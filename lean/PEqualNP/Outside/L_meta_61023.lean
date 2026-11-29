import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61023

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


def s0Mask : Nat := 25190400
def s0Goal : Nat := 8404992
def s0Words : List Nat := [24576, 8396800, 16793600, 25165824]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0Words, 3, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Links := dagLookupLinks 0x20820804 0x3c2a1503 6 3 4 3 1 3
def s0Data := fun i => decodeNode 3 7 0xc141418 i
def s0States := dagTrace s0Mask s0Words 2 s0Data
def s0Moves := @dagMoves 25 []
theorem s0Autos : DagMovesOK s0Mask s0Goal 25 s0Moves :=
  @dagMovesOfCheck 25 s0Mask s0Goal [] rfl
def s0Cut := dagKnownCloses s0Goal s0Cuts
def s0Tags := dagTraceTags s0Mask 4 (dagTagBases s0Words 0xc3c3 0xaa55 4) 2 s0Data
def s0Check := dagCheckNode s0Mask s0Goal none s0Cut 4 s0States s0Moves s0Links (0xc05c1a170c0381a0e,4) s0Tags
def s0Root (token : Nat) : Bool :=
  let state := rootState s0Words 2 token
  !dagAllowedRoot [] state.2.1 || dagLocal s0Mask s0Goal none s0Cut state ||
    dagRef 4 s0States s0Moves s0Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootsCheckBlock0 : treeBlock 0 16 s0Root = true := by decide +kernel
theorem s0RootsCheck : treeBlock 0 16 s0Root = true := s0RootsCheckBlock0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock0 : treeBlock 0 4 s0Check = true := by decide +kernel
theorem s0Nodes : treeBlock 0 4 s0Check = true := s0NodesBlock0

theorem s0Roots : dagCheckRoots s0Mask s0Goal none s0Cut []
    (dagRef 4 s0States s0Moves s0Links 0) s0Words 2 = true := s0RootsCheck
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0Words s0Goal 3 := by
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


def s1Mask : Nat := 20992000
def s1Goal : Nat := 4210688
def s1Words : List Nat := [20480, 4198400, 16793600, 20971520]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1Words, 3, s1Goal)
def s1Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5eb49ca307b98d5a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1Words s1Goal 3 := by
  apply lowerRelabelMasked s1Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s2Mask : Nat := 29388800
def s2Goal : Nat := 12599296
def s2Words : List Nat := [28672, 4198400, 8396800, 16793600, 29360128]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2Words, 4, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s1Fact]
def s2Links := dagLookupLinks 0xccc3 0x593809 4 2 5 2 1 2
def s2Data := fun i => decodeNode 2 7 0x193024 i
def s2States := dagTrace s2Mask s2Words 3 s2Data
def s2Moves := @dagMoves 25 []
theorem s2Autos : DagMovesOK s2Mask s2Goal 25 s2Moves :=
  @dagMovesOfCheck 25 s2Mask s2Goal [] rfl
def s2Cut := dagKnownCloses s2Goal s2Cuts
def s2Tags := dagTraceTags s2Mask 9 (dagTagBases s2Words 0x1f803f007007 0x1249224892db 9) 3 s2Data
def s2Check := dagCheckNode s2Mask s2Goal none s2Cut 3 s2States s2Moves s2Links (0x30170685c18170c0581a1606058300e06838180e,9) s2Tags
def s2Root (token : Nat) : Bool :=
  let state := rootState s2Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s2Mask s2Goal none s2Cut state ||
    dagRef 3 s2States s2Moves s2Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootsCheckBlock0 : treeBlock 0 32 s2Root = true := by decide +kernel
theorem s2RootsCheck : treeBlock 0 32 s2Root = true := s2RootsCheckBlock0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2NodesBlock0 : treeBlock 0 3 s2Check = true := by decide +kernel
theorem s2Nodes : treeBlock 0 3 s2Check = true := s2NodesBlock0

theorem s2Roots : dagCheckRoots s2Mask s2Goal none s2Cut []
    (dagRef 3 s2States s2Moves s2Links 0) s2Words 3 = true := s2RootsCheck
theorem s2Known : Known s2Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s0Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2Words s2Goal 4 := by
  apply lowerDag _ _ _ _ s2Autos _ _ _ s2Known _ s2Roots s2Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2Words; decide +kernel
  · decide +kernel
  · simp only [s2Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s3Mask : Nat := 811008
def s3Goal : Nat := 278528
def s3Words : List Nat := [24576, 270336, 540672, 786432]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3Words, 3, s3Goal)
def s3Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x13962f6ad2307b9ac5a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3Words s3Goal 3 := by
  apply lowerRelabelMasked s3Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s4Mask : Nat := 25976832
def s4Goal : Nat := 8667136
def s4Words : List Nat := [24576, 786432, 8658944, 17317888, 25165824]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4Words, 4, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s3Fact]
def s4Links := dagLookupLinks 0xccc3 0xb4c85 4 2 4 2 1 2
def s4Data := fun i => decodeNode 2 6 0x34914 i
def s4States := dagTrace s4Mask s4Words 3 s4Data
def s4Moves := @dagMoves 25 []
theorem s4Autos : DagMovesOK s4Mask s4Goal 25 s4Moves :=
  @dagMovesOfCheck 25 s4Mask s4Goal [] rfl
def s4Cut := dagKnownCloses s4Goal s4Cuts
def s4Tags := dagTraceTags s4Mask 9 (dagTagBases s4Words 0x1c003fe07007 0x124db1252449 9) 3 s4Data
def s4Check := dagCheckNode s4Mask s4Goal none s4Cut 3 s4States s4Moves s4Links (0x30170985c1a170c048261206848300e098381a0e,9) s4Tags
def s4Root (token : Nat) : Bool :=
  let state := rootState s4Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s4Mask s4Goal none s4Cut state ||
    dagRef 3 s4States s4Moves s4Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootsCheckBlock0 : treeBlock 0 32 s4Root = true := by decide +kernel
theorem s4RootsCheck : treeBlock 0 32 s4Root = true := s4RootsCheckBlock0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4NodesBlock0 : treeBlock 0 3 s4Check = true := by decide +kernel
theorem s4Nodes : treeBlock 0 3 s4Check = true := s4NodesBlock0

theorem s4Roots : dagCheckRoots s4Mask s4Goal none s4Cut []
    (dagRef 3 s4States s4Moves s4Links 0) s4Words 3 = true := s4RootsCheck
theorem s4Known : Known s4Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s0Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4Words s4Goal 4 := by
  apply lowerDag _ _ _ _ s4Autos _ _ _ s4Known _ s4Roots s4Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4Words; decide +kernel
  · decide +kernel
  · simp only [s4Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s5Mask : Nat := 20992640
def s5Goal : Nat := 4210816
def s5Words : List Nat := [640, 20480, 4198528, 16794112, 20971520]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5Words, 4, s5Goal)
def s5Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5eb449e728b9907b56a418a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5Words s5Goal 4 := by
  apply lowerRelabelMasked s5Rows s4Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s6Mask : Nat := 29389696
def s6Goal : Nat := 12599424
def s6Words : List Nat := [896, 28672, 4198528, 8397056, 16794112, 29360128]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6Words, 6, s6Goal)
def s6Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s5Fact]
def s6Links := dagLookupLinks 0xd82d61d60d41d40d02d00ce1ce0cc1c06be1be0be0bc1b63b60b41b40b40b02ae1ae0ae0ae0ae0a839a79a09a09439409219209018a38a08a08a08a08438408407297017007006e16646606416216206015845805805805615035005004c24a14814804613e43c13a13a03a03a03a0343340340267260260260203010 0x4f3284d31c490284f9344d9344b0284b0104902451c40503304e3284c31c4a034480284401c4462846934453344301c4101c3f6343e31c39010106203931d380080f92c3c6293b32a2831e3a01137010340083532a2431e3402a3001c30010326343131c2f0282a6201d314230080592c2d6291c6202c32a2b329293282831427011220082301c2301c1a6202532a243142202a200281d31c1d3280192c1e3291c31d19008183141a31d1902a1701c150341401c100100931c1001c0d62a1231d1102a0f0120901c080280a62009314080110392c0d6200c31d0b02a070280601e05012036290201e010124703f4203e4003d3d03b3603a330392e03726036210351f02f1b02e1602d1301f0e01b040170000f 12 5 12 7 1 5
def s6Data := fun i => decodeNode 7 19 0x31024198489349e651224d2698e48010960692009248144803f012690ccd21b144401c8607c00072081e806347c638f80ec0314b732a6e022dcc75c004380106e07400ca9a0153403900c68bcc717808300285e06e018a53995273294ec40a8ca1398a270114e06c00ca9118a2201c46054880d400142002f0065270ca0e98e9c02e0063a5c0a8b98a1801c2e05a000d0a00e1401f0063a3c0a8780e100121e03601880298e8502a0ac4020c504008880280a03c14048280b806290203c04048080780 i
def s6States := dagTrace s6Mask s6Words 5 s6Data
def s6Moves := @dagMoves 25 []
theorem s6Autos : DagMovesOK s6Mask s6Goal 25 s6Moves :=
  @dagMovesOfCheck 25 s6Mask s6Goal [] rfl
def s6Cut := dagKnownCloses s6Goal s6Cuts
def s6Tags := dagTraceTags s6Mask 20 (dagTagBases s6Words 0xffc00003e0f800007c1f003e00001f 0x8421094a524a529210846318c18c63 20) 5 s6Data
def s6Check := dagCheckNode s6Mask s6Goal none s6Cut 82 s6States s6Moves s6Links (0xc05c1a170605c12170405c30160685818160485810160c0381a0e06038120e0403830070681c18070481c1007,20) s6Tags
def s6Root (token : Nat) : Bool :=
  let state := rootState s6Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s6Mask s6Goal none s6Cut state ||
    dagRef 82 s6States s6Moves s6Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootsCheckBlock0 : treeBlock 0 32 s6Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootsCheckBlock32 : treeBlock 32 32 s6Root = true := by decide +kernel
theorem s6RootsCheck : treeBlock 0 64 s6Root = true := (@treeBlock_merge 0 32 32 s6Root s6RootsCheckBlock0 s6RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6NodesBlock0 : treeBlock 0 8 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6NodesBlock8 : treeBlock 8 8 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6NodesBlock16 : treeBlock 16 8 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6NodesBlock24 : treeBlock 24 8 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6NodesBlock32 : treeBlock 32 8 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6NodesBlock40 : treeBlock 40 8 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6NodesBlock48 : treeBlock 48 8 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6NodesBlock56 : treeBlock 56 8 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6NodesBlock64 : treeBlock 64 8 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6NodesBlock72 : treeBlock 72 8 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6NodesBlock80 : treeBlock 80 2 s6Check = true := by decide +kernel
theorem s6Nodes : treeBlock 0 82 s6Check = true := (@treeBlock_merge 0 40 42 s6Check (@treeBlock_merge 0 16 24 s6Check (@treeBlock_merge 0 8 8 s6Check s6NodesBlock0 s6NodesBlock8) (@treeBlock_merge 16 8 16 s6Check s6NodesBlock16 (@treeBlock_merge 24 8 8 s6Check s6NodesBlock24 s6NodesBlock32))) (@treeBlock_merge 40 24 18 s6Check (@treeBlock_merge 40 8 16 s6Check s6NodesBlock40 (@treeBlock_merge 48 8 8 s6Check s6NodesBlock48 s6NodesBlock56)) (@treeBlock_merge 64 8 10 s6Check s6NodesBlock64 (@treeBlock_merge 72 8 2 s6Check s6NodesBlock72 s6NodesBlock80))))

theorem s6Roots : dagCheckRoots s6Mask s6Goal none s6Cut []
    (dagRef 82 s6States s6Moves s6Links 0) s6Words 5 = true := s6RootsCheck
theorem s6Known : Known s6Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s2Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6Words s6Goal 6 := by
  apply lowerDag _ _ _ _ s6Autos _ _ _ s6Known _ s6Roots s6Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6Words; decide +kernel
  · decide +kernel
  · simp only [s6Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s7Mask : Nat := 29361052
def s7Goal : Nat := 12583056
def s7Words : List Nat := [28, 896, 4194436, 8388872, 16777744, 29360128]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7Words, 6, s7Goal)
def s7Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca3079062735283b16a31420 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7Words s7Goal 6 := by
  apply lowerRelabelMasked s7Rows s6Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s8Mask : Nat := 27289600
def s8Goal : Nat := 10502144
def s8Words : List Nat := [26624, 2099200, 8396800, 16793600, 27262976]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8Words, 4, s8Goal)
def s8Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6d49ca307b9ab62928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8Words s8Goal 4 := by
  apply lowerRelabelMasked s8Rows s2Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s9Mask : Nat := 25165848
def s9Goal : Nat := 8388624
def s9Words : List Nat := [24, 8388616, 16777232, 25165824]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9Words, 3, s9Goal)
def s9Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307906e6b16a4a0e628820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9Words s9Goal 3 := by
  apply lowerRelabelMasked s9Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s10Mask : Nat := 27263002
def s10Goal : Nat := 10485778
def s10Words : List Nat := [26, 2097154, 8388616, 16777232, 27262976]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10Words, 4, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact]
def s10Links := dagLookupLinks 0x882 0x3c0d 4 2 5 2 1 2
def s10Data := fun i => decodeNode 2 7 0x3834 i
def s10States := dagTrace s10Mask s10Words 3 s10Data
def s10Moves := @dagMoves 25 []
theorem s10Autos : DagMovesOK s10Mask s10Goal 25 s10Moves :=
  @dagMovesOfCheck 25 s10Mask s10Goal [] rfl
def s10Cut := dagKnownCloses s10Goal s10Cuts
def s10Tags := dagTraceTags s10Mask 8 (dagTagBases s10Words 0xf00cc0330f 0xaaaa550055 8) 3 s10Data
def s10Check := dagCheckNode s10Mask s10Goal none s10Cut 2 s10States s10Moves s10Links (0xc05c06170c05406150c01006040c0040601,8) s10Tags
def s10Root (token : Nat) : Bool :=
  let state := rootState s10Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s10Mask s10Goal none s10Cut state ||
    dagRef 2 s10States s10Moves s10Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10RootsCheckBlock0 : treeBlock 0 32 s10Root = true := by decide +kernel
theorem s10RootsCheck : treeBlock 0 32 s10Root = true := s10RootsCheckBlock0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock0 : treeBlock 0 2 s10Check = true := by decide +kernel
theorem s10Nodes : treeBlock 0 2 s10Check = true := s10NodesBlock0

theorem s10Roots : dagCheckRoots s10Mask s10Goal none s10Cut []
    (dagRef 2 s10States s10Moves s10Links 0) s10Words 3 = true := s10RootsCheck
theorem s10Known : Known s10Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s9Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10Words s10Goal 4 := by
  apply lowerDag _ _ _ _ s10Autos _ _ _ s10Known _ s10Roots s10Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10Words; decide +kernel
  · decide +kernel
  · simp only [s10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    subst b
    decide +kernel


def s11Mask : Nat := 25190424
def s11Goal : Nat := 8405008
def s11Words : List Nat := [24, 24576, 8396808, 16793616, 25165824]
def s11Fact : Nat × List Nat × Nat × Nat := (s11Mask, s11Words, 4, s11Goal)
def s11Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xd75ab4192728df107b16a4a0e628820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11Words s11Goal 4 := by
  apply lowerRelabelMasked s11Rows s4Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s12Mask : Nat := 18892800
def s12Goal : Nat := 2113536
def s12Words : List Nat := [18432, 2099200, 16793600, 18874368]
def s12Fact : Nat × List Nat × Nat × Nat := (s12Mask, s12Words, 3, s12Goal)
def s12Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18aded49ca307b96d62928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12Words s12Goal 3 := by
  apply lowerRelabelMasked s12Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s13Mask : Nat := 18892818
def s13Goal : Nat := 2113554
def s13Words : List Nat := [18, 18432, 2099202, 16793616, 18874368]
def s13Fact : Nat × List Nat × Nat × Nat := (s13Mask, s13Words, 4, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s12Fact]
def s13Links := dagLookupLinks 0x882 0x3a16 4 2 5 2 1 2
def s13Data := fun i => decodeNode 2 7 0x3458 i
def s13States := dagTrace s13Mask s13Words 3 s13Data
def s13Moves := @dagMoves 25 []
theorem s13Autos : DagMovesOK s13Mask s13Goal 25 s13Moves :=
  @dagMovesOfCheck 25 s13Mask s13Goal [] rfl
def s13Cut := dagKnownCloses s13Goal s13Cuts
def s13Tags := dagTraceTags s13Mask 8 (dagTagBases s13Words 0xc03cc3300f 0xaaaa555500 8) 3 s13Data
def s13Check := dagCheckNode s13Mask s13Goal none s13Cut 2 s13States s13Moves s13Links (0xc05416150c038160e0c01016040c0041601,8) s13Tags
def s13Root (token : Nat) : Bool :=
  let state := rootState s13Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s13Mask s13Goal none s13Cut state ||
    dagRef 2 s13States s13Moves s13Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootsCheckBlock0 : treeBlock 0 32 s13Root = true := by decide +kernel
theorem s13RootsCheck : treeBlock 0 32 s13Root = true := s13RootsCheckBlock0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock0 : treeBlock 0 2 s13Check = true := by decide +kernel
theorem s13Nodes : treeBlock 0 2 s13Check = true := s13NodesBlock0

theorem s13Roots : dagCheckRoots s13Mask s13Goal none s13Cut []
    (dagRef 2 s13States s13Moves s13Links 0) s13Words 3 = true := s13RootsCheck
theorem s13Known : Known s13Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s12Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13Words s13Goal 4 := by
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

    subst b
    decide +kernel


def s14Mask : Nat := 27289626
def s14Goal : Nat := 10502162
def s14Words : List Nat := [26, 26624, 2099202, 8396808, 16793616, 27262976]
def s14Fact : Nat × List Nat × Nat × Nat := (s14Mask, s14Words, 6, s14Goal)
def s14Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact, s10Fact, s11Fact, s13Fact]
def s14Links := dagLookupLinks 0xec7d83a0f40e43c8380e84cc398320e40bc7782f05a2b03602c0561a07402805009c320e30c608c1182113c3780f01c1380700d09a0321586b0160282500985302604c09052024048088500810 0x1a9943331c62050d64d19c9a319346d880d0ca1918e300285a038b40a1719a2c02856038a40a1400e2401c48650998d1298e230283e01084ca9000f1e0103202068c50c80f1c32a3603c60070b31a1531c24c404004880141332a226503c07869950c01e1403818070118a0101c5e07ea80f9381ea203b3a0745c0e4a01b8e0361606a240bc40170702d0a03e1006c180b8000f 11 5 12 6 1 5
def s14Data := fun i => decodeNode 6 18 0x31030934d4ca30934ccc730934c40a3003f00cd2b028b40a2b01cac0f80028a0072803d018d2331c8cca240288c0ec032a78079e0087c041e03a00ca9801e60c51901e640718039018d1531c540dc032a3d88123283c0a1001e3c0d8032a30078c03500070a02f000b8002d00070601f0006c001700c50201c0403c0 i
def s14States := dagTrace s14Mask s14Words 5 s14Data
def s14Moves := @dagMoves 25 []
theorem s14Autos : DagMovesOK s14Mask s14Goal 25 s14Moves :=
  @dagMovesOfCheck 25 s14Mask s14Goal [] rfl
def s14Cut := dagKnownCloses s14Goal s14Cuts
def s14Tags := dagTraceTags s14Mask 20 (dagTagBases s14Words 0xff00000ff0f00000f00f00f00000ff 0x888888888855555222226666611111 20) 5 s14Data
def s14Check := dagCheckNode s14Mask s14Goal none s14Cut 55 s14States s14Moves s14Links (0xc05c1a170585c06170c0541a150585406150c0381a0e05838060e0c0101a040581006040c0041a01058040601,20) s14Tags
def s14Root (token : Nat) : Bool :=
  let state := rootState s14Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s14Mask s14Goal none s14Cut state ||
    dagRef 55 s14States s14Moves s14Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14RootsCheckBlock0 : treeBlock 0 32 s14Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14RootsCheckBlock32 : treeBlock 32 32 s14Root = true := by decide +kernel
theorem s14RootsCheck : treeBlock 0 64 s14Root = true := (@treeBlock_merge 0 32 32 s14Root s14RootsCheckBlock0 s14RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock0 : treeBlock 0 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock8 : treeBlock 8 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock16 : treeBlock 16 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock24 : treeBlock 24 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock32 : treeBlock 32 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock40 : treeBlock 40 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock48 : treeBlock 48 7 s14Check = true := by decide +kernel
theorem s14Nodes : treeBlock 0 55 s14Check = true := (@treeBlock_merge 0 24 31 s14Check (@treeBlock_merge 0 8 16 s14Check s14NodesBlock0 (@treeBlock_merge 8 8 8 s14Check s14NodesBlock8 s14NodesBlock16)) (@treeBlock_merge 24 16 15 s14Check (@treeBlock_merge 24 8 8 s14Check s14NodesBlock24 s14NodesBlock32) (@treeBlock_merge 40 8 7 s14Check s14NodesBlock40 s14NodesBlock48)))

theorem s14Roots : dagCheckRoots s14Mask s14Goal none s14Cut []
    (dagRef 55 s14States s14Moves s14Links 0) s14Words 5 = true := s14RootsCheck
theorem s14Known : Known s14Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s13Stock) s11Stock) s10Stock) s8Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14Words s14Goal 6 := by
  apply lowerDag _ _ _ _ s14Autos _ _ _ s14Known _ s14Roots s14Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s14Words; decide +kernel
  · decide +kernel
  · simp only [s14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


def s15Mask : Nat := 23069398
def s15Goal : Nat := 6291602
def s15Words : List Nat := [22, 704, 2097218, 4194436, 16777744, 23068672]
def s15Fact : Nat × List Nat × Nat × Nat := (s15Mask, s15Words, 6, s15Goal)
def s15Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x225c349ca3079d2e3358b520b6c0ea0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15Words s15Goal 6 := by
  apply lowerRelabelMasked s15Rows s14Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s16Mask : Nat := 31458270
def s16Goal : Nat := 14680210
def s16Words : List Nat := [30, 960, 2097218, 4194436, 8388872, 16777744, 31457280]
def s16Fact : Nat × List Nat × Nat × Nat := (s16Mask, s16Words, 7, s16Goal)
def s16Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact, s15Fact]
def s16Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s16Data := fun i => decodeNode 1 2 0x0 i
def s16States := dagTrace s16Mask s16Words 6 s16Data
def s16Moves := @dagMoves 25 []
theorem s16Autos : DagMovesOK s16Mask s16Goal 25 s16Moves :=
  @dagMovesOfCheck 25 s16Mask s16Goal [] rfl
def s16Cut := dagKnownCloses s16Goal s16Cuts
def s16Tags := dagTraceTags s16Mask 36 (dagTagBases s16Words 0xffffc0000000000fc0fc000000003f03f000000fc003f00003f000000000fff 0x820820820c30c30c3028a28a28a04104104110410410471c71c71c0c30c30c3 36) 6 s16Data
def s16Check := dagCheckNode s16Mask s16Goal none s16Cut 0 s16States s16Moves s16Links (0xc05c12170405c0c170185c04170c0581216040580c160185804160c0541215040540c150185404150c01c12070401c0c070181c04070c0101204040100c040181004040c0041201040040c01018040401,36) s16Tags
def s16Root (token : Nat) : Bool :=
  let state := rootState s16Words 6 token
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
theorem s16RootsCheck : treeBlock 0 128 s16Root = true := (@treeBlock_merge 0 64 64 s16Root (@treeBlock_merge 0 32 32 s16Root s16RootsCheckBlock0 s16RootsCheckBlock32) (@treeBlock_merge 64 32 32 s16Root s16RootsCheckBlock64 s16RootsCheckBlock96))

theorem s16Nodes : treeBlock 0 0 s16Check = true := rfl

theorem s16Roots : dagCheckRoots s16Mask s16Goal none s16Cut []
    (dagRef 0 s16States s16Moves s16Links 0) s16Words 6 = true := s16RootsCheck
theorem s16Known : Known s16Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s15Stock) s7Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16Words s16Goal 7 := by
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

    rcases h with rfl | rfl <;> decide +kernel


def s17Mask : Nat := 25952280
def s17Goal : Nat := 8650768
def s17Words : List Nat := [24, 786432, 8650760, 17301520, 25165824]
def s17Fact : Nat × List Nat × Nat × Nat := (s17Mask, s17Words, 4, s17Goal)
def s17Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307906e6b16a4a0e628820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17Words s17Goal 4 := by
  apply lowerRelabelMasked s17Rows s4Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s18Mask : Nat := 25976856
def s18Goal : Nat := 8667152
def s18Words : List Nat := [24, 24576, 786432, 8658952, 17317904, 25165824]
def s18Fact : Nat × List Nat × Nat × Nat := (s18Mask, s18Words, 5, s18Goal)
def s18Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s17Fact, s11Fact]
def s18Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s18Data := fun i => decodeNode 1 2 0x0 i
def s18States := dagTrace s18Mask s18Words 4 s18Data
def s18Moves := @dagMoves 25 []
theorem s18Autos : DagMovesOK s18Mask s18Goal 25 s18Moves :=
  @dagMovesOfCheck 25 s18Mask s18Goal [] rfl
def s18Cut := dagKnownCloses s18Goal s18Cuts
def s18Tags := dagTraceTags s18Mask 16 (dagTagBases s18Words 0xf00000ffff000f0000f0000f 0x8888cccc3333444422221111 16) 4 s18Data
def s18Check := dagCheckNode s18Mask s18Goal none s18Cut 0 s18States s18Moves s18Links (0xc05c26170685c06170c04826120684806120c038260e06838060e0c0102604068100604,16) s18Tags
def s18Root (token : Nat) : Bool :=
  let state := rootState s18Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s18Mask s18Goal none s18Cut state ||
    dagRef 0 s18States s18Moves s18Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootsCheckBlock0 : treeBlock 0 32 s18Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootsCheckBlock32 : treeBlock 32 32 s18Root = true := by decide +kernel
theorem s18RootsCheck : treeBlock 0 64 s18Root = true := (@treeBlock_merge 0 32 32 s18Root s18RootsCheckBlock0 s18RootsCheckBlock32)

theorem s18Nodes : treeBlock 0 0 s18Check = true := rfl

theorem s18Roots : dagCheckRoots s18Mask s18Goal none s18Cut []
    (dagRef 0 s18States s18Moves s18Links 0) s18Words 4 = true := s18RootsCheck
theorem s18Known : Known s18Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s17Stock) s4Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18Words s18Goal 5 := by
  apply lowerDag _ _ _ _ s18Autos _ _ _ s18Known _ s18Roots s18Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s18Words; decide +kernel
  · decide +kernel
  · simp only [s18Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s19Mask : Nat := 20992660
def s19Goal : Nat := 4210832
def s19Words : List Nat := [20, 640, 20480, 4198532, 16794128, 20971520]
def s19Fact : Nat × List Nat × Nat × Nat := (s19Mask, s19Words, 5, s19Goal)
def s19Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5eb449e728b9907b56a418a410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19Words s19Goal 5 := by
  apply lowerRelabelMasked s19Rows s18Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s20Mask : Nat := 29389724
def s20Goal : Nat := 12599440
def s20Words : List Nat := [28, 896, 28672, 4198532, 8397064, 16794128, 29360128]
def s20Fact : Nat × List Nat × Nat × Nat := (s20Mask, s20Words, 7, s20Goal)
def s20Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s7Fact, s19Fact]
def s20Links := dagLookupLinks 0xd207442d103402cf0b3a1cd0f340cd03302cc032e1ca0f242c903202c803200c68f1a0c493120c483120c407100c403100c4030e1bf26fc0be86f81be02f61bc8af20bc06cf1b28ac62af92bc1af02bc0ae86b43ad02b40ad02b40a922a40a886a20a882a20a692943a4868c3a20a880a186860a1067e39f827e09e8a7819e027809d867419d026a59436500928e4a08f9a3838d863608d823418b8e2e08b062a18a822a085aa160858212284821208482101828dfc77e85f817c11f007c01ee17b81ee07b81e837a01d887585d607489c097001be16f81ba26e81b816e01b806d85b226c81b016c01b006c01a8464ad90164018a362818a0610d821608180160017a35e817815d857605c896e25a0d661590564059016405901621559956055055215481501540136d4d053024c012e14b052a14a81262498124148091654581160458116045810a637d8da23490ca4310cc212f88bc12e08b042c00ae1281c9e127809c127009a1250c94023108c023008c023007c81f007a11e807a01e807811d847411d007211b886c116a4581160058014104c2120846110884010f843e00f043630d802c50b002c00a082800a002420238004 0xe302877014388071ec050e101c799943800d1b8050f33287681436c041e2638f00106e00e3b98a1c0668ed02875014364041d4068e501c6f1943a00d1ce0507f31872814378091ae018dc01c6e00e38e4b1c4c54e16267019537cc75bc632dd3146d81535c039b2068d60286b00835cc71aa068d33347c61c3de4d9eb264f46364b3153c8cd9de6649f31d7601b3ac0d5d2052e60257200eb68071b0022d400d6900431d8d1820689562a5880433589128668c63286001432c07196c50cd9346618e32807191258c76204a194b18c758a054bf01e6180eab002186650c16206018eafc0790c0248231e5e00f2cc020e40207731c5e01a2e806172050b70105c80e2dc07174650b80345b00e2d0cd166050ae3285780c2b8c5162c40b002a568142b00787c024d092d67c963398ad92c4ec432a4898f3080ad7c054bd0295d80fad406d64012ab0084e31a2a4c611a0683292c4ab1029cc64f80526401921004291891366508c0285100e2898a149268a331c5080e2240a1100509d92c4e31026cc74626287f0254500f23c0750e0387a0111f804264ca13002079010419941e0c71260509592c4a3152180a904052920193b8088f802100650806244819823cca0ec0386300c2d00e221880b46322c00846b10230c74566288b0264500f2240750e038860083980e20c060e40202962042193208c50fc03c7501d3880e1b0048c401a4b008400141fcc90fc068740283c80e1c80a0f00306100c3a18a1cc068c201c720083e4961ed880f46546031a3b98a1d80a8ea0527102835809180034920105f00c2f18c1bc0d0dc0386c034358141a4030d0050680103498e19c0d0cc0505a01c3098e184ca0b20505801c2a80817cca0ae0505401c2d00e148070b00385b6200698a168078b20225700e22804154070a80185202832496045880c6654623293018e978c68886285d02a2e0149580a0a603c5101d2800411c030980384a01026014120060940504601c240081180608e6484501c27318134cd0960504901c220061098808264c02314200150fc0787c010a892d534962958ad40c4e9f62118310278cad34654973274b18aa44c511c0568502a408149f407ce003a6d01b3500999403c9e01a430091e8040b80d04405032629138148840a006010383241898e0b40a0380383731c0d80e0d404034020373280c80e0680406a6501901c1c31a0d8ca030050340101600e0ca4b0626542b02a148148540742201a020081280e0b0040580382e6201680e8ac0445263a2401d0a0090180204f258266200a98e8940a84805213012080070140203cc401e6200d80c068040340381b3280c80e03c03044c42216201018f87cc543a6281c01f0c00d85c04c2001e0f00c0ab140500d0260500e00c0798e0340a01e6380c0280580e03cc70140500b0100580802c0401a6380c01c050080458a0206500e31c0481a0200a00c0500501c01b100080447725a3a92c1c9958ccc9c6063a2f02b150150a00a44603a1601c0900981c03c08012010086883d2a81c8780d40005a 14 5 12 8 1 5
def s20Data := fun i => decodeNode 8 20 0xc38d2936d2028f6932d2636d2328f3336d231cf0010f0332d2628ed028ed036d2035d2034ea029d2034e7028e7025d2028e501dd292cdb62adb626db32adb31ddb319db314db01cdc02adb01cd2034d9011d231cd5010d6034d500dd2334d3008d207a0092dab92cab62bab934ca31cca628cb01cca627ab92cc5620c531dc502ac532aab328c302bab620bf31dbf01ebf02aab029ab034bc01fab328b601cb9034b601cb701cb601bab334b3028b3009ab620ac02aac018af314ae028ac01eac008ab07200318a992d3d319a792c3d62b3d934a131ca1628a201ca16273d6213d32b3d92c9b6209b31d9b32a3d32898010983273d3153d92c9262a9202893019923143d3308f3288f02b3d6208631d860268601e8601d866208801c860088602a3d3268201883314820293d028803247e0347e01f3d92c716207132a7101c79018783147102a71029713147201a72008720287101d3d0346e01c6e01b3d0346b0286b0133d31c6601068034660286600f3d92c5032a50329503286131d503285f31a5002a50029506205701e570115701c5800e570285001c5500c5401e500285201d500085000d3d63044334440284c028440284a01c4401048324450184601c4500c440093d6203e3263e02a3e01e3e0083e0083d06a0092d0192c0132b0163434328373283432835010343270192c3132a3131d0102b016202b01d2b01c2c0112b02a0131d290290192c246202402a240292401d01621176201731f17315176201e3141701f173281901c1a01c1901b170131701c0162813034130281301301628083280831c0f31c0831c0a01c0a0100b0100a034080280800f010280501c050090162002011020080105a00 i
def s20States := dagTrace s20Mask s20Words 6 s20Data
def s20Moves := @dagMoves 25 []
theorem s20Autos : DagMovesOK s20Mask s20Goal 25 s20Moves :=
  @dagMovesOfCheck 25 s20Mask s20Goal [] rfl
def s20Cut := dagKnownCloses s20Goal s20Cuts
def s20Tags := dagTraceTags s20Mask 35 (dagTagBases s20Words 0x1fff800000000fe03fff000000001fc07f000007f000000001fc000000007f 0x102040810244891224264c99326224489122c183060c060c1830603060c183 35) 6 s20Data
def s20Check := dagCheckNode s20Mask s20Goal none s20Cut 249 s20States s20Moves s20Links (0x30170685c18170485c10170185c04170c0581a1606058121604058061601058300e06838180e04838100e01838040e0c01c1a070601c12070401c06070101c3004068101804048101004018100404,35) s20Tags
def s20Root (token : Nat) : Bool :=
  let state := rootState s20Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s20Mask s20Goal none s20Cut state ||
    dagRef 249 s20States s20Moves s20Links 0 token state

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
theorem s20RootsCheck : treeBlock 0 128 s20Root = true := (@treeBlock_merge 0 64 64 s20Root (@treeBlock_merge 0 32 32 s20Root s20RootsCheckBlock0 s20RootsCheckBlock32) (@treeBlock_merge 64 32 32 s20Root s20RootsCheckBlock64 s20RootsCheckBlock96))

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
theorem s20NodesBlock248 : treeBlock 248 1 s20Check = true := by decide +kernel
theorem s20Nodes : treeBlock 0 249 s20Check = true := (@treeBlock_merge 0 128 121 s20Check (@treeBlock_merge 0 64 64 s20Check (@treeBlock_merge 0 32 32 s20Check (@treeBlock_merge 0 16 16 s20Check (@treeBlock_merge 0 8 8 s20Check s20NodesBlock0 s20NodesBlock8) (@treeBlock_merge 16 8 8 s20Check s20NodesBlock16 s20NodesBlock24)) (@treeBlock_merge 32 16 16 s20Check (@treeBlock_merge 32 8 8 s20Check s20NodesBlock32 s20NodesBlock40) (@treeBlock_merge 48 8 8 s20Check s20NodesBlock48 s20NodesBlock56))) (@treeBlock_merge 64 32 32 s20Check (@treeBlock_merge 64 16 16 s20Check (@treeBlock_merge 64 8 8 s20Check s20NodesBlock64 s20NodesBlock72) (@treeBlock_merge 80 8 8 s20Check s20NodesBlock80 s20NodesBlock88)) (@treeBlock_merge 96 16 16 s20Check (@treeBlock_merge 96 8 8 s20Check s20NodesBlock96 s20NodesBlock104) (@treeBlock_merge 112 8 8 s20Check s20NodesBlock112 s20NodesBlock120)))) (@treeBlock_merge 128 64 57 s20Check (@treeBlock_merge 128 32 32 s20Check (@treeBlock_merge 128 16 16 s20Check (@treeBlock_merge 128 8 8 s20Check s20NodesBlock128 s20NodesBlock136) (@treeBlock_merge 144 8 8 s20Check s20NodesBlock144 s20NodesBlock152)) (@treeBlock_merge 160 16 16 s20Check (@treeBlock_merge 160 8 8 s20Check s20NodesBlock160 s20NodesBlock168) (@treeBlock_merge 176 8 8 s20Check s20NodesBlock176 s20NodesBlock184))) (@treeBlock_merge 192 32 25 s20Check (@treeBlock_merge 192 16 16 s20Check (@treeBlock_merge 192 8 8 s20Check s20NodesBlock192 s20NodesBlock200) (@treeBlock_merge 208 8 8 s20Check s20NodesBlock208 s20NodesBlock216)) (@treeBlock_merge 224 16 9 s20Check (@treeBlock_merge 224 8 8 s20Check s20NodesBlock224 s20NodesBlock232) (@treeBlock_merge 240 8 1 s20Check s20NodesBlock240 s20NodesBlock248)))))

theorem s20Roots : dagCheckRoots s20Mask s20Goal none s20Cut []
    (dagRef 249 s20States s20Moves s20Links 0) s20Words 6 = true := s20RootsCheck
theorem s20Known : Known s20Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s19Stock) s7Stock) s6Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20Words s20Goal 7 := by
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

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s21Mask : Nat := 27263834
def s21Goal : Nat := 10485778
def s21Words : List Nat := [26, 832, 2097218, 8388872, 16777744, 27262976]
def s21Fact : Nat × List Nat × Nat × Nat := (s21Mask, s21Words, 5, s21Goal)
def s21Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact]
def s21Links := dagLookupLinks 0xe78c62820804 0x501c56286934401c303d20391035002d 6 3 12 3 1 3
def s21Data := fun i => decodeNode 3 15 0x126918a280e403d007200d40168 i
def s21States := dagTrace s21Mask s21Words 4 s21Data
def s21Moves := @dagMoves 25 []
theorem s21Autos : DagMovesOK s21Mask s21Goal 25 s21Moves :=
  @dagMovesOfCheck 25 s21Mask s21Goal [] rfl
def s21Cut := dagKnownCloses s21Goal s21Cuts
def s21Tags := dagTraceTags s21Mask 20 (dagTagBases s21Words 0xffc00003e0f800007c1f00000003ff 0x84210c6318294a510842739ce08421 20) 4 s21Data
def s21Check := dagCheckNode s21Mask s21Goal none s21Cut 7 s21States s21Moves s21Links (0xc05c12170405c0c170185c30150485410150305406150c0101204040100c04018103001048041001030040601,20) s21Tags
def s21Root (token : Nat) : Bool :=
  let state := rootState s21Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s21Mask s21Goal none s21Cut state ||
    dagRef 7 s21States s21Moves s21Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock0 : treeBlock 0 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock32 : treeBlock 32 32 s21Root = true := by decide +kernel
theorem s21RootsCheck : treeBlock 0 64 s21Root = true := (@treeBlock_merge 0 32 32 s21Root s21RootsCheckBlock0 s21RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock0 : treeBlock 0 7 s21Check = true := by decide +kernel
theorem s21Nodes : treeBlock 0 7 s21Check = true := s21NodesBlock0

theorem s21Roots : dagCheckRoots s21Mask s21Goal none s21Cut []
    (dagRef 7 s21States s21Moves s21Links 0) s21Words 4 = true := s21RootsCheck
theorem s21Known : Known s21Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s10Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21Words s21Goal 5 := by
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

    subst b
    decide +kernel


def s22Mask : Nat := 27290458
def s22Goal : Nat := 10502162
def s22Words : List Nat := [26, 832, 26624, 2099266, 8397064, 16794128, 27262976]
def s22Fact : Nat × List Nat × Nat × Nat := (s22Mask, s22Words, 7, s22Goal)
def s22Cuts : List (Nat × List Nat × Nat × Nat) := [s14Fact, s21Fact]
def s22Links := dagLookupLinks 0x20247f0de8a7811de17689d817509d217389c457085be26f81be06f81be06e89b436a95a4367119a16681943640990063858e0630586361818225d997415d017215b896835a0166157915e057815a25681562558154152954625105440508542050813e24d911cd4685181458516045050e343050c043010c043010c03e28f803e00f423d00f023c00ec23b00ea13a80ea03988e603980e223880e203788bd12e84b622c88b012c00ae12990a222880a0128009c227009c026849a02680962250494020a48011f847e01f047631d807221c046e11b806641980660198062217885e017043d00f003c00e843810e003610d803220c803010c002e10a882a00a04280098426009042400238004 0x9493045194204c70da050893284018e1b00a1292643a62946195214ca10663c7f31c3a8151c40a4d60506501149b14244ca0fc6388f0283e98e24e4d0f86387d31c48c9a1f0c70f60208f9343d00825310124c50903283c98e2380a0e80388cc403980e220c710e038866261c18e98c0751526c8993542c9a0dcc74c403a38628169941a00a107880376281599419c0a0fcc487e6263c18e9c0074fa6387b01c3eb141ed8a0fd2687c31c3d00e1e24d058c60819364049a9fe4d0f2c647731d3780e9d0070e926875c403980e18cca0e0638610103849a1c7100c46506f31c2f8081a8078d00246a934303121a24d0db26c6c93535c9a1a4078ce02463328308141800a0c72686193430012197100c8660623282f81425f1092d88295c4046c9f0d98a516654843284118f1d8c70e40546e02933014178044aa6505431c2999a164070b0c605333427814120040ab258546290731014cca8a46284e02a26014928074a20243f0082781413804098638430102518e10804090020460342280e10c0d084050403341f8081730e0b726a1292c2d31b0c98a820c52336202b99b158c78a06384d0362581a9240a48e03c44019208088f80205e6503a92c1718e0e0ca05a6382c31c1c49a0eb10073278373281598e0a8cd04e050340241519a0980a05ac402d934163180940705f2582e62915b108318805465429314120150880a42e01025028128140940704e6502602812008088c70380201b0100d008064c70400681f0280f00e06c0a0340381c0340c80c05c040798703b9351b4968464b06ac6c3362a09b148c98806266c3031e1418e08c0d84206a1d0190c0088580201c6380c31c05014038c700e0380c32805014014070060200701c0281a00c0d0298701392c093150458a420c400f3360699502cc781206c080350301501007404022010082e83e8f41d42a0da0005d 14 5 12 8 1 5
def s22Data := fun i => decodeNode 8 20 0xc425ec415ec405ec408e934936288e934913288e9348f0288e93e5ec408c32a5e936859358531c8701c8762686934853285ec408331e5e9367793577934779347a6287d31c7a6287b01c7a632779347831d7731c5ec40739347401c7302a5ec406f9347031c6f0295e9366793567934679346a01e6793468012670285ec405f3305f934633285f93460024600285f0115e07d00c383e9353e6363e01c59630583363e31e3e92c516295132a51314510125131c3e0284e0104e0363e31c4c0353e31c4a0293e0104801e3e0344501c450193e03442028420113e3343f0103f0083e07500c381693516c403793c37934383283792d16636160243462a16620163361631e1692c29629299342c6302c6212932a293142931c16328240282401c25010240361631c22035160341e0281e01c1e01916034190281a01c1a0181901116010170081606d00c380192c0162a0162901620013360131c0e32a013280c31e010280a036010350101c0702a010340501d0103403011010080105d00 i
def s22States := dagTrace s22Mask s22Words 6 s22Data
def s22Moves := @dagMoves 25 []
theorem s22Autos : DagMovesOK s22Mask s22Goal 25 s22Moves :=
  @dagMovesOfCheck 25 s22Mask s22Goal [] rfl
def s22Cut := dagKnownCloses s22Goal s22Cuts
def s22Tags := dagTraceTags s22Mask 35 (dagTagBases s22Words 0x1fff800000000fffc07f000000001fc000fe0007f000000000000000003fff 0x102040810244891224254a952a5244891224c183060c070e1c387010204081 35) 6 s22Data
def s22Check := dagCheckNode s22Mask s22Goal none s22Cut 152 s22States s22Moves s22Links (0x30170685c16170485c10170305c06170c0541a15058541215040540c1501854300e06838160e04838100e03038060e0c0101a04058101204040100c04018103001068041601048041001030040601,35) s22Tags
def s22Root (token : Nat) : Bool :=
  let state := rootState s22Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s22Mask s22Goal none s22Cut state ||
    dagRef 152 s22States s22Moves s22Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22RootsCheckBlock0 : treeBlock 0 32 s22Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22RootsCheckBlock32 : treeBlock 32 32 s22Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22RootsCheckBlock64 : treeBlock 64 32 s22Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22RootsCheckBlock96 : treeBlock 96 32 s22Root = true := by decide +kernel
theorem s22RootsCheck : treeBlock 0 128 s22Root = true := (@treeBlock_merge 0 64 64 s22Root (@treeBlock_merge 0 32 32 s22Root s22RootsCheckBlock0 s22RootsCheckBlock32) (@treeBlock_merge 64 32 32 s22Root s22RootsCheckBlock64 s22RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock0 : treeBlock 0 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock8 : treeBlock 8 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock16 : treeBlock 16 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock24 : treeBlock 24 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock32 : treeBlock 32 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock40 : treeBlock 40 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock48 : treeBlock 48 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock56 : treeBlock 56 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock64 : treeBlock 64 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock72 : treeBlock 72 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock80 : treeBlock 80 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock88 : treeBlock 88 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock96 : treeBlock 96 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock104 : treeBlock 104 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock112 : treeBlock 112 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock120 : treeBlock 120 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock128 : treeBlock 128 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock136 : treeBlock 136 8 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NodesBlock144 : treeBlock 144 8 s22Check = true := by decide +kernel
theorem s22Nodes : treeBlock 0 152 s22Check = true := (@treeBlock_merge 0 72 80 s22Check (@treeBlock_merge 0 32 40 s22Check (@treeBlock_merge 0 16 16 s22Check (@treeBlock_merge 0 8 8 s22Check s22NodesBlock0 s22NodesBlock8) (@treeBlock_merge 16 8 8 s22Check s22NodesBlock16 s22NodesBlock24)) (@treeBlock_merge 32 16 24 s22Check (@treeBlock_merge 32 8 8 s22Check s22NodesBlock32 s22NodesBlock40) (@treeBlock_merge 48 8 16 s22Check s22NodesBlock48 (@treeBlock_merge 56 8 8 s22Check s22NodesBlock56 s22NodesBlock64)))) (@treeBlock_merge 72 40 40 s22Check (@treeBlock_merge 72 16 24 s22Check (@treeBlock_merge 72 8 8 s22Check s22NodesBlock72 s22NodesBlock80) (@treeBlock_merge 88 8 16 s22Check s22NodesBlock88 (@treeBlock_merge 96 8 8 s22Check s22NodesBlock96 s22NodesBlock104))) (@treeBlock_merge 112 16 24 s22Check (@treeBlock_merge 112 8 8 s22Check s22NodesBlock112 s22NodesBlock120) (@treeBlock_merge 128 8 16 s22Check s22NodesBlock128 (@treeBlock_merge 136 8 8 s22Check s22NodesBlock136 s22NodesBlock144)))))

theorem s22Roots : dagCheckRoots s22Mask s22Goal none s22Cut []
    (dagRef 152 s22States s22Moves s22Links 0) s22Words 6 = true := s22RootsCheck
theorem s22Known : Known s22Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s21Stock) s14Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22Words s22Goal 7 := by
  apply lowerDag _ _ _ _ s22Autos _ _ _ s22Known _ s22Roots s22Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s22Words; decide +kernel
  · decide +kernel
  · simp only [s22Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s23Mask : Nat := 31488990
def s23Goal : Nat := 14696594
def s23Words : List Nat := [30, 960, 30720, 2099266, 4198532, 8397064, 16794128, 31457280]
def s23Fact : Nat × List Nat × Nat × Nat := (s23Mask, s23Words, 8, s23Goal)
def s23Cuts : List (Nat × List Nat × Nat × Nat) := [s16Fact, s20Fact, s22Fact]
def s23Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s23Data := fun i => decodeNode 1 2 0x0 i
def s23States := dagTrace s23Mask s23Words 7 s23Data
def s23Moves := @dagMoves 25 []
theorem s23Autos : DagMovesOK s23Mask s23Goal 25 s23Moves :=
  @dagMovesOfCheck 25 s23Mask s23Goal [] rfl
def s23Cut := dagKnownCloses s23Goal s23Cuts
def s23Tags := dagTraceTags s23Mask 63 (dagTagBases s23Words 0xffffffe0000000000000003fe00ff803fe0000000000000003fe00007fc000000003fe0000003fe0000003fe0000000000000003fe0000000000000003ffff 0x80402010080402011088442211088441148a45229148a4510482412090482411209048241209048e070381c0e070380381c0e070381c0e00c06030180c0603 63) 7 s23Data
def s23Check := dagCheckNode s23Mask s23Goal none s23Cut 0 s23States s23Moves s23Links (0x30170685c18170585c12170405c0c170185c04170c0581a16060581616048581016030580616010583015068541815058541215040540c150185404150c0381a0e06038160e04838100e03038060e0103830070681c18070581c12070401c0c070181c04070c0101a04060101604048101004030100604010103001068041801058041201040040c01018040401,63) s23Tags
def s23Root (token : Nat) : Bool :=
  let state := rootState s23Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s23Mask s23Goal none s23Cut state ||
    dagRef 0 s23States s23Moves s23Links 0 token state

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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23RootsCheckBlock128 : treeBlock 128 32 s23Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23RootsCheckBlock160 : treeBlock 160 32 s23Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23RootsCheckBlock192 : treeBlock 192 32 s23Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23RootsCheckBlock224 : treeBlock 224 32 s23Root = true := by decide +kernel
theorem s23RootsCheck : treeBlock 0 256 s23Root = true := (@treeBlock_merge 0 128 128 s23Root (@treeBlock_merge 0 64 64 s23Root (@treeBlock_merge 0 32 32 s23Root s23RootsCheckBlock0 s23RootsCheckBlock32) (@treeBlock_merge 64 32 32 s23Root s23RootsCheckBlock64 s23RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s23Root (@treeBlock_merge 128 32 32 s23Root s23RootsCheckBlock128 s23RootsCheckBlock160) (@treeBlock_merge 192 32 32 s23Root s23RootsCheckBlock192 s23RootsCheckBlock224)))

theorem s23Nodes : treeBlock 0 0 s23Check = true := rfl

theorem s23Roots : dagCheckRoots s23Mask s23Goal none s23Cut []
    (dagRef 0 s23States s23Moves s23Links 0) s23Words 7 = true := s23RootsCheck
theorem s23Known : Known s23Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s22Stock) s20Stock) s16Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23Words s23Goal 8 := by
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

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s24Mask : Nat := 30439357
def s24Goal : Nat := 13648017
def s24Words : List Nat := [29, 928, 29696, 1049633, 4198532, 8397064, 16794128, 30408704]
def s24Fact : Nat × List Nat × Nat × Nat := (s24Mask, s24Words, 8, s24Goal)
def s24Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca307b9ac52d28394c418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24Words s24Goal 8 := by
  apply lowerRelabelMasked s24Rows s23Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s25Mask : Nat := 29388800
def s25Goal : Nat := 12599296
def s25Words : List Nat := [28672, 4198400, 8396800, 16793600, 29360128]
def s25Fact : Nat × List Nat × Nat × Nat := (s25Mask, s25Words, 3, s25Goal)
def s25Cuts : List (Nat × List Nat × Nat × Nat) := []
def s25Links := dagLookupLinks 0x882 0x3809 4 2 5 2 1 2
def s25Data := fun i => decodeNode 2 7 0x3024 i
def s25States := dagTrace s25Mask s25Words 2 s25Data
def s25Moves := @dagMoves 25 []
theorem s25Autos : DagMovesOK s25Mask s25Goal 25 s25Moves :=
  @dagMovesOfCheck 25 s25Mask s25Goal [] rfl
def s25Cut := dagKnownCloses s25Goal s25Cuts
def s25Tags := dagTraceTags s25Mask 9 (dagTagBases s25Words 0x1f803f007007 0x1249224892db 9) 2 s25Data
def s25Check := dagCheckNode s25Mask s25Goal none s25Cut 2 s25States s25Moves s25Links (0x30170685c18170c0581a1606058300e06838180e,9) s25Tags
def s25Root (token : Nat) : Bool :=
  let state := rootState s25Words 2 token
  !dagAllowedRoot [] state.2.1 || dagLocal s25Mask s25Goal none s25Cut state ||
    dagRef 2 s25States s25Moves s25Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock0 : treeBlock 0 32 s25Root = true := by decide +kernel
theorem s25RootsCheck : treeBlock 0 32 s25Root = true := s25RootsCheckBlock0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25NodesBlock0 : treeBlock 0 2 s25Check = true := by decide +kernel
theorem s25Nodes : treeBlock 0 2 s25Check = true := s25NodesBlock0

theorem s25Roots : dagCheckRoots s25Mask s25Goal none s25Cut []
    (dagRef 2 s25States s25Moves s25Links 0) s25Words 2 = true := s25RootsCheck
theorem s25Known : Known s25Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25Words s25Goal 3 := by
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

    exact False.elim h


def s26Mask : Nat := 27289600
def s26Goal : Nat := 10502144
def s26Words : List Nat := [26624, 2099200, 8396800, 16793600, 27262976]
def s26Fact : Nat × List Nat × Nat × Nat := (s26Mask, s26Words, 3, s26Goal)
def s26Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6d49ca307b9ab62928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26Words s26Goal 3 := by
  apply lowerRelabelMasked s26Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s27Mask : Nat := 23091200
def s27Goal : Nat := 6307840
def s27Words : List Nat := [22528, 2099200, 4198400, 16793600, 23068672]
def s27Fact : Nat × List Nat × Nat × Nat := (s27Mask, s27Words, 3, s27Goal)
def s27Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b56f49ca307b98b6a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27Words s27Goal 3 := by
  apply lowerRelabelMasked s27Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s28Mask : Nat := 31488000
def s28Goal : Nat := 14696448
def s28Words : List Nat := [30720, 2099200, 4198400, 8396800, 16793600, 31457280]
def s28Fact : Nat × List Nat × Nat × Nat := (s28Mask, s28Words, 4, s28Goal)
def s28Cuts : List (Nat × List Nat × Nat × Nat) := [s25Fact, s26Fact, s27Fact]
def s28Links := dagLookupLinks 0x2948c1a3 0xc081c5103120c0011 5 2 10 3 1 2
def s28Data := fun i => decodeNode 3 13 0x1880218603142088 i
def s28States := dagTrace s28Mask s28Words 3 s28Data
def s28Moves := @dagMoves 25 []
theorem s28Autos : DagMovesOK s28Mask s28Goal 25 s28Moves :=
  @dagMovesOfCheck 25 s28Mask s28Goal [] rfl
def s28Cut := dagKnownCloses s28Goal s28Cuts
def s28Tags := dagTraceTags s28Mask 16 (dagTagBases s28Words 0xfff0000ff0000f0000f0000f 0x888888884444222211117777 16) 3 s28Data
def s28Check := dagCheckNode s28Mask s28Goal none s28Cut 5 s28States s28Moves s28Links (0xc05c1a170605c16170c0581a160605816160c0541a150605416150c0381a0e06038160e,16) s28Tags
def s28Root (token : Nat) : Bool :=
  let state := rootState s28Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s28Mask s28Goal none s28Cut state ||
    dagRef 5 s28States s28Moves s28Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28RootsCheckBlock0 : treeBlock 0 32 s28Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28RootsCheckBlock32 : treeBlock 32 32 s28Root = true := by decide +kernel
theorem s28RootsCheck : treeBlock 0 64 s28Root = true := (@treeBlock_merge 0 32 32 s28Root s28RootsCheckBlock0 s28RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28NodesBlock0 : treeBlock 0 5 s28Check = true := by decide +kernel
theorem s28Nodes : treeBlock 0 5 s28Check = true := s28NodesBlock0

theorem s28Roots : dagCheckRoots s28Mask s28Goal none s28Cut []
    (dagRef 5 s28States s28Moves s28Links 0) s28Words 3 = true := s28RootsCheck
theorem s28Known : Known s28Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s27Stock) s26Stock) s25Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28Words s28Goal 4 := by
  apply lowerDag _ _ _ _ s28Autos _ _ _ s28Known _ s28Roots s28Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s28Words; decide +kernel
  · decide +kernel
  · simp only [s28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s29Mask : Nat := 29389696
def s29Goal : Nat := 12599424
def s29Words : List Nat := [896, 28672, 4198528, 8397056, 16794112, 29360128]
def s29Fact : Nat × List Nat × Nat × Nat := (s29Mask, s29Words, 5, s29Goal)
def s29Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s5Fact]
def s29Links := dagLookupLinks 0x119 0xe50036 3 1 10 2 1 1
def s29Data := fun i => decodeNode 2 12 0xca10d8 i
def s29States := dagTrace s29Mask s29Words 4 s29Data
def s29Moves := @dagMoves 25 []
theorem s29Autos : DagMovesOK s29Mask s29Goal 25 s29Moves :=
  @dagMovesOfCheck 25 s29Mask s29Goal [] rfl
def s29Cut := dagKnownCloses s29Goal s29Cuts
def s29Tags := dagTraceTags s29Mask 20 (dagTagBases s29Words 0xffc00003e0f800007c1f003e00001f 0x8421094a524a529210846318c18c63 20) 4 s29Data
def s29Check := dagCheckNode s29Mask s29Goal none s29Cut 2 s29States s29Moves s29Links (0xc05c1a170605c12170405c30160685818160485810160c0381a0e06038120e0403830070681c18070481c1007,20) s29Tags
def s29Root (token : Nat) : Bool :=
  let state := rootState s29Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s29Mask s29Goal none s29Cut state ||
    dagRef 2 s29States s29Moves s29Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29RootsCheckBlock0 : treeBlock 0 32 s29Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29RootsCheckBlock32 : treeBlock 32 32 s29Root = true := by decide +kernel
theorem s29RootsCheck : treeBlock 0 64 s29Root = true := (@treeBlock_merge 0 32 32 s29Root s29RootsCheckBlock0 s29RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29NodesBlock0 : treeBlock 0 2 s29Check = true := by decide +kernel
theorem s29Nodes : treeBlock 0 2 s29Check = true := s29NodesBlock0

theorem s29Roots : dagCheckRoots s29Mask s29Goal none s29Cut []
    (dagRef 2 s29States s29Moves s29Links 0) s29Words 4 = true := s29RootsCheck
theorem s29Known : Known s29Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s2Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29Words s29Goal 5 := by
  apply lowerDag _ _ _ _ s29Autos _ _ _ s29Known _ s29Roots s29Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s29Words; decide +kernel
  · decide +kernel
  · simp only [s29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s30Mask : Nat := 27290432
def s30Goal : Nat := 10502144
def s30Words : List Nat := [832, 26624, 2099264, 8397056, 16794112, 27262976]
def s30Fact : Nat × List Nat × Nat × Nat := (s30Mask, s30Words, 4, s30Goal)
def s30Cuts : List (Nat × List Nat × Nat × Nat) := [s26Fact]
def s30Links := dagLookupLinks 0x9 0x32 2 1 6 1 1 1
def s30Data := fun i => decodeNode 1 7 0x64 i
def s30States := dagTrace s30Mask s30Words 3 s30Data
def s30Moves := @dagMoves 25 []
theorem s30Autos : DagMovesOK s30Mask s30Goal 25 s30Moves :=
  @dagMovesOfCheck 25 s30Mask s30Goal [] rfl
def s30Cut := dagKnownCloses s30Goal s30Cuts
def s30Tags := dagTraceTags s30Mask 18 (dagTagBases s30Words 0xfff00003ffc0000fc0000fc0000 0x8208249244924892496186071c7 18) 3 s30Data
def s30Check := dagCheckNode s30Mask s30Goal none s30Cut 1 s30States s30Moves s30Links (0xc05c1a170585c12170405c0c170c0541a15058541215040540c150c0381a0e05838120e040380c0e,18) s30Tags
def s30Root (token : Nat) : Bool :=
  let state := rootState s30Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s30Mask s30Goal none s30Cut state ||
    dagRef 1 s30States s30Moves s30Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30RootsCheckBlock0 : treeBlock 0 32 s30Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30RootsCheckBlock32 : treeBlock 32 32 s30Root = true := by decide +kernel
theorem s30RootsCheck : treeBlock 0 64 s30Root = true := (@treeBlock_merge 0 32 32 s30Root s30RootsCheckBlock0 s30RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30NodesBlock0 : treeBlock 0 1 s30Check = true := by decide +kernel
theorem s30Nodes : treeBlock 0 1 s30Check = true := s30NodesBlock0

theorem s30Roots : dagCheckRoots s30Mask s30Goal none s30Cut []
    (dagRef 1 s30States s30Moves s30Links 0) s30Words 3 = true := s30RootsCheck
theorem s30Known : Known s30Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s26Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30Words s30Goal 4 := by
  apply lowerDag _ _ _ _ s30Autos _ _ _ s30Known _ s30Roots s30Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s30Words; decide +kernel
  · decide +kernel
  · simp only [s30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    subst b
    decide +kernel


def s31Mask : Nat := 23091904
def s31Goal : Nat := 6307968
def s31Words : List Nat := [704, 22528, 2099264, 4198528, 16794112, 23068672]
def s31Fact : Nat × List Nat × Nat × Nat := (s31Mask, s31Words, 5, s31Goal)
def s31Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18adaf49ca307b96c6a9263a0a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31Words s31Goal 5 := by
  apply lowerRelabelMasked s31Rows s29Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s32Mask : Nat := 31488960
def s32Goal : Nat := 14696576
def s32Words : List Nat := [960, 30720, 2099264, 4198528, 8397056, 16794112, 31457280]
def s32Fact : Nat × List Nat × Nat × Nat := (s32Mask, s32Words, 6, s32Goal)
def s32Cuts : List (Nat × List Nat × Nat × Nat) := [s28Fact, s29Fact, s30Fact, s31Fact]
def s32Links := dagLookupLinks 0x27098660946238460180200801c4701b16c1384c12148120444d4340d0304c0300c0288a011804 0x1b01c6c041d63470c71a02848ca1432855881231d50c50b008498a0192c618a5762058ca9332844c79001128020b01c2c070e62034ca8c31e280a83028118803011224b0762a18c74502a080a01012641acf06a241a4002b 10 4 12 5 1 4
def s32Data := fun i => decodeNode 5 17 0x18d34639a010d814681ac0c53062081954188286294328831448c7a0023006a031028ca9463ca01c5815281a41258162a098e840a82c40301118140404820560 i
def s32States := dagTrace s32Mask s32Words 5 s32Data
def s32Moves := @dagMoves 25 []
theorem s32Autos : DagMovesOK s32Mask s32Goal 25 s32Moves :=
  @dagMovesOfCheck 25 s32Mask s32Goal [] rfl
def s32Cut := dagKnownCloses s32Goal s32Cuts
def s32Tags := dagTraceTags s32Mask 35 (dagTagBases s32Words 0x1fffff000000001fc07f000000001fc000fe0007f000000001fc000000007f 0x102040810224489122224489122204081020244891225c3870e1c070e1c387 35) 5 s32Data
def s32Check := dagCheckNode s32Mask s32Goal none s32Cut 30 s32States s32Moves s32Links (0x30170685c18170585c12170405c0c170c0581a16060581616048581016030583015068541815058541215040540c150c0381a0e06038160e04838100e0303830070681c18070581c12070401c0c07,35) s32Tags
def s32Root (token : Nat) : Bool :=
  let state := rootState s32Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s32Mask s32Goal none s32Cut state ||
    dagRef 30 s32States s32Moves s32Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32RootsCheckBlock0 : treeBlock 0 32 s32Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32RootsCheckBlock32 : treeBlock 32 32 s32Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32RootsCheckBlock64 : treeBlock 64 32 s32Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32RootsCheckBlock96 : treeBlock 96 32 s32Root = true := by decide +kernel
theorem s32RootsCheck : treeBlock 0 128 s32Root = true := (@treeBlock_merge 0 64 64 s32Root (@treeBlock_merge 0 32 32 s32Root s32RootsCheckBlock0 s32RootsCheckBlock32) (@treeBlock_merge 64 32 32 s32Root s32RootsCheckBlock64 s32RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32NodesBlock0 : treeBlock 0 8 s32Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32NodesBlock8 : treeBlock 8 8 s32Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32NodesBlock16 : treeBlock 16 8 s32Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32NodesBlock24 : treeBlock 24 6 s32Check = true := by decide +kernel
theorem s32Nodes : treeBlock 0 30 s32Check = true := (@treeBlock_merge 0 16 14 s32Check (@treeBlock_merge 0 8 8 s32Check s32NodesBlock0 s32NodesBlock8) (@treeBlock_merge 16 8 6 s32Check s32NodesBlock16 s32NodesBlock24))

theorem s32Roots : dagCheckRoots s32Mask s32Goal none s32Cut []
    (dagRef 30 s32States s32Moves s32Links 0) s32Words 5 = true := s32RootsCheck
theorem s32Known : Known s32Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s31Stock) s30Stock) s29Stock) s28Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32Words s32Goal 6 := by
  apply lowerDag _ _ _ _ s32Autos _ _ _ s32Known _ s32Roots s32Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s32Words; decide +kernel
  · decide +kernel
  · simp only [s32Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


def s33Mask : Nat := 24141536
def s33Goal : Nat := 7356544
def s33Words : List Nat := [736, 23552, 1049632, 2099264, 4198528, 16794112, 24117248]
def s33Fact : Nat × List Nat × Nat × Nat := (s33Mask, s33Words, 6, s33Goal)
def s33Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ada979ca307b96c535263950418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33Words s33Goal 6 := by
  apply lowerRelabelMasked s33Rows s32Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s34Mask : Nat := 27289626
def s34Goal : Nat := 10502162
def s34Words : List Nat := [26, 26624, 2099202, 8396808, 16793616, 27262976]
def s34Fact : Nat × List Nat × Nat × Nat := (s34Mask, s34Words, 5, s34Goal)
def s34Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact, s10Fact]
def s34Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s34Data := fun i => decodeNode 1 2 0x0 i
def s34States := dagTrace s34Mask s34Words 4 s34Data
def s34Moves := @dagMoves 25 []
theorem s34Autos : DagMovesOK s34Mask s34Goal 25 s34Moves :=
  @dagMovesOfCheck 25 s34Mask s34Goal [] rfl
def s34Cut := dagKnownCloses s34Goal s34Cuts
def s34Tags := dagTraceTags s34Mask 20 (dagTagBases s34Words 0xff00000ff0f00000f00f00f00000ff 0x888888888855555222226666611111 20) 4 s34Data
def s34Check := dagCheckNode s34Mask s34Goal none s34Cut 0 s34States s34Moves s34Links (0xc05c1a170585c06170c0541a150585406150c0381a0e05838060e0c0101a040581006040c0041a01058040601,20) s34Tags
def s34Root (token : Nat) : Bool :=
  let state := rootState s34Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s34Mask s34Goal none s34Cut state ||
    dagRef 0 s34States s34Moves s34Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34RootsCheckBlock0 : treeBlock 0 32 s34Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34RootsCheckBlock32 : treeBlock 32 32 s34Root = true := by decide +kernel
theorem s34RootsCheck : treeBlock 0 64 s34Root = true := (@treeBlock_merge 0 32 32 s34Root s34RootsCheckBlock0 s34RootsCheckBlock32)

theorem s34Nodes : treeBlock 0 0 s34Check = true := rfl

theorem s34Roots : dagCheckRoots s34Mask s34Goal none s34Cut []
    (dagRef 0 s34States s34Moves s34Links 0) s34Words 4 = true := s34RootsCheck
theorem s34Known : Known s34Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s10Stock) s8Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34Words s34Goal 5 := by
  apply lowerDag _ _ _ _ s34Autos _ _ _ s34Known _ s34Roots s34Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s34Words; decide +kernel
  · decide +kernel
  · simp only [s34Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s35Mask : Nat := 26240025
def s35Goal : Nat := 9453585
def s35Words : List Nat := [25, 25600, 1049601, 8396808, 16793616, 26214400]
def s35Fact : Nat × List Nat × Nat × Nat := (s35Mask, s35Words, 5, s35Goal)
def s35Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca307b9ac52d28398a418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35Words s35Goal 5 := by
  apply lowerRelabelMasked s35Rows s34Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s36Mask : Nat := 19942400
def s36Goal : Nat := 3162112
def s36Words : List Nat := [19456, 1049600, 2099200, 16793600, 19922944]
def s36Fact : Nat × List Nat × Nat × Nat := (s36Mask, s36Words, 4, s36Goal)
def s36Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f69ca307b96a6b128398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36Words s36Goal 4 := by
  apply lowerRelabelMasked s36Rows s2Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s37Mask : Nat := 17843217
def s37Goal : Nat := 1064977
def s37Words : List Nat := [17, 17408, 1049601, 16793616, 17825792]
def s37Fact : Nat × List Nat × Nat × Nat := (s37Mask, s37Words, 4, s37Goal)
def s37Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca307b9ac52d28398a418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37Words s37Goal 4 := by
  apply lowerRelabelMasked s37Rows s13Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s38Mask : Nat := 19942419
def s38Goal : Nat := 3162131
def s38Words : List Nat := [19, 19456, 1049601, 2099202, 16793616, 19922944]
def s38Fact : Nat × List Nat × Nat × Nat := (s38Mask, s38Words, 5, s38Goal)
def s38Cuts : List (Nat × List Nat × Nat × Nat) := [s36Fact, s13Fact, s37Fact]
def s38Links := dagLookupLinks 0xcc61 0x2c64824032 4 2 10 2 1 2
def s38Data := fun i => decodeNode 2 12 0xc650490c8 i
def s38States := dagTrace s38Mask s38Words 4 s38Data
def s38Moves := @dagMoves 25 []
theorem s38Autos : DagMovesOK s38Mask s38Goal 25 s38Moves :=
  @dagMovesOfCheck 25 s38Mask s38Goal [] rfl
def s38Cut := dagKnownCloses s38Goal s38Cuts
def s38Tags := dagTraceTags s38Mask 18 (dagTagBases s38Words 0xfc0000fc0e00e070070380001ff 0x9249249244924892496db6c0000 18) 4 s38Data
def s38Check := dagCheckNode s38Mask s38Goal none s38Cut 3 s38States s38Moves s38Links (0xc05416150505430140585014140c038160e0503830040581014040c0041601050043000058001400,18) s38Tags
def s38Root (token : Nat) : Bool :=
  let state := rootState s38Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s38Mask s38Goal none s38Cut state ||
    dagRef 3 s38States s38Moves s38Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38RootsCheckBlock0 : treeBlock 0 32 s38Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38RootsCheckBlock32 : treeBlock 32 32 s38Root = true := by decide +kernel
theorem s38RootsCheck : treeBlock 0 64 s38Root = true := (@treeBlock_merge 0 32 32 s38Root s38RootsCheckBlock0 s38RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38NodesBlock0 : treeBlock 0 3 s38Check = true := by decide +kernel
theorem s38Nodes : treeBlock 0 3 s38Check = true := s38NodesBlock0

theorem s38Roots : dagCheckRoots s38Mask s38Goal none s38Cut []
    (dagRef 3 s38States s38Moves s38Links 0) s38Words 4 = true := s38RootsCheck
theorem s38Known : Known s38Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s37Stock) s13Stock) s36Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38Words s38Goal 5 := by
  apply lowerDag _ _ _ _ s38Autos _ _ _ s38Known _ s38Roots s38Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s38Words; decide +kernel
  · decide +kernel
  · simp only [s38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s39Mask : Nat := 28339227
def s39Goal : Nat := 11550739
def s39Words : List Nat := [27, 27648, 1049601, 2099202, 8396808, 16793616, 28311552]
def s39Fact : Nat × List Nat × Nat × Nat := (s39Mask, s39Words, 6, s39Goal)
def s39Cuts : List (Nat × List Nat × Nat × Nat) := [s34Fact, s35Fact, s38Fact]
def s39Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s39Data := fun i => decodeNode 1 2 0x0 i
def s39States := dagTrace s39Mask s39Words 5 s39Data
def s39Moves := @dagMoves 25 []
theorem s39Autos : DagMovesOK s39Mask s39Goal 25 s39Moves :=
  @dagMovesOfCheck 25 s39Mask s39Goal [] rfl
def s39Cut := dagKnownCloses s39Goal s39Cuts
def s39Tags := dagTraceTags s39Mask 35 (dagTagBases s39Words 0x1fffc000000007fe007c000000007c0007c0007c0007c0007c000000007fff 0x10842108421084210825294a529210842108210842109ce739ce7042108421 35) 5 s39Data
def s39Check := dagCheckNode s39Mask s39Goal none s39Cut 0 s39States s39Moves s39Links (0x30170685c16170505c06170c0541a150585414150185430140685016140505006140c0381a0e05838140e0183830040681016040501006040c0041a01058041401018043000068001600050000600,35) s39Tags
def s39Root (token : Nat) : Bool :=
  let state := rootState s39Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s39Mask s39Goal none s39Cut state ||
    dagRef 0 s39States s39Moves s39Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RootsCheckBlock0 : treeBlock 0 32 s39Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RootsCheckBlock32 : treeBlock 32 32 s39Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RootsCheckBlock64 : treeBlock 64 32 s39Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RootsCheckBlock96 : treeBlock 96 32 s39Root = true := by decide +kernel
theorem s39RootsCheck : treeBlock 0 128 s39Root = true := (@treeBlock_merge 0 64 64 s39Root (@treeBlock_merge 0 32 32 s39Root s39RootsCheckBlock0 s39RootsCheckBlock32) (@treeBlock_merge 64 32 32 s39Root s39RootsCheckBlock64 s39RootsCheckBlock96))

theorem s39Nodes : treeBlock 0 0 s39Check = true := rfl

theorem s39Roots : dagCheckRoots s39Mask s39Goal none s39Cut []
    (dagRef 0 s39States s39Moves s39Links 0) s39Words 5 = true := s39RootsCheck
theorem s39Known : Known s39Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s38Stock) s35Stock) s34Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39Words s39Goal 6 := by
  apply lowerDag _ _ _ _ s39Autos _ _ _ s39Known _ s39Roots s39Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s39Words; decide +kernel
  · decide +kernel
  · simp only [s39Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s40Mask : Nat := 24140823
def s40Goal : Nat := 7356435
def s40Words : List Nat := [23, 23552, 1049601, 2099202, 4198404, 16793616, 24117248]
def s40Fact : Nat × List Nat × Nat × Nat := (s40Mask, s40Words, 6, s40Goal)
def s40Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5eb49ca307b98d5a928398a410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40Words s40Goal 6 := by
  apply lowerRelabelMasked s40Rows s39Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s41Mask : Nat := 24118007
def s41Goal : Nat := 7340179
def s41Words : List Nat := [23, 736, 1048609, 2097218, 4194436, 16777744, 24117248]
def s41Fact : Nat × List Nat × Nat × Nat := (s41Mask, s41Words, 6, s41Goal)
def s41Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x225c209ca3079d2e315ac5a916c0eb4 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41Words s41Goal 6 := by
  apply lowerRelabelMasked s41Rows s39Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s42Mask : Nat := 24311
def s42Goal : Nat := 16531
def s42Words : List Nat := [23, 736, 1057, 2114, 4228, 16912, 23552]
def s42Fact : Nat × List Nat × Nat × Nat := (s42Mask, s42Words, 6, s42Goal)
def s42Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x209018bdab499cc92c98b72a307b503 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42Words s42Goal 6 := by
  apply lowerRelabelMasked s42Rows s32Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s43Mask : Nat := 23091904
def s43Goal : Nat := 6307968
def s43Words : List Nat := [704, 22528, 2099264, 4198528, 16794112, 23068672]
def s43Fact : Nat × List Nat × Nat × Nat := (s43Mask, s43Words, 6, s43Goal)
def s43Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18adaf49ca307b96c6a9263a0a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43Words s43Goal 6 := by
  apply lowerRelabelMasked s43Rows s6Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s44Mask : Nat := 23091222
def s44Goal : Nat := 6307858
def s44Words : List Nat := [22, 22528, 2099202, 4198404, 16793616, 23068672]
def s44Fact : Nat × List Nat × Nat × Nat := (s44Mask, s44Words, 6, s44Goal)
def s44Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5eb49ca307b98d5a928398a410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44Words s44Goal 6 := by
  apply lowerRelabelMasked s44Rows s14Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s45Mask : Nat := 23091926
def s45Goal : Nat := 6307986
def s45Words : List Nat := [22, 704, 22528, 2099266, 4198532, 16794128, 23068672]
def s45Fact : Nat × List Nat × Nat × Nat := (s45Mask, s45Words, 7, s45Goal)
def s45Cuts : List (Nat × List Nat × Nat × Nat) := [s43Fact, s44Fact]
def s45Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s45Data := fun i => decodeNode 1 2 0x0 i
def s45States := dagTrace s45Mask s45Words 6 s45Data
def s45Moves := @dagMoves 25 []
theorem s45Autos : DagMovesOK s45Mask s45Goal 25 s45Moves :=
  @dagMovesOfCheck 25 s45Mask s45Goal [] rfl
def s45Cut := dagKnownCloses s45Goal s45Cuts
def s45Tags := dagTraceTags s45Mask 36 (dagTagBases s45Words 0xfff000000000fc0fc0fc003f00003f00003f000fc000000003f000000000fff 0x82082082092492492445145145128a28a28a618618618186186186041041041 36) 6 s45Data
def s45Check := dagCheckNode s45Mask s45Goal none s45Cut 0 s45States s45Moves s45Links (0xc05818160585812160305804160c05418150585412150305404150c038180e05838120e03038040e0c01c18070581c12070301c04070c01018040581012040301004040c0041801058041201030040401,36) s45Tags
def s45Root (token : Nat) : Bool :=
  let state := rootState s45Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s45Mask s45Goal none s45Cut state ||
    dagRef 0 s45States s45Moves s45Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45RootsCheckBlock0 : treeBlock 0 32 s45Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45RootsCheckBlock32 : treeBlock 32 32 s45Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45RootsCheckBlock64 : treeBlock 64 32 s45Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45RootsCheckBlock96 : treeBlock 96 32 s45Root = true := by decide +kernel
theorem s45RootsCheck : treeBlock 0 128 s45Root = true := (@treeBlock_merge 0 64 64 s45Root (@treeBlock_merge 0 32 32 s45Root s45RootsCheckBlock0 s45RootsCheckBlock32) (@treeBlock_merge 64 32 32 s45Root s45RootsCheckBlock64 s45RootsCheckBlock96))

theorem s45Nodes : treeBlock 0 0 s45Check = true := rfl

theorem s45Roots : dagCheckRoots s45Mask s45Goal none s45Cut []
    (dagRef 0 s45States s45Moves s45Links 0) s45Words 6 = true := s45RootsCheck
theorem s45Known : Known s45Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s44Stock) s43Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45Words s45Goal 7 := by
  apply lowerDag _ _ _ _ s45Autos _ _ _ s45Known _ s45Roots s45Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s45Words; decide +kernel
  · decide +kernel
  · simp only [s45Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s46Mask : Nat := 22042293
def s46Goal : Nat := 5259409
def s46Words : List Nat := [21, 672, 21504, 1049633, 4198532, 16794128, 22020096]
def s46Fact : Nat × List Nat × Nat × Nat := (s46Mask, s46Words, 7, s46Goal)
def s46Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca307b9ac52d28394c418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46Words s46Goal 7 := by
  apply lowerRelabelMasked s46Rows s45Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s47Mask : Nat := 24141559
def s47Goal : Nat := 7356563
def s47Words : List Nat := [23, 736, 23552, 1049633, 2099266, 4198532, 16794128, 24117248]
def s47Fact : Nat × List Nat × Nat × Nat := (s47Mask, s47Words, 8, s47Goal)
def s47Cuts : List (Nat × List Nat × Nat × Nat) := [s33Fact, s40Fact, s41Fact, s42Fact, s45Fact, s46Fact]
def s47Links := dagLookupLinks 0xb70eda1b606d04b28ec81b10ac40b086c01ac22b00ab0aa82a986a41a7129a1a50e8e3a3068c0a2868a0a206842a0867289c067009c026e19a0e6619906602980260097865c197025c096865a09606580941240890023e18e0e3618d823418d022e38b0628289862608906240888622086921a0860618085861608582141812204080860208005fa376c1d43738dc837185c606f91be06e0db806d09b406c09b006b85ae06b81ae06b819e867819e067819e067819e0649990163858e063818c16301882620188061857a659a9660598156855054e3520d48052013c64f013a14e813814e013614a992a04a812a0490d240490122147891e047811c1451114045010e343810e042890a042810623ca8ee23a88e433900e40378cde03590d41338cce0320cc803200c803200c802f18bc02e84ba02e04b802d84aa62a80aa02a80aa02a04a422900a402900a4028849281fa87a21d887031c007001a8c6a01890601168c5a0150c5401500540150054012184801184460110444010843660d803600d803600d043020c003000c003000b841e802a8005 0xdb94069314328cd1bec68d131c6f4a03418a1ca668e40346119a2d4ca158068ab02870b142a80d1be650a701c7061c36e4d5bd258d562a6e99b324ca966054a60286de2033d8d16c6689d03460994294071b1880d7634601942900a164038d564067b1a2c40a17e668a10344e00e320ca1a2050bb31c6749a2e8c7172050d29356849633d8a99ac40c732a5c1942c00a99803cc831c6431a32a50192c80c731c5f18e2f404178638c402860c9a26c0417a038bb6285f314af188174628b901262c9ab0e4b184c6ab6629603102fcc79706389a01e500142da4d16ac809f0345918e2c8cd166c80b13285818e2a4ca150c68ae0285000e2acc7152038aa92c5431028cc794e054a53285199a280cd15b258ac6355331a2758a548c40a232a5098f27c079360509b0104ec9a270c7134068e6c4171e1c38a505b9280da9366cc9ab5a4b1a8c6cd362a65b14318cd96e668b432a5781b2780d132054946344519a1f4c711ac408431e3e18e20ccd10e6508131c3c19425188126654773284418f23d881226548031e47b141fcc711ac408631e3c19422e4b114c408932a419949dcca11063c8731d4318a2124b106c548262040995200ca4fe628783283a98a1e8ca0f2c40783143a98a1f5884f8c407b31f3b98f1d8c54e86289792d4b4962558ad24c549062947310a318810a6547e31e3998e1c70e0dd2587063630b1a9698d0b2c546062927b101618d0dd880656402bb1a1a98d4c6c684e62035e1c1864d4d52585f62a2a314949880c925858934324961a24b4cf2586662b2d314995884c6c4061c40304a017d900b86385b92c2c3101624d0bb26a5a9342cb1a95d880ab26a5463528b10149900a2c504f635273101be4d4db25a6c92c34b1a9898d0bcc565662a29b149418849ac40486341f01a1058806403c310341e0140ac07090c404702a1e80f10d8808a0542d0281500f0a40a086c50360281400e1058807603c3401c1fc960f9880626523d31e1e18e8ecc506a6282931c1a98a0e588470c403731f1698e8d8c54686282f010173100a4c50526383292c18b150c18a45ac502c620159950a8ca4506284b92d254961258ac8cc54446292131090188074054330281380f08a500306801b92c0619502cd002c6680532811496084cd82e6541d92c0f99b01ccd008654033340ec9a040cd0046501b92c0a995038ca0338701892c05b1a85d8a82cc521562007b1000d8a01ec401392d094960458ac0ec521062107310024070112580362001b140330e01726c0a93503c9a01a4b00ac6c04635013100970e449870239371049b07a4d43925a1a92c0a19b034cd002654980e7390731303944c1c600067 14 5 12 8 1 5
def s47Data := fun i => decodeNode 8 20 0xc4199334e4034e4c389994199628e1c38dd328df92cdd336dd94099c40db9369993599c40d7634d792c99640d56369962a99935cc028d192ccc62acc934ce620cc01ecc62899940c7640c7634c831cc733699935b8028c492cb8635b8934c1620b831eb8629b901cbd620b9628bb314b9012b931cb833499934b5640b532a99640b0334b2328b031cb003699028ae92c9f6359f31cab92ca701ca9620a702aa76349f328a56209f334a332a9f31e9f334a001e9f034999349a31c9a0109b0349a02a990e70092d7392c7362b736209332a9362a7332a91629736288f621736208d6207392c866208632a8631e8631d863148632a7392c7f62a7f6207f32a7f3297f3147f31e73621746207431f743287a620783147831e7431574314753147431c730e600c3870636709354dc406e92d4d92c4dc386a92c6a6354d92d6392c6362b636216392c64620636344dc405f9405f6405f62b4d9355731c5c92c5b9345763557934586205762a4d93554635546294d64051628516214d6354e6204e6204d0e50092d2792c2762b276204702a4762a2702a45629276284362127620416202792c3b6203b31e3b31d3b3143b02a27621346203431f343153431435314340282792c2862a28629280102f6202e628286202832a283292831c293142801e270e300c3901c38019370192c2133621936013361f935019341d92d0192c1b92c01c381592c1562a1562915620153360192d0e92c0e62b0e6210e6200f6200e33401c3802936029350201c0992c089340292c026360263502628036200232a0106700 i
def s47States := dagTrace s47Mask s47Words 7 s47Data
def s47Moves := @dagMoves 25 []
theorem s47Autos : DagMovesOK s47Mask s47Goal 25 s47Moves :=
  @dagMovesOfCheck 25 s47Mask s47Goal [] rfl
def s47Cut := dagKnownCloses s47Goal s47Cuts
def s47Tags := dagTraceTags s47Mask 64 (dagTagBases s47Words 0xffffff0000000000000000ff00ff0000ff000000ff00000000ff00000000ff000000ff00000000ff000000ff0000000000000000ff0000000000000000ffffff 0x8080808080808080888888888888888841414141414141412424242424242424121212121212121270707070707070700e0e0e0e0e0e0e0e0101010101010101 64) 7 s47Data
def s47Check := dagCheckNode s47Mask s47Goal none s47Cut 231 s47States s47Moves s47Links (0xc0581816058581416048580c160285804160c0541815058541415048540c150285404150c0501814058501414048500c140285004140c038180e05838140e048380c0e02838040e0c01c18070581c14070481c0c070281c04070c0101804058101404048100c040281004040c0041801058041401048040c010280404010c0001800058001400048000c00028000400,64) s47Tags
def s47Root (token : Nat) : Bool :=
  let state := rootState s47Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s47Mask s47Goal none s47Cut state ||
    dagRef 231 s47States s47Moves s47Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47RootsCheckBlock0 : treeBlock 0 32 s47Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47RootsCheckBlock32 : treeBlock 32 32 s47Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47RootsCheckBlock64 : treeBlock 64 32 s47Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47RootsCheckBlock96 : treeBlock 96 32 s47Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47RootsCheckBlock128 : treeBlock 128 32 s47Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47RootsCheckBlock160 : treeBlock 160 32 s47Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47RootsCheckBlock192 : treeBlock 192 32 s47Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47RootsCheckBlock224 : treeBlock 224 32 s47Root = true := by decide +kernel
theorem s47RootsCheck : treeBlock 0 256 s47Root = true := (@treeBlock_merge 0 128 128 s47Root (@treeBlock_merge 0 64 64 s47Root (@treeBlock_merge 0 32 32 s47Root s47RootsCheckBlock0 s47RootsCheckBlock32) (@treeBlock_merge 64 32 32 s47Root s47RootsCheckBlock64 s47RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s47Root (@treeBlock_merge 128 32 32 s47Root s47RootsCheckBlock128 s47RootsCheckBlock160) (@treeBlock_merge 192 32 32 s47Root s47RootsCheckBlock192 s47RootsCheckBlock224)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock0 : treeBlock 0 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock8 : treeBlock 8 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock16 : treeBlock 16 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock24 : treeBlock 24 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock32 : treeBlock 32 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock40 : treeBlock 40 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock48 : treeBlock 48 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock56 : treeBlock 56 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock64 : treeBlock 64 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock72 : treeBlock 72 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock80 : treeBlock 80 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock88 : treeBlock 88 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock96 : treeBlock 96 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock104 : treeBlock 104 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock112 : treeBlock 112 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock120 : treeBlock 120 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock128 : treeBlock 128 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock136 : treeBlock 136 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock144 : treeBlock 144 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock152 : treeBlock 152 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock160 : treeBlock 160 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock168 : treeBlock 168 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock176 : treeBlock 176 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock184 : treeBlock 184 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock192 : treeBlock 192 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock200 : treeBlock 200 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock208 : treeBlock 208 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock216 : treeBlock 216 8 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NodesBlock224 : treeBlock 224 7 s47Check = true := by decide +kernel
theorem s47Nodes : treeBlock 0 231 s47Check = true := (@treeBlock_merge 0 112 119 s47Check (@treeBlock_merge 0 56 56 s47Check (@treeBlock_merge 0 24 32 s47Check (@treeBlock_merge 0 8 16 s47Check s47NodesBlock0 (@treeBlock_merge 8 8 8 s47Check s47NodesBlock8 s47NodesBlock16)) (@treeBlock_merge 24 16 16 s47Check (@treeBlock_merge 24 8 8 s47Check s47NodesBlock24 s47NodesBlock32) (@treeBlock_merge 40 8 8 s47Check s47NodesBlock40 s47NodesBlock48))) (@treeBlock_merge 56 24 32 s47Check (@treeBlock_merge 56 8 16 s47Check s47NodesBlock56 (@treeBlock_merge 64 8 8 s47Check s47NodesBlock64 s47NodesBlock72)) (@treeBlock_merge 80 16 16 s47Check (@treeBlock_merge 80 8 8 s47Check s47NodesBlock80 s47NodesBlock88) (@treeBlock_merge 96 8 8 s47Check s47NodesBlock96 s47NodesBlock104)))) (@treeBlock_merge 112 56 63 s47Check (@treeBlock_merge 112 24 32 s47Check (@treeBlock_merge 112 8 16 s47Check s47NodesBlock112 (@treeBlock_merge 120 8 8 s47Check s47NodesBlock120 s47NodesBlock128)) (@treeBlock_merge 136 16 16 s47Check (@treeBlock_merge 136 8 8 s47Check s47NodesBlock136 s47NodesBlock144) (@treeBlock_merge 152 8 8 s47Check s47NodesBlock152 s47NodesBlock160))) (@treeBlock_merge 168 32 31 s47Check (@treeBlock_merge 168 16 16 s47Check (@treeBlock_merge 168 8 8 s47Check s47NodesBlock168 s47NodesBlock176) (@treeBlock_merge 184 8 8 s47Check s47NodesBlock184 s47NodesBlock192)) (@treeBlock_merge 200 16 15 s47Check (@treeBlock_merge 200 8 8 s47Check s47NodesBlock200 s47NodesBlock208) (@treeBlock_merge 216 8 7 s47Check s47NodesBlock216 s47NodesBlock224)))))

theorem s47Roots : dagCheckRoots s47Mask s47Goal none s47Cut []
    (dagRef 231 s47States s47Moves s47Links 0) s47Words 7 = true := s47RootsCheck
theorem s47Known : Known s47Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s46Stock) s45Stock) s42Stock) s41Stock) s40Stock) s33Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47Words s47Goal 8 := by
  apply lowerDag _ _ _ _ s47Autos _ _ _ s47Known _ s47Roots s47Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s47Words; decide +kernel
  · decide +kernel
  · simp only [s47Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


def s48Mask : Nat := 32538623
def s48Goal : Nat := 15745171
def s48Words : List Nat := [31, 992, 31744, 1049633, 2099266, 4198532, 8397064, 16794128, 32505856]
def s48Fact : Nat × List Nat × Nat × Nat := (s48Mask, s48Words, 9, s48Goal)
def s48Cuts : List (Nat × List Nat × Nat × Nat) := [s23Fact, s24Fact, s47Fact]
def s48Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s48Data := fun i => decodeNode 1 2 0x0 i
def s48States := dagTrace s48Mask s48Words 8 s48Data
def s48Moves := @dagMoves 25 []
theorem s48Autos : DagMovesOK s48Mask s48Goal 25 s48Moves :=
  @dagMovesOfCheck 25 s48Mask s48Goal [] rfl
def s48Cut := dagKnownCloses s48Goal s48Cuts
def s48Tags := dagTraceTags s48Mask 99 (dagTagBases s48Words 0x7ffffffffff8000000000000000000000000ffe003ff800001ffc0000000000000000000000007ff000000007ff00000000000001ffc00000000003ff800000000007ff00000000000ffe00000000001ffc0000000000000000000000007ff0000000000000000000000001ffffffff 0x40080100200400801002004008410821042084108210420840849092124248490921242484880901202404809012024048088811022044088110220440880881102204408811022044088f01e03c0780f01e03c0780f001e03c0780f01e03c0780f01e00300600c0180300600c01803 99) 8 s48Data
def s48Check := dagCheckNode s48Mask s48Goal none s48Cut 0 s48States s48Moves s48Links (0x30170685c18170585c14170485c10170305c0a170185c04170c0581a16060581616050581216040580c16028580616010583015068541815058541415048541015030540a150185404150c0501a14060501614050501214040500c1402850061401050300e06838180e05838140e04838100e030380a0e01838040e0c01c1a070601c16070501c12070401c0c070281c06070101c3004068101804058101404048101004030100a040181004040c0041a01060041601050041201040040c01028040601010043000068001800058001400048001000030000a00018000400,99) s48Tags
def s48Root (token : Nat) : Bool :=
  let state := rootState s48Words 8 token
  !dagAllowedRoot [] state.2.1 || dagLocal s48Mask s48Goal none s48Cut state ||
    dagRef 0 s48States s48Moves s48Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootsCheckBlock0 : treeBlock 0 32 s48Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootsCheckBlock32 : treeBlock 32 32 s48Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootsCheckBlock64 : treeBlock 64 32 s48Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootsCheckBlock96 : treeBlock 96 32 s48Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootsCheckBlock128 : treeBlock 128 32 s48Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootsCheckBlock160 : treeBlock 160 32 s48Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootsCheckBlock192 : treeBlock 192 32 s48Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootsCheckBlock224 : treeBlock 224 32 s48Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootsCheckBlock256 : treeBlock 256 32 s48Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootsCheckBlock288 : treeBlock 288 32 s48Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootsCheckBlock320 : treeBlock 320 32 s48Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootsCheckBlock352 : treeBlock 352 32 s48Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootsCheckBlock384 : treeBlock 384 32 s48Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootsCheckBlock416 : treeBlock 416 32 s48Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootsCheckBlock448 : treeBlock 448 32 s48Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootsCheckBlock480 : treeBlock 480 32 s48Root = true := by decide +kernel
theorem s48RootsCheck : treeBlock 0 512 s48Root = true := (@treeBlock_merge 0 256 256 s48Root (@treeBlock_merge 0 128 128 s48Root (@treeBlock_merge 0 64 64 s48Root (@treeBlock_merge 0 32 32 s48Root s48RootsCheckBlock0 s48RootsCheckBlock32) (@treeBlock_merge 64 32 32 s48Root s48RootsCheckBlock64 s48RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s48Root (@treeBlock_merge 128 32 32 s48Root s48RootsCheckBlock128 s48RootsCheckBlock160) (@treeBlock_merge 192 32 32 s48Root s48RootsCheckBlock192 s48RootsCheckBlock224))) (@treeBlock_merge 256 128 128 s48Root (@treeBlock_merge 256 64 64 s48Root (@treeBlock_merge 256 32 32 s48Root s48RootsCheckBlock256 s48RootsCheckBlock288) (@treeBlock_merge 320 32 32 s48Root s48RootsCheckBlock320 s48RootsCheckBlock352)) (@treeBlock_merge 384 64 64 s48Root (@treeBlock_merge 384 32 32 s48Root s48RootsCheckBlock384 s48RootsCheckBlock416) (@treeBlock_merge 448 32 32 s48Root s48RootsCheckBlock448 s48RootsCheckBlock480))))

theorem s48Nodes : treeBlock 0 0 s48Check = true := rfl

theorem s48Roots : dagCheckRoots s48Mask s48Goal none s48Cut []
    (dagRef 0 s48States s48Moves s48Links 0) s48Words 8 = true := s48RootsCheck
theorem s48Known : Known s48Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s47Stock) s24Stock) s23Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : Lower s48Mask s48Words s48Goal 9 := by
  apply lowerDag _ _ _ _ s48Autos _ _ _ s48Known _ s48Roots s48Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s48Words; decide +kernel
  · decide +kernel
  · simp only [s48Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s49Mask : Nat := 1048575
def s49Goal : Nat := 508051
def s49Words : List Nat := [31, 992, 31744, 33825, 67650, 135300, 270600, 541200, 1015808]
def s49Fact : Nat × List Nat × Nat × Nat := (s49Mask, s49Words, 9, s49Goal)
def s49Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x139460fc5ed5a39ac5a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : Lower s49Mask s49Words s49Goal 9 := by
  apply lowerRelabelMasked s49Rows s48Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s50Mask : Nat := 1014750
def s50Goal : Nat := 475282
def s50Words : List Nat := [30, 960, 30720, 67650, 135300, 270600, 541200, 983040]
def s50Fact : Nat × List Nat × Nat × Nat := (s50Mask, s50Words, 8, s50Goal)
def s50Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1394618bdab47b9ac5a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : Lower s50Mask s50Words s50Goal 8 := by
  apply lowerRelabelMasked s50Rows s23Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s51Mask : Nat := 851994
def s51Goal : Nat := 327698
def s51Words : List Nat := [26, 65538, 262152, 524304, 851968]
def s51Fact : Nat × List Nat × Nat × Nat := (s51Mask, s51Words, 4, s51Goal)
def s51Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1396217b56917b9ac5a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : Lower s51Mask s51Words s51Goal 4 := by
  apply lowerRelabelMasked s51Rows s10Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s52Mask : Nat := 28114970
def s52Goal : Nat := 10813458
def s52Words : List Nat := [26, 851968, 2162690, 8650760, 17301520, 27262976]
def s52Fact : Nat × List Nat × Nat × Nat := (s52Mask, s52Words, 5, s52Goal)
def s52Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact, s51Fact, s17Fact]
def s52Links := dagLookupLinks 0xcc61 0x5d2d19 4 2 5 2 1 2
def s52Data := fun i => decodeNode 2 7 0x1d5ae4 i
def s52States := dagTrace s52Mask s52Words 4 s52Data
def s52Moves := @dagMoves 25 []
theorem s52Autos : DagMovesOK s52Mask s52Goal 25 s52Moves :=
  @dagMovesOfCheck 25 s52Mask s52Goal [] rfl
def s52Cut := dagKnownCloses s52Goal s52Cuts
def s52Tags := dagTraceTags s52Mask 18 (dagTagBases s52Words 0xfc0000038e380071c703f00003f 0x924936db6249240000492489249 18) 4 s52Data
def s52Check := dagCheckNode s52Mask s52Goal none s52Cut 3 s52States s52Moves s52Links (0xc05c26170185c30150985406150c04826120184830100984006100c0102604018103001098040601,18) s52Tags
def s52Root (token : Nat) : Bool :=
  let state := rootState s52Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s52Mask s52Goal none s52Cut state ||
    dagRef 3 s52States s52Moves s52Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52RootsCheckBlock0 : treeBlock 0 32 s52Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52RootsCheckBlock32 : treeBlock 32 32 s52Root = true := by decide +kernel
theorem s52RootsCheck : treeBlock 0 64 s52Root = true := (@treeBlock_merge 0 32 32 s52Root s52RootsCheckBlock0 s52RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52NodesBlock0 : treeBlock 0 3 s52Check = true := by decide +kernel
theorem s52Nodes : treeBlock 0 3 s52Check = true := s52NodesBlock0

theorem s52Roots : dagCheckRoots s52Mask s52Goal none s52Cut []
    (dagRef 3 s52States s52Moves s52Links 0) s52Words 4 = true := s52RootsCheck
theorem s52Known : Known s52Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s17Stock) s51Stock) s10Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : Lower s52Mask s52Words s52Goal 5 := by
  apply lowerDag _ _ _ _ s52Autos _ _ _ s52Known _ s52Roots s52Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s52Words; decide +kernel
  · decide +kernel
  · simp only [s52Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s53Mask : Nat := 878618
def s53Goal : Nat := 344082
def s53Words : List Nat := [26, 26624, 67586, 270344, 540688, 851968]
def s53Fact : Nat × List Nat × Nat × Nat := (s53Mask, s53Words, 6, s53Goal)
def s53Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1396217b56917b9ac5a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : Lower s53Mask s53Words s53Goal 6 := by
  apply lowerRelabelMasked s53Rows s14Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s54Mask : Nat := 19482624
def s54Goal : Nat := 2179072
def s54Words : List Nat := [18432, 589824, 2164736, 17317888, 18874368]
def s54Fact : Nat × List Nat × Nat × Nat := (s54Mask, s54Words, 4, s54Goal)
def s54Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18aded49c2517b96d62928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : Lower s54Mask s54Words s54Goal 4 := by
  apply lowerRelabelMasked s54Rows s4Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s55Mask : Nat := 19482642
def s55Goal : Nat := 2179090
def s55Words : List Nat := [18, 18432, 589824, 2164738, 17317904, 18874368]
def s55Fact : Nat × List Nat × Nat × Nat := (s55Mask, s55Words, 5, s55Goal)
def s55Cuts : List (Nat × List Nat × Nat × Nat) := [s54Fact, s13Fact]
def s55Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s55Data := fun i => decodeNode 1 2 0x0 i
def s55States := dagTrace s55Mask s55Words 4 s55Data
def s55Moves := @dagMoves 25 []
theorem s55Autos : DagMovesOK s55Mask s55Goal 25 s55Moves :=
  @dagMovesOfCheck 25 s55Mask s55Goal [] rfl
def s55Cut := dagKnownCloses s55Goal s55Cuts
def s55Tags := dagTraceTags s55Mask 15 (dagTagBases s55Words 0x380001f8fc0e38000e0003f 0x24926db6249292489248000 15) 4 s55Data
def s55Check := dagCheckNode s55Mask s55Goal none s55Cut 0 s55States s55Moves s55Links (0x30150985416150c040261005840300e09838160e0c0102604058103001098041601,15) s55Tags
def s55Root (token : Nat) : Bool :=
  let state := rootState s55Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s55Mask s55Goal none s55Cut state ||
    dagRef 0 s55States s55Moves s55Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootsCheckBlock0 : treeBlock 0 32 s55Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootsCheckBlock32 : treeBlock 32 32 s55Root = true := by decide +kernel
theorem s55RootsCheck : treeBlock 0 64 s55Root = true := (@treeBlock_merge 0 32 32 s55Root s55RootsCheckBlock0 s55RootsCheckBlock32)

theorem s55Nodes : treeBlock 0 0 s55Check = true := rfl

theorem s55Roots : dagCheckRoots s55Mask s55Goal none s55Cut []
    (dagRef 0 s55States s55Moves s55Links 0) s55Words 4 = true := s55RootsCheck
theorem s55Known : Known s55Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s13Stock) s54Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : Lower s55Mask s55Words s55Goal 5 := by
  apply lowerDag _ _ _ _ s55Autos _ _ _ s55Known _ s55Roots s55Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s55Words; decide +kernel
  · decide +kernel
  · simp only [s55Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s56Mask : Nat := 28141594
def s56Goal : Nat := 10829842
def s56Words : List Nat := [26, 26624, 851968, 2164738, 8658952, 17317904, 27262976]
def s56Fact : Nat × List Nat × Nat × Nat := (s56Mask, s56Words, 7, s56Goal)
def s56Cuts : List (Nat × List Nat × Nat × Nat) := [s52Fact, s14Fact, s53Fact, s18Fact, s55Fact]
def s56Links := dagLookupLinks 0xacab0ac29ba4690a0a80a02729c27098a6096627866117d1f07c1e2781e0781d96f1b86a9a868599661915d1705c1624d9224491042508404eb3a0da360d8328c8320ba254901ec781e06a1a05a160581284809404 0x3d01c380103b328410284001c370103d0343b0303b3253a314380343702835334420353f0313e0293c01d3901c36011340082c0102a0103192c2b01129010230082f0282e01c2a6202c02a2b02929028210082401c22010253182432822328279302663423028210101f6261e32a3202b300292d02728011200091d0081a024140101901c1701019028170281a334180281601c1402a1100812634110100f32a0e3281b02b1502713011100090d0080b620060110400809315083140601d030080401c030100a01d0701c0501102009010083303b1c0330c02b0001b 10 3 12 7 1 3
def s56Data := fun i => decodeNode 7 19 0x6ad00a2000e4003168052d00d1e80eb432574628e8071a01a370286e022d0cd1a8043403b00056764b188149d0285c038b809ce8152902952c40a80a148089d93042c6884c61299424028426508804108049d6263c65478020e8198002b1a668580a0c814160282e0385809c6815140111ac684404088048d32a1c650380206815806201603a04c54418a0801c0203a18044080e030100601204020080d80 i
def s56States := dagTrace s56Mask s56Words 6 s56Data
def s56Moves := @dagMoves 25 []
theorem s56Autos : DagMovesOK s56Mask s56Goal 25 s56Moves :=
  @dagMovesOfCheck 25 s56Mask s56Goal [] rfl
def s56Cut := dagKnownCloses s56Goal s56Cuts
def s56Tags := dagTraceTags s56Mask 35 (dagTagBases s56Words 0x1ff800000000003ff07c1f0000007c1f003e007fe000000003e000000003ff 0x108421084318c6318c14a5294a5108421084842108420c6318c63042108421 35) 6 s56Data
def s56Check := dagCheckNode s56Mask s56Goal none s56Cut 67 s56States s56Moves s56Links (0x30170985c1a170585c06170c0542615068541615018543012098481a120584806120c040261006840161001840300e098381a0e05838060e0c0102604068101604018103001098041a01058040601,35) s56Tags
def s56Root (token : Nat) : Bool :=
  let state := rootState s56Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s56Mask s56Goal none s56Cut state ||
    dagRef 67 s56States s56Moves s56Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56RootsCheckBlock0 : treeBlock 0 32 s56Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56RootsCheckBlock32 : treeBlock 32 32 s56Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56RootsCheckBlock64 : treeBlock 64 32 s56Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56RootsCheckBlock96 : treeBlock 96 32 s56Root = true := by decide +kernel
theorem s56RootsCheck : treeBlock 0 128 s56Root = true := (@treeBlock_merge 0 64 64 s56Root (@treeBlock_merge 0 32 32 s56Root s56RootsCheckBlock0 s56RootsCheckBlock32) (@treeBlock_merge 64 32 32 s56Root s56RootsCheckBlock64 s56RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56NodesBlock0 : treeBlock 0 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56NodesBlock8 : treeBlock 8 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56NodesBlock16 : treeBlock 16 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56NodesBlock24 : treeBlock 24 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56NodesBlock32 : treeBlock 32 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56NodesBlock40 : treeBlock 40 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56NodesBlock48 : treeBlock 48 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56NodesBlock56 : treeBlock 56 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56NodesBlock64 : treeBlock 64 3 s56Check = true := by decide +kernel
theorem s56Nodes : treeBlock 0 67 s56Check = true := (@treeBlock_merge 0 32 35 s56Check (@treeBlock_merge 0 16 16 s56Check (@treeBlock_merge 0 8 8 s56Check s56NodesBlock0 s56NodesBlock8) (@treeBlock_merge 16 8 8 s56Check s56NodesBlock16 s56NodesBlock24)) (@treeBlock_merge 32 16 19 s56Check (@treeBlock_merge 32 8 8 s56Check s56NodesBlock32 s56NodesBlock40) (@treeBlock_merge 48 8 11 s56Check s56NodesBlock48 (@treeBlock_merge 56 8 3 s56Check s56NodesBlock56 s56NodesBlock64))))

theorem s56Roots : dagCheckRoots s56Mask s56Goal none s56Cut []
    (dagRef 67 s56States s56Moves s56Links 0) s56Words 6 = true := s56RootsCheck
theorem s56Known : Known s56Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s55Stock) s18Stock) s53Stock) s14Stock) s52Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Stock : Lower s56Mask s56Words s56Goal 7 := by
  apply lowerDag _ _ _ _ s56Autos _ _ _ s56Known _ s56Roots s56Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s56Words; decide +kernel
  · decide +kernel
  · simp only [s56Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel


def s57Mask : Nat := 28142426
def s57Goal : Nat := 10829842
def s57Words : List Nat := [26, 832, 26624, 851968, 2164802, 8659208, 17318416, 27262976]
def s57Fact : Nat × List Nat × Nat × Nat := (s57Mask, s57Words, 8, s57Goal)
def s57Cuts : List (Nat × List Nat × Nat × Nat) := [s56Fact, s22Fact]
def s57Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s57Data := fun i => decodeNode 1 2 0x0 i
def s57States := dagTrace s57Mask s57Words 7 s57Data
def s57Moves := @dagMoves 25 []
theorem s57Autos : DagMovesOK s57Mask s57Goal 25 s57Moves :=
  @dagMovesOfCheck 25 s57Mask s57Goal [] rfl
def s57Cut := dagKnownCloses s57Goal s57Cuts
def s57Tags := dagTraceTags s57Mask 56 (dagTagBases s57Words 0xffff000000000000000000ffff00ff00ff0000000000ff00ff0000ff0000ffff00000000000000ff0000000000000000000000000000ffff 0x80808080808080c8c8c8c8c8c8c8252525252525251212121212121240404040404040303030303030300e0e0e0e0e0e0e01010101010101 56) 7 s57Data
def s57Check := dagCheckNode s57Mask s57Goal none s57Cut 0 s57States s57Moves s57Links (0xc05c26170685c16170485c10170305c06170c05426150685416150485410150305406150c04826120684816120484810120304806120c04026100684016100484010100304006100c038260e06838160e04838100e03038060e0c01026040681016040481010040301006040c0042601068041601048041001030040601,56) s57Tags
def s57Root (token : Nat) : Bool :=
  let state := rootState s57Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s57Mask s57Goal none s57Cut state ||
    dagRef 0 s57States s57Moves s57Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RootsCheckBlock0 : treeBlock 0 32 s57Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RootsCheckBlock32 : treeBlock 32 32 s57Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RootsCheckBlock64 : treeBlock 64 32 s57Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RootsCheckBlock96 : treeBlock 96 32 s57Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RootsCheckBlock128 : treeBlock 128 32 s57Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RootsCheckBlock160 : treeBlock 160 32 s57Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RootsCheckBlock192 : treeBlock 192 32 s57Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RootsCheckBlock224 : treeBlock 224 32 s57Root = true := by decide +kernel
theorem s57RootsCheck : treeBlock 0 256 s57Root = true := (@treeBlock_merge 0 128 128 s57Root (@treeBlock_merge 0 64 64 s57Root (@treeBlock_merge 0 32 32 s57Root s57RootsCheckBlock0 s57RootsCheckBlock32) (@treeBlock_merge 64 32 32 s57Root s57RootsCheckBlock64 s57RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s57Root (@treeBlock_merge 128 32 32 s57Root s57RootsCheckBlock128 s57RootsCheckBlock160) (@treeBlock_merge 192 32 32 s57Root s57RootsCheckBlock192 s57RootsCheckBlock224)))

theorem s57Nodes : treeBlock 0 0 s57Check = true := rfl

theorem s57Roots : dagCheckRoots s57Mask s57Goal none s57Cut []
    (dagRef 0 s57States s57Moves s57Links 0) s57Words 7 = true := s57RootsCheck
theorem s57Known : Known s57Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s22Stock) s56Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Stock : Lower s57Mask s57Words s57Goal 8 := by
  apply lowerDag _ _ _ _ s57Autos _ _ _ s57Known _ s57Roots s57Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s57Words; decide +kernel
  · decide +kernel
  · simp only [s57Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s58Mask : Nat := 23812118
def s58Goal : Nat := 6504466
def s58Words : List Nat := [22, 22528, 720896, 2164738, 4329476, 17317904, 23068672]
def s58Fact : Nat × List Nat × Nat × Nat := (s58Mask, s58Words, 7, s58Goal)
def s58Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5eb49c6507b98d5a928398a410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Stock : Lower s58Mask s58Words s58Goal 7 := by
  apply lowerRelabelMasked s58Rows s56Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s59Mask : Nat := 23812822
def s59Goal : Nat := 6504594
def s59Words : List Nat := [22, 704, 22528, 720896, 2164802, 4329604, 17318416, 23068672]
def s59Fact : Nat × List Nat × Nat × Nat := (s59Mask, s59Words, 8, s59Goal)
def s59Cuts : List (Nat × List Nat × Nat × Nat) := [s58Fact, s45Fact]
def s59Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s59Data := fun i => decodeNode 1 2 0x0 i
def s59States := dagTrace s59Mask s59Words 7 s59Data
def s59Moves := @dagMoves 25 []
theorem s59Autos : DagMovesOK s59Mask s59Goal 25 s59Moves :=
  @dagMovesOfCheck 25 s59Mask s59Goal [] rfl
def s59Cut := dagKnownCloses s59Goal s59Cuts
def s59Tags := dagTraceTags s59Mask 56 (dagTagBases s59Words 0xfffc00000000000000000fe03f80fe03f8001fc00001fc07f000007f0003fff00000000000000fe00000000000001fc00000000000003fff 0x81020408102040c993264c99326422448912244891142850a142850a408102040810203060c183060c180c183060c1830602040810204081 56) 7 s59Data
def s59Check := dagCheckNode s59Mask s59Goal none s59Cut 0 s59States s59Moves s59Links (0xc0582616060581616048580c160105830150985418150585412150305404150c0442611060441611048440c110104430100984018100584012100304004100c038260e06038160e048380c0e0103830070981c18070581c12070301c04070c0102604060101604048100c04010103001098041801058041201030040401,56) s59Tags
def s59Root (token : Nat) : Bool :=
  let state := rootState s59Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s59Mask s59Goal none s59Cut state ||
    dagRef 0 s59States s59Moves s59Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59RootsCheckBlock0 : treeBlock 0 32 s59Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59RootsCheckBlock32 : treeBlock 32 32 s59Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59RootsCheckBlock64 : treeBlock 64 32 s59Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59RootsCheckBlock96 : treeBlock 96 32 s59Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59RootsCheckBlock128 : treeBlock 128 32 s59Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59RootsCheckBlock160 : treeBlock 160 32 s59Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59RootsCheckBlock192 : treeBlock 192 32 s59Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59RootsCheckBlock224 : treeBlock 224 32 s59Root = true := by decide +kernel
theorem s59RootsCheck : treeBlock 0 256 s59Root = true := (@treeBlock_merge 0 128 128 s59Root (@treeBlock_merge 0 64 64 s59Root (@treeBlock_merge 0 32 32 s59Root s59RootsCheckBlock0 s59RootsCheckBlock32) (@treeBlock_merge 64 32 32 s59Root s59RootsCheckBlock64 s59RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s59Root (@treeBlock_merge 128 32 32 s59Root s59RootsCheckBlock128 s59RootsCheckBlock160) (@treeBlock_merge 192 32 32 s59Root s59RootsCheckBlock192 s59RootsCheckBlock224)))

theorem s59Nodes : treeBlock 0 0 s59Check = true := rfl

theorem s59Roots : dagCheckRoots s59Mask s59Goal none s59Cut []
    (dagRef 0 s59States s59Moves s59Links 0) s59Words 7 = true := s59RootsCheck
theorem s59Known : Known s59Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s45Stock) s58Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59Stock : Lower s59Mask s59Words s59Goal 8 := by
  apply lowerDag _ _ _ _ s59Autos _ _ _ s59Known _ s59Roots s59Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s59Words; decide +kernel
  · decide +kernel
  · simp only [s59Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s60Mask : Nat := 32472030
def s60Goal : Nat := 15155346
def s60Words : List Nat := [30, 960, 30720, 983040, 2164802, 4329604, 8659208, 17318416, 31457280]
def s60Fact : Nat × List Nat × Nat × Nat := (s60Mask, s60Words, 9, s60Goal)
def s60Cuts : List (Nat × List Nat × Nat × Nat) := [s23Fact, s50Fact, s57Fact, s59Fact]
def s60Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s60Data := fun i => decodeNode 1 2 0x0 i
def s60States := dagTrace s60Mask s60Words 8 s60Data
def s60Moves := @dagMoves 25 []
theorem s60Autos : DagMovesOK s60Mask s60Goal 25 s60Moves :=
  @dagMovesOfCheck 25 s60Mask s60Goal [] rfl
def s60Cut := dagKnownCloses s60Goal s60Cuts
def s60Tags := dagTraceTags s60Mask 100 (dagTagBases s60Words 0xfffffffc00000000000000000000000000000000ffc00ffc00ffc00003ff000000000000000003ff00000ffc00003ff0000000000ffc00003ff00000003ff00000003fffffff0000000000000000000000000ffc0000000000000000000000003ff0000000000000000000000000fffff 0x8020080200802008020080200c4310c4310c4310c4310c43102288a2288a2288a2288a2288a104411044110441104411044109024090240902409024090244010040100401004010040100380e0380e0380e0380e0380e00701c0701c0701c0701c0701c00c0300c0300c0300c0300c03 100) 8 s60Data
def s60Check := dagCheckNode s60Mask s60Goal none s60Cut 0 s60States s60Moves s60Links (0xc05c26170685c18170585c12170405c0c170185c04170c0582616068581816058581216040580c160185804160c0542615068541815058541215040540c150185404150c0482612068481812058481212040480c120184804120c0442611068441811058441211040440c110184404110c0402610068401810058401210040400c100184004100c038260e06838180e05838120e040380c0e01838040e0c01c26070681c18070581c12070401c0c070181c04070c0102604068101804058101204040100c040181004040c0042601068041801058041201040040c01018040401,100) s60Tags
def s60Root (token : Nat) : Bool :=
  let state := rootState s60Words 8 token
  !dagAllowedRoot [] state.2.1 || dagLocal s60Mask s60Goal none s60Cut state ||
    dagRef 0 s60States s60Moves s60Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootsCheckBlock0 : treeBlock 0 32 s60Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootsCheckBlock32 : treeBlock 32 32 s60Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootsCheckBlock64 : treeBlock 64 32 s60Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootsCheckBlock96 : treeBlock 96 32 s60Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootsCheckBlock128 : treeBlock 128 32 s60Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootsCheckBlock160 : treeBlock 160 32 s60Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootsCheckBlock192 : treeBlock 192 32 s60Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootsCheckBlock224 : treeBlock 224 32 s60Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootsCheckBlock256 : treeBlock 256 32 s60Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootsCheckBlock288 : treeBlock 288 32 s60Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootsCheckBlock320 : treeBlock 320 32 s60Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootsCheckBlock352 : treeBlock 352 32 s60Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootsCheckBlock384 : treeBlock 384 32 s60Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootsCheckBlock416 : treeBlock 416 32 s60Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootsCheckBlock448 : treeBlock 448 32 s60Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootsCheckBlock480 : treeBlock 480 32 s60Root = true := by decide +kernel
theorem s60RootsCheck : treeBlock 0 512 s60Root = true := (@treeBlock_merge 0 256 256 s60Root (@treeBlock_merge 0 128 128 s60Root (@treeBlock_merge 0 64 64 s60Root (@treeBlock_merge 0 32 32 s60Root s60RootsCheckBlock0 s60RootsCheckBlock32) (@treeBlock_merge 64 32 32 s60Root s60RootsCheckBlock64 s60RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s60Root (@treeBlock_merge 128 32 32 s60Root s60RootsCheckBlock128 s60RootsCheckBlock160) (@treeBlock_merge 192 32 32 s60Root s60RootsCheckBlock192 s60RootsCheckBlock224))) (@treeBlock_merge 256 128 128 s60Root (@treeBlock_merge 256 64 64 s60Root (@treeBlock_merge 256 32 32 s60Root s60RootsCheckBlock256 s60RootsCheckBlock288) (@treeBlock_merge 320 32 32 s60Root s60RootsCheckBlock320 s60RootsCheckBlock352)) (@treeBlock_merge 384 64 64 s60Root (@treeBlock_merge 384 32 32 s60Root s60RootsCheckBlock384 s60RootsCheckBlock416) (@treeBlock_merge 448 32 32 s60Root s60RootsCheckBlock448 s60RootsCheckBlock480))))

theorem s60Nodes : treeBlock 0 0 s60Check = true := rfl

theorem s60Roots : dagCheckRoots s60Mask s60Goal none s60Cut []
    (dagRef 0 s60States s60Moves s60Links 0) s60Words 8 = true := s60RootsCheck
theorem s60Known : Known s60Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s59Stock) s57Stock) s50Stock) s23Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Stock : Lower s60Mask s60Words s60Goal 9 := by
  apply lowerDag _ _ _ _ s60Autos _ _ _ s60Known _ s60Roots s60Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s60Words; decide +kernel
  · decide +kernel
  · simp only [s60Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


def s61Mask : Nat := 31389629
def s61Goal : Nat := 14074001
def s61Words : List Nat := [29, 928, 29696, 950272, 1082401, 4329604, 8659208, 17318416, 30408704]
def s61Fact : Nat × List Nat × Nat × Nat := (s61Mask, s61Words, 9, s61Goal)
def s61Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca2f839ac52d28394c418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Stock : Lower s61Mask s61Words s61Goal 9 := by
  apply lowerRelabelMasked s61Rows s60Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s62Mask : Nat := 28311579
def s62Goal : Nat := 11534355
def s62Words : List Nat := [27, 1048577, 2097154, 8388616, 16777232, 28311552]
def s62Fact : Nat × List Nat × Nat × Nat := (s62Mask, s62Words, 4, s62Goal)
def s62Cuts : List (Nat × List Nat × Nat × Nat) := []
def s62Links := dagLookupLinks 0x882 0xf019 4 2 6 2 1 2
def s62Data := fun i => decodeNode 2 8 0xe064 i
def s62States := dagTrace s62Mask s62Words 3 s62Data
def s62Moves := @dagMoves 25 []
theorem s62Autos : DagMovesOK s62Mask s62Goal 25 s62Moves :=
  @dagMovesOfCheck 25 s62Mask s62Goal [] rfl
def s62Cut := dagKnownCloses s62Goal s62Cuts
def s62Tags := dagTraceTags s62Mask 12 (dagTagBases s62Words 0xfc0030c0030c0c303f 0xaaaaaa555000000555 12) 3 s62Data
def s62Check := dagCheckNode s62Mask s62Goal none s62Cut 2 s62States s62Moves s62Links (0xc05c06170c05406150c05006140c01006040c00406010c0000600,12) s62Tags
def s62Root (token : Nat) : Bool :=
  let state := rootState s62Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s62Mask s62Goal none s62Cut state ||
    dagRef 2 s62States s62Moves s62Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62RootsCheckBlock0 : treeBlock 0 32 s62Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62RootsCheckBlock32 : treeBlock 32 32 s62Root = true := by decide +kernel
theorem s62RootsCheck : treeBlock 0 64 s62Root = true := (@treeBlock_merge 0 32 32 s62Root s62RootsCheckBlock0 s62RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62NodesBlock0 : treeBlock 0 2 s62Check = true := by decide +kernel
theorem s62Nodes : treeBlock 0 2 s62Check = true := s62NodesBlock0

theorem s62Roots : dagCheckRoots s62Mask s62Goal none s62Cut []
    (dagRef 2 s62States s62Moves s62Links 0) s62Words 3 = true := s62RootsCheck
theorem s62Known : Known s62Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Stock : Lower s62Mask s62Words s62Goal 4 := by
  apply lowerDag _ _ _ _ s62Autos _ _ _ s62Known _ s62Roots s62Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s62Words; decide +kernel
  · decide +kernel
  · simp only [s62Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    exact False.elim h


def s63Mask : Nat := 884763
def s63Goal : Nat := 360467
def s63Words : List Nat := [27, 32769, 65538, 262152, 524304, 884736]
def s63Fact : Nat × List Nat × Nat × Nat := (s63Mask, s63Words, 4, s63Goal)
def s63Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x139620fbdab48b9ac5a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Stock : Lower s63Mask s63Words s63Goal 4 := by
  apply lowerRelabelMasked s63Rows s62Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s64Mask : Nat := 25976832
def s64Goal : Nat := 8667136
def s64Words : List Nat := [24576, 786432, 8658944, 17317888, 25165824]
def s64Fact : Nat × List Nat × Nat × Nat := (s64Mask, s64Words, 3, s64Goal)
def s64Cuts : List (Nat × List Nat × Nat × Nat) := []
def s64Links := dagLookupLinks 0x882 0xc85 4 2 4 2 1 2
def s64Data := fun i => decodeNode 2 6 0x914 i
def s64States := dagTrace s64Mask s64Words 2 s64Data
def s64Moves := @dagMoves 25 []
theorem s64Autos : DagMovesOK s64Mask s64Goal 25 s64Moves :=
  @dagMovesOfCheck 25 s64Mask s64Goal [] rfl
def s64Cut := dagKnownCloses s64Goal s64Cuts
def s64Tags := dagTraceTags s64Mask 9 (dagTagBases s64Words 0x1c003fe07007 0x124db1252449 9) 2 s64Data
def s64Check := dagCheckNode s64Mask s64Goal none s64Cut 2 s64States s64Moves s64Links (0x30170985c1a170c048261206848300e098381a0e,9) s64Tags
def s64Root (token : Nat) : Bool :=
  let state := rootState s64Words 2 token
  !dagAllowedRoot [] state.2.1 || dagLocal s64Mask s64Goal none s64Cut state ||
    dagRef 2 s64States s64Moves s64Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64RootsCheckBlock0 : treeBlock 0 32 s64Root = true := by decide +kernel
theorem s64RootsCheck : treeBlock 0 32 s64Root = true := s64RootsCheckBlock0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64NodesBlock0 : treeBlock 0 2 s64Check = true := by decide +kernel
theorem s64Nodes : treeBlock 0 2 s64Check = true := s64NodesBlock0

theorem s64Roots : dagCheckRoots s64Mask s64Goal none s64Cut []
    (dagRef 2 s64States s64Moves s64Links 0) s64Words 2 = true := s64RootsCheck
theorem s64Known : Known s64Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Stock : Lower s64Mask s64Words s64Goal 3 := by
  apply lowerDag _ _ _ _ s64Autos _ _ _ s64Known _ s64Roots s64Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s64Words; decide +kernel
  · decide +kernel
  · simp only [s64Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    exact False.elim h


def s65Mask : Nat := 25952280
def s65Goal : Nat := 8650768
def s65Words : List Nat := [24, 786432, 8650760, 17301520, 25165824]
def s65Fact : Nat × List Nat × Nat × Nat := (s65Mask, s65Words, 3, s65Goal)
def s65Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307906e6b16a4a0e628820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Stock : Lower s65Mask s65Words s65Goal 3 := by
  apply lowerRelabelMasked s65Rows s64Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s66Mask : Nat := 28114970
def s66Goal : Nat := 10813458
def s66Words : List Nat := [26, 851968, 2162690, 8650760, 17301520, 27262976]
def s66Fact : Nat × List Nat × Nat × Nat := (s66Mask, s66Words, 4, s66Goal)
def s66Cuts : List (Nat × List Nat × Nat × Nat) := [s65Fact]
def s66Links := dagLookupLinks 0x9 0x19 2 1 5 1 1 1
def s66Data := fun i => decodeNode 1 6 0x32 i
def s66States := dagTrace s66Mask s66Words 3 s66Data
def s66Moves := @dagMoves 25 []
theorem s66Autos : DagMovesOK s66Mask s66Goal 25 s66Moves :=
  @dagMovesOfCheck 25 s66Mask s66Goal [] rfl
def s66Cut := dagKnownCloses s66Goal s66Cuts
def s66Tags := dagTraceTags s66Mask 18 (dagTagBases s66Words 0xfc0000038e380071c703f00003f 0x924936db6249240000492489249 18) 3 s66Data
def s66Check := dagCheckNode s66Mask s66Goal none s66Cut 1 s66States s66Moves s66Links (0xc05c26170185c30150985406150c04826120184830100984006100c0102604018103001098040601,18) s66Tags
def s66Root (token : Nat) : Bool :=
  let state := rootState s66Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s66Mask s66Goal none s66Cut state ||
    dagRef 1 s66States s66Moves s66Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RootsCheckBlock0 : treeBlock 0 32 s66Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RootsCheckBlock32 : treeBlock 32 32 s66Root = true := by decide +kernel
theorem s66RootsCheck : treeBlock 0 64 s66Root = true := (@treeBlock_merge 0 32 32 s66Root s66RootsCheckBlock0 s66RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66NodesBlock0 : treeBlock 0 1 s66Check = true := by decide +kernel
theorem s66Nodes : treeBlock 0 1 s66Check = true := s66NodesBlock0

theorem s66Roots : dagCheckRoots s66Mask s66Goal none s66Cut []
    (dagRef 1 s66States s66Moves s66Links 0) s66Words 3 = true := s66RootsCheck
theorem s66Known : Known s66Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s65Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Stock : Lower s66Mask s66Words s66Goal 4 := by
  apply lowerDag _ _ _ _ s66Autos _ _ _ s66Known _ s66Roots s66Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s66Words; decide +kernel
  · decide +kernel
  · simp only [s66Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    subst b
    decide +kernel


def s67Mask : Nat := 27033625
def s67Goal : Nat := 9732113
def s67Words : List Nat := [25, 819200, 1081345, 8650760, 17301520, 26214400]
def s67Fact : Nat × List Nat × Nat × Nat := (s67Mask, s67Words, 4, s67Goal)
def s67Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca2f839ac5a928398a418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Stock : Lower s67Mask s67Words s67Goal 4 := by
  apply lowerRelabelMasked s67Rows s66Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s68Mask : Nat := 29196315
def s68Goal : Nat := 11894803
def s68Words : List Nat := [27, 884736, 1081345, 2162690, 8650760, 17301520, 28311552]
def s68Fact : Nat × List Nat × Nat × Nat := (s68Mask, s68Words, 5, s68Goal)
def s68Cuts : List (Nat × List Nat × Nat × Nat) := [s62Fact, s63Fact, s66Fact, s67Fact]
def s68Links := dagLookupLinks 0x4080e5c3870e0701 0x30183e202b1e231d1b14101d080d0031 7 3 11 4 1 3
def s68Data := fun i => decodeNode 4 15 0xc40206198f0b1d1628207440688310 i
def s68States := dagTrace s68Mask s68Words 4 s68Data
def s68Moves := @dagMoves 25 []
theorem s68Autos : DagMovesOK s68Mask s68Goal 25 s68Moves :=
  @dagMovesOfCheck 25 s68Mask s68Goal [] rfl
def s68Cut := dagKnownCloses s68Goal s68Cuts
def s68Tags := dagTraceTags s68Mask 27 (dagTagBases s68Words 0x1ff000000000e070380001c0e070070381c01ff0000001ff 0x124924936db6db1249249000000000000012492491249249 27) 4 s68Data
def s68Check := dagCheckNode s68Mask s68Goal none s68Cut 8 s68States s68Moves s68Links (0x30170985c06170c05426150185430140985006140c04826120184830100984006100c03c260f0183c30040981006040c0042601018043000098000600,27) s68Tags
def s68Root (token : Nat) : Bool :=
  let state := rootState s68Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s68Mask s68Goal none s68Cut state ||
    dagRef 8 s68States s68Moves s68Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68RootsCheckBlock0 : treeBlock 0 32 s68Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68RootsCheckBlock32 : treeBlock 32 32 s68Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68RootsCheckBlock64 : treeBlock 64 32 s68Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68RootsCheckBlock96 : treeBlock 96 32 s68Root = true := by decide +kernel
theorem s68RootsCheck : treeBlock 0 128 s68Root = true := (@treeBlock_merge 0 64 64 s68Root (@treeBlock_merge 0 32 32 s68Root s68RootsCheckBlock0 s68RootsCheckBlock32) (@treeBlock_merge 64 32 32 s68Root s68RootsCheckBlock64 s68RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68NodesBlock0 : treeBlock 0 8 s68Check = true := by decide +kernel
theorem s68Nodes : treeBlock 0 8 s68Check = true := s68NodesBlock0

theorem s68Roots : dagCheckRoots s68Mask s68Goal none s68Cut []
    (dagRef 8 s68States s68Moves s68Links 0) s68Words 4 = true := s68RootsCheck
theorem s68Known : Known s68Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s67Stock) s66Stock) s63Stock) s62Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68Stock : Lower s68Mask s68Words s68Goal 5 := by
  apply lowerDag _ _ _ _ s68Autos _ _ _ s68Known _ s68Roots s68Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s68Words; decide +kernel
  · decide +kernel
  · simp only [s68Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


def s69Mask : Nat := 912411
def s69Goal : Nat := 376851
def s69Words : List Nat := [27, 27648, 33793, 67586, 270344, 540688, 884736]
def s69Fact : Nat × List Nat × Nat × Nat := (s69Mask, s69Words, 6, s69Goal)
def s69Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x139620fbdab48b9ac5a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Stock : Lower s69Mask s69Words s69Goal 6 := by
  apply lowerRelabelMasked s69Rows s39Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s70Mask : Nat := 28141594
def s70Goal : Nat := 10829842
def s70Words : List Nat := [26, 26624, 851968, 2164738, 8658952, 17317904, 27262976]
def s70Fact : Nat × List Nat × Nat × Nat := (s70Mask, s70Words, 6, s70Goal)
def s70Cuts : List (Nat × List Nat × Nat × Nat) := [s52Fact, s34Fact]
def s70Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s70Data := fun i => decodeNode 1 2 0x0 i
def s70States := dagTrace s70Mask s70Words 5 s70Data
def s70Moves := @dagMoves 25 []
theorem s70Autos : DagMovesOK s70Mask s70Goal 25 s70Moves :=
  @dagMovesOfCheck 25 s70Mask s70Goal [] rfl
def s70Cut := dagKnownCloses s70Goal s70Cuts
def s70Tags := dagTraceTags s70Mask 35 (dagTagBases s70Words 0x1ff800000000003ff07c1f0000007c1f003e007fe000000003e000000003ff 0x108421084318c6318c14a5294a5108421084842108420c6318c63042108421 35) 5 s70Data
def s70Check := dagCheckNode s70Mask s70Goal none s70Cut 0 s70States s70Moves s70Links (0x30170985c1a170585c06170c0542615068541615018543012098481a120584806120c040261006840161001840300e098381a0e05838060e0c0102604068101604018103001098041a01058040601,35) s70Tags
def s70Root (token : Nat) : Bool :=
  let state := rootState s70Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s70Mask s70Goal none s70Cut state ||
    dagRef 0 s70States s70Moves s70Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70RootsCheckBlock0 : treeBlock 0 32 s70Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70RootsCheckBlock32 : treeBlock 32 32 s70Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70RootsCheckBlock64 : treeBlock 64 32 s70Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70RootsCheckBlock96 : treeBlock 96 32 s70Root = true := by decide +kernel
theorem s70RootsCheck : treeBlock 0 128 s70Root = true := (@treeBlock_merge 0 64 64 s70Root (@treeBlock_merge 0 32 32 s70Root s70RootsCheckBlock0 s70RootsCheckBlock32) (@treeBlock_merge 64 32 32 s70Root s70RootsCheckBlock64 s70RootsCheckBlock96))

theorem s70Nodes : treeBlock 0 0 s70Check = true := rfl

theorem s70Roots : dagCheckRoots s70Mask s70Goal none s70Cut []
    (dagRef 0 s70States s70Moves s70Links 0) s70Words 5 = true := s70RootsCheck
theorem s70Known : Known s70Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s34Stock) s52Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70Stock : Lower s70Mask s70Words s70Goal 6 := by
  apply lowerDag _ _ _ _ s70Autos _ _ _ s70Known _ s70Roots s70Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s70Words; decide +kernel
  · decide +kernel
  · simp only [s70Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s71Mask : Nat := 27059225
def s71Goal : Nat := 9748497
def s71Words : List Nat := [25, 25600, 819200, 1082369, 8658952, 17317904, 26214400]
def s71Fact : Nat × List Nat × Nat × Nat := (s71Mask, s71Words, 6, s71Goal)
def s71Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca2f839ac52d28398a418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71Stock : Lower s71Mask s71Words s71Goal 6 := by
  apply lowerRelabelMasked s71Rows s70Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s72Mask : Nat := 946176
def s72Goal : Nat := 409600
def s72Words : List Nat := [28672, 135168, 270336, 540672, 917504]
def s72Fact : Nat × List Nat × Nat × Nat := (s72Mask, s72Words, 3, s72Goal)
def s72Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1394717b56907b9ac5a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72Stock : Lower s72Mask s72Words s72Goal 3 := by
  apply lowerRelabelMasked s72Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s73Mask : Nat := 21647360
def s73Goal : Nat := 4341760
def s73Words : List Nat := [20480, 655360, 4329472, 17317888, 20971520]
def s73Fact : Nat × List Nat × Nat × Nat := (s73Mask, s73Words, 3, s73Goal)
def s73Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5eb49c6507b98d5a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73Stock : Lower s73Mask s73Words s73Goal 3 := by
  apply lowerRelabelMasked s73Rows s64Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s74Mask : Nat := 30306304
def s74Goal : Nat := 12992512
def s74Words : List Nat := [28672, 917504, 4329472, 8658944, 17317888, 29360128]
def s74Fact : Nat × List Nat × Nat × Nat := (s74Mask, s74Words, 4, s74Goal)
def s74Cuts : List (Nat × List Nat × Nat × Nat) := [s25Fact, s72Fact, s64Fact, s73Fact]
def s74Links := dagLookupLinks 0x9 0x11 2 1 5 1 1 1
def s74Data := fun i => decodeNode 1 6 0x22 i
def s74States := dagTrace s74Mask s74Words 3 s74Data
def s74Moves := @dagMoves 25 []
theorem s74Autos : DagMovesOK s74Mask s74Goal 25 s74Moves :=
  @dagMovesOfCheck 25 s74Mask s74Goal [] rfl
def s74Cut := dagKnownCloses s74Goal s74Cuts
def s74Tags := dagTraceTags s74Mask 20 (dagTagBases s74Words 0xff0000000ff0f000f0f000ff00000f 0x88888ccccc22222111114444433333 20) 3 s74Data
def s74Check := dagCheckNode s74Mask s74Goal none s74Cut 1 s74States s74Moves s74Links (0xc05c26170685c18170c05826160685818160c04826120684818120c04426110684418110c038260e06838180e,20) s74Tags
def s74Root (token : Nat) : Bool :=
  let state := rootState s74Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s74Mask s74Goal none s74Cut state ||
    dagRef 1 s74States s74Moves s74Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74RootsCheckBlock0 : treeBlock 0 32 s74Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74RootsCheckBlock32 : treeBlock 32 32 s74Root = true := by decide +kernel
theorem s74RootsCheck : treeBlock 0 64 s74Root = true := (@treeBlock_merge 0 32 32 s74Root s74RootsCheckBlock0 s74RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74NodesBlock0 : treeBlock 0 1 s74Check = true := by decide +kernel
theorem s74Nodes : treeBlock 0 1 s74Check = true := s74NodesBlock0

theorem s74Roots : dagCheckRoots s74Mask s74Goal none s74Cut []
    (dagRef 1 s74States s74Moves s74Links 0) s74Words 3 = true := s74RootsCheck
theorem s74Known : Known s74Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s73Stock) s64Stock) s72Stock) s25Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Stock : Lower s74Mask s74Words s74Goal 4 := by
  apply lowerDag _ _ _ _ s74Autos _ _ _ s74Known _ s74Roots s74Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s74Words; decide +kernel
  · decide +kernel
  · simp only [s74Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


def s75Mask : Nat := 20564992
def s75Goal : Nat := 3260416
def s75Words : List Nat := [19456, 622592, 1082368, 2164736, 17317888, 19922944]
def s75Fact : Nat × List Nat × Nat × Nat := (s75Mask, s75Words, 4, s75Goal)
def s75Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f69c1f28b96a6b128398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75Stock : Lower s75Mask s75Words s75Goal 4 := by
  apply lowerRelabelMasked s75Rows s74Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s76Mask : Nat := 19942400
def s76Goal : Nat := 3162112
def s76Words : List Nat := [19456, 1049600, 2099200, 16793600, 19922944]
def s76Fact : Nat × List Nat × Nat × Nat := (s76Mask, s76Words, 3, s76Goal)
def s76Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f69ca307b96a6b128398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76Stock : Lower s76Mask s76Words s76Goal 3 := by
  apply lowerRelabelMasked s76Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s77Mask : Nat := 19942419
def s77Goal : Nat := 3162131
def s77Words : List Nat := [19, 19456, 1049601, 2099202, 16793616, 19922944]
def s77Fact : Nat × List Nat × Nat × Nat := (s77Mask, s77Words, 4, s77Goal)
def s77Cuts : List (Nat × List Nat × Nat × Nat) := [s76Fact]
def s77Links := dagLookupLinks 0x9 0x32 2 1 6 1 1 1
def s77Data := fun i => decodeNode 1 7 0x64 i
def s77States := dagTrace s77Mask s77Words 3 s77Data
def s77Moves := @dagMoves 25 []
theorem s77Autos : DagMovesOK s77Mask s77Goal 25 s77Moves :=
  @dagMovesOfCheck 25 s77Mask s77Goal [] rfl
def s77Cut := dagKnownCloses s77Goal s77Cuts
def s77Tags := dagTraceTags s77Mask 18 (dagTagBases s77Words 0xfc0000fc0e00e070070380001ff 0x9249249244924892496db6c0000 18) 3 s77Data
def s77Check := dagCheckNode s77Mask s77Goal none s77Cut 1 s77States s77Moves s77Links (0xc05416150505430140585014140c038160e0503830040581014040c0041601050043000058001400,18) s77Tags
def s77Root (token : Nat) : Bool :=
  let state := rootState s77Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s77Mask s77Goal none s77Cut state ||
    dagRef 1 s77States s77Moves s77Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RootsCheckBlock0 : treeBlock 0 32 s77Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RootsCheckBlock32 : treeBlock 32 32 s77Root = true := by decide +kernel
theorem s77RootsCheck : treeBlock 0 64 s77Root = true := (@treeBlock_merge 0 32 32 s77Root s77RootsCheckBlock0 s77RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77NodesBlock0 : treeBlock 0 1 s77Check = true := by decide +kernel
theorem s77Nodes : treeBlock 0 1 s77Check = true := s77NodesBlock0

theorem s77Roots : dagCheckRoots s77Mask s77Goal none s77Cut []
    (dagRef 1 s77States s77Moves s77Links 0) s77Words 3 = true := s77RootsCheck
theorem s77Known : Known s77Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s76Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Stock : Lower s77Mask s77Words s77Goal 4 := by
  apply lowerDag _ _ _ _ s77Autos _ _ _ s77Known _ s77Roots s77Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s77Words; decide +kernel
  · decide +kernel
  · simp only [s77Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    subst b
    decide +kernel


def s78Mask : Nat := 20565011
def s78Goal : Nat := 3260435
def s78Words : List Nat := [19, 19456, 622592, 1082369, 2164738, 17317904, 19922944]
def s78Fact : Nat × List Nat × Nat × Nat := (s78Mask, s78Words, 5, s78Goal)
def s78Cuts : List (Nat × List Nat × Nat × Nat) := [s75Fact, s77Fact]
def s78Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s78Data := fun i => decodeNode 1 2 0x0 i
def s78States := dagTrace s78Mask s78Words 4 s78Data
def s78Moves := @dagMoves 25 []
theorem s78Autos : DagMovesOK s78Mask s78Goal 25 s78Moves :=
  @dagMovesOfCheck 25 s78Mask s78Goal [] rfl
def s78Cut := dagKnownCloses s78Goal s78Cuts
def s78Tags := dagTraceTags s78Mask 32 (dagTagBases s78Words 0xff0000000000ff00f0f000f00f0f000f00ff00000000f00000000fff 0x88888888cccccccc2222222211111111444444443333333300000000 32) 4 s78Data
def s78Check := dagCheckNode s78Mask s78Goal none s78Cut 0 s78States s78Moves s78Links (0xc05426150585414150c05026140585014140c04026100584014100c03c260f0583c140f0c038260e05838140e0c01026040581014040c00426010580414010c0002600058001400,32) s78Tags
def s78Root (token : Nat) : Bool :=
  let state := rootState s78Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s78Mask s78Goal none s78Cut state ||
    dagRef 0 s78States s78Moves s78Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78RootsCheckBlock0 : treeBlock 0 32 s78Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78RootsCheckBlock32 : treeBlock 32 32 s78Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78RootsCheckBlock64 : treeBlock 64 32 s78Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78RootsCheckBlock96 : treeBlock 96 32 s78Root = true := by decide +kernel
theorem s78RootsCheck : treeBlock 0 128 s78Root = true := (@treeBlock_merge 0 64 64 s78Root (@treeBlock_merge 0 32 32 s78Root s78RootsCheckBlock0 s78RootsCheckBlock32) (@treeBlock_merge 64 32 32 s78Root s78RootsCheckBlock64 s78RootsCheckBlock96))

theorem s78Nodes : treeBlock 0 0 s78Check = true := rfl

theorem s78Roots : dagCheckRoots s78Mask s78Goal none s78Cut []
    (dagRef 0 s78States s78Moves s78Links 0) s78Words 4 = true := s78RootsCheck
theorem s78Known : Known s78Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s77Stock) s75Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78Stock : Lower s78Mask s78Words s78Goal 5 := by
  apply lowerDag _ _ _ _ s78Autos _ _ _ s78Known _ s78Roots s78Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s78Words; decide +kernel
  · decide +kernel
  · simp only [s78Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s79Mask : Nat := 29223963
def s79Goal : Nat := 11911187
def s79Words : List Nat := [27, 27648, 884736, 1082369, 2164738, 8658952, 17317904, 28311552]
def s79Fact : Nat × List Nat × Nat × Nat := (s79Mask, s79Words, 7, s79Goal)
def s79Cuts : List (Nat × List Nat × Nat × Nat) := [s68Fact, s39Fact, s69Fact, s70Fact, s71Fact, s78Fact]
def s79Links := dagLookupLinks 0xf07c0e4f81e0371dc361d4750d4350ccb30bd296a067194a14842107c9f07c1f07c1f0785d15d97054950505314c121390e0380e0380a406401 0x296345605254044200424024500209807110082231442010918811808a00103e010a58813813250253c04850044100413010220206d8a080081a92c240223c0404804180282e03844c7083101592c28c544c0a890148f0280e0102807040080b3181465020ca06c980c634120501c0402b13046200665408c796496aa92c3ac54700acc814960271c02218024080400063 10 4 12 6 1 4
def s79Data := fun i => decodeNode 6 18 0x24b41029ae4b0162078042802678072602579881f0117cc52100884041f0087c091e62a040ac16286e4b1a029040a1701c5c09c192c3d8a8f02a3c0a4f31c4588100283c04419301d8d073182cca0a0281cca080101c024162609880232a08c7820080418c0 i
def s79States := dagTrace s79Mask s79Words 6 s79Data
def s79Moves := @dagMoves 25 []
theorem s79Autos : DagMovesOK s79Mask s79Goal 25 s79Moves :=
  @dagMovesOfCheck 25 s79Mask s79Goal [] rfl
def s79Cut := dagKnownCloses s79Goal s79Cuts
def s79Tags := dagTraceTags s79Mask 60 (dagTagBases s79Words 0xffffc0000000000000000000fff000fc003f00000000003f000fc0000fc0000fc003f00003f00003ffff000000000000000fc000000000000003ffff 0x820820820820820c30c30c30c30c3024924924924924910410410410410408208208208208241041041041041038e38e38e38e38e041041041041041 60) 6 s79Data
def s79Check := dagCheckNode s79Mask s79Goal none s79Cut 45 s79States s79Moves s79Links (0xc05c26170685c16170505c06170c05426150685416150505406150c05026140685016140505006140c04826120684816120504806120c04026100684016100504006100c03c260f0683c160f0503c060f0c038260e06838160e05038060e0c01026040681016040501006040c00426010680416010500406010c0002600068001600050000600,60) s79Tags
def s79Root (token : Nat) : Bool :=
  let state := rootState s79Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s79Mask s79Goal none s79Cut state ||
    dagRef 45 s79States s79Moves s79Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79RootsCheckBlock0 : treeBlock 0 32 s79Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79RootsCheckBlock32 : treeBlock 32 32 s79Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79RootsCheckBlock64 : treeBlock 64 32 s79Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79RootsCheckBlock96 : treeBlock 96 32 s79Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79RootsCheckBlock128 : treeBlock 128 32 s79Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79RootsCheckBlock160 : treeBlock 160 32 s79Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79RootsCheckBlock192 : treeBlock 192 32 s79Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79RootsCheckBlock224 : treeBlock 224 32 s79Root = true := by decide +kernel
theorem s79RootsCheck : treeBlock 0 256 s79Root = true := (@treeBlock_merge 0 128 128 s79Root (@treeBlock_merge 0 64 64 s79Root (@treeBlock_merge 0 32 32 s79Root s79RootsCheckBlock0 s79RootsCheckBlock32) (@treeBlock_merge 64 32 32 s79Root s79RootsCheckBlock64 s79RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s79Root (@treeBlock_merge 128 32 32 s79Root s79RootsCheckBlock128 s79RootsCheckBlock160) (@treeBlock_merge 192 32 32 s79Root s79RootsCheckBlock192 s79RootsCheckBlock224)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79NodesBlock0 : treeBlock 0 8 s79Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79NodesBlock8 : treeBlock 8 8 s79Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79NodesBlock16 : treeBlock 16 8 s79Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79NodesBlock24 : treeBlock 24 8 s79Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79NodesBlock32 : treeBlock 32 8 s79Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79NodesBlock40 : treeBlock 40 5 s79Check = true := by decide +kernel
theorem s79Nodes : treeBlock 0 45 s79Check = true := (@treeBlock_merge 0 24 21 s79Check (@treeBlock_merge 0 8 16 s79Check s79NodesBlock0 (@treeBlock_merge 8 8 8 s79Check s79NodesBlock8 s79NodesBlock16)) (@treeBlock_merge 24 8 13 s79Check s79NodesBlock24 (@treeBlock_merge 32 8 5 s79Check s79NodesBlock32 s79NodesBlock40)))

theorem s79Roots : dagCheckRoots s79Mask s79Goal none s79Cut []
    (dagRef 45 s79States s79Moves s79Links 0) s79Words 6 = true := s79RootsCheck
theorem s79Known : Known s79Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s78Stock) s71Stock) s70Stock) s69Stock) s39Stock) s68Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79Stock : Lower s79Mask s79Words s79Goal 7 := by
  apply lowerDag _ _ _ _ s79Autos _ _ _ s79Known _ s79Roots s79Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s79Words; decide +kernel
  · decide +kernel
  · simp only [s79Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


def s80Mask : Nat := 24894487
def s80Goal : Nat := 7585811
def s80Words : List Nat := [23, 23552, 753664, 1082369, 2164738, 4329476, 17317904, 24117248]
def s80Fact : Nat × List Nat × Nat × Nat := (s80Mask, s80Words, 7, s80Goal)
def s80Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5eb49c6507b98d5a928398a410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80Stock : Lower s80Mask s80Words s80Goal 7 := by
  apply lowerRelabelMasked s80Rows s79Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s81Mask : Nat := 24870935
def s81Goal : Nat := 7569427
def s81Words : List Nat := [23, 753664, 1081345, 2162690, 4325380, 17301520, 24117248]
def s81Fact : Nat × List Nat × Nat × Nat := (s81Mask, s81Words, 5, s81Goal)
def s81Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5eb49c6507b9ac5a928398a410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81Stock : Lower s81Mask s81Words s81Goal 5 := by
  apply lowerRelabelMasked s81Rows s68Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s82Mask : Nat := 754423
def s82Goal : Nat := 229523
def s82Words : List Nat := [23, 736, 32801, 65602, 131204, 524816, 753664]
def s82Fact : Nat × List Nat × Nat × Nat := (s82Mask, s82Words, 6, s82Goal)
def s82Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x226020bdab491d2e315ac5a91198e0f 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Stock : Lower s82Mask s82Words s82Goal 6 := by
  apply lowerRelabelMasked s82Rows s39Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s83Mask : Nat := 23789590
def s83Goal : Nat := 6488082
def s83Words : List Nat := [22, 720896, 2162690, 4325380, 17301520, 23068672]
def s83Fact : Nat × List Nat × Nat × Nat := (s83Mask, s83Words, 5, s83Goal)
def s83Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5eb49c6507b9ac5a928398a410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Stock : Lower s83Mask s83Words s83Goal 5 := by
  apply lowerRelabelMasked s83Rows s52Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s84Mask : Nat := 23069398
def s84Goal : Nat := 6291602
def s84Words : List Nat := [22, 704, 2097218, 4194436, 16777744, 23068672]
def s84Fact : Nat × List Nat × Nat × Nat := (s84Mask, s84Words, 5, s84Goal)
def s84Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x225c349ca3079d2e3358b520b6c0ea0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Stock : Lower s84Mask s84Words s84Goal 5 := by
  apply lowerRelabelMasked s84Rows s34Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s85Mask : Nat := 23790294
def s85Goal : Nat := 6488210
def s85Words : List Nat := [22, 704, 720896, 2162754, 4325508, 17302032, 23068672]
def s85Fact : Nat × List Nat × Nat × Nat := (s85Mask, s85Words, 6, s85Goal)
def s85Cuts : List (Nat × List Nat × Nat × Nat) := [s83Fact, s84Fact]
def s85Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s85Data := fun i => decodeNode 1 2 0x0 i
def s85States := dagTrace s85Mask s85Words 5 s85Data
def s85Moves := @dagMoves 25 []
theorem s85Autos : DagMovesOK s85Mask s85Goal 25 s85Moves :=
  @dagMovesOfCheck 25 s85Mask s85Goal [] rfl
def s85Cut := dagKnownCloses s85Goal s85Cuts
def s85Tags := dagTraceTags s85Mask 35 (dagTagBases s85Words 0x1ff8000000000001f07c1f07c0007c1f003e007fe000000003e000000003ff 0x10842108439ce739ce042108421108421084842108420c6318c63042108421 35) 5 s85Data
def s85Check := dagCheckNode s85Mask s85Goal none s85Cut 0 s85States s85Moves s85Links (0x30160985812160305804160c0542615048540c150105430110984412110304404110c0402610048400c100104030070981c12070301c04070c0102604048100c04010103001098041201030040401,35) s85Tags
def s85Root (token : Nat) : Bool :=
  let state := rootState s85Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s85Mask s85Goal none s85Cut state ||
    dagRef 0 s85States s85Moves s85Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootsCheckBlock0 : treeBlock 0 32 s85Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootsCheckBlock32 : treeBlock 32 32 s85Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootsCheckBlock64 : treeBlock 64 32 s85Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootsCheckBlock96 : treeBlock 96 32 s85Root = true := by decide +kernel
theorem s85RootsCheck : treeBlock 0 128 s85Root = true := (@treeBlock_merge 0 64 64 s85Root (@treeBlock_merge 0 32 32 s85Root s85RootsCheckBlock0 s85RootsCheckBlock32) (@treeBlock_merge 64 32 32 s85Root s85RootsCheckBlock64 s85RootsCheckBlock96))

theorem s85Nodes : treeBlock 0 0 s85Check = true := rfl

theorem s85Roots : dagCheckRoots s85Mask s85Goal none s85Cut []
    (dagRef 0 s85States s85Moves s85Links 0) s85Words 5 = true := s85RootsCheck
theorem s85Known : Known s85Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s84Stock) s83Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85Stock : Lower s85Mask s85Words s85Goal 6 := by
  apply lowerDag _ _ _ _ s85Autos _ _ _ s85Known _ s85Roots s85Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s85Words; decide +kernel
  · decide +kernel
  · simp only [s85Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s86Mask : Nat := 22708917
def s86Goal : Nat := 5406865
def s86Words : List Nat := [21, 672, 688128, 1081377, 4325508, 17302032, 22020096]
def s86Fact : Nat × List Nat × Nat × Nat := (s86Mask, s86Words, 6, s86Goal)
def s86Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca2f839ac5a928394c418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86Stock : Lower s86Mask s86Words s86Goal 6 := by
  apply lowerRelabelMasked s86Rows s85Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s87Mask : Nat := 7340263
def s87Goal : Nat := 7340163
def s87Words : List Nat := [7, 224, 1048609, 2097218, 4194436, 7340032]
def s87Fact : Nat × List Nat × Nat × Nat := (s87Mask, s87Words, 4, s87Goal)
def s87Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x2c5c209ca3079dcd3158b5251620eb4 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87Stock : Lower s87Mask s87Words s87Goal 4 := by
  apply lowerRelabelMasked s87Rows s77Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s88Mask : Nat := 229607
def s88Goal : Nat := 229507
def s88Words : List Nat := [7, 224, 32801, 65602, 131204, 229376]
def s88Fact : Nat × List Nat × Nat × Nat := (s88Mask, s88Words, 4, s88Goal)
def s88Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x2c5c20b569391dcd3158b5251120e0f 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88Stock : Lower s88Mask s88Words s88Goal 4 := by
  apply lowerRelabelMasked s88Rows s77Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s89Mask : Nat := 6488262
def s89Goal : Nat := 6488194
def s89Words : List Nat := [6, 192, 196608, 2162754, 4325508, 6291456]
def s89Fact : Nat × List Nat × Nat × Nat := (s89Mask, s89Words, 4, s89Goal)
def s89Cuts : List (Nat × List Nat × Nat × Nat) := []
def s89Links := dagLookupLinks 0x882 0x330b 4 2 5 2 1 2
def s89Data := fun i => decodeNode 2 7 0x262c i
def s89States := dagTrace s89Mask s89Words 3 s89Data
def s89Moves := @dagMoves 25 []
theorem s89Autos : DagMovesOK s89Mask s89Goal 25 s89Moves :=
  @dagMovesOfCheck 25 s89Mask s89Goal [] rfl
def s89Cut := dagKnownCloses s89Goal s89Cuts
def s89Tags := dagTraceTags s89Mask 12 (dagTagBases s89Words 0xf00ccc3330f000c003 0x555aaa000aaa555 12) 3 s89Data
def s89Check := dagCheckNode s89Mask s89Goal none s89Cut 2 s89States s89Moves s89Links (0x305804160305404150304404110304004100301c0407030040401,12) s89Tags
def s89Root (token : Nat) : Bool :=
  let state := rootState s89Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s89Mask s89Goal none s89Cut state ||
    dagRef 2 s89States s89Moves s89Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s89RootsCheckBlock0 : treeBlock 0 32 s89Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s89RootsCheckBlock32 : treeBlock 32 32 s89Root = true := by decide +kernel
theorem s89RootsCheck : treeBlock 0 64 s89Root = true := (@treeBlock_merge 0 32 32 s89Root s89RootsCheckBlock0 s89RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s89NodesBlock0 : treeBlock 0 2 s89Check = true := by decide +kernel
theorem s89Nodes : treeBlock 0 2 s89Check = true := s89NodesBlock0

theorem s89Roots : dagCheckRoots s89Mask s89Goal none s89Cut []
    (dagRef 2 s89States s89Moves s89Links 0) s89Words 3 = true := s89RootsCheck
theorem s89Known : Known s89Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s89Stock : Lower s89Mask s89Words s89Goal 4 := by
  apply lowerDag _ _ _ _ s89Autos _ _ _ s89Known _ s89Roots s89Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s89Words; decide +kernel
  · decide +kernel
  · simp only [s89Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    exact False.elim h


def s90Mask : Nat := 5406885
def s90Goal : Nat := 5406849
def s90Words : List Nat := [5, 160, 163840, 1081377, 4325508, 5242880]
def s90Fact : Nat × List Nat × Nat × Nat := (s90Mask, s90Words, 4, s90Goal)
def s90Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca2f839ac5a928394c418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90Stock : Lower s90Mask s90Words s90Goal 4 := by
  apply lowerRelabelMasked s90Rows s89Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s91Mask : Nat := 7569639
def s91Goal : Nat := 7569539
def s91Words : List Nat := [7, 224, 229376, 1081377, 2162754, 4325508, 7340032]
def s91Fact : Nat × List Nat × Nat × Nat := (s91Mask, s91Words, 5, s91Goal)
def s91Cuts : List (Nat × List Nat × Nat × Nat) := [s87Fact, s88Fact, s89Fact, s90Fact]
def s91Links := dagLookupLinks 0x40810203970e0701 0x26307c78d8a141a182420442040023 7 3 10 4 1 3
def s91Data := fun i => decodeNode 4 14 0xc787141068718404841110204230 i
def s91States := dagTrace s91Mask s91Words 4 s91Data
def s91Moves := @dagMoves 25 []
theorem s91Autos : DagMovesOK s91Mask s91Goal 25 s91Moves :=
  @dagMovesOfCheck 25 s91Mask s91Goal [] rfl
def s91Cut := dagKnownCloses s91Goal s91Cuts
def s91Tags := dagTraceTags s91Mask 27 (dagTagBases s91Words 0x1ff0000381c0e00e070380381c0e00ff8000000e0000003f 0x924924c924924492492400000036db6db1249249 27) 4 s91Data
def s91Check := dagCheckNode s91Mask s91Goal none s91Cut 8 s91States s91Moves s91Links (0xc16028580416030540a15010540c14028500414030440a11010440c100284004100303c0a0f0103c0c070281c0407030040a01010040c00028000400,27) s91Tags
def s91Root (token : Nat) : Bool :=
  let state := rootState s91Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s91Mask s91Goal none s91Cut state ||
    dagRef 8 s91States s91Moves s91Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91RootsCheckBlock0 : treeBlock 0 32 s91Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91RootsCheckBlock32 : treeBlock 32 32 s91Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91RootsCheckBlock64 : treeBlock 64 32 s91Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91RootsCheckBlock96 : treeBlock 96 32 s91Root = true := by decide +kernel
theorem s91RootsCheck : treeBlock 0 128 s91Root = true := (@treeBlock_merge 0 64 64 s91Root (@treeBlock_merge 0 32 32 s91Root s91RootsCheckBlock0 s91RootsCheckBlock32) (@treeBlock_merge 64 32 32 s91Root s91RootsCheckBlock64 s91RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91NodesBlock0 : treeBlock 0 8 s91Check = true := by decide +kernel
theorem s91Nodes : treeBlock 0 8 s91Check = true := s91NodesBlock0

theorem s91Roots : dagCheckRoots s91Mask s91Goal none s91Cut []
    (dagRef 8 s91States s91Moves s91Links 0) s91Words 4 = true := s91RootsCheck
theorem s91Known : Known s91Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s90Stock) s89Stock) s88Stock) s87Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91Stock : Lower s91Mask s91Words s91Goal 5 := by
  apply lowerDag _ _ _ _ s91Autos _ _ _ s91Known _ s91Roots s91Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s91Words; decide +kernel
  · decide +kernel
  · simp only [s91Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


def s92Mask : Nat := 24871671
def s92Goal : Nat := 7569555
def s92Words : List Nat := [23, 736, 753664, 1081377, 2162754, 4325508, 17302032, 24117248]
def s92Fact : Nat × List Nat × Nat × Nat := (s92Mask, s92Words, 7, s92Goal)
def s92Cuts : List (Nat × List Nat × Nat × Nat) := [s81Fact, s41Fact, s82Fact, s85Fact, s86Fact, s91Fact]
def s92Links := dagLookupLinks 0x8a18918188017d379479077277076175175072372071165c6506506416405f55f05f05f05e15595505415405224994814624514504413e63c23c03b13a13a03913543413313123013002f12f02e12952902812802712701f81e11d11d01c11931811621511501501231201111010c401b001 0x3701837328476204a32a363283431e2b029490261e011090083332847628403283231c3e31c2f01d1c011080083f31407008420243331c3f31417011060083d32444621436204131f3631d403153e3143c01f1601d2a0132500f0f009050083901038620333141501d3701a030083331c3a629366283562034329323142d0291401d29011020081731c15628280103092c2b6292f6202e32a163282d31e2701e110110e00815328156282400c28028280102b9342a334143282931c27034230182431c210282432821328213282563423328220342001c153281831c1d3241731c133181a31c18318196201531d1331a173140d00815628136281e6291c6201b329163281431e12319110290c0080d01c0d01c0d01c0f3280e0280c0100401c0a6240301c06010073140301106008043180331c0931d083140501c020124862946621456203b3283131e2c0292601f1f01b100110b0090100800063 12 4 12 7 1 4
def s92Data := fun i => decodeNode 7 19 0x6552409a4b14816288ec42058800b10bc6207804908c7de18abc3147e628f0c91e80fbc32802c52c8041cb103701a6ec50c98819194b231c66628c8c780c962d6205a654b4c796814819344e6689cc713808280344e03e058d10194243284006880ca1080e2001b02c5244c90eb10113292263869880b98c183142e650458a0a98f1162826632440a4880881328180503007068080c00902c4828c74118a023140c01018070118c0431c0602408020083180 i
def s92States := dagTrace s92Mask s92Words 6 s92Data
def s92Moves := @dagMoves 25 []
theorem s92Autos : DagMovesOK s92Mask s92Goal 25 s92Moves :=
  @dagMovesOfCheck 25 s92Mask s92Goal [] rfl
def s92Cut := dagKnownCloses s92Goal s92Cuts
def s92Tags := dagTraceTags s92Mask 60 (dagTagBases s92Words 0xffffc000000000000000000003f000fc003f000fc000003f000fc0000fc0000fc003f00003f00003ffff000000000000000fc000000000000003ffff 0x820820820820820e38e38e38e38e3804104104104104110410410410410408208208208208241041041041041038e38e38e38e38e041041041041041 60) 6 s92Data
def s92Check := dagCheckNode s92Mask s92Goal none s92Cut 75 s92States s92Moves s92Links (0xc0582616048580c160285804160c0542615048540c150285404150c0502614048500c140285004140c0442611048440c110284404110c0402610048400c100284004100c03c260f0483c0c0f0283c040f0c01c26070481c0c070281c04070c0102604048100c040281004040c0042601048040c010280404010c0002600048000c00028000400,60) s92Tags
def s92Root (token : Nat) : Bool :=
  let state := rootState s92Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s92Mask s92Goal none s92Cut state ||
    dagRef 75 s92States s92Moves s92Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92RootsCheckBlock0 : treeBlock 0 32 s92Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92RootsCheckBlock32 : treeBlock 32 32 s92Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92RootsCheckBlock64 : treeBlock 64 32 s92Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92RootsCheckBlock96 : treeBlock 96 32 s92Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92RootsCheckBlock128 : treeBlock 128 32 s92Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92RootsCheckBlock160 : treeBlock 160 32 s92Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92RootsCheckBlock192 : treeBlock 192 32 s92Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92RootsCheckBlock224 : treeBlock 224 32 s92Root = true := by decide +kernel
theorem s92RootsCheck : treeBlock 0 256 s92Root = true := (@treeBlock_merge 0 128 128 s92Root (@treeBlock_merge 0 64 64 s92Root (@treeBlock_merge 0 32 32 s92Root s92RootsCheckBlock0 s92RootsCheckBlock32) (@treeBlock_merge 64 32 32 s92Root s92RootsCheckBlock64 s92RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s92Root (@treeBlock_merge 128 32 32 s92Root s92RootsCheckBlock128 s92RootsCheckBlock160) (@treeBlock_merge 192 32 32 s92Root s92RootsCheckBlock192 s92RootsCheckBlock224)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92NodesBlock0 : treeBlock 0 8 s92Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92NodesBlock8 : treeBlock 8 8 s92Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92NodesBlock16 : treeBlock 16 8 s92Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92NodesBlock24 : treeBlock 24 8 s92Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92NodesBlock32 : treeBlock 32 8 s92Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92NodesBlock40 : treeBlock 40 8 s92Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92NodesBlock48 : treeBlock 48 8 s92Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92NodesBlock56 : treeBlock 56 8 s92Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92NodesBlock64 : treeBlock 64 8 s92Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92NodesBlock72 : treeBlock 72 3 s92Check = true := by decide +kernel
theorem s92Nodes : treeBlock 0 75 s92Check = true := (@treeBlock_merge 0 40 35 s92Check (@treeBlock_merge 0 16 24 s92Check (@treeBlock_merge 0 8 8 s92Check s92NodesBlock0 s92NodesBlock8) (@treeBlock_merge 16 8 16 s92Check s92NodesBlock16 (@treeBlock_merge 24 8 8 s92Check s92NodesBlock24 s92NodesBlock32))) (@treeBlock_merge 40 16 19 s92Check (@treeBlock_merge 40 8 8 s92Check s92NodesBlock40 s92NodesBlock48) (@treeBlock_merge 56 8 11 s92Check s92NodesBlock56 (@treeBlock_merge 64 8 3 s92Check s92NodesBlock64 s92NodesBlock72))))

theorem s92Roots : dagCheckRoots s92Mask s92Goal none s92Cut []
    (dagRef 75 s92States s92Moves s92Links 0) s92Words 6 = true := s92RootsCheck
theorem s92Known : Known s92Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s91Stock) s86Stock) s85Stock) s82Stock) s41Stock) s81Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92Stock : Lower s92Mask s92Words s92Goal 7 := by
  apply lowerDag _ _ _ _ s92Autos _ _ _ s92Known _ s92Roots s92Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s92Words; decide +kernel
  · decide +kernel
  · simp only [s92Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


def s93Mask : Nat := 777975
def s93Goal : Nat := 245907
def s93Words : List Nat := [23, 736, 23552, 33825, 67650, 135300, 541200, 753664]
def s93Fact : Nat × List Nat × Nat × Nat := (s93Mask, s93Words, 8, s93Goal)
def s93Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x13c460fbdab4939ac5a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s93Stock : Lower s93Mask s93Words s93Goal 8 := by
  apply lowerRelabelMasked s93Rows s47Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s94Mask : Nat := 22730421
def s94Goal : Nat := 5423249
def s94Words : List Nat := [21, 672, 21504, 688128, 1082401, 4329604, 17318416, 22020096]
def s94Fact : Nat × List Nat × Nat × Nat := (s94Mask, s94Words, 8, s94Goal)
def s94Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca2f839ac52d28394c418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s94Stock : Lower s94Mask s94Words s94Goal 8 := by
  apply lowerRelabelMasked s94Rows s59Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s95Mask : Nat := 24895223
def s95Goal : Nat := 7585939
def s95Words : List Nat := [23, 736, 23552, 753664, 1082401, 2164802, 4329604, 17318416, 24117248]
def s95Fact : Nat × List Nat × Nat × Nat := (s95Mask, s95Words, 9, s95Goal)
def s95Cuts : List (Nat × List Nat × Nat × Nat) := [s80Fact, s92Fact, s47Fact, s93Fact, s59Fact, s94Fact]
def s95Links := dagLookupLinks 0xdfa16fc877dc5be45de476f187770fbb80ddc06ed8775c9b96cdc81ee3877107b804dbe16de876dcdb6c1db226d9036c43b601db006d42369c3b4a2da40eccaf61a7b0a1d7e3ebf035f81af82d7b0eb9a35c83adc4d6d0eb6835b03ad80d691eb40759c3acc1d6606b3035981acc0d612eb0835803ac00d593ea63752c3a960d481e9f2b4f05a723d380e9b874d07a661d311698074c01a600d2a3695034a43a4e2d1f46883f43c3a1c1d0c16848f41c5a0c1d050e818b3e939f02cf6167a0b3b8d9bd0cdd0e6e8336499b01cd616698f334d980dcc0065f872dd196c1cb606579f2b8395c0cad0e56072b019580cac065587290f9461ca3065107261592e1c95164a83254191c7c8d0e458b22078e37c700e38031b478ca8c640e2f1b17818bc0c5b1e28ab14418a01c4e16270313438981c4826230b11058861c430621830fc987e0c383e16330ac38560c2a0e14870a418520c261e0daf06c18360c17260b8305c18283c0a56048701c58083c0406010b00437fc3bfc15fd86fec17f41bf90dfc82fe417e66bf305f526f9c77cc1be415eb3af21d78c2bc605df9eef8377c0bbd0dde82ef417781bb255d902ec817602bb005d786e9557481ba405d08ee8417420ba105d082e7c572c9b950dca82e5037261b901dc802e40171e1b8f05c60ee2c370c5b796dbc82de036ee1b760dbb02db916dc0b6d0db606db016d80b6c05b586d8d16c60b6305b106d6916b40b5a05ac0ad6016b00b5805ac02d5c36ae0b560da81ad40169e1b464da20ad00964f9b2515910ec80563e1b1a2d8b12c54361e6b0c1d8586c28360e3b05158206c1016061b001d7f86bd175e42af10d759ab6275b00ad51d6a06b501592bac5256206b0855840ac10d5d1eae0556c2ab50d5a82ad03554aaa90d5482a98754a1aa505518aa8455401a9e1549aea4455201a8f0d468aa3035142a8a053d429a254c84a611d2f0e96c74b03a551d2a0694c34a03a4d1d1fba8f834744a390d1b8a8cc945e4a2c1d1602898d44a1a221d110288434401a2005100287c34326a19050c82860342e1a17050b068505412ba080d040281c34083a0405018680834021a000cff867f833fc09fe04ff027f813fa19fc0cf9a67cc13e419f204f9027c813e029ee14efbe77833ba19da1ced0276813b219d904ec0676013b009d614e62a72c339229b4acd7966ac934c59a414d1866693332199904ca9263cd31c198d0cc58a614d2fe697d14bc165d852ec097414b88e5a512d019651cb20658c32c0395f0cae0e57012b8095b0cac0e55852ac09550caa0650e3282293f149d164dc726a29340c971a4b4325819291c938a498324a1923148aba450322429120488864403220090d1c858a428320679020c808640411fe28ff047f823fc11fe08ff047e0e3cd31b598d90c6a9234c519e48cb246316310518238bf145e8a2b6115628a7245116278913a189b144d0625c7122688f14468a230311238842c410a1fc70f458790c3b8a1d450e628720c380a1b850d4486a04340a19850ca186504320618850b298580c2b0a12990940848142386114508a08440c220210c307a683a1c1b120d8106a18340c19860c45060182e1417020b43042c81f140f0606c70341818140a120501024281204080a03c301a280b140506020501008070bfea9ff02ff427f90bfb0dfd04fe807f30bf981fc82fde37ee0bf685fb40fd817e91bf405f9c2fc837e403f185f882fc217e103f081f802fc007df0bef81f782fbc07d92bec81f602fb007d043e041ef84f7a17ba1bdd01ee42f7017b803db85ed44f6247b103d881ec02f5e17af03d781ebc0f5e07af03d781eb82f4e77a703d381e906f4807a30bcb35e542f2a07940bc909deeeef417771bb915dc42ee207700bb329d7ceebc175c13ae01d684ea0a74e13a685d2c4e7cd73b1b9d05cdc6e60772f0b9689ca86e3cc71a238d01c604e2e1715138799c28ae1217061b8285c048df666f7237b05bd42de436ef1b7135b842dbe26dd136d0db604dae16d5136a81b0a6d8216bf135f81afc0d7266b61b5a85ac48d6206b00b549daa40d5016a8035309a942d4816a11b5005a800d3e16983b4b85a544d2a06940b4a01a500d261693034905a480d148674b339099bc6cd8366c0336019910cc4265f1b2e0d96c2cb036570b2b059488ca2164f131d558e80c7406390b1c058d84c6a16340b19858c82c4ad6250310918802c3e161d130c9185c4c2c16141309098480c2406110b08818440c22061103051d8242c1206052302057d9cbea15f312f8897c40bdc35ee02f0b57802bc005da32eb8d75c0bac15d222e8857402ba005c93ae30d7142b8625c112e0817002b7275b902dc056e00b7005b70adb816d82b6c05ac52d6016b00b5805ac02d6016ac2b5605aa0acfad67c0b3e059e0acf016780b3c059e02cb9d621eb0c258412c2016084b0215800abd955e44aee25760abb015c88ad8656a12b38d5906ac8056402ae9d56c4ab035570aa9915482a9e354f02a6895302a9045470aa38150c8a86054302a18150c0a84154202a0854dd4a6e05360a9a094cc2a64153202978d4bc0a5e052f0297814bc0a5e052f02978149d0a4e05260a8ac544c4a22250e1a86854302a1425052a747539849c444e10a700537c29a8b4d0226785338299c04cb1a6125304296cb4b41259092b4a95624a9125481298694a14a40a5201269491ad48c0a448d2148908148212408520028fc247d0a3d891c168de146e0a35111a428ce245a6a2c8516028a844530a2905138889c0444522185108287e343e0a1e850e48870143042113908428401420020e1106c283224161a0a85050282614101a05950244810140612020900467eac3f311f888fc407e013ec21f508fa047cc23e509f090f68e7b213d711ea0cf5007a803d309e888f4407a013d001e800f40079e13cf01e60cf11078423bf19d83cec0076003af09d780ebc075e03af01d780e95474a03a219d084e80273e139f01ce0ce70072c639411c984e40671a338b11c504e24270e238701c288e0c46f8737b09bc88de026ee136b61b504da426d2036711b288d9406c6236301b180d8446acb35411a984d4826a2134d21a588d28268e334701a114cfc667c133c119d08ce046700337099a88cc0a660032f099780cb446581329199388c98264a1325019204c9006461323018da0c6c06322319018b88c5c062a2315018a80c54062a0315018a04c4c2626030c398600c3006142309098404c18460c0305098188bc645e012ed197680bb405cc72e3197180b8c05c602dd316e80b58e5aa12d4096810b3c259c12cd096680b34058e62be495e84af4057622ba095d00ae4256e22b6095b00ad8056a12b4095908aa1454e12a4195200a8c254602a3015104a88054212a1015080a84052ea297014a88a54052812930944a8a24050e2287014380a1444fe627f013f809f444fa027d013d889ec04ea6275013a809d404ea0274093a009cc24dc526261310098804c02260012f8497444ba025d012e8097024b23258092c0096004ae1256092a0895004a6124a492500924248e2247012304918048c024509228090864840242012084900247c2235491a048d0046802340119848bc845c122d0915888a82454022a0114848a40450122329118088824440222011100884242ea1ffc0f1f078443c011dc20ed8475c83ae01d608ea8475023a421c568e204700837841bb08db906d4436811af28d7046a4a35011a800d09c680233c219d08ce806550328119210c78c6344318118c00c48c620230c218410b9c45cc02e4117200b8845c402dc316e00b32059042c2316008ae1057002b4215908ac0456002ae115608a6a452c4296014a08a5005242292014520a1885082284013e209f004ec62741137189b044d4226a01340899084c80262112c2895844a0624e1125109204480823e111e088f004742238111c008d8446822321119008c8046402301117088b8045c02226111008804440020ab104088108408020020ff087f803f821fc00fc107c103e001ee10f7007b803d821ea10f31079803c821e020ef0877803b821d060e708730439421c620e300710438421be20df006a2c2f6e17620ba085d002d8816c00b600598c2cc015680a9105480298614a10a3105104274a138109a104a9424c411e408d104680234011a008b104390218210a1085004280200a100007f083c1c1dc20ea20721838841c400da406c0836001b000d8006c0036001b000c6906208310018420c2005d202e8017400b8105a102d0016420ae2055102a8015020a61053002980144408cb04410208c10400801040001f840f4407a003c081e000ec2076003b001d800e440720034281a000d0006610320819000c4206200300818000bc205c1023580a3c00660001 0x5623404ab04054933408633435301c5486403523280eb0405c90285c801c5ab9425be9415aa94056e92c56334256134050b32a4c104148703d5ca0355c703135101d25301105a0085c30300c2c3856d92c50a32a3ee02635001d25001105f00834f01c5c334034e3285c20285c101c57c92d56c92c50932a5c50375c40355c003343902b3ed02734d01d24f0110e80090580085053404dc3285b703c5030305040345560284da01c5033405553344d93285bc01c53b33442e0284b433453a64042d3344bc04042f0345ba0285b901c5b501c5383343af0344650285b001053602853501c5b592c57b6205b431d5b331455f02a5340284df01e5b20123610283603345b001c5330285b7c3857a92c55e3365323344de32a3ae0354640295b601d5b101c5af0115ae0085bec3857992c5bd34250234055d3365543344dd32a4d83284380415bb03e5b803d5ad03c4bb03548503142c0293ec02534c01d24e01104f00855b3343b39323bf92c5a633659d03234b01d24d01104d0085a96285a801c3636245a7c385a662024c03559c0325a402959c02634a01104a00834901024c3405a43345a203034801c5a101c5a10345a23405a002859f01c59a01c59801059501059a62059931459802a55a01e59701259501c59d92c59c33655932a59b01d59601c5940115930085ab92d5aa92c5a533655832a5a303759e0335920324bd02b48602734701d2490110e40090490084ef0245906284ee03058f01c58ec3857762024803558703258c0295870264f00254e70243460110420081b493434501024834058c33434401c4f13343633344f064058a02858901c5840104ed3345810104ea01c57662058531458402a4e90284d601e58301258101c0539304e802857592c5873364e73344d532a58601d58201c58001157f00857892d57492c58d3364e63344d432a58b03743403558803357e03242b02b3eb02734301d2470110e20090410084d032852f01c52e32857b01c4cf34055332857a03c4d33404d23284ca0244cb0284ca33457601c3bf9323b392c5773364c933442a03557503234201d24601103f00852c3344c732852b3344a30344a533434101c52a6404a23403403284a404057202857101c57cc385799365789355749345523365293344d132a4c632857304157003d4a10354290293ea02533f01d24401103e00855033456d02933e01d24301103c00852532852432849d0281cf3304a032833d01c52363449c33433c32849f03456a02856901c56e92d56c92c54f32a52232856b0375680334ba02b49b02948402733b01d23b0110e000903b00849903455c6365576355516204b603548203156502932801103900855b63450563555062023503556202954802532701103700855e03c55f01055e03c55a01055c92c55b6205590322340294b801d32601103600853903055601055792c55362042803555503253a03153203023302942501d32501103500852e0304cf63455362855192c5506202310294b101d48101932401103400848001854e31c47f02454d63c47e024321010566c39564c3856392d56192c56063750263555d62b55862a55462955262154f62054c0372300354830334b702b4b002948302747d02542401f3e901b3200110dd00903300822803431f31c08603454901c53e63552862051f03548203154a02954802531e01102d00854402408492c4236295276203e801a31d01102f00854433431c31c54301c53062152662054602b54502954202742201f3e701b31b0110d500902a00854001c4fb62853903053d01041b01c41a3284b403441c02853b01c4ef62853701036102846601c4ec31c53762052f31453601153500853992c52e62036002946701d53801153401053300853fc3853e92c52d62042103553c03253a03153203051002947c02541901d31a0110240084e393052f01052e03031931c4a503452b01c53092c52d62a4d36294c962852c03552a03121f02941801d3e60193180110230084cc62652701d31701102100831631c4a002852401c52862152662052502b52302750e01f21a01d48101b3150110d100902000830701052162830601051a63022802830501051e31c30401c41701c4b433451c31c41602851631c1fe02851831c5183281f001c5166205153141f701d48001a5140120d000851a92c51932951731d51331c5123141fa02947f02630901d0cf0081b49344b493030301030201050f930301010520c3851f92c42163551d63251b63151163051062950e62047e0261ba02541501e3080112ff0100ce00854792d54192c53162b4e662952962152262050d02b21902947d02741401f3e401b2fe0110cd00901f0085059404dc6404e292c4d062050a03521102940c01d2fd01101c0084de03c50701c504010506c3850592c4cf6202100355030324af02947c02540b01d2fc01101600850162850001c4fe0104ffc384e592c4ce62048e0354fd0324c50293e302540a01d2fb0110140084ef0244fb6284ee0304fa01c4cd62001a3144cc92c4f862a4f76293636204f601e4f501d4f401c2fa01100f0082f90104f101c4ec0104ef62801101c4eb0104ec31c4eb6204cb3144ea00801a6244ee92c4ca6204ed0114e90104e80084f992d4f392c4d36214c96204f202b20d0294f00274e702641001f3e301b2f80110c700900e0084e593401101c4e39304e292c4db62a4d76294e103548d02940901d2f701100d0084df0104de03c4da0104dc92c4db6204080354d90324ae02920b01d2f60110080084d60104d792c4d262040f0354d503220a02940e01d2f50110060084d39344d26344cd01c4cb0104cc92c3636202090294ca0262f40110040084c86304d092c4cf62a4ce6294c96284c703548b02920801d2f30110030081b49342ef01048ec404c594048a0402ee01050bc39509c385089375029364fc9354e69344e492d4e092c4dd6374d86364d46354d16214c66204ad03748903547b0334c402b2070293e202740d01f40501d3e201b2ed0110c50090020084b53402e001c2353404ab0342df01c4b33344040284b43344b26404033344bc0404c00284bf01c2343344b832847a0242de01c4b43343fdc404bcc3c4af3402333344ae3282dd01c2313344b13282dc01c2d80102d70104b86284790242d60104990282d50102d401040201c4013284b40344b301c2d30104b6c384b592c4af6354286294b26254b162047903240001e2e20112d10100c40081b49342d00102cf0102109404af9344086404ae6343ff01c2ce0104c2f444c1c384389414be93d4bd9364bb9354ba92c4b93422303404b73364b03344ad32a4780324770313fe02a2e101d2cc01c1c50110c30084973404ab0342c401c2c301c0ebc384a993549e92c49032a4a80360ef0353fa02a2cb01d2c201c1c401105900848f34049433448c3282c101c2c00104a53342bf01c4a301c4a4c3c42a93421f33448b3284a203c3f80282be01c1d06242bd0104a03282bc01c2bb01c49d01c0ebc3849f93249e92c49232a21a32849c0322ca01d2ba01c1c20110bd0082b201049a6284990282b10102b001049631c2af01c1b49342ae0102ad0104939302ac010498c3849792c48f6354956324946291b06254926203f701e2c80112aa0100bb0083f401c2a90102a80102a70103f301c2a60102a50102096282a4010490c3848f93648e93520d93448d92c48c63640f63548b62048a02a1c10293f501e3fc01d3f101c2c70112a10100ba0084aac394a7c384a69374349353e19334a192d49b92c49133621933448932a3fb02b3f002a3e10272c501d29801c1bb0110c10090b90080ef04047103445e02844501c47a33445d02844401c47c64045c02844301c48163445b02844201c47933446f02845801c0d903446e02845701c45601c37f01048031c45301c3c701047f63046c01c452010482c3847c93548192c47e3361ba3353e032629731d0b831447602a47302946b02846201d45101c43c00845001c47cc4044103447502844f01c44d01c46901c44c01047a93447933446802844b01c1ba64029632844a02843e01c3639343bd0243df0183b3c404763404413344753283bc0303de02446101c47364046002844801c46d3284690283c732446e92c46d62046c02a46701a2950110b700846902846601046602846733446501c471c383bf93647092c46f33646b33446a32a46803646402629401d1b90110b600846102846133446264046003444701c44d02845033445632845533445432844c02837f01045332445792c45062945662045531d45431445202a1b80293dd01a0b500845093444d62844c0281b83340a101c45ec3845d93645c93545b92c45a62945962045833645133444f32a44e31e44b03644a0353dc0261b70110b400841c33442733442664044803444702836333436393408633429301c445c3844493644393544292c44132a44031d43f31443e03529201d0b30080849300c2c3c43c334487f44486c42485c41484c3848364247d64047b6364783424773413db3322913291b631d0b231447403647203546303445f02944902844601d43d01c43b0080efc4021133440c3283d202428a01c21034042833440832828901c4133404123344073283d102428801c04602828701c286010436c3842a92c43533620d33440f32a29001d28501c1b50110b100842733442664042f03443302843201c0c2c3c41d3344063283f90343d002428401c41c33441b02841a33442e01c42f93c40b34042533420b32842d03c28301c3fdc4041034020a33440e3283da02428101c20933428001c42a9344183342083283f803427f01c1b493427a01041c02842701c41c63041a03027901021094042893442693040b6404256344000343cf0182780103ce0184239343cd0182770102760103cc01841c32842031c3cb0243c901841e9303c801827501041b01041c63041a030274010209628273010417010416330422c3842193641393520d93441f93241d92c4196364106354186204150361b30353d901a3d50193c301828f0112700100b00083c201826f0101b493426e010413c404129403f60403c101826d0101b49343d801826c0101b493426b01026a010410c4040f94040e6403f50403d70182690102680102670103636243d80242660103f30282650102640102630103f202826201040cc3840b93640a93540992c4086364076354066203ff0363fc0353f10343d702628e0112600100af00840202840133440401c40201040132440363c4000343ff01c1b433428201c28d0103fdc401b33401c13343fc3283d402428c01c1b20103f401c3f201c0866241af3243f492c3f36203f23143fac380eb9323f992c3d46323f86203f70363f602a3f501e3f101c439f44438c42437c41434c40431c3e430c3842c94242b94142992c42434241434041133620733440d32a4053283fe0423fb0413f00403d60263d30253c002428b01d25d01c1b10110ae0083a401c3ee3403d23343a302836a01c3a202836901c3e36403da3343a102836801c3e66343b20343a002836701c3e03303cf3283660403be03439e01c3ce62839d0103e83343cd32839c01c36202839b01c3bd0303c401c3e7c383e39353e692c1b03353e03323d932a3d53293c332825c31d0aa3143e503637403535f0343aa01d39901c3580083d832839801c3e3c403d73283b004039701c1b06403d433425b32839502835c01c3df3283dd31c39401c3bd0103930103df33439201c3910103dd3343bb03439001c3e06403de3343dc3283ba04038f0283bc0103d833438e01c3d863438d01038c0103d89343ad03438b0103da9403d93403d73283ac04038a01c1af33438901c1af33438801c35b0103d56403d43401ae31c38702835a01c38601c3c233438501c3c832838401c3b90283820103810103ce6283800103c601c37f0103cc31c3c502837e01c3c70103ca01c37d0103c962437c01037f0103c60103c73243c53183cd92c3c26293cb6263c86203c402a3730293a901137a0103570083790103c29343780103d2c383d19353d092c3cf3363c33343c132a3b80363b60353a801d37601c3720113560083bd0243b901c3910103bd33439001c3bb01c3b90283bf9403663403be3343bc03c3ba0303b80283733343a701c3710103746403b63343a602837001c3633343623283600243639343ad01c3610283603343af01c3ad01c3b4c383b39353b292c3b133635f3343b032a0eb0353ae0323ac02a25a01d1ad0110a90083a932836f03436e0283a93343a703436d01036e02836f3343a70283aa6403a83343a604036c01c3a403438602839833438e02839b32839a32838301c39402438201c38131c39d02838001c37b01039c92c39862939b62039a3141ac02939402638d01e38901d37a01c0a600838c01c39893438b01c3770281ac3343880280a101c39301c39101039302839102839433439202839001c38c02838c32838c62838e63438d03438b01c1ab0281ab0283893343880341aa01037902837c01c37b01c38131c37f01037d31838062037931d37e31a37c31437b00837962838692c38562938462038331438202a37a02837801e3770123a3c383a29363a19353a092c39f62039e33639933439732a39631e39503538f03238a02a3870293760281a90110a500837332836f01c36e01037333437103436d01c37102836e01c36e02836f33436d02837464037233437004036c02836333436232836101036492c3636293626200860293600262590110a400808633435b02825801c35b03436ac3836993636893536792c36633636533535f33435e31d35d31435c03535a02925701d0a300835701c3570283583343560283edf443ecc423ebc413eac383e96423e46403e26363e13413db33e3d63363d33353c03342563291a831d0a23143b70423b50413ab0403a502937502836b01d35901c35500808102831f3340a103435301034b9403273402df04035203017e0101a701034f01033e92c32d6202fd32a2ec31e35003534e03228a02a1a601117b0100980082fc3403253342f63282890402dd03428302817a01017901017803434902817803434902834b92c32c62034a33632632a2eb31e3480362de02a1a501117601009600817503434502812462817503434502834292c32b6203463362f83342f532a2ea31e34403629003528503428102a1a40111740100950082f43342800341730102c00283193342bf0343410103429343183342f332834003c2be03427f0281710101700101010242bd01c3163282bc02833d01033e92c32a62032432a3153282e831e33c0322dc02a2ca0292ba0281a201116a0100940083396302e73403233341690103123341680100810282db03433701033994033863431134033631c2da0401670103103402e63342f23282b904016601016502830f33433303416401016502830f3342b803427e02833101033264030e34033031c2b704027d03416301030d3342e431c2b60341620101610101600102f132827c02815f01030b31c2b401c15d01032d92c32c62a32b62932a62032232a30a3282f031e2d902a2c90292b302827b01e1a101115c0102d503415703431f0241560282d701c27a03415502827901c1530282d301c1520281500282d201c328c3832792c2fc63532662a3256293246202e73353233293113253223143210361a003514f0342d602a2e20292d102829702527801e09300808102830503431f02431762030c31431d02931c02627701e08e00827603430302827401c2c00282f462831903014002827301c2bd01c31762030b31431602630101e19b01d13b01c08c00831463031232815103413a03416502830f33413903427202813802813401030c6202f131d30b31430001e19a01d13301c27101211202830963018902430731c12462830262430692c30562027632930432630331d30131415101930000831e92d31b92c31a62b2f862931862131562031332b31132731031f30e31b30d31530a31430802b2ff02a19902913202829702728f01f27001e25c01b09e00908b00812b02826801c12a0342d002826701c2a70342ef02826601c2fa92c2f46202f13142f902a19802912702826c01e08a0082a602826501c2640342cf02812501c26b03412302826a01c1220282f46282a402812101c2a303412001c2f16282a202811f01c2610101246282a79342ef6342fdc382fc9362fb9352f89342f792c2f66362f56352f36202e63292f231d2f03142ce0362c70352a10342ee02a19702911e02826901e28e01d26001c08900825f03429f0282e963029e02829d02829c03429b03429a0282ecc382eb9362ea9352e892c2e76362e662a2e56252e43142cd0362c603529903425e02a0880081a03402e23342960301920102d40341570341560282d701c2829342d00341550282cf01c1530282d301c0810281510342db0101500282d201c2d731c2d592c2d46202d032927a31d2d331429d0292d200812462812a6342d06282643342cf32829d3282e0c382df92c2896352de62a2dd6292dc6202da3252d93142d803614f0342d602a2d10282ce01e2cd01219001019b32818f01019a32818e01019893418d02828d01c2cbc382909352ca92c2c96202c83361993342c732a2c631e28c02a25b02619101118a01009d0082b00340a192c2c36292bb6202b53142a901e2a00122a80342ae0282a501c2c00282bf9302806281400282a401c1023182bd01c0a192c2bc6262bb6202b43142ac01e13b01c29e01213a03429c0282a301c1650281390342b801013802829a0101340100a192c2b562027c31d2b43142ab01e13301c2a20122b231c1246282ad6242b192c2b06202a83292af3262ae31d1833192ac31429d02915201d2ab00812231c12031c2a992c2a862a2a76291276282a66202a532a26b3292a431429c01d2a30112a200829f3242a092c25f62929e62029d32a29c31e29b31929a0082c492d2c292c2c162b28562925b6272be6212ba6202b931f2b731b2b63152b33142aa02a1320282a101e29901218933429502818933429301029533418801008102829303429764029634018731c29403429201c19833418601019893418503428d03428293418503418d02828d01c290c4028f34019733428e32828c04018401012b02826801c12a03427a02826401c26f03426e02826301c28792c28062027c31428602a12702826b01e25f01227502826201c26703427902812501c12402828293426c03412302826a01c12202828062827302812101c27203427e01012001c27c62827102811f01c26101012462812a63427a62826733427932812231c12031c27792c27662a26f62912762827562027432a26c32927331427200d27100812462826f93426e63412462812462826c93426b63426a33426892c26762a26662926562026432a26332926231426100825f93428ac3828993628893528593428492c28363628163527f62027d31927b31427803627003426d02a11e02826901e26001c25e0121833342590341833342580102593340a103418201008102808102825933425803425c64025b34018131c25a04025701c351c3934dc3834c93734793634393533f92d33b92c33a63733563333462b32f62732e6213296203203362fe3342ed32a2e331e2e10372cc0362c503529803429103328b02b25d02a2560271800110f601009c00908700808633417f01c24d94023534025433017e01c17d01c17c01c1a701c24392c25233525133221132a2013251e831d1d33142500351a601d17b01c07a00821034023333420b32817a01c17901c1780101e762824b32817702824d92c24c33624a33123432a1e631d1c93141a501d17601c07900817501024692c24833621433520d33420a32a1e531d1c83141b50351a401d17401c07800820933417301c22033417201c24693424533c21f33420832817101c23f33017001c21e32816f01c22c33424132816e02816d01c16c01c23f92c23232a23e32921c32823d31d1db3141c30291a301d16b01c07700824392c24233224033123c33023132a22b32921a3281e431d1c73141c20291a201d16a01c0760081f73281fa63423a32815b02823993c21833020032415a01c1590102376281580101570101560101b4934155010154010232930153010236c3823592c21063520063223462a2336292316201ba0251a001114f01007500814e01c1fe01822f9341fd32422e03414d01c14c01c22c93014b01c22dc382149351ff93222b92c21332a2063261ff3251fc3241e231d1dc31419f01d14901c0730081480101fe3241fd6302296282280281470101460101450101d062019e01114401002c00808692c22662a22562922462821b62022302a0d902919d01114301002b00814201014101022093020962814001013f01013e0100d762019c01113d01007100813c01008692c21e62621d62521c62421b62019b01113b01007000822792d22292c22162b20d6292066271fc62621f62121a6201b301f1b001b19901113201008300906f00813101c13001c21864021733421632812f02812e01c1b493412d010214c4021334012c01c12b01012a0101290100d762801101c12801020e92c20962019801112701006e0081db6341260101250101b49341230101d06241220101cf630209628121010211c3821093620f93520d93420c92c20b63620a6352086201c103519701111e01006d00820431c11d01c08633411c01c20433420664020534020332811b0281f432811a0281f231c11801c1f13281170281f00100d73281ef31c1fe02811601c1fd92c1f831d1ed31c1eb31419601d11401c06b00811301c1f731c11201c1fa6341f63281110281f73281f86341f63341ee31c1f001c1ef6201ee3140690081f492c1f36201f232a1f13291ed3281da3141c00290680081d06241100101cf3301eb32810f01c201c382006361ff6351fc6341e16291d96201fb3361f93351f53291ec3281ea3141bf03519502910e0280670081e73301e8c381e69361e59351e492c1e36251e23351e13251d83141be0350660080863341df03410d01c10c01c10b01010a0101db3341da31c10901c1dec3c1dd9401dc3341d93241d831c10801c1ca6341070101ce3281cd6341d50281060100d69301cc6341050101cd6241040101030101020101d032810101c1ce01c1000100d76240ff0101cf92c1ca6291cd6261cc6201bd01d1940110fe0100fd0101ca9340fc0100fb0100fa0101d69351d49321d392c1d26361d16351cb6341c962a1c86291c76201bc0291930110f701019201c19001c1c333018f01c1b493418d0101c032818c0281bd63418b0101c4c381b59351c292c1c132a1bf3251be31d1bc3141b202a19101d18a01c08200818931c1b801c18801c0810101b83341ba6401873281b90341b70281b433418601c1240101b49341af0181850101b5c401b33401b20401ae02418401c1af32818331c1ac01c1ab0101af3341aa01c08633418201c1ab01c0810101ab0281ac3341aa0281b06401ae3341813281ad0401a90281a703419833418603419c3281a333019b32818f02819a32818e02818902419632419e62819c62419d92c19862919662619b62019a31418501e18301a07f00819893418d03419663418c03419463418b02812462811232819092c18662918f62018e31418d01e18c01918b0081893341880281240281246281869341850340810281833341820341a6c381a59361a49351a292c1a16201a033619f33519933419732a19532519331419203619103518a03418703218402a18102607e00808102817963415703417f02417062016131417d02917c02612b01e11a01910500812a03415502812501c17962016031417802a17702515601e0fc00817362015f31417502a12e02912702812301e0fb00812202814102817362817203014002812101c16d02413f01c14c02816d62015e31415401e16c01d13d01c10a00817062015d31416f02616e02516b02415301e14b01d13b01c0fa00815202816832815103413a03416502816433413903413802812001c13501015e01813401016162016031e15f31d15d31415001e14a01d13301c11f01211900d0f800811232815b63013102411801815931c12462815462415892c15762012a32911832615631e15531d15331415201d15101915000814e62811601814c62411500c14d92c12e62911762614b62014a31412d01e11d01a11701911401810b00811632414831c10231413700808162014631e14531d14431c13c31413600814162412231c09031413500808162013f31a13e31913d31813c31413400813701013500c08162013631412001111500e13400814762114362014231f12731d11d31b11431a14031513b31413a01313900f13800913300813133413002812462812e93412d03409031c12862012231412000810a32812462810231810132412231c12031c12b92c12a62a12962912762812662012532a12332912131411f00808102811d33411c03411531c09001c11662011531411000811232810231810102411001c11a92c11962011832a11732911432810931411302a11102910f00808102810a02810d93010c63410b0281090180fd32810032808f6240ff32810031810201c0903181016200fd31d10031a0ff3140f90080fd6280f902810762910662610562010432a1033290fe3280fc31e0fb31d0fa3140f800817e92d17b92c17a62b17662a17462917162116a62016932b16732716631f16331b16231515c31415a02b14f02a14902913202812f02712c01f11e01e11b01b10e0191080090f7008253c3924fc3824e93724993624793524492d23b92c23833723033622a33521933421533321232b20732a2023271e93251e031d1d73151c63141c50371bb0351b60331b102b1a802718001d0f601c07d0090650080dc33409b01c07c0280db3340f303409a01c07b0100c00280f19340de3400df3340bf0400c00280cc3340bc0280863340a101c0efc380ee9360ed9350e192c0ec3360d83340cb32a0bf0360eb0350ac0260a001d08501105700809901c0e9c3c05f03409801c07a0100c2c3c0d43340be03409701c0ca3340e69400d33400c63340c932809601c0790100c83340e3c3c0c73340b103409501c0780100d23280e193c0d13280bd02809401c0760100bc0280dfc3c0dc9400de93c0750340c40280b802409301009201007c0280910100720340d992c0cc6290d262007202a0860290ab01a09f0110290080900100d762808f0100d693002f02808e01008493008d0100ca6340d263007001c08c01006a31806c6240d00100726300cf3240dc9350db9320da9310d89300d592c0d46350d36310c76290d16200ce02a08302906f0280b80260b001e0aa01a09e01108b0100cc9340ca9340c893006e02808a0100cbc3c0c993c0c79340c663c0ba03406d0280af01c0890100bc93007c6280bf93c0750340c40280843340c2c3c08333409d01c0820100c06280bc0280ad93007001c0bc93006e6280579320bf93105992c0be6350b16290bd6200bb02a06f0280ba01e0b701c0b50100b70280b50280b83340b60280b401c0b301005393006e02806e6280b19340b003406d0280af01c0ab3340ad0340a801c0a70100ab9300a40280a60100a40280a70280a76240a89300a60280a40280acc3c0aa3340a90340a501c0a301008102809f3340a103408001008102809f93007f02807f0280a0c3c09e33409d03407e01009202809102809993008d02808a02808c01c09263409031c08f62409262909162608e62008d32908a31d08c31408a62809b93509a93209892c09763509662a09562909462009302a08b02808901e08801208101008633408001c08493007f01007c02808102808093007f028085c3c08333408203407e01c07c02806e02807101c07702407001c06c01807493006b01806c32407131802962607262502b62006e31d06b31a07031401a62406e62806a01006c62406901006a31806901c06b32806801c07b93207a92c07962a07862907662007502a07302906f02806d01e0670190660110f4c410f2c3e0f0c3d0eac3c0e8c380e79410e593d0e49360e29350e092c0dd3360cd3340c532a0c30360c10350b90340b20320ae02a0a202609c01d08701c07d011065010062930032028031028062c4006162803803403a02805393005563001e02805f92c05463105e62a05d62903d62005c02a02e02801d01e04d63403703405993203c62001c01e02902805793c02802800c02805593405363402703400b02801b01c01a028053930019028054c3c05263402603400a02801801c01703400901c050c3c01603403502800801c04b03404c02804c93004b63004e93104d62004a02a03601e01302804302804692c04062004502a01002800701e04393004893204793104493003f62004202a00e02800601e00502804093000402803f62802302800301c02201c03d63203c62003401e02001c03163403a93203992c03263603863203762001632903631e03531d03431403162403193402f62002732501e31d02231402c31c02b62602131402963000c62801a32802793001932802593000431c02232602131403262b03062702e62602d62102a62002832b02632702431f00e31d02331502031401a62400c32401b63001e62800b33001a62801a62401b93001962801793001593001162000531401362601262501062400f62000431400c62800b93000993000793000562400431c01d93201c92c01863201662a01462900e62800d62000a33200832a00632900331406393706093305b93205a92d05892c05663705163304f62b04962a04162903e62103b62003302a01f02800201e5c6c395bfc385ac93759193657d93556f92d56792c54b33650c3344c332a4ac03748803543a0333ef02b35402725501d0f50110640090010080000c7 17 5 12 11 1 5
def s95Data := fun i => decodeNode 11 23 0x6b71c0a2e400e5c8031b8f8720040dee001adc0340b82051704072e0819dc0c380038716b4d0ad680e5bc03eb5a0516e4072dc81edadc38b5c03b6ba4b2d918edb2314b640256c8072d700e5b0011b5c0116b80f2d6c9b80192db252596498a2d400e5a8c38b4cc41698cdac919a5a4037b2468167c0d2d081459f01cb3e06764a4b2c999b59301db26c4165cc52cb815597012b2e03964c072ca808d93008b2606564a4d800b1458f01cb1f871638cdabf19a58c037afc051624072c4819d7e336afe03b5fcc52c1815583012b060395fc072c0808d7f008afe0655fa4d400e1c57001caf60795ea4dab849ad70336aea0395d80cabac9a570041ae00515c4072b881ed7092d00325b5a00a6b6c96568037ad00515a4072b4819d6892c0038735300a6b2e1c54c92da9805358a4b2a631bd4c010abe0795798aea6496559620ab20215680caacb1554c92caaa0215580caaab14d4c628aa6c435324b2a8310550620a986395398f2a681bd4c336002053520072a4812d4892da1a0575080a6a119a54301ca8604f50a4b28680e540c38a652594c80429e81953201ca760634ca4b299808d33620a6a0234d40229a808533008a660614c98ae86c9652a010a5e0614b98aa9501ad2a01ca560634a988686b10d2301da4ec4148c0ae9180e524027a46c414358a290e1c50e92ca1c6394798ca8718e51c631a1d259448ca68919451831da24c41450c528a00951431ca246294498c287314d0e930a1ec414380ae8699a001c3998806b42b0e26249bcc401ca0f87140e4b281808504032a0726d3118a28000e500c389fa0213f80ca7ec9acc46289f40393ea4b673b154f46299e803d3d00767a00e4f492c9ce05739c07278813ce76289df2593a00467418e4ec6209d40113a8042740044e80269cf2693124d272c96cc49309c72593840d670c964c40109be0793798de624964d96209b20213680ca6cb1b4c492c9aa0213580ca6ab1acc49349a4c69349886624964c762a98ec5331c07266c964ca01099604d3298a263b184c803598ec4131250262815cc432a003e892b70e2568144bf01c97f27b2b64da56e1e4bc93595b2592b4d0a56b144b833695b8712c64b25881a4b301c966c4b2c58825899a4ad93495cc692b8caa5681b8010349578732264d65401b4a8c3891326f224cd252e1e4a201c94607928a4b6449944a09329392592700724e81949c92c912c512640a24ce1c49292c9246392598ca49314c92930926c41248cda44e1c48a93691526b22a4b24531b48a620914055228caa4481a801f448778850ef1061de1c43b6428778711fa4b23f18e4806308fe66d1f99021de2047c6368772691e4cd23c9a143b3418766811d4ca23a81b43b6408e606b0ef0e2324964643368c92591b18823601546c3348c86551900a23481b4643348ca05119807232813464034876c81180cd23081a46002987787112a4da2549ac4a92c894c531298822519b44a92c8a4c41148c762918a4523248a6055148cd22549a45032a89463d1298a22601444c03689406b1280a21d81a44702888e03b0ef0e21f49b43e93587d2590f8caa1f18ec3e31487c06b0f80721d99a43c008876066007d11f86213f0c417e18710d4cda1ae203f00288640390cb0f9f861c3f093c85a0390b80f216ca13f09417e12690aa4b1f849a42501c84f2610958d2129a13f09348478710564da0a98e42093282b26107a4b20ab1841a0108360610698da0ab1041501082e6610580da0a9a03f0c40825281048cd9f862040e94081cc81038ca9f861c40693680d26b01a4b20331b40663580cc41018ca1f800e40463c7fe021008c920081a3ff01c7fe084fc3101fe1943fc0417e1870fc64b1f8b103f10367e2054fc4079f8c963f26207e4628fc8071f88203f002b002680fbbd11aae21355c416ab870d55909aa99a3e8c387cb258f940d9f2b20355c407c6c6cd54d05aab203dc3347be668f70cd1ee9943dc33e6ab280f5cd01ebc9a3d83287ae66cd55901ea1a03d43356ab870f064d5e0c963c1336782c50f3a4b1e218e3cc626788038f29891e4b103c432478a020f18c61e28153c4334783268f08ca9e099a355940770668ee0cd1de81e3b801c776060ee00a1dc8143b80426aa668ed8105aae1c3ac935759258eb0cd9d61953ac01c75e064eb0071d68153ac0406aac80e98cd1d499a3a602874e080e980a5aa81a3a4c386ed26cdda4d5bb4963766206ec66cdd80a1cec9639a620734628e68cd1bb49a39832a6ec63cdd80d5bb19a390028726050e400a1c880e3900326ecc68e2c0d1c5b1438c01c716054dd8cd1c401a3880296ed258ddd8a5bbb103773146ee054ddcc71c0b1037b0106fe634decc61be98a37b0086f6050ddd8a1bc80f3770126ee050dd80a1aab2036c3346e6668db00a1b882036c3346da050db80a1b681436c01d6ab870d6a4d9ad49ab5a92c6b466cd68cd5ad4963606296c0c40d80041b08133603346b463ad68c51ad01ab5a0346b6052d68071aa99a3560286ae050d58021aa8138010106a6060d4b0e52b01ab4e01069e064d3b0e12b49ba5692c69066cd200a1a481b3489364ac66cd100a1a281b3449354ad268d00041a081e34092d4ad258cf00419e81933c92c4acc6e95a5019b31a33601066e638cd98cd2b315a56034666c80cc00419898e3306274acc4295a4b19531532a629654c40ca98812b61c32192c642c54c858a590b10321329642628c840d99099b25602463f25abfc0a58e01331c92c5fec56bfc0c18cb10aff62062c04cc598817fb1831432b5fe650c48c9d7f98faff33461e636bfcc557fb1030b314616628bfd8c184815aff31c60f258c018818019330031d600c48c08c518000430002a5fe66895b0e17749b2ee9355dd258be40a97cc9a2ee92c5dcc6cbb98d5773142f46205dc63abb98a17898a2ee6345de054bb8ca92b61c2e49365c926ab918c174c962e46365c8c54b918957218a2e431e4ac668b880dd2b61c2cd92c59ac54b358a566b102cd0105b664ab34c516681b2cd31c5ae054b364b1693102d23145a4010b480a166b142cf32859e03cb340496681b256c3858d258b198816319b2c632a58c63cb180d52b496a99629587258a658ad4c8142c093057ec42a640715eb132bb620576c40a64c7d4c8082b831b53262aa658815a18a2b4314532638aca4b155b102ab32655663aaad8915698a2ab008556054a664b1513152a2629544c40a88ca95118a2a2011544010a880794cc9629a32453ec40a68ca94d18f29a319534010a680494c81a256640524680a48cd14a81a292034526038a480cd2b62028c340518650a300714682028c02b4ad87097a4d92f49aa5e92c50c054a1a4d12f49625e6364bd268a098d52f3142806204bc0209f8c652f31427c3144bcc509e4ca13c81b25e92c4e2c549c5881389952713144e201a9c40213881a25e9344dcc689b80a92f49a26a6344d46689a80792f49626162a4c2c52985881309952613294c26289840213080e25e9344be0249780a92b3202573404ae08095ccd12c01a25801c4ae04e95807400998254c391ec66a940cc92801aa50c381ed26e3da4b12519b24a32849666292a4d87b19b2489351ed268914cf122c968f692c4786648f0ca120998a3c92c47a6528f4c751e99823c92c1ec6508ea4f11c99b8f662846f8708c64b118b152316294632608c98811899b0f693445c0688bb0e115c9822c92c45666a3d98a11401422892d434c5488d8a511b1422302a4472588698ad0d498220621434c4c86d8950db1221b620436c40868cd07b32021633442c650858ccc7b6202133404266563db0e10449b20893541125883a4d104496208636410c6a8218a104b1020832a1ecc8080cd010199a20432840664e3db0e0f531b1ea6353d40507fa4b0feb1a1ea3363d4c687e8cd4f531a1f63283ee6687d8ca4f54961ed6203da6547b4ca4f680e1f06203dc6287b8ca0f69941ea3283d66287a8c947b61c1e13303cf26c7864d4f0c961e16253c266a784c94f098e8f60343bf878762500ec19a1d83343b4638768c90ec18e1d83151ed26a71c0a0eac991c792c38ec6c71d8d4e39941d092c398038739898e63101cc63438f2687298a8e3b149c762038e6283d80dc7b61c1bc3303872586f0ca8de1941c032537863a6f18d0de98a1bc0351ecc806dc0d0db99a1b802836e0663db100d949a1b43403640806c80ac7b3201a933435e6686a4100d499a1aa0283560506a80a0d48138f603434f8706064d8c0c9a981330347258605880c099b181335302c5067a4b0cd31219c620334628668cd0c0c9a19832a302c68658c94c0b1a19431430206c6040d4c0c9618b62031662862c078c580c98b008316068604cd0c40141880323032686140d0c2815181334304068608098c080e8f60242ff25a3dc0a4be01317c92c1eec563dd880bb8151770252eec543dc0a8bab148f76282e40605c98847bb1016b0262d604a5ad880b600e96c0242d6c403dccac7b9941683271ee63e3dc0a0b299a16431b1ee62a3dd880ae98f15d31d2ba030578c50ae98a0f76302b60563dcc70acc961506202a063c540c74a83121543142a003a540064a800415002a1eec5053a4b0a531214c6202946285280a47b98e14862126663c510c74a218e14462026663e4cd890a098a93331a2786324f0c609e18a13c3142660264cc03c9980493301026e6284d00309a8041340082660503dccd0980141300271ef2684b40d09680f8f792c23ec5447d8a48fb1012862823ec4047cca88fb1412432923e638488c508f98e12000823e03c3dccd08e01a11c01b1ef25843d8808799510f32921ec40454c508a99410f02a21e6504480a48780e11000821e0323de4c084b1a109028212050428060848048f76291f0c4c3e18807c1950f83291f00384098807f98d0ff3141fe6503e18a07e98f0f831d1f06283e00a07c8040f80081ee0383d804400e208650341e787c1964d078e1e865c381d726c3ae4d47599b0eb0351d78781970f074e1c0659410cb28039a4f432c9b065c3c1c726a1964f070c96065c3c1bd278378cd832c9a8ce93219d26233a4b06cc980ce6281af26035a4b06731a8ce63119cc60349880670080d032419e054338cd032c9a0ccc3c18d26832a4f0634980c893418cc78318ca8328140c40360cb8783080d432b140c0931174c6a2e98805d4980bc02a17403c2e80d03299a0b302816e0502cc0a05a80e0b30101660641964d05781a0af01c15e0541940d056e1e0a393015666828c0d051c980a662414e050298070518140a401014604c1940d050e1e09d93013e6682740d04e80e8659351112642224c04cc96088635110c542218a44431008802a110c522318984618e09062411ec40230ca44618a08c028110c502280784400908801c0ca66821b0f03f4980843340fc0681f80a040c9807f0280fe0381f80443281407c9320cd2581998a8333148660240eec401980a8334980740290ccc4a1c0c603898a0700280ccc501b80783331206c3280d06301a80703480e0680190cc022198040328048019370058801858a030c9980292c0b8c541718a42e01505c93200525a00a4c82cc9600293c0aec6e00a4d02ae1e0529300a6c681498cc0161e05062b0052621298802549804b6300960541298a8014990429310852581140a822c980429300860541098a40149804062807ec420098c81e31003c6200052640d24b01a31903462006863c0d0c741a18a03402a004c560824d018b1382062005ec4c0818841018e02c626056c400818c01499582093004e64e0824c01298f82031504064c084c501098a020028004c5007a4c801c96003930032c480698a00cb1900393002ec5400e4c00ab1480362601ec4a03d88008b1200f62001ec5000d88001b1400c93001666400e4c00499500393000e65200d8900298e00431400603c00802000863800 i
def s95States := dagTrace s95Mask s95Words 8 s95Data
def s95Moves := @dagMoves 25 []
theorem s95Autos : DagMovesOK s95Mask s95Goal 25 s95Moves :=
  @dagMovesOfCheck 25 s95Mask s95Goal [] rfl
def s95Cut := dagKnownCloses s95Goal s95Cuts
def s95Tags := dagTraceTags s95Mask 99 (dagTagBases s95Words 0x7ffffff00000000000000000000000000000003fe00ff80001ff00003fe0000003fe000000001ff00003fe000000001ff0000001ff00003fe000000001ff0000001ffffffc0000000000000000000000007fc0000000000000000000000007fc0000000000000000000000007ffffff 0x4020100804020100804020100c46231188c46231188c46231041209048241209048241209044824120904824120904824120482412090482412090482412402010080402010080402010070381c0e070381c0e070381c01c0e070381c0e070381c0e070040201008040201008040201 99) 8 s95Data
def s95Check := dagCheckNode s95Mask s95Goal none s95Cut 1483 s95States s95Moves s95Links (0x3016098581816058581416048580c160285804160c0542615060541615050541215030540a15010543014098501814058501414048500c140285004140c0442611060441611050441211030440a11010443010098401810058401410048400c100284004100c03c260f0603c160f0503c120f0303c0a0f0103c300e09838180e05838140e048380c0e02838040e0c01c26070601c16070501c12070301c0a070101c3004098101804058101404048100c040281004040c0042601060041601050041201030040a01010043000098001800058001400048000c00028000400,99) s95Tags
def s95Root (token : Nat) : Bool :=
  let state := rootState s95Words 8 token
  !dagAllowedRoot [] state.2.1 || dagLocal s95Mask s95Goal none s95Cut state ||
    dagRef 1483 s95States s95Moves s95Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RootsCheckBlock0 : treeBlock 0 32 s95Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RootsCheckBlock32 : treeBlock 32 32 s95Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RootsCheckBlock64 : treeBlock 64 32 s95Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RootsCheckBlock96 : treeBlock 96 32 s95Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RootsCheckBlock128 : treeBlock 128 32 s95Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RootsCheckBlock160 : treeBlock 160 32 s95Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RootsCheckBlock192 : treeBlock 192 32 s95Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RootsCheckBlock224 : treeBlock 224 32 s95Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RootsCheckBlock256 : treeBlock 256 32 s95Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RootsCheckBlock288 : treeBlock 288 32 s95Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RootsCheckBlock320 : treeBlock 320 32 s95Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RootsCheckBlock352 : treeBlock 352 32 s95Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RootsCheckBlock384 : treeBlock 384 32 s95Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RootsCheckBlock416 : treeBlock 416 32 s95Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RootsCheckBlock448 : treeBlock 448 32 s95Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RootsCheckBlock480 : treeBlock 480 32 s95Root = true := by decide +kernel
theorem s95RootsCheck : treeBlock 0 512 s95Root = true := (@treeBlock_merge 0 256 256 s95Root (@treeBlock_merge 0 128 128 s95Root (@treeBlock_merge 0 64 64 s95Root (@treeBlock_merge 0 32 32 s95Root s95RootsCheckBlock0 s95RootsCheckBlock32) (@treeBlock_merge 64 32 32 s95Root s95RootsCheckBlock64 s95RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s95Root (@treeBlock_merge 128 32 32 s95Root s95RootsCheckBlock128 s95RootsCheckBlock160) (@treeBlock_merge 192 32 32 s95Root s95RootsCheckBlock192 s95RootsCheckBlock224))) (@treeBlock_merge 256 128 128 s95Root (@treeBlock_merge 256 64 64 s95Root (@treeBlock_merge 256 32 32 s95Root s95RootsCheckBlock256 s95RootsCheckBlock288) (@treeBlock_merge 320 32 32 s95Root s95RootsCheckBlock320 s95RootsCheckBlock352)) (@treeBlock_merge 384 64 64 s95Root (@treeBlock_merge 384 32 32 s95Root s95RootsCheckBlock384 s95RootsCheckBlock416) (@treeBlock_merge 448 32 32 s95Root s95RootsCheckBlock448 s95RootsCheckBlock480))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock0 : treeBlock 0 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock8 : treeBlock 8 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock16 : treeBlock 16 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock24 : treeBlock 24 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock32 : treeBlock 32 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock40 : treeBlock 40 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock48 : treeBlock 48 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock56 : treeBlock 56 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock64 : treeBlock 64 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock72 : treeBlock 72 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock80 : treeBlock 80 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock88 : treeBlock 88 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock96 : treeBlock 96 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock104 : treeBlock 104 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock112 : treeBlock 112 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock120 : treeBlock 120 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock128 : treeBlock 128 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock136 : treeBlock 136 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock144 : treeBlock 144 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock152 : treeBlock 152 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock160 : treeBlock 160 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock168 : treeBlock 168 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock176 : treeBlock 176 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock184 : treeBlock 184 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock192 : treeBlock 192 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock200 : treeBlock 200 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock208 : treeBlock 208 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock216 : treeBlock 216 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock224 : treeBlock 224 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock232 : treeBlock 232 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock240 : treeBlock 240 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock248 : treeBlock 248 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock256 : treeBlock 256 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock264 : treeBlock 264 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock272 : treeBlock 272 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock280 : treeBlock 280 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock288 : treeBlock 288 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock296 : treeBlock 296 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock304 : treeBlock 304 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock312 : treeBlock 312 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock320 : treeBlock 320 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock328 : treeBlock 328 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock336 : treeBlock 336 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock344 : treeBlock 344 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock352 : treeBlock 352 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock360 : treeBlock 360 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock368 : treeBlock 368 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock376 : treeBlock 376 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock384 : treeBlock 384 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock392 : treeBlock 392 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock400 : treeBlock 400 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock408 : treeBlock 408 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock416 : treeBlock 416 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock424 : treeBlock 424 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock432 : treeBlock 432 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock440 : treeBlock 440 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock448 : treeBlock 448 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock456 : treeBlock 456 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock464 : treeBlock 464 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock472 : treeBlock 472 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock480 : treeBlock 480 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock488 : treeBlock 488 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock496 : treeBlock 496 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock504 : treeBlock 504 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock512 : treeBlock 512 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock520 : treeBlock 520 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock528 : treeBlock 528 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock536 : treeBlock 536 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock544 : treeBlock 544 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock552 : treeBlock 552 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock560 : treeBlock 560 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock568 : treeBlock 568 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock576 : treeBlock 576 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock584 : treeBlock 584 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock592 : treeBlock 592 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock600 : treeBlock 600 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock608 : treeBlock 608 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock616 : treeBlock 616 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock624 : treeBlock 624 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock632 : treeBlock 632 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock640 : treeBlock 640 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock648 : treeBlock 648 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock656 : treeBlock 656 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock664 : treeBlock 664 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock672 : treeBlock 672 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock680 : treeBlock 680 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock688 : treeBlock 688 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock696 : treeBlock 696 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock704 : treeBlock 704 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock712 : treeBlock 712 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock720 : treeBlock 720 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock728 : treeBlock 728 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock736 : treeBlock 736 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock744 : treeBlock 744 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock752 : treeBlock 752 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock760 : treeBlock 760 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock768 : treeBlock 768 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock776 : treeBlock 776 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock784 : treeBlock 784 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock792 : treeBlock 792 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock800 : treeBlock 800 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock808 : treeBlock 808 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock816 : treeBlock 816 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock824 : treeBlock 824 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock832 : treeBlock 832 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock840 : treeBlock 840 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock848 : treeBlock 848 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock856 : treeBlock 856 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock864 : treeBlock 864 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock872 : treeBlock 872 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock880 : treeBlock 880 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock888 : treeBlock 888 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock896 : treeBlock 896 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock904 : treeBlock 904 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock912 : treeBlock 912 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock920 : treeBlock 920 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock928 : treeBlock 928 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock936 : treeBlock 936 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock944 : treeBlock 944 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock952 : treeBlock 952 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock960 : treeBlock 960 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock968 : treeBlock 968 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock976 : treeBlock 976 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock984 : treeBlock 984 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock992 : treeBlock 992 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1000 : treeBlock 1000 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1008 : treeBlock 1008 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1016 : treeBlock 1016 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1024 : treeBlock 1024 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1032 : treeBlock 1032 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1040 : treeBlock 1040 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1048 : treeBlock 1048 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1056 : treeBlock 1056 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1064 : treeBlock 1064 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1072 : treeBlock 1072 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1080 : treeBlock 1080 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1088 : treeBlock 1088 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1096 : treeBlock 1096 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1104 : treeBlock 1104 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1112 : treeBlock 1112 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1120 : treeBlock 1120 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1128 : treeBlock 1128 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1136 : treeBlock 1136 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1144 : treeBlock 1144 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1152 : treeBlock 1152 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1160 : treeBlock 1160 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1168 : treeBlock 1168 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1176 : treeBlock 1176 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1184 : treeBlock 1184 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1192 : treeBlock 1192 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1200 : treeBlock 1200 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1208 : treeBlock 1208 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1216 : treeBlock 1216 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1224 : treeBlock 1224 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1232 : treeBlock 1232 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1240 : treeBlock 1240 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1248 : treeBlock 1248 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1256 : treeBlock 1256 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1264 : treeBlock 1264 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1272 : treeBlock 1272 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1280 : treeBlock 1280 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1288 : treeBlock 1288 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1296 : treeBlock 1296 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1304 : treeBlock 1304 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1312 : treeBlock 1312 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1320 : treeBlock 1320 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1328 : treeBlock 1328 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1336 : treeBlock 1336 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1344 : treeBlock 1344 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1352 : treeBlock 1352 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1360 : treeBlock 1360 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1368 : treeBlock 1368 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1376 : treeBlock 1376 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1384 : treeBlock 1384 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1392 : treeBlock 1392 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1400 : treeBlock 1400 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1408 : treeBlock 1408 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1416 : treeBlock 1416 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1424 : treeBlock 1424 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1432 : treeBlock 1432 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1440 : treeBlock 1440 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1448 : treeBlock 1448 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1456 : treeBlock 1456 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1464 : treeBlock 1464 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1472 : treeBlock 1472 8 s95Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95NodesBlock1480 : treeBlock 1480 3 s95Check = true := by decide +kernel
theorem s95Nodes : treeBlock 0 1483 s95Check = true := (@treeBlock_merge 0 744 739 s95Check (@treeBlock_merge 0 368 376 s95Check (@treeBlock_merge 0 184 184 s95Check (@treeBlock_merge 0 88 96 s95Check (@treeBlock_merge 0 40 48 s95Check (@treeBlock_merge 0 16 24 s95Check (@treeBlock_merge 0 8 8 s95Check s95NodesBlock0 s95NodesBlock8) (@treeBlock_merge 16 8 16 s95Check s95NodesBlock16 (@treeBlock_merge 24 8 8 s95Check s95NodesBlock24 s95NodesBlock32))) (@treeBlock_merge 40 24 24 s95Check (@treeBlock_merge 40 8 16 s95Check s95NodesBlock40 (@treeBlock_merge 48 8 8 s95Check s95NodesBlock48 s95NodesBlock56)) (@treeBlock_merge 64 8 16 s95Check s95NodesBlock64 (@treeBlock_merge 72 8 8 s95Check s95NodesBlock72 s95NodesBlock80)))) (@treeBlock_merge 88 48 48 s95Check (@treeBlock_merge 88 24 24 s95Check (@treeBlock_merge 88 8 16 s95Check s95NodesBlock88 (@treeBlock_merge 96 8 8 s95Check s95NodesBlock96 s95NodesBlock104)) (@treeBlock_merge 112 8 16 s95Check s95NodesBlock112 (@treeBlock_merge 120 8 8 s95Check s95NodesBlock120 s95NodesBlock128))) (@treeBlock_merge 136 24 24 s95Check (@treeBlock_merge 136 8 16 s95Check s95NodesBlock136 (@treeBlock_merge 144 8 8 s95Check s95NodesBlock144 s95NodesBlock152)) (@treeBlock_merge 160 8 16 s95Check s95NodesBlock160 (@treeBlock_merge 168 8 8 s95Check s95NodesBlock168 s95NodesBlock176))))) (@treeBlock_merge 184 88 96 s95Check (@treeBlock_merge 184 40 48 s95Check (@treeBlock_merge 184 16 24 s95Check (@treeBlock_merge 184 8 8 s95Check s95NodesBlock184 s95NodesBlock192) (@treeBlock_merge 200 8 16 s95Check s95NodesBlock200 (@treeBlock_merge 208 8 8 s95Check s95NodesBlock208 s95NodesBlock216))) (@treeBlock_merge 224 24 24 s95Check (@treeBlock_merge 224 8 16 s95Check s95NodesBlock224 (@treeBlock_merge 232 8 8 s95Check s95NodesBlock232 s95NodesBlock240)) (@treeBlock_merge 248 8 16 s95Check s95NodesBlock248 (@treeBlock_merge 256 8 8 s95Check s95NodesBlock256 s95NodesBlock264)))) (@treeBlock_merge 272 48 48 s95Check (@treeBlock_merge 272 24 24 s95Check (@treeBlock_merge 272 8 16 s95Check s95NodesBlock272 (@treeBlock_merge 280 8 8 s95Check s95NodesBlock280 s95NodesBlock288)) (@treeBlock_merge 296 8 16 s95Check s95NodesBlock296 (@treeBlock_merge 304 8 8 s95Check s95NodesBlock304 s95NodesBlock312))) (@treeBlock_merge 320 24 24 s95Check (@treeBlock_merge 320 8 16 s95Check s95NodesBlock320 (@treeBlock_merge 328 8 8 s95Check s95NodesBlock328 s95NodesBlock336)) (@treeBlock_merge 344 8 16 s95Check s95NodesBlock344 (@treeBlock_merge 352 8 8 s95Check s95NodesBlock352 s95NodesBlock360)))))) (@treeBlock_merge 368 184 192 s95Check (@treeBlock_merge 368 88 96 s95Check (@treeBlock_merge 368 40 48 s95Check (@treeBlock_merge 368 16 24 s95Check (@treeBlock_merge 368 8 8 s95Check s95NodesBlock368 s95NodesBlock376) (@treeBlock_merge 384 8 16 s95Check s95NodesBlock384 (@treeBlock_merge 392 8 8 s95Check s95NodesBlock392 s95NodesBlock400))) (@treeBlock_merge 408 24 24 s95Check (@treeBlock_merge 408 8 16 s95Check s95NodesBlock408 (@treeBlock_merge 416 8 8 s95Check s95NodesBlock416 s95NodesBlock424)) (@treeBlock_merge 432 8 16 s95Check s95NodesBlock432 (@treeBlock_merge 440 8 8 s95Check s95NodesBlock440 s95NodesBlock448)))) (@treeBlock_merge 456 48 48 s95Check (@treeBlock_merge 456 24 24 s95Check (@treeBlock_merge 456 8 16 s95Check s95NodesBlock456 (@treeBlock_merge 464 8 8 s95Check s95NodesBlock464 s95NodesBlock472)) (@treeBlock_merge 480 8 16 s95Check s95NodesBlock480 (@treeBlock_merge 488 8 8 s95Check s95NodesBlock488 s95NodesBlock496))) (@treeBlock_merge 504 24 24 s95Check (@treeBlock_merge 504 8 16 s95Check s95NodesBlock504 (@treeBlock_merge 512 8 8 s95Check s95NodesBlock512 s95NodesBlock520)) (@treeBlock_merge 528 8 16 s95Check s95NodesBlock528 (@treeBlock_merge 536 8 8 s95Check s95NodesBlock536 s95NodesBlock544))))) (@treeBlock_merge 552 96 96 s95Check (@treeBlock_merge 552 48 48 s95Check (@treeBlock_merge 552 24 24 s95Check (@treeBlock_merge 552 8 16 s95Check s95NodesBlock552 (@treeBlock_merge 560 8 8 s95Check s95NodesBlock560 s95NodesBlock568)) (@treeBlock_merge 576 8 16 s95Check s95NodesBlock576 (@treeBlock_merge 584 8 8 s95Check s95NodesBlock584 s95NodesBlock592))) (@treeBlock_merge 600 24 24 s95Check (@treeBlock_merge 600 8 16 s95Check s95NodesBlock600 (@treeBlock_merge 608 8 8 s95Check s95NodesBlock608 s95NodesBlock616)) (@treeBlock_merge 624 8 16 s95Check s95NodesBlock624 (@treeBlock_merge 632 8 8 s95Check s95NodesBlock632 s95NodesBlock640)))) (@treeBlock_merge 648 48 48 s95Check (@treeBlock_merge 648 24 24 s95Check (@treeBlock_merge 648 8 16 s95Check s95NodesBlock648 (@treeBlock_merge 656 8 8 s95Check s95NodesBlock656 s95NodesBlock664)) (@treeBlock_merge 672 8 16 s95Check s95NodesBlock672 (@treeBlock_merge 680 8 8 s95Check s95NodesBlock680 s95NodesBlock688))) (@treeBlock_merge 696 24 24 s95Check (@treeBlock_merge 696 8 16 s95Check s95NodesBlock696 (@treeBlock_merge 704 8 8 s95Check s95NodesBlock704 s95NodesBlock712)) (@treeBlock_merge 720 8 16 s95Check s95NodesBlock720 (@treeBlock_merge 728 8 8 s95Check s95NodesBlock728 s95NodesBlock736))))))) (@treeBlock_merge 744 368 371 s95Check (@treeBlock_merge 744 184 184 s95Check (@treeBlock_merge 744 88 96 s95Check (@treeBlock_merge 744 40 48 s95Check (@treeBlock_merge 744 16 24 s95Check (@treeBlock_merge 744 8 8 s95Check s95NodesBlock744 s95NodesBlock752) (@treeBlock_merge 760 8 16 s95Check s95NodesBlock760 (@treeBlock_merge 768 8 8 s95Check s95NodesBlock768 s95NodesBlock776))) (@treeBlock_merge 784 24 24 s95Check (@treeBlock_merge 784 8 16 s95Check s95NodesBlock784 (@treeBlock_merge 792 8 8 s95Check s95NodesBlock792 s95NodesBlock800)) (@treeBlock_merge 808 8 16 s95Check s95NodesBlock808 (@treeBlock_merge 816 8 8 s95Check s95NodesBlock816 s95NodesBlock824)))) (@treeBlock_merge 832 48 48 s95Check (@treeBlock_merge 832 24 24 s95Check (@treeBlock_merge 832 8 16 s95Check s95NodesBlock832 (@treeBlock_merge 840 8 8 s95Check s95NodesBlock840 s95NodesBlock848)) (@treeBlock_merge 856 8 16 s95Check s95NodesBlock856 (@treeBlock_merge 864 8 8 s95Check s95NodesBlock864 s95NodesBlock872))) (@treeBlock_merge 880 24 24 s95Check (@treeBlock_merge 880 8 16 s95Check s95NodesBlock880 (@treeBlock_merge 888 8 8 s95Check s95NodesBlock888 s95NodesBlock896)) (@treeBlock_merge 904 8 16 s95Check s95NodesBlock904 (@treeBlock_merge 912 8 8 s95Check s95NodesBlock912 s95NodesBlock920))))) (@treeBlock_merge 928 88 96 s95Check (@treeBlock_merge 928 40 48 s95Check (@treeBlock_merge 928 16 24 s95Check (@treeBlock_merge 928 8 8 s95Check s95NodesBlock928 s95NodesBlock936) (@treeBlock_merge 944 8 16 s95Check s95NodesBlock944 (@treeBlock_merge 952 8 8 s95Check s95NodesBlock952 s95NodesBlock960))) (@treeBlock_merge 968 24 24 s95Check (@treeBlock_merge 968 8 16 s95Check s95NodesBlock968 (@treeBlock_merge 976 8 8 s95Check s95NodesBlock976 s95NodesBlock984)) (@treeBlock_merge 992 8 16 s95Check s95NodesBlock992 (@treeBlock_merge 1000 8 8 s95Check s95NodesBlock1000 s95NodesBlock1008)))) (@treeBlock_merge 1016 48 48 s95Check (@treeBlock_merge 1016 24 24 s95Check (@treeBlock_merge 1016 8 16 s95Check s95NodesBlock1016 (@treeBlock_merge 1024 8 8 s95Check s95NodesBlock1024 s95NodesBlock1032)) (@treeBlock_merge 1040 8 16 s95Check s95NodesBlock1040 (@treeBlock_merge 1048 8 8 s95Check s95NodesBlock1048 s95NodesBlock1056))) (@treeBlock_merge 1064 24 24 s95Check (@treeBlock_merge 1064 8 16 s95Check s95NodesBlock1064 (@treeBlock_merge 1072 8 8 s95Check s95NodesBlock1072 s95NodesBlock1080)) (@treeBlock_merge 1088 8 16 s95Check s95NodesBlock1088 (@treeBlock_merge 1096 8 8 s95Check s95NodesBlock1096 s95NodesBlock1104)))))) (@treeBlock_merge 1112 184 187 s95Check (@treeBlock_merge 1112 88 96 s95Check (@treeBlock_merge 1112 40 48 s95Check (@treeBlock_merge 1112 16 24 s95Check (@treeBlock_merge 1112 8 8 s95Check s95NodesBlock1112 s95NodesBlock1120) (@treeBlock_merge 1128 8 16 s95Check s95NodesBlock1128 (@treeBlock_merge 1136 8 8 s95Check s95NodesBlock1136 s95NodesBlock1144))) (@treeBlock_merge 1152 24 24 s95Check (@treeBlock_merge 1152 8 16 s95Check s95NodesBlock1152 (@treeBlock_merge 1160 8 8 s95Check s95NodesBlock1160 s95NodesBlock1168)) (@treeBlock_merge 1176 8 16 s95Check s95NodesBlock1176 (@treeBlock_merge 1184 8 8 s95Check s95NodesBlock1184 s95NodesBlock1192)))) (@treeBlock_merge 1200 48 48 s95Check (@treeBlock_merge 1200 24 24 s95Check (@treeBlock_merge 1200 8 16 s95Check s95NodesBlock1200 (@treeBlock_merge 1208 8 8 s95Check s95NodesBlock1208 s95NodesBlock1216)) (@treeBlock_merge 1224 8 16 s95Check s95NodesBlock1224 (@treeBlock_merge 1232 8 8 s95Check s95NodesBlock1232 s95NodesBlock1240))) (@treeBlock_merge 1248 24 24 s95Check (@treeBlock_merge 1248 8 16 s95Check s95NodesBlock1248 (@treeBlock_merge 1256 8 8 s95Check s95NodesBlock1256 s95NodesBlock1264)) (@treeBlock_merge 1272 8 16 s95Check s95NodesBlock1272 (@treeBlock_merge 1280 8 8 s95Check s95NodesBlock1280 s95NodesBlock1288))))) (@treeBlock_merge 1296 96 91 s95Check (@treeBlock_merge 1296 48 48 s95Check (@treeBlock_merge 1296 24 24 s95Check (@treeBlock_merge 1296 8 16 s95Check s95NodesBlock1296 (@treeBlock_merge 1304 8 8 s95Check s95NodesBlock1304 s95NodesBlock1312)) (@treeBlock_merge 1320 8 16 s95Check s95NodesBlock1320 (@treeBlock_merge 1328 8 8 s95Check s95NodesBlock1328 s95NodesBlock1336))) (@treeBlock_merge 1344 24 24 s95Check (@treeBlock_merge 1344 8 16 s95Check s95NodesBlock1344 (@treeBlock_merge 1352 8 8 s95Check s95NodesBlock1352 s95NodesBlock1360)) (@treeBlock_merge 1368 8 16 s95Check s95NodesBlock1368 (@treeBlock_merge 1376 8 8 s95Check s95NodesBlock1376 s95NodesBlock1384)))) (@treeBlock_merge 1392 48 43 s95Check (@treeBlock_merge 1392 24 24 s95Check (@treeBlock_merge 1392 8 16 s95Check s95NodesBlock1392 (@treeBlock_merge 1400 8 8 s95Check s95NodesBlock1400 s95NodesBlock1408)) (@treeBlock_merge 1416 8 16 s95Check s95NodesBlock1416 (@treeBlock_merge 1424 8 8 s95Check s95NodesBlock1424 s95NodesBlock1432))) (@treeBlock_merge 1440 24 19 s95Check (@treeBlock_merge 1440 8 16 s95Check s95NodesBlock1440 (@treeBlock_merge 1448 8 8 s95Check s95NodesBlock1448 s95NodesBlock1456)) (@treeBlock_merge 1464 8 11 s95Check s95NodesBlock1464 (@treeBlock_merge 1472 8 3 s95Check s95NodesBlock1472 s95NodesBlock1480))))))))

theorem s95Roots : dagCheckRoots s95Mask s95Goal none s95Cut []
    (dagRef 1483 s95States s95Moves s95Links 0) s95Words 8 = true := s95RootsCheck
theorem s95Known : Known s95Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s94Stock) s59Stock) s93Stock) s47Stock) s92Stock) s80Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95Stock : Lower s95Mask s95Words s95Goal 9 := by
  apply lowerDag _ _ _ _ s95Autos _ _ _ s95Known _ s95Roots s95Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s95Words; decide +kernel
  · decide +kernel
  · simp only [s95Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


def s96Mask : Nat := 33554431
def s96Goal : Nat := 16236691
def s96Words : List Nat := [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856]
def s96Fact : Nat × List Nat × Nat × Nat := (s96Mask, s96Words, 10, s96Goal)
def s96Cuts : List (Nat × List Nat × Nat × Nat) := [s48Fact, s49Fact, s60Fact, s61Fact, s95Fact]
def s96Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s96Data := fun i => decodeNode 1 2 0x0 i
def s96States := dagTrace s96Mask s96Words 9 s96Data
def s96Moves := @dagMoves 25 []
theorem s96Autos : DagMovesOK s96Mask s96Goal 25 s96Moves :=
  @dagMovesOfCheck 25 s96Mask s96Goal [] rfl
def s96Cut := dagKnownCloses s96Goal s96Cuts
def s96Tags := dagTraceTags s96Mask 156 (dagTagBases s96Words 0xffffffffffff000000000000000000000000000000000000000000000000000fff000fff000000fff000000000fff000000000000000000000000000fff000000000fff000000000fff000000000000000fff000000000fff000000000000fff000000000000fff000000000fff000000000000fff000000000000ffffffffffff000000000000000000000000000000000000000fff000000000000000000000000000000000000000fff000000000000000000000000000000000000000fffffffff 0x800800800800800800800800800800800800800c20c20c20c20c20c20c20c20c20c20c20c20c202122122122122122122122122122122122122121011011011011011011011011011011011011010880880880880880880880880880880880880880440440440440440440440440440440440440444004004004004004004004004004004004004003c03c03c03c03c03c03c03c03c03c03c03c03c003c03c03c03c03c03c03c03c03c03c03c03c03c003003003003003003003003003003003003003 156) 9 s96Data
def s96Check := dagCheckNode s96Mask s96Goal none s96Cut 0 s96States s96Moves s96Links (0xc05c26170685c18170585c14170485c10170305c0a170185c04170c0582616068581816058581416048581016030580a160185804160c0542615068541815058541415048541015030540a150185404150c0502614068501814058501414048501014030500a140185004140c0482612068481812058481412048481012030480a120184804120c0442611068441811058441411048441011030440a110184404110c0402610068401810058401410048401010030400a100184004100c03c260f0683c180f0583c140f0483c100f0303c0a0f0183c040f0c038260e06838180e05838140e04838100e030380a0e01838040e0c01c26070681c18070581c14070481c10070301c0a070181c04070c0102604068101804058101404048101004030100a040181004040c0042601068041801058041401048041001030040a010180404010c0002600068001800058001400048001000030000a00018000400,156) s96Tags
def s96Root (token : Nat) : Bool :=
  let state := rootState s96Words 9 token
  !dagAllowedRoot [] state.2.1 || dagLocal s96Mask s96Goal none s96Cut state ||
    dagRef 0 s96States s96Moves s96Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock0 : treeBlock 0 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock32 : treeBlock 32 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock64 : treeBlock 64 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock96 : treeBlock 96 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock128 : treeBlock 128 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock160 : treeBlock 160 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock192 : treeBlock 192 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock224 : treeBlock 224 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock256 : treeBlock 256 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock288 : treeBlock 288 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock320 : treeBlock 320 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock352 : treeBlock 352 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock384 : treeBlock 384 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock416 : treeBlock 416 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock448 : treeBlock 448 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock480 : treeBlock 480 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock512 : treeBlock 512 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock544 : treeBlock 544 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock576 : treeBlock 576 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock608 : treeBlock 608 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock640 : treeBlock 640 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock672 : treeBlock 672 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock704 : treeBlock 704 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock736 : treeBlock 736 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock768 : treeBlock 768 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock800 : treeBlock 800 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock832 : treeBlock 832 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock864 : treeBlock 864 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock896 : treeBlock 896 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock928 : treeBlock 928 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock960 : treeBlock 960 32 s96Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootsCheckBlock992 : treeBlock 992 32 s96Root = true := by decide +kernel
theorem s96RootsCheck : treeBlock 0 1024 s96Root = true := (@treeBlock_merge 0 512 512 s96Root (@treeBlock_merge 0 256 256 s96Root (@treeBlock_merge 0 128 128 s96Root (@treeBlock_merge 0 64 64 s96Root (@treeBlock_merge 0 32 32 s96Root s96RootsCheckBlock0 s96RootsCheckBlock32) (@treeBlock_merge 64 32 32 s96Root s96RootsCheckBlock64 s96RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s96Root (@treeBlock_merge 128 32 32 s96Root s96RootsCheckBlock128 s96RootsCheckBlock160) (@treeBlock_merge 192 32 32 s96Root s96RootsCheckBlock192 s96RootsCheckBlock224))) (@treeBlock_merge 256 128 128 s96Root (@treeBlock_merge 256 64 64 s96Root (@treeBlock_merge 256 32 32 s96Root s96RootsCheckBlock256 s96RootsCheckBlock288) (@treeBlock_merge 320 32 32 s96Root s96RootsCheckBlock320 s96RootsCheckBlock352)) (@treeBlock_merge 384 64 64 s96Root (@treeBlock_merge 384 32 32 s96Root s96RootsCheckBlock384 s96RootsCheckBlock416) (@treeBlock_merge 448 32 32 s96Root s96RootsCheckBlock448 s96RootsCheckBlock480)))) (@treeBlock_merge 512 256 256 s96Root (@treeBlock_merge 512 128 128 s96Root (@treeBlock_merge 512 64 64 s96Root (@treeBlock_merge 512 32 32 s96Root s96RootsCheckBlock512 s96RootsCheckBlock544) (@treeBlock_merge 576 32 32 s96Root s96RootsCheckBlock576 s96RootsCheckBlock608)) (@treeBlock_merge 640 64 64 s96Root (@treeBlock_merge 640 32 32 s96Root s96RootsCheckBlock640 s96RootsCheckBlock672) (@treeBlock_merge 704 32 32 s96Root s96RootsCheckBlock704 s96RootsCheckBlock736))) (@treeBlock_merge 768 128 128 s96Root (@treeBlock_merge 768 64 64 s96Root (@treeBlock_merge 768 32 32 s96Root s96RootsCheckBlock768 s96RootsCheckBlock800) (@treeBlock_merge 832 32 32 s96Root s96RootsCheckBlock832 s96RootsCheckBlock864)) (@treeBlock_merge 896 64 64 s96Root (@treeBlock_merge 896 32 32 s96Root s96RootsCheckBlock896 s96RootsCheckBlock928) (@treeBlock_merge 960 32 32 s96Root s96RootsCheckBlock960 s96RootsCheckBlock992)))))

theorem s96Nodes : treeBlock 0 0 s96Check = true := rfl

theorem s96Roots : dagCheckRoots s96Mask s96Goal none s96Cut []
    (dagRef 0 s96States s96Moves s96Links 0) s96Words 9 = true := s96RootsCheck
theorem s96Known : Known s96Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s95Stock) s61Stock) s60Stock) s49Stock) s48Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96Stock : Lower s96Mask s96Words s96Goal 10 := by
  apply lowerDag _ _ _ _ s96Autos _ _ _ s96Known _ s96Roots s96Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s96Words; decide +kernel
  · decide +kernel
  · simp only [s96Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel


end PEqualNP.Outside.L_meta_61023

open PEqualNP.Outside.L_meta_61023 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_61023 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (16236691 : ℕ).testBit (5 * u.val + v.val)) C) := by
  let raw : List (BitVec (5 * 5)) := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
  let target : BitVec (5 * 5) := 16236691
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) s96Stock
  refine promiseLower raw target _ ?_ ?_ root (by decide +kernel)
  · decide +kernel
  · decide +kernel
