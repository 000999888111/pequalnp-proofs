import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97388__k13_aux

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

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12297829381041378645 * 18446744073709551616 + 12297829381041378645), 0), ((2863311530 * 18446744073709551616 + 2863311530), 31)], [((6148914689804861440 * 18446744073709551616 + 6148914689804861440), 31)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12297829382473034410 * 18446744073709551616 + 6148914691236517205), 0), (0xaaaaaaaaaaaaaaaa, 63)], [((6148914691236517205 * 18446744073709551616 + 0), 63)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14757395256390660915 * 18446744073709551616 + 14757395256390660915), 0), ((3435973836 * 18446744073709551616 + 3435973836), 30)], [((3689348813882916864 * 18446744073709551616 + 3689348813882916864), 30)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17361641481138401520 * 18446744073709551616 + 1085102592571150095), 0), (0xf0f0f0f0f0f0f0f0, 60)], [((1085102592571150095 * 18446744073709551616 + 0), 60)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14714328930390887475 * 18446744073709551616 + 14714328930390887475), 0), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6)], [((3674993371882992384 * 18446744073709551616 + 3674993371882992384), 6)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17361393124654452495 * 18446744073709551616 + 17361393124654452495), 0), ((264913582878960 * 18446744073709551616 + 264913582878960), 12)], [((1085086035472220160 * 18446744073709551616 + 1085086035472220160), 12)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([((1085102592571150095 * 18446744073709551616 + 1085102592571150095), 4)], [((17361641481138401520 * 18446744073709551616 + 17361641481138401520), 4)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([((71777214294589695 * 18446744073709551616 + 71777214294589695), 8)], [((18374966859414961920 * 18446744073709551616 + 18374966859414961920), 8)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([((11068046444225730969 * 18446744073709551616 + 11068046444225730969), 0), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)], [((4919131752989213764 * 18446744073709551616 + 4919131752989213764), 1)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17298308644996116495 * 18446744073709551616 + 17298308644996116495), 0), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)], [((1080880403494997760 * 18446744073709551616 + 1080880403494997760), 4)])
def moveStage10 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18374687579166474495 * 18446744073709551616 + 18374687579166474495), 0), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)], [((71776119077928960 * 18446744073709551616 + 71776119077928960), 8)])
def moveStage11 : (List (Nat × Nat) × List (Nat × Nat)) := ([((6148914691236517205 * 18446744073709551616 + 6148914691236517205), 1)], [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 1)])
def moveStage12 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12297735558912431445 * 18446744073709551616 + 12297735558912431445), 0), ((187647121205930 * 18446744073709551616 + 187647121205930), 15)], [((6148820867675914240 * 18446744073709551616 + 6148820867675914240), 15)])
def moveStage13 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17361641477348724495 * 18446744073709551616 + 17361641477348724495), 0), ((4042322160 * 18446744073709551616 + 4042322160), 28)], [((1085102592318504960 * 18446744073709551616 + 1085102592318504960), 28)])
def moveStage14 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12273903644374837845 * 18446744073709551616 + 12273903644374837845), 0), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7)], [((6124988953138320640 * 18446744073709551616 + 6124988953138320640), 7)])
def moveStage15 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18374966859414961920 * 18446744073709551616 + 71777214294589695), 0), (0xff00ff00ff00ff00, 56)], [((71777214294589695 * 18446744073709551616 + 0), 56)])
def moveStage16 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14757395258967641292 * 18446744073709551616 + 3689348814741910323), 0), (0xcccccccccccccccc, 62)], [((3689348814741910323 * 18446744073709551616 + 0), 62)])
def moveStage17 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18446744069414584320 * 18446744073709551616 + 4294967295), 0), (0xffffffff00000000, 32)], [((4294967295 * 18446744073709551616 + 0), 32)])
def moveStage18 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14106333703424951235 * 18446744073709551616 + 14106333703424951235), 0), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)], [((3472328296227680304 * 18446744073709551616 + 3472328296227680304), 2)])
def moveStage19 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18374966855153418495 * 18446744073709551616 + 18374966855153418495), 0), ((4278255360 * 18446744073709551616 + 4278255360), 24)], [((71777214277877760 * 18446744073709551616 + 71777214277877760), 24)])
def moveStage20 : (List (Nat × Nat) × List (Nat × Nat)) := ([((11936128518282651045 * 18446744073709551616 + 11936128518282651045), 0), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)], [((5787213827046133840 * 18446744073709551616 + 5787213827046133840), 3)])
def moveStage21 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18446462598732906495 * 18446744073709551616 + 18446462598732906495), 0), ((4294901760 * 18446744073709551616 + 4294901760), 16)], [((281470681743360 * 18446744073709551616 + 281470681743360), 16)])
def moveStage22 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14757226376558555955 * 18446744073709551616 + 14757226376558555955), 0), ((225176545447116 * 18446744073709551616 + 225176545447116), 14)], [((3689292520605548544 * 18446744073709551616 + 3689292520605548544), 14)])
def moveStage23 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffffffffffff, 64)], [((18446744073709551615 * 18446744073709551616 + 0), 64)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6, moveStage7, moveStage8, moveStage9, moveStage10, moveStage11, moveStage12, moveStage13, moveStage14, moveStage15, moveStage16, moveStage17, moveStage18, moveStage19, moveStage20, moveStage21, moveStage22, moveStage23]
def sBase : List Nat := [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0)]
def sGoal : Nat := (849952839505239 * 18446744073709551616 + 1230350312017171967)
def s0Mask : Nat := (206158430256 * 18446744073709551616 + 206158430256)
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 5, 6]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 5, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : (Nat × Nat) := ((1271654909234 * 18446744073709551616 + 649822651288700996), 6)
def s0Witnesses := unpackWitnesses s0StockWords [18469, 264741, 526917]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x40e1 0xb881b142020007 5 2 11 1 2 3
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x22e i
def s0Tags := dagTraceTags s0Mask 6 (dagTagBases s0StockWords 0x3330 0x1bb76 6) 4 s0Data
def s0States := dagTrace s0Mask s0StockWords 4 s0Data
def s0Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [5, 1, 2, 3, 4, 0, 6] 0 i.val)
def s0Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [5, 1, 2, 3, 4, 0, 6] 0 i.val)
def s0Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [6, 1, 2, 3, 4, 0, 5] 0 i.val)
def s0Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [5, 1, 2, 3, 4, 6, 0] 0 i.val)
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
def s1Mask : Nat := (219043332147 * 18446744073709551616 + 219043332147)
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 2, 5, 6]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 6, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [18469, 279077, 526885, 789061]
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
def s2Mask : Nat := (1030792151280 * 18446744073709551616 + 1030792151280)
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 1, 5, 6]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 6, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [18469, 280614, 526885, 789061]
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
def s3Mask : Nat := 0xff00000000
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 1, 2]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 5, s3Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 3, 4, 5, 6, 7]) s0Stock (by decide +kernel)
def s4Mask : Nat := (1095216660480 * 18446744073709551616 + 1095216660480)
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 2, 6]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 6, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [17443, 279075, 541221, 804964]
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
def s5Mask : Nat := 0xff000000ff
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 2, 5]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 6, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [17443, 279075, 541221, 788003]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 6 := by
  apply essentialLift (witnesses := s5Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s6Mask : Nat := (22518341739479120 * 18446744073709551616 + 22518341739479120)
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [1, 4, 5, 6]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 5, s6Goal)
def s6Cuts : List (Nat × List Nat × Nat × Nat) := []
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s6Sample : (Nat × Nat) := (((2817 * 18446744073709551616 + 9565751918912611378) * 18446744073709551616 + 652603318481250388), 8)
def s6Witnesses := unpackWitnesses s6StockWords [10262, 265238, 527398, 804964]
def s6Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x9 0xf 2 1 4 1 1 2
def s6Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s6Tags := dagTraceTags s6Mask 8 (dagTagBases s6StockWords 0x31c27c0 0xf5da7f2 8) 4 s6Data
def s6States := dagTrace s6Mask s6StockWords 4 s6Data
def s6MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s6Moves := dagMoves s6MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Autos : DagMovesOK s6Mask s6Goal 128 s6Moves := dagMovesOfCheck (by decide +kernel)
def s6Check := dagCheckNode s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) 1 s6States s6Moves s6Links s6Sample s6Tags
def s6RootAt (token : Nat) : Bool :=
  let s := rootState s6StockWords 4 token
  !dagAllowedRoot s6Witnesses s.2.1 || dagLocal s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s ||
  dagRef 1 s6States s6Moves s6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootBlock0 : treeBlock 0 16 s6RootAt = true := by decide +kernel
theorem s6Roots : dagCheckRoots s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s6Witnesses (dagRef 1 s6States s6Moves s6Links 0) s6StockWords 4 = true := s6RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block0 : treeBlock 0 1 s6Check = true := by decide +kernel
theorem s6Blocks : treeBlock 0 1 s6Check = true := s6Block0
theorem s6Known : Known s6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 5 := by
  apply lowerDag _ _ _ _ s6Autos _ _ _ s6Known _ s6Roots s6Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6StockWords; decide +kernel
  · decide +kernel
  · simp only [s6Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s7Mask : Nat := (876173328588 * 18446744073709551616 + 876173328588)
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 2, 5, 6]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 5, s7Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [8, 3, 9, 10, 11, 6]) s6Stock (by decide +kernel)
def s8Mask : Nat := (1095216660735 * 18446744073709551616 + 0)
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 2, 5]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 5, s8Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [8, 12, 13, 14, 9, 15, 6, 7]) s6Stock (by decide +kernel)
def s9Mask : Nat := (1095216660735 * 18446744073709551616 + 1095216660735)
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 2, 5, 6]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 9, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s2Fact, s4Fact, s5Fact, s0Fact, s7Fact, s3Fact, s8Fact]
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s9Sample : (Nat × Nat) := ((((((((((4698441219 * 18446744073709551616 + 1263334883731211402) * 18446744073709551616 + 365496685373239432) * 18446744073709551616 + 5486531143285228057) * 18446744073709551616 + 327145543959348291) * 18446744073709551616 + 3537729532525119588) * 18446744073709551616 + 2531445796928324040) * 18446744073709551616 + 16173307540965302913) * 18446744073709551616 + 14178566591264720403) * 18446744073709551616 + 127475467292036706), 34)
def s9Witnesses := unpackWitnesses s9StockWords [17443, 279075, 541221, 788003, 1050179]
def s9Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks (((((((89103949637765 * 18446744073709551616 + 1198542726821382659) * 18446744073709551616 + 4622818443101668952) * 18446744073709551616 + 14630331642267594894) * 18446744073709551616 + 1279647121867479075) * 18446744073709551616 + 315401855424348680) * 18446744073709551616 + 4686028618389277593) * 18446744073709551616 + 3756638793277431809) ((((((((((((((((((((((((2 * 18446744073709551616 + 8511887700584333657) * 18446744073709551616 + 10676401413987806990) * 18446744073709551616 + 1533865545123758346) * 18446744073709551616 + 897111449234752728) * 18446744073709551616 + 8112754320258482225) * 18446744073709551616 + 4036536710578310287) * 18446744073709551616 + 39398184002988825) * 18446744073709551616 + 13678319547661388881) * 18446744073709551616 + 585060034960453758) * 18446744073709551616 + 5416592017682015842) * 18446744073709551616 + 11748854552409785219) * 18446744073709551616 + 10548636238380896672) * 18446744073709551616 + 2103747849998090146) * 18446744073709551616 + 1640298366221156905) * 18446744073709551616 + 18024896887712482520) * 18446744073709551616 + 9406226671157265996) * 18446744073709551616 + 4956114639625660057) * 18446744073709551616 + 9733304297563852386) * 18446744073709551616 + 118903595916919228) * 18446744073709551616 + 12693138278560320584) * 18446744073709551616 + 343895939512541577) * 18446744073709551616 + 14101052334398923408) * 18446744073709551616 + 13897580768303100000) * 18446744073709551616 + 2740442849307787295) 11 4 12 6 1 5
def s9Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 (((((((((((13438224329097 * 18446744073709551616 + 12998395208149353316) * 18446744073709551616 + 12802678828418504224) * 18446744073709551616 + 1103248896030898721) * 18446744073709551616 + 8133697070943053838) * 18446744073709551616 + 10666505241961448033) * 18446744073709551616 + 13914091579631869977) * 18446744073709551616 + 10596063401715393137) * 18446744073709551616 + 3530976985556197403) * 18446744073709551616 + 1155604322722308450) * 18446744073709551616 + 43268309338043920) * 18446744073709551616 + 1371351051550196704) i
def s9Tags := dagTraceTags s9Mask 34 (dagTagBases s9StockWords ((1072915257 * 18446744073709551616 + 14990453194175925709) * 18446744073709551616 + 732811201489145482) ((1186484171707 * 18446744073709551616 + 17404965344752398303) * 18446744073709551616 + 1056997911050182039) 34) 8 s9Data
def s9States := dagTrace s9Mask s9StockWords 8 s9Data
def s9Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 6, 5, 3, 4, 2, 1] 0 i.val)
def s9Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 6, 5, 3, 4, 2, 1] 0 i.val)
def s9MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [16, 13]), s9Move0Map, s9Move0Inverse)]
def s9Moves := dagMoves s9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Autos : DagMovesOK s9Mask s9Goal 128 s9Moves := dagMovesOfCheck (by decide +kernel)
def s9Check := dagCheckNode s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) 44 s9States s9Moves s9Links s9Sample s9Tags
def s9RootAt (token : Nat) : Bool :=
  let s := rootState s9StockWords 8 token
  !dagAllowedRoot s9Witnesses s.2.1 || dagLocal s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s ||
  dagRef 44 s9States s9Moves s9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootBlock0 : treeBlock 0 32 s9RootAt = true := by decide +kernel
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 44 s9States s9Moves s9Links 0) s9StockWords 8 = true := s9RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block16 : treeBlock 16 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block32 : treeBlock 32 12 s9Check = true := by decide +kernel
theorem s9Blocks : treeBlock 0 44 s9Check = true := (@treeBlock_merge 0 16 28 s9Check s9Block0 (@treeBlock_merge 16 16 12 s9Check s9Block16 s9Block32))
theorem s9Known : Known s9Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s3Stock) s7Stock) s0Stock) s5Stock) s4Stock) s2Stock) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s10Mask : Nat := (52982716575792 * 18446744073709551616 + 52982716575792)
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 3, 5, 6]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 6, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [6157, 264717, 526885, 789061]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 6 := by
  apply essentialLift (witnesses := s10Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s11Mask : Nat := (56294136348672 * 18446744073709551616 + 56294136348672)
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 2, 3, 6]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 5, s11Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [8, 13, 10, 9, 6, 7]) s6Stock (by decide +kernel)
def s12Mask : Nat := (56294136361779 * 18446744073709551616 + 0)
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 2, 3, 5]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 5, s12Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [8, 13, 10, 9, 15, 6, 7]) s6Stock (by decide +kernel)
def s13Mask : Nat := (56294136361779 * 18446744073709551616 + 56294136361779)
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 2, 3, 5, 6]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 8, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact, s1Fact, s11Fact, s12Fact]
def s13Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s13Sample : (Nat × Nat) := ((((((5067728570851408 * 18446744073709551616 + 5197235476419381412) * 18446744073709551616 + 1236396539141063429) * 18446744073709551616 + 2455413084260152858) * 18446744073709551616 + 658671413079713798) * 18446744073709551616 + 10019565872760541800), 21)
def s13Witnesses := unpackWitnesses s13StockWords [4105, 279077, 524809, 789029, 1051205]
def s13Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1c3870e1c3160b30c781 (((21470662181889 * 18446744073709551616 + 5039775314496986534) * 18446744073709551616 + 2023889509352145713) * 18446744073709551616 + 9311333122233597983) 7 3 12 4 1 4
def s13Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 ((3203713 * 18446744073709551616 + 4869169667162033302) * 18446744073709551616 + 1163934291455934712) i
def s13Tags := dagTraceTags s13Mask 21 (dagTagBases s13StockWords (17959015119 * 18446744073709551616 + 9812892338997777478) (327465358283 * 18446744073709551616 + 14447386798707407999) 21) 7 s13Data
def s13States := dagTrace s13Mask s13StockWords 7 s13Data
def s13Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 4, 6, 5] 0 i.val)
def s13Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 4, 6, 5] 0 i.val)
def s13MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [17]), s13Move0Map, s13Move0Inverse)]
def s13Moves := dagMoves s13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Autos : DagMovesOK s13Mask s13Goal 128 s13Moves := dagMovesOfCheck (by decide +kernel)
def s13Check := dagCheckNode s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) 10 s13States s13Moves s13Links s13Sample s13Tags
def s13RootAt (token : Nat) : Bool :=
  let s := rootState s13StockWords 7 token
  !dagAllowedRoot s13Witnesses s.2.1 || dagLocal s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s ||
  dagRef 10 s13States s13Moves s13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootBlock0 : treeBlock 0 32 s13RootAt = true := by decide +kernel
theorem s13Roots : dagCheckRoots s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s13Witnesses (dagRef 10 s13States s13Moves s13Links 0) s13StockWords 7 = true := s13RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block0 : treeBlock 0 10 s13Check = true := by decide +kernel
theorem s13Blocks : treeBlock 0 10 s13Check = true := s13Block0
theorem s13Known : Known s13Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s12Stock) s11Stock) s1Stock) s10Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 8 := by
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
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s14Mask : Nat := 0xffff0000000000000000
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 2, 3]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 7, s14Goal)
def s14Cuts : List (Nat × List Nat × Nat × Nat) := []
def s14Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s14Sample : (Nat × Nat) := ((((8 * 18446744073709551616 + 7210871052983936785) * 18446744073709551616 + 9828018156236063783) * 18446744073709551616 + 1371667703233284678), 11)
def s14Witnesses := unpackWitnesses s14StockWords [33859, 295491, 557637, 819785]
def s14Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((154006826534408 * 18446744073709551616 + 13913908484258401937) * 18446744073709551616 + 12768309952703995905) ((((((((((3720711 * 18446744073709551616 + 3549356764795503244) * 18446744073709551616 + 5784878241324043336) * 18446744073709551616 + 7785885383537536084) * 18446744073709551616 + 14124005657820804754) * 18446744073709551616 + 15470525670570045754) * 18446744073709551616 + 7359245471875640505) * 18446744073709551616 + 10630801831132272837) * 18446744073709551616 + 4798764898964604137) * 18446744073709551616 + 35210818417143904) * 18446744073709551616 + 2163982097004363791) 11 5 12 4 3 6
def s14Data : (Nat → Nat × Nat) := fun i => decodeNode 4 15 (((6612521014 * 18446744073709551616 + 2616679947078484273) * 18446744073709551616 + 17393854785249740819) * 18446744073709551616 + 1161401093977047280) i
def s14Tags := dagTraceTags s14Mask 11 (dagTagBases s14StockWords 0x5826c71f00 0x358aee75757 11) 6 s14Data
def s14States := dagTrace s14Mask s14StockWords 6 s14Data
def s14Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s14Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s14Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s14Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s14Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 1, 2, 4, 5, 6] 0 i.val)
def s14Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 3, 1, 4, 5, 6] 0 i.val)
def s14Move3Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 3, 1, 4, 5, 6] 0 i.val)
def s14Move3Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 1, 2, 4, 5, 6] 0 i.val)
def s14MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [9]), s14Move0Map, s14Move0Inverse), ((moveSchedule moveStages [18]), s14Move1Map, s14Move1Inverse), ((moveSchedule moveStages [18, 4]), s14Move2Map, s14Move2Inverse), ((moveSchedule moveStages [4, 18]), s14Move3Map, s14Move3Inverse)]
def s14Moves := dagMoves s14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Autos : DagMovesOK s14Mask s14Goal 128 s14Moves := dagMovesOfCheck (by decide +kernel)
def s14Check := dagCheckNode s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) 15 s14States s14Moves s14Links s14Sample s14Tags
def s14RootAt (token : Nat) : Bool :=
  let s := rootState s14StockWords 6 token
  !dagAllowedRoot s14Witnesses s.2.1 || dagLocal s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) s ||
  dagRef 15 s14States s14Moves s14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14RootBlock0 : treeBlock 0 16 s14RootAt = true := by decide +kernel
theorem s14Roots : dagCheckRoots s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) s14Witnesses (dagRef 15 s14States s14Moves s14Links 0) s14StockWords 6 = true := s14RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block0 : treeBlock 0 15 s14Check = true := by decide +kernel
theorem s14Blocks : treeBlock 0 15 s14Check = true := s14Block0
theorem s14Known : Known s14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 7 := by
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
    exact False.elim h
def s15Mask : Nat := 0xffff000000000000ffff
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 1, 2, 3, 6]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 8, s15Goal)
def s15Witnesses := unpackWitnesses s15StockWords [4105, 268302, 529422, 786953, 1050179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 8 := by
  apply essentialLift (witnesses := s15Witnesses) (cut := s14Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s14StockWords) (by decide +kernel)
  · exact s14Stock
  · decide +kernel
def s16Mask : Nat := (281470681808895 * 18446744073709551616 + 0)
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 1, 2, 3, 5]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 8, s16Goal)
def s16Witnesses := unpackWitnesses s16StockWords [33859, 295491, 557637, 819785, 1083492]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 8 := by
  apply essentialLift (witnesses := s16Witnesses) (cut := s14Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s14StockWords) (by decide +kernel)
  · exact s14Stock
  · decide +kernel
def s17Mask : Nat := (264913582878960 * 18446744073709551616 + 264913582878960)
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 1, 3, 5, 6]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 7, s17Goal)
def s17Witnesses := unpackWitnesses s17StockWords [6157, 268302, 526861, 789029, 1051205]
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
def s18Mask : Nat := 0xffff0000ffff
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 1, 2, 3, 5]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 7, s18Goal)
def s18Witnesses := unpackWitnesses s18StockWords [4105, 268302, 529422, 786953, 1050147]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 7 := by
  apply essentialLift (witnesses := s18Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s19Mask : Nat := (281470681743360 * 18446744073709551616 + 281470681743360)
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 1, 2, 3, 6]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 7, s19Goal)
def s19Witnesses := unpackWitnesses s19StockWords [17443, 279075, 541221, 803369, 1067108]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 7 := by
  apply essentialLift (witnesses := s19Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s20Mask : Nat := (88304527626320 * 18446744073709551616 + 88304527626320)
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [1, 3, 5, 6]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 5, s20Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [10]) s6Stock (by decide +kernel)
def s21Mask : Nat := (93823560602965 * 18446744073709551616 + 93823560602965)
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [1, 2, 3, 5, 6]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 6, s21Goal)
def s21Witnesses := unpackWitnesses s21StockWords [6158, 267278, 527374, 789542, 1067108]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 6 := by
  apply essentialLift (witnesses := s21Witnesses) (cut := s20Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s20StockWords) (by decide +kernel)
  · exact s20Stock
  · decide +kernel
def s22Mask : Nat := (225176545447116 * 18446744073709551616 + 225176545447116)
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 2, 3, 5, 6]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 6, s22Goal)
def s22Witnesses := unpackWitnesses s22StockWords [5131, 267278, 525835, 788003, 1050179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 6 := by
  apply essentialLift (witnesses := s22Witnesses) (cut := s7Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s7StockWords) (by decide +kernel)
  · exact s7Stock
  · decide +kernel
def s23Mask : Nat := 0xcccc000000000000cccc
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 2, 3, 6]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 5, s23Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [8, 3, 19, 5, 11, 6]) s6Stock (by decide +kernel)
def s24Mask : Nat := 0xffff00000000
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 1, 2, 3]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 6, s24Goal)
def s24Witnesses := unpackWitnesses s24StockWords [17443, 279075, 541221, 803369]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 6 := by
  apply essentialLift (witnesses := s24Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s25Mask : Nat := (281470681808895 * 18446744073709551616 + 281470681808895)
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [0, 1, 2, 3, 5, 6]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 11, s25Goal)
def s25Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s13Fact, s15Fact, s16Fact, s17Fact, s18Fact, s19Fact, s14Fact, s20Fact, s10Fact, s21Fact, s22Fact, s23Fact, s24Fact]
def s25Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s25Sample : (Nat × Nat) := ((((((((((((((((((324334353118661650 * 18446744073709551616 + 578433845789075476) * 18446744073709551616 + 14294766113219854448) * 18446744073709551616 + 1736706185492521008) * 18446744073709551616 + 6352549793022280802) * 18446744073709551616 + 1304078868717929229) * 18446744073709551616 + 9566597376714875793) * 18446744073709551616 + 10189009643608629522) * 18446744073709551616 + 9821724762140068934) * 18446744073709551616 + 2815178176140444754) * 18446744073709551616 + 3172523740003246384) * 18446744073709551616 + 2021046513247215920) * 18446744073709551616 + 10416269798236300305) * 18446744073709551616 + 6388516880178089314) * 18446744073709551616 + 11772876281578031176) * 18446744073709551616 + 16172734712617120922) * 18446744073709551616 + 10115668743608345106) * 18446744073709551616 + 9873511760624404033), 64)
def s25Witnesses := unpackWitnesses s25StockWords [4105, 268302, 529422, 786953, 1050147, 1312323]
def s25Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((((((((((((((((((((((((((((((((((((((((((((((((((((((266878880 * 18446744073709551616 + 18339777053810729214) * 18446744073709551616 + 9509931053320568451) * 18446744073709551616 + 18018875994114262010) * 18446744073709551616 + 1146236065863170575) * 18446744073709551616 + 16735271755328393192) * 18446744073709551616 + 4584944263452682303) * 18446744073709551616 + 9366928638929829697) * 18446744073709551616 + 18196776838313722107) * 18446744073709551616 + 282618126258993675) * 18446744073709551616 + 16721760130721973218) * 18446744073709551616 + 2272134323337682975) * 18446744073709551616 + 8682343010314096496) * 18446744073709551616 + 9052787239541497917) * 18446744073709551616 + 9292619107629350051) * 18446744073709551616 + 17475026754261992686) * 18446744073709551616 + 9778509754996419843) * 18446744073709551616 + 12974536528891773874) * 18446744073709551616 + 1065166324458040862) * 18446744073709551616 + 12158172984043245208) * 18446744073709551616 + 4206618803600005178) * 18446744073709551616 + 6983257446446823969) * 18446744073709551616 + 16754413221787066599) * 18446744073709551616 + 547783737671214723) * 18446744073709551616 + 10961295821406307216) * 18446744073709551616 + 4485647904849235982) * 18446744073709551616 + 4627731071412211264) * 18446744073709551616 + 4107533564114778232) * 18446744073709551616 + 13971014369101756608) * 18446744073709551616 + 16358072264106222050) * 18446744073709551616 + 542699220071670019) * 18446744073709551616 + 9515560896473138052) * 18446744073709551616 + 1013371767462528014) * 18446744073709551616 + 610103463119044016) * 18446744073709551616 + 17762998523086586228) * 18446744073709551616 + 16272221520519001088) * 18446744073709551616 + 14884174859586429897) * 18446744073709551616 + 10600994585404949007) * 18446744073709551616 + 160978600910694104) * 18446744073709551616 + 6579949149541286474) * 18446744073709551616 + 17918594410744130194) * 18446744073709551616 + 2983534193121306728) * 18446744073709551616 + 2638980155633592160) * 18446744073709551616 + 11279945079988749201) * 18446744073709551616 + 10826716143669251458) * 18446744073709551616 + 3893539870492559900) * 18446744073709551616 + 1758762996510621799) * 18446744073709551616 + 17897099845318244216) * 18446744073709551616 + 15979181672221839708) * 18446744073709551616 + 4642949240108669761) * 18446744073709551616 + 7610406579121758307) * 18446744073709551616 + 972889570230360477) * 18446744073709551616 + 6932579510597782864) * 18446744073709551616 + 2664533153978325028) * 18446744073709551616 + 3012709388631307042) * 18446744073709551616 + 5460097419534527493) * 18446744073709551616 + 17154140761697812481) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((137415329896040290 * 18446744073709551616 + 5408826588983074880) * 18446744073709551616 + 882839170525901057) * 18446744073709551616 + 16442998467406039237) * 18446744073709551616 + 1150568686192705356) * 18446744073709551616 + 7529174637248856560) * 18446744073709551616 + 3640026863434303503) * 18446744073709551616 + 10490183168114512472) * 18446744073709551616 + 8938700707241000180) * 18446744073709551616 + 4896968637619376071) * 18446744073709551616 + 11682168247083743863) * 18446744073709551616 + 887484529591383107) * 18446744073709551616 + 16250966270551212820) * 18446744073709551616 + 2216686073514851133) * 18446744073709551616 + 1221936758164489169) * 18446744073709551616 + 16755529782664464926) * 18446744073709551616 + 5053105053934107936) * 18446744073709551616 + 17400292542280613061) * 18446744073709551616 + 541506242403376579) * 18446744073709551616 + 1457849444277203181) * 18446744073709551616 + 5287745562369976455) * 18446744073709551616 + 7137651805346687276) * 18446744073709551616 + 4218817803073932800) * 18446744073709551616 + 15081992765636486201) * 18446744073709551616 + 9803933482626724129) * 18446744073709551616 + 10106205160736430409) * 18446744073709551616 + 734442595723723729) * 18446744073709551616 + 1010097240459127180) * 18446744073709551616 + 4774405496878201278) * 18446744073709551616 + 10575244421243701320) * 18446744073709551616 + 3679472519928120872) * 18446744073709551616 + 8343271143316245090) * 18446744073709551616 + 228562796932450320) * 18446744073709551616 + 292737361165836885) * 18446744073709551616 + 10120852906866651921) * 18446744073709551616 + 17609782491102460200) * 18446744073709551616 + 2039924105552621604) * 18446744073709551616 + 12739048618034598380) * 18446744073709551616 + 14125252481534595988) * 18446744073709551616 + 5053353844611779700) * 18446744073709551616 + 8725902128134192519) * 18446744073709551616 + 500339144566477862) * 18446744073709551616 + 2386358323435057373) * 18446744073709551616 + 1873979248570082693) * 18446744073709551616 + 110353316136592928) * 18446744073709551616 + 3964900865341169408) * 18446744073709551616 + 4735133426200659184) * 18446744073709551616 + 147918470112485429) * 18446744073709551616 + 5061599082583163129) * 18446744073709551616 + 10376771416743012354) * 18446744073709551616 + 5314252073924834892) * 18446744073709551616 + 4641254432191891766) * 18446744073709551616 + 36981294176555533) * 18446744073709551616 + 7468122833137600040) * 18446744073709551616 + 7694770311048308468) * 18446744073709551616 + 9460030535377619345) * 18446744073709551616 + 9950953125366343779) * 18446744073709551616 + 906515557047337091) * 18446744073709551616 + 4776778211479311900) * 18446744073709551616 + 1822036116642613912) * 18446744073709551616 + 9278850445234836224) * 18446744073709551616 + 7279436325269675033) * 18446744073709551616 + 2966800733678737536) * 18446744073709551616 + 14058348518175857762) * 18446744073709551616 + 9687464950826408370) * 18446744073709551616 + 5778996317897138379) * 18446744073709551616 + 5350721818492004484) * 18446744073709551616 + 11063104998192255572) * 18446744073709551616 + 3350740123993032314) * 18446744073709551616 + 2409990687694226988) * 18446744073709551616 + 10667092394367930416) * 18446744073709551616 + 16035173231119893009) * 18446744073709551616 + 9292125587831648655) * 18446744073709551616 + 14687100502957566918) * 18446744073709551616 + 3917441529228147058) * 18446744073709551616 + 131242110329590795) * 18446744073709551616 + 8620477676939729008) * 18446744073709551616 + 6459508416437114467) * 18446744073709551616 + 7079766940332198692) * 18446744073709551616 + 11029846638189109338) * 18446744073709551616 + 14501789236771590850) * 18446744073709551616 + 4062956721386760098) * 18446744073709551616 + 1596889095924111244) * 18446744073709551616 + 8694789385675113146) * 18446744073709551616 + 5333786204225673749) * 18446744073709551616 + 8237130474688119088) * 18446744073709551616 + 12146948496041348389) * 18446744073709551616 + 9566082704455832070) * 18446744073709551616 + 3036277601494411429) * 18446744073709551616 + 7043986689300940484) * 18446744073709551616 + 11640829714457781042) * 18446744073709551616 + 3010181719585236346) * 18446744073709551616 + 2396639315393791089) * 18446744073709551616 + 9982862047726161960) * 18446744073709551616 + 11423469123093410385) * 18446744073709551616 + 3631064912681521353) * 18446744073709551616 + 9944810079767242630) * 18446744073709551616 + 4345632038518931766) * 18446744073709551616 + 7192926745967248649) * 18446744073709551616 + 9883170201114350224) * 18446744073709551616 + 5388909435573839458) * 18446744073709551616 + 164491082158508297) * 18446744073709551616 + 2887351912054806598) * 18446744073709551616 + 10995693051083945026) * 18446744073709551616 + 2937477583900013718) * 18446744073709551616 + 10414904127281053080) * 18446744073709551616 + 9255769528719274424) * 18446744073709551616 + 7197933403360237071) * 18446744073709551616 + 11973697622016330924) * 18446744073709551616 + 8077549916457669925) * 18446744073709551616 + 9529835921714319602) * 18446744073709551616 + 5774070505336547460) * 18446744073709551616 + 8800322583628138211) * 18446744073709551616 + 13945404430742470711) * 18446744073709551616 + 2327369523151273729) * 18446744073709551616 + 16788615676257928162) * 18446744073709551616 + 5910894942616303646) * 18446744073709551616 + 5511909069880171000) * 18446744073709551616 + 16731842094546795083) * 18446744073709551616 + 532286835961765126) * 18446744073709551616 + 2898569113825321187) * 18446744073709551616 + 2666625658762397702) * 18446744073709551616 + 16800693456318648922) * 18446744073709551616 + 3649235516678255714) * 18446744073709551616 + 85679865588204449) * 18446744073709551616 + 10341886614414174260) * 18446744073709551616 + 2644849147491541681) * 18446744073709551616 + 7260931079610331539) * 18446744073709551616 + 9737660952587406988) * 18446744073709551616 + 5793680125928264032) * 18446744073709551616 + 7098288781235588743) * 18446744073709551616 + 5360119488315424) * 18446744073709551616 + 7638641761631446602) * 18446744073709551616 + 235261431210379779) * 18446744073709551616 + 4832721159005687910) * 18446744073709551616 + 40755547067221763) * 18446744073709551616 + 111962663735182143) * 18446744073709551616 + 1424947396709460760) * 18446744073709551616 + 12119803704799322896) * 18446744073709551616 + 343983443459579927) * 18446744073709551616 + 13869435387650900040) * 18446744073709551616 + 3458906876048239569) * 18446744073709551616 + 415637427412211392) * 18446744073709551616 + 5339299125668102324) * 18446744073709551616 + 17600460449281839045) * 18446744073709551616 + 8291138610243257966) * 18446744073709551616 + 2417426023754247217) * 18446744073709551616 + 4708836128512803601) * 18446744073709551616 + 10341675504112795689) * 18446744073709551616 + 9257239719083926481) * 18446744073709551616 + 4666893019231084943) * 18446744073709551616 + 9917792873019744512) * 18446744073709551616 + 7795731609122017432) * 18446744073709551616 + 72731130888430089) * 18446744073709551616 + 5280490631429390436) * 18446744073709551616 + 2666201971538599400) * 18446744073709551616 + 9381651976952350854) * 18446744073709551616 + 4832586975973018689) * 18446744073709551616 + 1821809617853768322) * 18446744073709551616 + 4719035447492638) * 18446744073709551616 + 1098942209609186048) * 18446744073709551616 + 4644659276489982402) * 18446744073709551616 + 5963738519276243725) * 18446744073709551616 + 5498360888000983296) * 18446744073709551616 + 7220009916459745296) * 18446744073709551616 + 14046748697036392576) * 18446744073709551616 + 1159475969060905048) * 18446744073709551616 + 10714253890109411522) * 18446744073709551616 + 10596975434887972486) * 18446744073709551616 + 1372762416849373234) * 18446744073709551616 + 6957045342680875536) * 18446744073709551616 + 2703285839667936271) * 18446744073709551616 + 4400049141614928880) * 18446744073709551616 + 7838199392023712528) * 18446744073709551616 + 217077704984234764) * 18446744073709551616 + 5770520662879989836) * 18446744073709551616 + 279381535580227970) * 18446744073709551616 + 1100008437112576252) * 18446744073709551616 + 950743411215838404) * 18446744073709551616 + 22744225096368387) * 18446744073709551616 + 1441645003184069637) * 18446744073709551616 + 69814597565809248) * 18446744073709551616 + 1153554892091031615) 14 5 13 9 1 6
def s25Data : (Nat → Nat × Nat) := fun i => decodeNode 8 21 ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((401629 * 18446744073709551616 + 8810892247652921724) * 18446744073709551616 + 17603378043575673581) * 18446744073709551616 + 16759948344806647251) * 18446744073709551616 + 15072224421508041393) * 18446744073709551616 + 9966533193453081423) * 18446744073709551616 + 4941119238049178782) * 18446744073709551616 + 9868164720603051532) * 18446744073709551616 + 11935183381899536274) * 18446744073709551616 + 9447374547775964161) * 18446744073709551616 + 15431909777219874915) * 18446744073709551616 + 12335153050779042379) * 18446744073709551616 + 1552687071251223702) * 18446744073709551616 + 3033342921199473236) * 18446744073709551616 + 5857567433641174184) * 18446744073709551616 + 11426904353691605237) * 18446744073709551616 + 4090405160521183810) * 18446744073709551616 + 5821485141973595204) * 18446744073709551616 + 7251959547748804744) * 18446744073709551616 + 10544126924107796752) * 18446744073709551616 + 11862621215449915935) * 18446744073709551616 + 1765683768377427005) * 18446744073709551616 + 7044168096051642490) * 18446744073709551616 + 3743566106422467828) * 18446744073709551616 + 263375160906228193) * 18446744073709551616 + 9804095185317282697) * 18446744073709551616 + 2889829990904972966) * 18446744073709551616 + 2320788609240927506) * 18446744073709551616 + 6370345260440623500) * 18446744073709551616 + 10433724909222113561) * 18446744073709551616 + 4714305685427869700) * 18446744073709551616 + 9419604167306029349) * 18446744073709551616 + 9603398616316201159) * 18446744073709551616 + 9972280540558160670) * 18446744073709551616 + 10635391929191559760) * 18446744073709551616 + 2772565020608406688) * 18446744073709551616 + 5401014777643437176) * 18446744073709551616 + 10692535841691236897) * 18446744073709551616 + 1894617741785507074) * 18446744073709551616 + 1702941856276826628) * 18446744073709551616 + 224368071502713094) * 18446744073709551616 + 15173813467219368973) * 18446744073709551616 + 62039701521309721) * 18446744073709551616 + 137584724764690480) * 18446744073709551616 + 10700983319659602012) * 18446744073709551616 + 14403327583788294321) * 18446744073709551616 + 9801381159969571161) * 18446744073709551616 + 2885185651593577071) * 18446744073709551616 + 4905318297833309342) * 18446744073709551616 + 9810020661770225536) * 18446744073709551616 + 17598459864999529802) * 18446744073709551616 + 5793885882885347523) * 18446744073709551616 + 9277445494727782599) * 18446744073709551616 + 11630018319379618964) * 18446744073709551616 + 188737856368320530) * 18446744073709551616 + 9600847733988599359) * 18446744073709551616 + 662310939286178880) * 18446744073709551616 + 1154047954521439520) * 18446744073709551616 + 2073803063684444416) * 18446744073709551616 + 4091451843309151488) * 18446744073709551616 + 7467534590120822880) * 18446744073709551616 + 15154618768185512641) * 18446744073709551616 + 5933503934484385794) * 18446744073709551616 + 10163520883639993093) * 18446744073709551616 + 69849806922594826) * 18446744073709551616 + 126188767723208721) * 18446744073709551616 + 16753541569105715233) * 18446744073709551616 + 10574746929330282563) * 18446744073709551616 + 1153498370523357312) * 18446744073709551616 + 4828986041091490014) * 18446744073709551616 + 9801685123535864217) * 18446744073709551616 + 868284334120502042) * 18446744073709551616 + 1736366907853112882) * 18446744073709551616 + 6931479088070134793) * 18446744073709551616 + 6944592419747797969) * 18446744073709551616 + 42907360618881819) * 18446744073709551616 + 9302330203516715831) * 18446744073709551616 + 151143338425221246) * 18446744073709551616 + 289198084083220588) * 18446744073709551616 + 577129595816468928) * 18446744073709551616 + 688980702506672656) * 18446744073709551616 + 1373598491334697952) * 18446744073709551616 + 2527646398829563328) * 18446744073709551616 + 4629139673255512448) * 18446744073709551616 + 9233509538359951104) i
def s25Tags := dagTraceTags s25Mask 64 (dagTagBases s25StockWords (((((72541342895288451 * 18446744073709551616 + 126472958962756606) * 18446744073709551616 + 1784144826493759878) * 18446744073709551616 + 502306947390772520) * 18446744073709551616 + 7506939576856503958) * 18446744073709551616 + 16651338592219892801) (((((2558528264055944675 * 18446744073709551616 + 5028646517266377725) * 18446744073709551616 + 11022171363267311750) * 18446744073709551616 + 1079051433496556860) * 18446744073709551616 + 7597257860023207511) * 18446744073709551616 + 17804832668922142411) 64) 10 s25Data
def s25States := dagTrace s25Mask s25StockWords 10 s25Data
def s25MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s25Moves := dagMoves s25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Autos : DagMovesOK s25Mask s25Goal 128 s25Moves := dagMovesOfCheck (by decide +kernel)
def s25Check := dagCheckNode s25Mask s25Goal s25Chart (dagKnownCloses s25Goal s25Cuts) 257 s25States s25Moves s25Links s25Sample s25Tags
def s25RootAt (token : Nat) : Bool :=
  let s := rootState s25StockWords 10 token
  !dagAllowedRoot s25Witnesses s.2.1 || dagLocal s25Mask s25Goal s25Chart (dagKnownCloses s25Goal s25Cuts) s ||
  dagRef 257 s25States s25Moves s25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootBlock0 : treeBlock 0 64 s25RootAt = true := by decide +kernel
theorem s25Roots : dagCheckRoots s25Mask s25Goal s25Chart (dagKnownCloses s25Goal s25Cuts) s25Witnesses (dagRef 257 s25States s25Moves s25Links 0) s25StockWords 10 = true := s25RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block0 : treeBlock 0 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block16 : treeBlock 16 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block32 : treeBlock 32 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block48 : treeBlock 48 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block64 : treeBlock 64 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block80 : treeBlock 80 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block96 : treeBlock 96 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block112 : treeBlock 112 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block128 : treeBlock 128 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block144 : treeBlock 144 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block160 : treeBlock 160 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block176 : treeBlock 176 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block192 : treeBlock 192 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block208 : treeBlock 208 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block224 : treeBlock 224 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block240 : treeBlock 240 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block256 : treeBlock 256 1 s25Check = true := by decide +kernel
theorem s25Blocks : treeBlock 0 257 s25Check = true := (@treeBlock_merge 0 128 129 s25Check (@treeBlock_merge 0 64 64 s25Check (@treeBlock_merge 0 32 32 s25Check (@treeBlock_merge 0 16 16 s25Check s25Block0 s25Block16) (@treeBlock_merge 32 16 16 s25Check s25Block32 s25Block48)) (@treeBlock_merge 64 32 32 s25Check (@treeBlock_merge 64 16 16 s25Check s25Block64 s25Block80) (@treeBlock_merge 96 16 16 s25Check s25Block96 s25Block112))) (@treeBlock_merge 128 64 65 s25Check (@treeBlock_merge 128 32 32 s25Check (@treeBlock_merge 128 16 16 s25Check s25Block128 s25Block144) (@treeBlock_merge 160 16 16 s25Check s25Block160 s25Block176)) (@treeBlock_merge 192 32 33 s25Check (@treeBlock_merge 192 16 16 s25Check s25Block192 s25Block208) (@treeBlock_merge 224 16 17 s25Check s25Block224 (@treeBlock_merge 240 16 1 s25Check s25Block240 s25Block256)))))
theorem s25Known : Known s25Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s24Stock) s23Stock) s22Stock) s21Stock) s10Stock) s20Stock) s14Stock) s19Stock) s18Stock) s17Stock) s16Stock) s15Stock) s13Stock) s9Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 11 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s26Mask : Nat := (3472328296227680304 * 18446744073709551616 + 3472328296227680304)
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 3, 4, 5, 6]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 7, s26Goal)
def s26Witnesses := unpackWitnesses s26StockWords [6157, 264717, 526869, 789029, 1051205]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 7 := by
  apply essentialLift (witnesses := s26Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s27Mask : Nat := (14355442858917939 * 18446744073709551616 + 14355442858917939)
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 2, 4, 5, 6]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 7, s27Goal)
def s27Witnesses := unpackWitnesses s27StockWords [10261, 270869, 526869, 789029, 1051205]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 7 := by
  apply essentialLift (witnesses := s27Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s28Mask : Nat := (3689348813882916864 * 18446744073709551616 + 3689348813882916864)
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [0, 2, 3, 4, 6]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 6, s28Goal)
def s28Witnesses := unpackWitnesses s28StockWords [18469, 279077, 541225, 839800, 1067108]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 6 := by
  apply essentialLift (witnesses := s28Witnesses) (cut := s11Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s11StockWords) (by decide +kernel)
  · exact s11Stock
  · decide +kernel
def s29Mask : Nat := (13511005043687472 * 18446744073709551616 + 13511005043687472)
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [0, 4, 5, 6]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 6, s29Goal)
def s29Witnesses := unpackWitnesses s29StockWords [10261, 264725, 526885, 789061]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 6 := by
  apply essentialLift (witnesses := s29Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s30Mask : Nat := (3689348814741910323 * 18446744073709551616 + 0)
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [0, 2, 3, 4, 5]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 6, s30Goal)
def s30Witnesses := unpackWitnesses s30StockWords [34885, 295493, 557641, 839800, 1083492]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 6 := by
  apply essentialLift (witnesses := s30Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact s12Stock
  · decide +kernel
def s31Mask : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 2, 3, 4, 5, 6]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 10, s31Goal)
def s31Cuts : List (Nat × List Nat × Nat × Nat) := [s13Fact, s26Fact, s27Fact, s28Fact, s29Fact, s30Fact]
def s31Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s31Sample : (Nat × Nat) := ((((((((((((((((((324332429479780490 * 18446744073709551616 + 363248150239191184) * 18446744073709551616 + 5341616715432218952) * 18446744073709551616 + 9523446406019391681) * 18446744073709551616 + 2923109233192209795) * 18446744073709551616 + 14078710863732545295) * 18446744073709551616 + 504906481057669776) * 18446744073709551616 + 5703545909718708530) * 18446744073709551616 + 940835894597838908) * 18446744073709551616 + 1049072102061220010) * 18446744073709551616 + 8156605027260278980) * 18446744073709551616 + 15161381915386516136) * 18446744073709551616 + 4911795572128515522) * 18446744073709551616 + 14502912899281257766) * 18446744073709551616 + 9388211586072877133) * 18446744073709551616 + 9349587932252544655) * 18446744073709551616 + 947745938219742236) * 18446744073709551616 + 10234187997194012677), 64)
def s31Witnesses := unpackWitnesses s31StockWords [4105, 270869, 524809, 789013, 1051173, 1313349]
def s31Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((((((((((((((((((((((((((((((((((((43570807601673 * 18446744073709551616 + 16728515943545309664) * 18446744073709551616 + 7449407909624656038) * 18446744073709551616 + 13878552991682274976) * 18446744073709551616 + 11133577818521641114) * 18446744073709551616 + 9397334190269176450) * 18446744073709551616 + 7640823126667461226) * 18446744073709551616 + 695848613657602569) * 18446744073709551616 + 12116548432960039312) * 18446744073709551616 + 7359330951858059429) * 18446744073709551616 + 16183547126376064448) * 18446744073709551616 + 10881360845286523031) * 18446744073709551616 + 170021263205570178) * 18446744073709551616 + 6487831249021207130) * 18446744073709551616 + 677833115569379849) * 18446744073709551616 + 7504580922375276904) * 18446744073709551616 + 2711332462277513445) * 18446744073709551616 + 184821582856725442) * 18446744073709551616 + 10304864906463395981) * 18446744073709551616 + 10247387726527630722) * 18446744073709551616 + 3893599523796977200) * 18446744073709551616 + 1783463671373636648) * 18446744073709551616 + 9268869304127612968) * 18446744073709551616 + 6910350874536046687) * 18446744073709551616 + 11636881381401845568) * 18446744073709551616 + 8798312075179697269) * 18446744073709551616 + 995883999517831689) * 18446744073709551616 + 14134266623987418542) * 18446744073709551616 + 6246592332420979206) * 18446744073709551616 + 6942721476169963096) * 18446744073709551616 + 1828571990735603737) * 18446744073709551616 + 2334132954410293408) * 18446744073709551616 + 7098106246759735905) * 18446744073709551616 + 396903941176254209) * 18446744073709551616 + 8657555205687869808) * 18446744073709551616 + 414356189675601684) * 18446744073709551616 + 12849032799690998595) * 18446744073709551616 + 10055457322050906502) * 18446744073709551616 + 12111226318290223105) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1579703914481146563 * 18446744073709551616 + 14229348516029289729) * 18446744073709551616 + 97393938223011203) * 18446744073709551616 + 3771074887599506779) * 18446744073709551616 + 1086845530119655764) * 18446744073709551616 + 14106763935951571028) * 18446744073709551616 + 923605377476710932) * 18446744073709551616 + 13849784574206173701) * 18446744073709551616 + 2940659392314474741) * 18446744073709551616 + 4900852491326091084) * 18446744073709551616 + 5850511551337132814) * 18446744073709551616 + 1299618576176594947) * 18446744073709551616 + 4970583192027025213) * 18446744073709551616 + 1212701972504777382) * 18446744073709551616 + 3768541818152715457) * 18446744073709551616 + 10381472465884598584) * 18446744073709551616 + 3640271910828451917) * 18446744073709551616 + 4400354127855685138) * 18446744073709551616 + 16801879080173699204) * 18446744073709551616 + 12739859464875290873) * 18446744073709551616 + 2793221954487771189) * 18446744073709551616 + 3747031323169295315) * 18446744073709551616 + 1301333805725980772) * 18446744073709551616 + 9546453709410550924) * 18446744073709551616 + 14198777893857545792) * 18446744073709551616 + 596512687968732264) * 18446744073709551616 + 1085806508561170708) * 18446744073709551616 + 3549830473757706308) * 18446744073709551616 + 923535008716804623) * 18446744073709551616 + 11763475345304978244) * 18446744073709551616 + 1788790395950402864) * 18446744073709551616 + 17452367785682207540) * 18446744073709551616 + 4773007464046245901) * 18446744073709551616 + 1134964562842420322) * 18446744073709551616 + 290698848479033344) * 18446744073709551616 + 2377341243623673775) * 18446744073709551616 + 4917421688985191378) * 18446744073709551616 + 5408583597383504110) * 18446744073709551616 + 239667155413518394) * 18446744073709551616 + 9282173932727175694) * 18446744073709551616 + 5712878305307276483) * 18446744073709551616 + 8704628773937905824) * 18446744073709551616 + 15619542766161063748) * 18446744073709551616 + 3829379983626425297) * 18446744073709551616 + 958202619075022898) * 18446744073709551616 + 10032842448330830592) * 18446744073709551616 + 15044840267168287302) * 18446744073709551616 + 2319931208604140312) * 18446744073709551616 + 1315965922167046340) * 18446744073709551616 + 17636927169914222762) * 18446744073709551616 + 1816261697506217290) * 18446744073709551616 + 2747378897830687698) * 18446744073709551616 + 6398568760971329828) * 18446744073709551616 + 7927411731918618673) * 18446744073709551616 + 900758095469409234) * 18446744073709551616 + 9946529794163508322) * 18446744073709551616 + 121825076660416128) * 18446744073709551616 + 12157468443315096399) * 18446744073709551616 + 4948089351726877297) * 18446744073709551616 + 10360572864331845232) * 18446744073709551616 + 3742870393233546002) * 18446744073709551616 + 888385815607513291) * 18446744073709551616 + 12151254040782082) * 18446744073709551616 + 12381110660739203316) * 18446744073709551616 + 3170686436427558724) * 18446744073709551616 + 2968167522625553166) * 18446744073709551616 + 5326694712894974515) * 18446744073709551616 + 17431408610762756492) * 18446744073709551616 + 6064714009701255599) * 18446744073709551616 + 5343025149370475088) * 18446744073709551616 + 14792393157925184654) * 18446744073709551616 + 3639525071657124115) * 18446744073709551616 + 9251671271713801026) * 18446744073709551616 + 9225801120411219010) * 18446744073709551616 + 2526739758196011236) * 18446744073709551616 + 9422526340980441919) * 18446744073709551616 + 2057261469895037125) * 18446744073709551616 + 4783689358098071284) * 18446744073709551616 + 11669901989740813836) * 18446744073709551616 + 17615323900031026979) * 18446744073709551616 + 1448330335585599940) * 18446744073709551616 + 10666475869037203562) * 18446744073709551616 + 10574911005637427472) * 18446744073709551616 + 887319098449990406) * 18446744073709551616 + 20854990362641217) * 18446744073709551616 + 7496950490317848610) * 18446744073709551616 + 6279426749300558154) * 18446744073709551616 + 1523615607491196930) * 18446744073709551616 + 2671285576838303332) * 18446744073709551616 + 11617474509855298305) * 18446744073709551616 + 2903700125320881298) * 18446744073709551616 + 5769741212727820561) * 18446744073709551616 + 9810004708650985538) * 18446744073709551616 + 3756284455474637327) * 18446744073709551616 + 894591267540307843) * 18446744073709551616 + 9235208831065191512) * 18446744073709551616 + 13533601981302354172) * 18446744073709551616 + 3513811267349562947) * 18446744073709551616 + 799631008449732815) * 18446744073709551616 + 14016102581409031172) * 18446744073709551616 + 4073523189932034176) * 18446744073709551616 + 14708758515309339023) * 18446744073709551616 + 5009618037419290731) * 18446744073709551616 + 1135342757610578452) * 18446744073709551616 + 7219359871947645060) * 18446744073709551616 + 935640634624623904) * 18446744073709551616 + 13854060369217848176) * 18446744073709551616 + 2885893117746184252) * 18446744073709551616 + 288388740219404351) 14 5 13 8 1 6
def s31Data : (Nat → Nat × Nat) := fun i => decodeNode 8 21 (((((((((((((((((((((((((((((((((((((((((((((((((((((((((28197278853504 * 18446744073709551616 + 7587091788538463280) * 18446744073709551616 + 17439494180365952281) * 18446744073709551616 + 4839132200743650819) * 18446744073709551616 + 15435988978044600423) * 18446744073709551616 + 10088120702745088977) * 18446744073709551616 + 1442955733510701064) * 18446744073709551616 + 2755377417090059320) * 18446744073709551616 + 5352917731283984008) * 18446744073709551616 + 10431432426569078913) * 18446744073709551616 + 2443634421732112929) * 18446744073709551616 + 18145582893080835139) * 18446744073709551616 + 14055767475269789959) * 18446744073709551616 + 7148403488208966158) * 18446744073709551616 + 9232505630609513497) * 18446744073709551616 + 1765631379413939506) * 18446744073709551616 + 117524680677427294) * 18446744073709551616 + 14115114782648742076) * 18446744073709551616 + 14124945482144917880) * 18446744073709551616 + 1300203734256796272) * 18446744073709551616 + 1446707852741149763) * 18446744073709551616 + 5485694000529475328) * 18446744073709551616 + 5780639234308312112) * 18446744073709551616 + 16165783573715490145) * 18446744073709551616 + 13880108362392150068) * 18446744073709551616 + 10443887701285419399) * 18446744073709551616 + 127847973700269010) * 18446744073709551616 + 9457651688142854050) * 18446744073709551616 + 9672905373146775595) * 18446744073709551616 + 864858686202502804) * 18446744073709551616 + 1640612842556469516) * 18446744073709551616 + 2992608194901729728) * 18446744073709551616 + 6094498800973575232) * 18446744073709551616 + 10494799509557896833) * 18446744073709551616 + 2533566269429957890) * 18446744073709551616 + 4621276801472536452) * 18446744073709551616 + 3522977672232849415) * 18446744073709551616 + 8813610243923394574) * 18446744073709551616 + 3733609014568469532) * 18446744073709551616 + 7097939438255886387) * 18446744073709551616 + 15060479535766175841) * 18446744073709551616 + 11566089591270768832) * 18446744073709551616 + 5333952630539223424) * 18446744073709551616 + 6056216150400959140) * 18446744073709551616 + 17876235530543563825) * 18446744073709551616 + 17302846815083694324) * 18446744073709551616 + 4626487650814004328) * 18446744073709551616 + 4639620224152246470) * 18446744073709551616 + 9277551597638922253) * 18446744073709551616 + 121891899989576761) * 18446744073709551616 + 171629442441972800) * 18446744073709551616 + 302638520571330780) * 18446744073709551616 + 578255430678085752) * 18446744073709551616 + 1373809372651766672) * 18446744073709551616 + 1593149024708641792) * 18446744073709551616 + 2536372220415446464) * 18446744073709551616 + 4640398673397680000) * 18446744073709551616 + 9233509538359951104) i
def s31Tags := dagTraceTags s31Mask 64 (dagTagBases s31StockWords (((((36502645682731074 * 18446744073709551616 + 261902955548601340) * 18446744073709551616 + 583743365942580734) * 18446744073709551616 + 2343552976180541068) * 18446744073709551616 + 6221521742365755063) * 18446744073709551616 + 15954004910083868993) (((((1333626101035414611 * 18446744073709551616 + 550564356228959485) * 18446744073709551616 + 5231378982057742782) * 18446744073709551616 + 11596205415167917804) * 18446744073709551616 + 6870075892466747315) * 18446744073709551616 + 18266040379549383662) 64) 9 s31Data
def s31States := dagTrace s31Mask s31StockWords 9 s31Data
def s31Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 4, 6, 5] 0 i.val)
def s31Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 4, 6, 5] 0 i.val)
def s31MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [17]), s31Move0Map, s31Move0Inverse)]
def s31Moves := dagMoves s31MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Autos : DagMovesOK s31Mask s31Goal 128 s31Moves := dagMovesOfCheck (by decide +kernel)
def s31Check := dagCheckNode s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) 176 s31States s31Moves s31Links s31Sample s31Tags
def s31RootAt (token : Nat) : Bool :=
  let s := rootState s31StockWords 9 token
  !dagAllowedRoot s31Witnesses s.2.1 || dagLocal s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) s ||
  dagRef 176 s31States s31Moves s31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RootBlock0 : treeBlock 0 64 s31RootAt = true := by decide +kernel
theorem s31Roots : dagCheckRoots s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) s31Witnesses (dagRef 176 s31States s31Moves s31Links 0) s31StockWords 9 = true := s31RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block0 : treeBlock 0 16 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block16 : treeBlock 16 16 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block32 : treeBlock 32 16 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block48 : treeBlock 48 16 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block64 : treeBlock 64 16 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block80 : treeBlock 80 16 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block96 : treeBlock 96 16 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block112 : treeBlock 112 16 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block128 : treeBlock 128 16 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block144 : treeBlock 144 16 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block160 : treeBlock 160 16 s31Check = true := by decide +kernel
theorem s31Blocks : treeBlock 0 176 s31Check = true := (@treeBlock_merge 0 80 96 s31Check (@treeBlock_merge 0 32 48 s31Check (@treeBlock_merge 0 16 16 s31Check s31Block0 s31Block16) (@treeBlock_merge 32 16 32 s31Check s31Block32 (@treeBlock_merge 48 16 16 s31Check s31Block48 s31Block64))) (@treeBlock_merge 80 48 48 s31Check (@treeBlock_merge 80 16 32 s31Check s31Block80 (@treeBlock_merge 96 16 16 s31Check s31Block96 s31Block112)) (@treeBlock_merge 128 16 32 s31Check s31Block128 (@treeBlock_merge 144 16 16 s31Check s31Block144 s31Block160))))
theorem s31Known : Known s31Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s30Stock) s29Stock) s28Stock) s27Stock) s26Stock) s13Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 10 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s32Mask : Nat := 0xf0f0f0f00000000
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [0, 1, 3, 4]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 5, s32Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [8, 0, 20, 10, 15]) s6Stock (by decide +kernel)
def s33Mask : Nat := (1085102592318504960 * 18446744073709551616 + 1085102592318504960)
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [0, 1, 3, 4, 6]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 6, s33Goal)
def s33Witnesses := unpackWitnesses s33StockWords [17443, 279075, 541225, 803890, 1077368]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 6 := by
  apply essentialLift (witnesses := s33Witnesses) (cut := s32Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s32StockWords) (by decide +kernel)
  · exact s32Stock
  · decide +kernel
def s34Mask : Nat := (252645135 * 18446744073709551616 + 0)
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [0, 1, 3, 4]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 5, s34Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34StockWords s34Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [8, 0, 20, 10, 15, 6, 7]) s6Stock (by decide +kernel)
def s35Mask : Nat := (252645135 * 18446744073709551616 + 252645135)
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 1, 3, 4, 6]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 6, s35Goal)
def s35Witnesses := unpackWitnesses s35StockWords [4105, 270354, 524809, 787474, 1050179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35StockWords s35Goal 6 := by
  apply essentialLift (witnesses := s35Witnesses) (cut := s34Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s34StockWords) (by decide +kernel)
  · exact s34Stock
  · decide +kernel
def s36Mask : Nat := (1085102592571150095 * 18446744073709551616 + 0)
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [0, 1, 3, 4, 5]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 6, s36Goal)
def s36Witnesses := unpackWitnesses s36StockWords [33859, 295491, 557641, 820306, 1093752]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36StockWords s36Goal 6 := by
  apply essentialLift (witnesses := s36Witnesses) (cut := s34Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s34StockWords) (by decide +kernel)
  · exact s34Stock
  · decide +kernel
def s37Mask : Nat := 0xf0f0f0f0f0f0f0f
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [0, 1, 3, 4, 5]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 6, s37Goal)
def s37Witnesses := unpackWitnesses s37StockWords [4105, 270354, 524809, 787474, 1050147]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37StockWords s37Goal 6 := by
  apply essentialLift (witnesses := s37Witnesses) (cut := s32Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s32StockWords) (by decide +kernel)
  · exact s32Stock
  · decide +kernel
def s38Mask : Nat := (1085102592571150095 * 18446744073709551616 + 1085102592571150095)
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [0, 1, 3, 4, 5, 6]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 10, s38Goal)
def s38Cuts : List (Nat × List Nat × Nat × Nat) := [s33Fact, s35Fact, s36Fact, s37Fact, s34Fact, s32Fact]
def s38Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s38Sample : (Nat × Nat) := ((((((((((((((((((324332016371240070 * 18446744073709551616 + 218710459791163616) * 18446744073709551616 + 2739052275281441729) * 18446744073709551616 + 6923732528121848336) * 18446744073709551616 + 10972112716600574753) * 18446744073709551616 + 1211574352876477071) * 18446744073709551616 + 505478106713693340) * 18446744073709551616 + 5216333136386089513) * 18446744073709551616 + 1769180881356345953) * 18446744073709551616 + 1263416268842189876) * 18446744073709551616 + 5335802722432094220) * 18446744073709551616 + 10838529993049838105) * 18446744073709551616 + 344035081826280320) * 18446744073709551616 + 6388483855444116291) * 18446744073709551616 + 9374674536652445829) * 18446744073709551616 + 7395570470241832078) * 18446744073709551616 + 947746420728942901) * 18446744073709551616 + 10991359327350043754), 64)
def s38Witnesses := unpackWitnesses s38StockWords [4105, 270354, 524809, 787474, 1050147, 1312323]
def s38Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((195990938235456 * 18446744073709551616 + 12844462128198890048) * 18446744073709551616 + 12844462128198890048) * 18446744073709551616 + 12844461857603498242) * 18446744073709551616 + 12736655562826100928) * 18446744073709551616 + 12736374087849390272) * 18446744073709551616 + 12736374087849390272) * 18446744073709551616 + 12736374087849390272) * 18446744073709551616 + 12736374087849390272) * 18446744073709551616 + 12700907149837119170) * 18446744073709551616 + 12592256700708466114) * 18446744073709551616 + 12520198007142132930) * 18446744073709551616 + 12448139313584057536) * 18446744073709551616 + 12448139313584057536) * 18446744073709551616 + 12448139313584057536) * 18446744073709551616 + 12448139313584057536) * 18446744073709551616 + 12448139313584057536) * 18446744073709551616 + 12448139313584057536) * 18446744073709551616 + 12448139313579928641) * 18446744073709551616 + 12394376768386018304) * 18446744073709551616 + 12394095022822173632) * 18446744073709551616 + 12376080620017724352) * 18446744073709551616 + 12358347421602851712) * 18446744073709551616 + 12358065946626141056) * 18446744073709551616 + 12340332748211268416) * 18446744073709551616 + 12340051273234557760) * 18446744073709551616 + 12340051273234557760) * 18446744073709551616 + 12340051273234557760) * 18446744073709551616 + 12340051273234557760) * 18446744073709551616 + 12340051273234557760) * 18446744073709551616 + 12340051273234557760) * 18446744073709551616 + 12340051273234557760) * 18446744073709551616 + 12340051273234557760) * 18446744073709551616 + 12340051273234557760) * 18446744073709551616 + 12340051273234557760) * 18446744073709551616 + 12340051273234557760) * 18446744073709551616 + 12304582711707740226) * 18446744073709551616 + 12052942398876067585) * 18446744073709551616 + 12033801825577641665) * 18446744073709551616 + 12015787152186058369) * 18446744073709551616 + 11997772478794475073) * 18446744073709551616 + 11979757805402891840) * 18446744073709551616 + 11979757534811628992) * 18446744073709551616 + 11943728458619725185) * 18446744073709551616 + 11907980586792625152) * 18446744073709551616 + 11817625744853869121) * 18446744073709551616 + 11673789020948897920) * 18446744073709551616 + 11565420317396476032) * 18446744073709551616 + 11459021126898982528) * 18446744073709551616 + 11314903198600305666) * 18446744073709551616 + 11205688717153179654) * 18446744073709551616 + 10952919798559839872) * 18446744073709551616 + 10809366173121352578) * 18446744073709551616 + 10628656218673222017) * 18446744073709551616 + 10342674055978847619) * 18446744073709551616 + 10178569776524200642) * 18446744073709551616 + 9962677335490726273) * 18446744073709551616 + 9819404373296449600) * 18446744073709551616 + 9817996457234499141) * 18446744073709551616 + 9656146412865357186) * 18446744073709551616 + 9619835049914696704) * 18446744073709551616 + 9494013269967798466) * 18446744073709551616 + 9277556255478742597) * 18446744073709551616 + 9079676052540259073) * 18446744073709551616 + 8845485298449676162) * 18446744073709551616 + 8611013881172686593) * 18446744073709551616 + 8574984263806514880) * 18446744073709551616 + 8539236662583064065) * 18446744073709551616 + 8502925840827315712) * 18446744073709551616 + 8467458902806786946) * 18446744073709551616 + 8287311627733201408) * 18446744073709551616 + 8214691066561982976) * 18446744073709551616 + 8196957597555847425) * 18446744073709551616 + 8142631020059979712) * 18446744073709551616 + 8052557382514929216) * 18446744073709551616 + 7944470965688233158) * 18446744073709551616 + 7800915987326462532) * 18446744073709551616 + 7585302856589141830) * 18446744073709551616 + 7440060110723901248) * 18446744073709551616 + 7440060110711514563) * 18446744073709551616 + 7331970987988705353) * 18446744073709551616 + 6864710509141841098) * 18446744073709551616 + 5840972244629929386) * 18446744073709551616 + 4236541495195938065) * 18446744073709551616 + 2941169531517606543) * 18446744073709551616 + 1537146847962464257) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((2796604 * 18446744073709551616 + 3035496700668291628) * 18446744073709551616 + 4335425132727910442) * 18446744073709551616 + 6935589469075161152) * 18446744073709551616 + 12213819544963131840) * 18446744073709551616 + 3758817114570372138) * 18446744073709551616 + 7799155148527905852) * 18446744073709551616 + 3028160756068428169) * 18446744073709551616 + 3470529546634539049) * 18446744073709551616 + 9234676528890593296) * 18446744073709551616 + 2992131956799711552) * 18446744073709551616 + 2605630662012581032) * 18446744073709551616 + 2966790398752129853) * 18446744073709551616 + 12169629562268035328) * 18446744073709551616 + 4407018754089682984) * 18446744073709551616 + 17027029123067285316) * 18446744073709551616 + 2885743703520713702) * 18446744073709551616 + 2317278154160943139) * 18446744073709551616 + 13849730514575450928) * 18446744073709551616 + 2900335924753475631) * 18446744073709551616 + 5487652931352934555) * 18446744073709551616 + 14495991700915822600) * 18446744073709551616 + 7489279643597970313) * 18446744073709551616 + 3178281436606305305) * 18446744073709551616 + 2308138580249649228) * 18446744073709551616 + 7461418017339746150) * 18446744073709551616 + 3487827132241952807) * 18446744073709551616 + 2313767228910511648) * 18446744073709551616 + 11980473977187608064) * 18446744073709551616 + 3539196023430662182) * 18446744073709551616 + 16806350692349822496) * 18446744073709551616 + 11971466777395996128) * 18446744073709551616 + 3539160839052281894) * 18446744073709551616 + 9240302056183848976) * 18446744073709551616 + 2712095122995291727) * 18446744073709551616 + 5198891456684641317) * 18446744073709551616 + 14678545865763132) * 18446744073709551616 + 2693236298431604169) * 18446744073709551616 + 3181131368805643675) * 18446744073709551616 + 2527686385999904776) * 18446744073709551616 + 2686727190768264451) * 18446744073709551616 + 3862684490453234973) * 18446744073709551616 + 6919820586975962684) * 18446744073709551616 + 2652418026178880355) * 18446744073709551616 + 4333704379734827169) * 18446744073709551616 + 9450129143436754952) * 18446744073709551616 + 2639153518872388716) * 18446744073709551616 + 5198398875450814499) * 18446744073709551616 + 445966641900309564) * 18446744073709551616 + 2540927544974402607) * 18446744073709551616 + 4910098113375054880) * 18446744073709551616 + 443925509569602341) * 18446744073709551616 + 11115750420604527561) * 18446744073709551616 + 3486819962351008802) * 18446744073709551616 + 16586796461080144968) * 18446744073709551616 + 2552481211011309088) * 18446744073709551616 + 1180839496995584035) * 18446744073709551616 + 660941617093591828) * 18446744073709551616 + 2395944270353800448) * 18446744073709551616 + 604189663040847970) * 18446744073709551616 + 7155131717662163020) * 18446744073709551616 + 2468043113261441673) * 18446744073709551616 + 3180216577085871138) * 18446744073709551616 + 4623258241011420232) * 18446744073709551616 + 2453402014479557132) * 18446744073709551616 + 4044731783695242273) * 18446744073709551616 + 2312911494727197488) * 18446744073709551616 + 7046242401945133123) * 18446744073709551616 + 4620485583408679968) * 18446744073709551616 + 16375122480976732176) * 18446744073709551616 + 2341916202291175619) * 18446744073709551616 + 4620661555703523425) * 18446744073709551616 + 9892193454822353200) * 18446744073709551616 + 6962648726926008256) * 18446744073709551616 + 3756357438157099105) * 18446744073709551616 + 2974664014864384076) * 18446744073709551616 + 2332921916875874537) * 18446744073709551616 + 3179759178212384154) * 18446744073709551616 + 14056891810586854960) * 18446744073709551616 + 6944634327342784352) * 18446744073709551616 + 2044721384844441632) * 18446744073709551616 + 2966781465311831584) * 18446744073709551616 + 2288705585632517248) * 18446744073709551616 + 585362519204304991) * 18446744073709551616 + 9244798770776858676) * 18446744073709551616 + 6867782857976717097) * 18446744073709551616 + 3179266596973777950) * 18446744073709551616 + 13846913677084352520) * 18446744073709551616 + 2197809525176147529) * 18446744073709551616 + 3503276163812503582) * 18446744073709551616 + 4536585582141492) * 18446744073709551616 + 2148014839459224963) * 18446744073709551616 + 5484648997761861661) * 18446744073709551616 + 5493297695338332976) * 18446744073709551616 + 6693277158158130377) * 18446744073709551616 + 5196249331168136220) * 18446744073709551616 + 11763433576532304668) * 18446744073709551616 + 2037368778788445196) * 18446744073709551616 + 4331353761184171035) * 18446744073709551616 + 14715542195836413472) * 18446744073709551616 + 1801449041360591820) * 18446744073709551616 + 4042975915146616985) * 18446744073709551616 + 2527672778792611652) * 18446744073709551616 + 1994030425934928326) * 18446744073709551616 + 2312918452857210907) * 18446744073709551616 + 8018689137888142156) * 18446744073709551616 + 1946443834930502380) * 18446744073709551616 + 4349003121813569562) * 18446744073709551616 + 11756675964583176520) * 18446744073709551616 + 1903118401135450656) * 18446744073709551616 + 2619409758658183257) * 18446744073709551616 + 17240933775833680172) * 18446744073709551616 + 1857207737890642176) * 18446744073709551616 + 601694853828852761) * 18446744073709551616 + 9669326670092918848) * 18446744073709551616 + 1819498887743543590) * 18446744073709551616 + 2348912065504086040) * 18446744073709551616 + 12410962800855542060) * 18446744073709551616 + 1794201855662790851) * 18446744073709551616 + 5298066133985806598) * 18446744073709551616 + 9225650977851869493) * 18446744073709551616 + 10721148871774639302) * 18446744073709551616 + 2348736287212770328) * 18446744073709551616 + 6932454210937334840) * 18446744073709551616 + 1488770107036403267) * 18446744073709551616 + 1447994436197562772) * 18446744073709551616 + 10103851229791045939) * 18446744073709551616 + 1605864308358286790) * 18446744073709551616 + 4002756909227977615) * 18446744073709551616 + 443473335427671584) * 18446744073709551616 + 1207869662683139523) * 18446744073709551616 + 3102033631422652169) * 18446744073709551616 + 9447154139865162516) * 18446744073709551616 + 189160084213700553) * 18446744073709551616 + 3572596042507890966) * 18446744073709551616 + 2747222174892835613) * 18446744073709551616 + 9656584118791374208) * 18446744073709551616 + 583159258800732183) * 18446744073709551616 + 12196053494546269750) * 18446744073709551616 + 1685223146444295264) * 18446744073709551616 + 2672675397256087639) * 18446744073709551616 + 3625423191806512184) * 18446744073709551616 + 10802214206769075878) * 18446744073709551616 + 2672294981397591446) * 18446744073709551616 + 16371024051206177556) * 18446744073709551616 + 954821493369409440) * 18446744073709551616 + 2955839134999138326) * 18446744073709551616 + 14935226968622672182) * 18446744073709551616 + 1632894707584210566) * 18446744073709551616 + 2345323386208722314) * 18446744073709551616 + 16364257106734104613) * 18446744073709551616 + 1612320599145252128) * 18446744073709551616 + 600758104225694868) * 18446744073709551616 + 3186391471772535114) * 18446744073709551616 + 1596880205291329001) * 18446744073709551616 + 3897242271563000206) * 18446744073709551616 + 16583808288849453865) * 18446744073709551616 + 874583456096720288) * 18446744073709551616 + 3897162005154373141) * 18446744073709551616 + 4619027595308367886) * 18446744073709551616 + 6102172249593484524) * 18446744073709551616 + 4833712871377221908) * 18446744073709551616 + 10103918575083604287) * 18446744073709551616 + 1470767313580135465) * 18446744073709551616 + 3248231319356195793) * 18446744073709551616 + 16591140657411778099) * 18446744073709551616 + 10206893488027961478) * 18446744073709551616 + 2415519432901346129) * 18446744073709551616 + 14068983703385785139) * 18446744073709551616 + 1117784474921667107) * 18446744073709551616 + 2236427657722139908) * 18446744073709551616 + 16362795568811196479) * 18446744073709551616 + 1432205239472296864) * 18446744073709551616 + 3103965473505550099) * 18446744073709551616 + 4619306871278469135) * 18446744073709551616 + 1360096994345358031) * 18446744073709551616 + 5193399400080682002) * 18446744073709551616 + 7367064658312832544) * 18446744073709551616 + 1297948813330318531) * 18446744073709551616 + 1446077903442806801) * 18446744073709551616 + 17021374347372242497) * 18446744073709551616 + 9558362518729066531) * 18446744073709551616 + 1446042835185841681) * 18446744073709551616 + 2320498400406069278) * 18446744073709551616 + 5823805301270532268) * 18446744073709551616 + 5282876604050849040) * 18446744073709551616 + 10104969720899848526) * 18446744073709551616 + 1173541815084387654) * 18446744073709551616 + 3823562895722426639) * 18446744073709551616 + 14280931624719713824) * 18446744073709551616 + 9944850742369193795) * 18446744073709551616 + 3535082923923547524) * 18446744073709551616 + 4833504381071425573) * 18446744073709551616 + 855712557842958336) * 18446744073709551616 + 598717410522907662) * 18446744073709551616 + 17021371048844863008) * 18446744073709551616 + 1054746173693560803) * 18446744073709551616 + 1463212814083574798) * 18446744073709551616 + 6935840570242637866) * 18446744073709551616 + 783668176735865056) * 18446744073709551616 + 1877402945953353741) * 18446744073709551616 + 14935077297597548873) * 18446744073709551616 + 5578068836449324393) * 18446744073709551616 + 4327195313470779917) * 18446744073709551616 + 660917427836158761) * 18446744073709551616 + 919619999978752960) * 18446744073709551616 + 1876769699094595660) * 18446744073709551616 + 12848783683788508216) * 18446744073709551616 + 5506013436602879049) * 18446744073709551616 + 3606302670773954948) * 18446744073709551616 + 7358894861615612714) * 18446744073709551616 + 838559075378268067) * 18446744073709551616 + 1462403573477297163) * 18446744073709551616 + 9241680418360213558) * 18446744073709551616 + 801699055036271328) * 18446744073709551616 + 3605905686923320586) * 18446744073709551616 + 9231263094805258248) * 18446744073709551616 + 5355430912106727980) * 18446744073709551616 + 4038085287162033801) * 18446744073709551616 + 16587331399150331430) * 18446744073709551616 + 704286167250143107) * 18446744073709551616 + 1443861311638212105) * 18446744073709551616 + 2309510430387180112) * 18446744073709551616 + 688844625027795305) * 18446744073709551616 + 3209173392312115209) * 18446744073709551616 + 4838705633576952605) * 18446744073709551616 + 532291759606499552) * 18446744073709551616 + 3605413157224326664) * 18446744073709551616 + 13837389785779973956) * 18446744073709551616 + 615928857818334214) * 18446744073709551616 + 2326183211033643528) * 18446744073709551616 + 4846445096461665078) * 18446744073709551616 + 568352986899285923) * 18446744073709551616 + 2740303063274428935) * 18446744073709551616 + 4626893502029430826) * 18446744073709551616 + 495437769445607072) * 18446744073709551616 + 1893287852304712710) * 18446744073709551616 + 10106929050733136953) * 18446744073709551616 + 444792336657106409) * 18446744073709551616 + 4541327406176744197) * 18446744073709551616 + 14496248999725860419) * 18446744073709551616 + 5000753729200653670) * 18446744073709551616 + 3676421821401802501) * 18446744073709551616 + 441639624889385795) * 18446744073709551616 + 4945866105470518435) * 18446744073709551616 + 3676207416621606660) * 18446744073709551616 + 4836589073642816277) * 18446744073709551616 + 280089883048100768) * 18446744073709551616 + 4540684191836156675) * 18446744073709551616 + 9235479172359602207) * 18446744073709551616 + 225209681068622560) * 18446744073709551616 + 1081638005453621314) * 18446744073709551616 + 5712044473161256003) * 18446744073709551616 + 174583764661895724) * 18446744073709551616 + 4089841598226579330) * 18446744073709551616 + 664142308651927853) * 18446744073709551616 + 9325033165531857382) * 18446744073709551616 + 4540198207667712769) * 18446744073709551616 + 14279508856638899745) * 18446744073709551616 + 100804056091705635) * 18446744073709551616 + 4576012602053964672) * 18446744073709551616 + 14063475699625296671) * 18446744073709551616 + 9287297094263341091) * 18446744073709551616 + 1459518411844370177) * 18446744073709551616 + 4627168379952758827) * 18446744073709551616 + 63093278959927456) * 18446744073709551616 + 1945695858123083520) * 18446744073709551616 + 4614219430790955071) 16 6 13 9 2 7
def s38Data : (Nat → Nat × Nat) := fun i => decodeNode 9 21 ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((210 * 18446744073709551616 + 10630769444233070980) * 18446744073709551616 + 13190803118447444937) * 18446744073709551616 + 5629018054459442704) * 18446744073709551616 + 7360147883659365656) * 18446744073709551616 + 16175459560094637617) * 18446744073709551616 + 58970270538608727) * 18446744073709551616 + 36793864190593189) * 18446744073709551616 + 14088684207018684735) * 18446744073709551616 + 9766590362087981684) * 18446744073709551616 + 509960711016989851) * 18446744073709551616 + 1163332922548652320) * 18446744073709551616 + 1173322127807287774) * 18446744073709551616 + 10416143985022477080) * 18446744073709551616 + 9302297905299015241) * 18446744073709551616 + 7073334297539283459) * 18446744073709551616 + 6077506685958686723) * 18446744073709551616 + 9821291138900952846) * 18446744073709551616 + 1149078159061417112) * 18446744073709551616 + 2283589967710510140) * 18446744073709551616 + 4481505985123275352) * 18446744073709551616 + 8818615218845155632) * 18446744073709551616 + 16799982651514126665) * 18446744073709551616 + 14921003601243157251) * 18446744073709551616 + 6673800286199031686) * 18446744073709551616 + 1815004085691240203) * 18446744073709551616 + 13877945136658452503) * 18446744073709551616 + 897545386392043565) * 18446744073709551616 + 7044023764680199257) * 18446744073709551616 + 7062428779913703600) * 18446744073709551616 + 577973904369369430) * 18446744073709551616 + 5407323694918877864) * 18446744073709551616 + 1519191061422277952) * 18446744073709551616 + 1741285025485949376) * 18446744073709551616 + 5208698027235348696) * 18446744073709551616 + 17331656232229151073) * 18446744073709551616 + 16214520000048808244) * 18446744073709551616 + 145414878683757670) * 18446744073709551616 + 9503470558981970954) * 18446744073709551616 + 495000362260993564) * 18446744073709551616 + 842419769444568904) * 18446744073709551616 + 1425917721199298128) * 18446744073709551616 + 2793288578422607008) * 18446744073709551616 + 5188712234247899520) * 18446744073709551616 + 10090601278383244161) * 18446744073709551616 + 220685284943250945) * 18446744073709551616 + 10394321139485739010) * 18446744073709551616 + 13839586276089013381) * 18446744073709551616 + 9020754887197078794) * 18446744073709551616 + 8800115376154638865) * 18446744073709551616 + 274875847576716320) * 18446744073709551616 + 14321731713238100035) * 18446744073709551616 + 15060591789075533951) * 18446744073709551616 + 11674355889997086944) * 18446744073709551616 + 2091774830705672626) * 18446744073709551616 + 8938962877748413248) * 18446744073709551616 + 15571765537026213504) * 18446744073709551616 + 15002621213461450180) * 18446744073709551616 + 3487509609766459783) * 18446744073709551616 + 56636970462884427) * 18446744073709551616 + 4724935767685619737) * 18446744073709551616 + 9439734038129590303) * 18446744073709551616 + 432583264977387550) * 18446744073709551616 + 864849903262819572) * 18446744073709551616 + 1667880757206823392) * 18446744073709551616 + 3280873868185289600) * 18446744073709551616 + 6095062001914243104) * 18446744073709551616 + 11550612649107000577) * 18446744073709551616 + 4635340919646167554) * 18446744073709551616 + 8139151899264563204) * 18446744073709551616 + 14560179698872902665) * 18446744073709551616 + 7138287975872898066) * 18446744073709551616 + 14123450274468694052) * 18446744073709551616 + 14700099412697514052) * 18446744073709551616 + 10809216177770242176) * 18446744073709551616 + 4684871711932973312) * 18446744073709551616 + 4325707993046974960) * 18446744073709551616 + 16145166759328744393) * 18446744073709551616 + 12690664916682016610) * 18446744073709551616 + 16205160666631559) * 18446744073709551616 + 29623056394623563) * 18446744073709551616 + 57511081834197397) * 18446744073709551616 + 111644462360322112) * 18446744073709551616 + 216647874438545512) * 18446744073709551616 + 433225379939975284) * 18446744073709551616 + 865676703324928544) * 18446744073709551616 + 1606378432231727712) * 18446744073709551616 + 3102981521272465536) * 18446744073709551616 + 5272591570947852096) * 18446744073709551616 + 9247020343147627521) * 18446744073709551616 + 4400025112346700801) * 18446744073709551616 + 11101387166820232195) * 18446744073709551616 + 3683972622943295494) * 18446744073709551616 + 7187801192070754316) * 18446744073709551616 + 900825839418105880) * 18446744073709551616 + 1081075463604428844) * 18446744073709551616 + 4540017411172991058) * 18446744073709551616 + 7927060128838615204) * 18446744073709551616 + 12683481116598010161) * 18446744073709551616 + 6343753009134174818) * 18446744073709551616 + 4956051024381029) * 18446744073709551616 + 6927423537493313734) * 18446744073709551616 + 13854807492556492827) * 18446744073709551616 + 9259625151515861031) * 18446744073709551616 + 72330307394617382) * 18446744073709551616 + 144379139661529120) * 18446744073709551616 + 398674241454662088) * 18446744073709551616 + 508343998763590448) * 18446744073709551616 + 798685626991035424) * 18446744073709551616 + 1594274825227209920) * 18446744073709551616 + 2330050967191949184) * 18446744073709551616 + 4642087525136994048) * 18446744073709551616 + 9243642641816518144) i
def s38Tags := dagTraceTags s38Mask 64 (dagTagBases s38StockWords (((((9323847831567487 * 18446744073709551616 + 181586251853299149) * 18446744073709551616 + 730397329743757526) * 18446744073709551616 + 448313935101122211) * 18446744073709551616 + 8167588530224807721) * 18446744073709551616 + 12809997114681589844) (((((1306342333745214334 * 18446744073709551616 + 2496427647028763976) * 18446744073709551616 + 5416422532285055123) * 18446744073709551616 + 9690901591880587007) * 18446744073709551616 + 8780676214948622123) * 18446744073709551616 + 13103153743153479676) 64) 9 s38Data
def s38States := dagTrace s38Mask s38StockWords 9 s38Data
def s38Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 4, 6, 5] 0 i.val)
def s38Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 4, 6, 5] 0 i.val)
def s38Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 4, 3, 5, 6] 0 i.val)
def s38Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 4, 3, 5, 6] 0 i.val)
def s38Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 4, 3, 6, 5] 0 i.val)
def s38Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 4, 3, 6, 5] 0 i.val)
def s38MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [17]), s38Move0Map, s38Move0Inverse), ((moveSchedule moveStages [8, 10]), s38Move1Map, s38Move1Inverse), ((moveSchedule moveStages [8, 10, 17]), s38Move2Map, s38Move2Inverse)]
def s38Moves := dagMoves s38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Autos : DagMovesOK s38Mask s38Goal 128 s38Moves := dagMovesOfCheck (by decide +kernel)
def s38Check := dagCheckNode s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) 342 s38States s38Moves s38Links s38Sample s38Tags
def s38RootAt (token : Nat) : Bool :=
  let s := rootState s38StockWords 9 token
  !dagAllowedRoot s38Witnesses s.2.1 || dagLocal s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) s ||
  dagRef 342 s38States s38Moves s38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38RootBlock0 : treeBlock 0 64 s38RootAt = true := by decide +kernel
theorem s38Roots : dagCheckRoots s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) s38Witnesses (dagRef 342 s38States s38Moves s38Links 0) s38StockWords 9 = true := s38RootBlock0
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
theorem s38Block48 : treeBlock 48 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block64 : treeBlock 64 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block80 : treeBlock 80 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block96 : treeBlock 96 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block112 : treeBlock 112 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block128 : treeBlock 128 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block144 : treeBlock 144 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block160 : treeBlock 160 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block176 : treeBlock 176 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block192 : treeBlock 192 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block208 : treeBlock 208 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block224 : treeBlock 224 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block240 : treeBlock 240 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block256 : treeBlock 256 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block272 : treeBlock 272 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block288 : treeBlock 288 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block304 : treeBlock 304 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block320 : treeBlock 320 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block336 : treeBlock 336 6 s38Check = true := by decide +kernel
theorem s38Blocks : treeBlock 0 342 s38Check = true := (@treeBlock_merge 0 176 166 s38Check (@treeBlock_merge 0 80 96 s38Check (@treeBlock_merge 0 32 48 s38Check (@treeBlock_merge 0 16 16 s38Check s38Block0 s38Block16) (@treeBlock_merge 32 16 32 s38Check s38Block32 (@treeBlock_merge 48 16 16 s38Check s38Block48 s38Block64))) (@treeBlock_merge 80 48 48 s38Check (@treeBlock_merge 80 16 32 s38Check s38Block80 (@treeBlock_merge 96 16 16 s38Check s38Block96 s38Block112)) (@treeBlock_merge 128 16 32 s38Check s38Block128 (@treeBlock_merge 144 16 16 s38Check s38Block144 s38Block160)))) (@treeBlock_merge 176 80 86 s38Check (@treeBlock_merge 176 32 48 s38Check (@treeBlock_merge 176 16 16 s38Check s38Block176 s38Block192) (@treeBlock_merge 208 16 32 s38Check s38Block208 (@treeBlock_merge 224 16 16 s38Check s38Block224 s38Block240))) (@treeBlock_merge 256 48 38 s38Check (@treeBlock_merge 256 16 32 s38Check s38Block256 (@treeBlock_merge 272 16 16 s38Check s38Block272 s38Block288)) (@treeBlock_merge 304 16 22 s38Check s38Block304 (@treeBlock_merge 320 16 6 s38Check s38Block320 s38Block336)))))
theorem s38Known : Known s38Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s32Stock) s34Stock) s37Stock) s36Stock) s35Stock) s33Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38StockWords s38Goal 10 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s39Mask : Nat := (71777214294589695 * 18446744073709551616 + 71777214294589695)
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [0, 1, 2, 4, 5, 6]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 10, s39Goal)
def s39Witnesses := unpackWitnesses s39StockWords [10261, 270354, 533013, 787474, 1050147, 1312323]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39StockWords s39Goal 10 := by
  apply essentialLift (witnesses := s39Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact s9Stock
  · decide +kernel
def s40Mask : Nat := (4294967295 * 18446744073709551616 + 0)
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [0, 1, 2, 3, 4]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 8, s40Goal)
def s40Witnesses := unpackWitnesses s40StockWords [33859, 295491, 557637, 819785, 1082450]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40StockWords s40Goal 8 := by
  apply essentialLift (witnesses := s40Witnesses) (cut := s14Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s14StockWords) (by decide +kernel)
  · exact s14Stock
  · decide +kernel
def s41Mask : Nat := (6148914691236517205 * 18446744073709551616 + 0)
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [1, 2, 3, 4, 5]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 8, s41Goal)
def s41Cuts : List (Nat × List Nat × Nat × Nat) := []
def s41Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s41Sample : (Nat × Nat) := (((((((((2959019454860695708 * 18446744073709551616 + 5343824465040191768) * 18446744073709551616 + 12413658980600300449) * 18446744073709551616 + 5822136428591515267) * 18446744073709551616 + 13934392815725972165) * 18446744073709551616 + 14092256675422344713) * 18446744073709551616 + 14250147131135112986) * 18446744073709551616 + 10324118561157302844) * 18446744073709551616 + 1336590539306873962), 32)
def s41Witnesses := unpackWitnesses s41StockWords [38990, 300110, 560206, 820306, 1083492]
def s41Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((1753202712780 * 18446744073709551616 + 1838366287756105779) * 18446744073709551616 + 459591571939023962) * 18446744073709551616 + 14362094715226305030) * 18446744073709551616 + 4631962116537053185) (((((((((((((((447 * 18446744073709551616 + 1020005267495984738) * 18446744073709551616 + 9457598544851067843) * 18446744073709551616 + 466223759640069440) * 18446744073709551616 + 4623513486489590936) * 18446744073709551616 + 1298165034014362375) * 18446744073709551616 + 12754443820188375216) * 18446744073709551616 + 16649275953292800615) * 18446744073709551616 + 741792981755246538) * 18446744073709551616 + 14299378165692468322) * 18446744073709551616 + 1255449455521667482) * 18446744073709551616 + 11757581845549317417) * 18446744073709551616 + 10205773943062145037) * 18446744073709551616 + 14159766379675124961) * 18446744073709551616 + 9258318972481253472) * 18446744073709551616 + 2163982097004363807) 11 5 12 5 2 6
def s41Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 ((((((1674261451 * 18446744073709551616 + 183067625210249672) * 18446744073709551616 + 10594441075508810434) * 18446744073709551616 + 7062261325216506385) * 18446744073709551616 + 7061929474613379761) * 18446744073709551616 + 175923995071283505) * 18446744073709551616 + 67836092165980656) i
def s41Tags := dagTraceTags s41Mask 32 (dagTagBases s41StockWords ((1941735 * 18446744073709551616 + 588686359880191449) * 18446744073709551616 + 7449049444194980059) ((1115664638 * 18446744073709551616 + 9921266474873163209) * 18446744073709551616 + 8606896434678099923) 32) 7 s41Data
def s41States := dagTrace s41Mask s41StockWords 7 s41Data
def s41Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)
def s41Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)
def s41Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 4, 5, 3, 1, 2, 6] 0 i.val)
def s41Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 4, 5, 3, 1, 2, 6] 0 i.val)
def s41Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 5, 4, 3, 2, 1, 6] 0 i.val)
def s41Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 5, 4, 3, 2, 1, 6] 0 i.val)
def s41MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [18, 21]), s41Move0Map, s41Move0Inverse), ((moveSchedule moveStages [22, 13]), s41Move1Map, s41Move1Inverse), ((moveSchedule moveStages [2, 5]), s41Move2Map, s41Move2Inverse)]
def s41Moves := dagMoves s41MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Autos : DagMovesOK s41Mask s41Goal 128 s41Moves := dagMovesOfCheck (by decide +kernel)
def s41Check := dagCheckNode s41Mask s41Goal s41Chart (dagKnownCloses s41Goal s41Cuts) 26 s41States s41Moves s41Links s41Sample s41Tags
def s41RootAt (token : Nat) : Bool :=
  let s := rootState s41StockWords 7 token
  !dagAllowedRoot s41Witnesses s.2.1 || dagLocal s41Mask s41Goal s41Chart (dagKnownCloses s41Goal s41Cuts) s ||
  dagRef 26 s41States s41Moves s41Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41RootBlock0 : treeBlock 0 32 s41RootAt = true := by decide +kernel
theorem s41Roots : dagCheckRoots s41Mask s41Goal s41Chart (dagKnownCloses s41Goal s41Cuts) s41Witnesses (dagRef 26 s41States s41Moves s41Links 0) s41StockWords 7 = true := s41RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block0 : treeBlock 0 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block16 : treeBlock 16 10 s41Check = true := by decide +kernel
theorem s41Blocks : treeBlock 0 26 s41Check = true := (@treeBlock_merge 0 16 10 s41Check s41Block0 s41Block16)
theorem s41Known : Known s41Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41StockWords s41Goal 8 := by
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
    exact False.elim h
def s42Mask : Nat := 0xffffffff
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [0, 1, 2, 3, 4]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 8, s42Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42StockWords s42Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [8, 0, 9, 5, 23]) s41Stock (by decide +kernel)
def s43Mask : Nat := (3435973836 * 18446744073709551616 + 3435973836)
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [0, 2, 3, 4, 6]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 6, s43Goal)
def s43Witnesses := unpackWitnesses s43StockWords [5131, 267278, 525835, 787474, 1050179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43StockWords s43Goal 6 := by
  apply essentialLift (witnesses := s43Witnesses) (cut := s23Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s23StockWords) (by decide +kernel)
  · exact s23Stock
  · decide +kernel
def s44Mask : Nat := (15728880 * 18446744073709551616 + 15728880)
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [0, 1, 4, 6]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 5, s44Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44StockWords s44Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [8, 1, 20, 9, 21, 10, 11, 6]) s6Stock (by decide +kernel)
def s45Mask : Nat := (4042322160 * 18446744073709551616 + 4042322160)
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [0, 1, 3, 4, 6]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45StockWords, 6, s45Goal)
def s45Witnesses := unpackWitnesses s45StockWords [6157, 268302, 526861, 789013, 1051205]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45StockWords s45Goal 6 := by
  apply essentialLift (witnesses := s45Witnesses) (cut := s44Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s44StockWords) (by decide +kernel)
  · exact s44Stock
  · decide +kernel
def s46Mask : Nat := (16711935 * 18446744073709551616 + 16711935)
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [0, 1, 2, 4, 6]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46StockWords, 6, s46Goal)
def s46Witnesses := unpackWitnesses s46StockWords [10261, 270354, 533013, 787474, 1050179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46StockWords s46Goal 6 := by
  apply essentialLift (witnesses := s46Witnesses) (cut := s44Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s44StockWords) (by decide +kernel)
  · exact s44Stock
  · decide +kernel
def s47Mask : Nat := (4294967295 * 18446744073709551616 + 4294967295)
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [0, 1, 2, 3, 4, 6]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 10, s47Goal)
def s47Cuts : List (Nat × List Nat × Nat × Nat) := [s15Fact, s40Fact, s42Fact, s43Fact, s45Fact, s35Fact, s46Fact, s44Fact]
def s47Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s47Sample : (Nat × Nat) := ((((((((((((((((((324332016388017170 * 18446744073709551616 + 586173020916197396) * 18446744073709551616 + 12272636176306810992) * 18446744073709551616 + 1735578032871137442) * 18446744073709551616 + 17397454040288299301) * 18446744073709551616 + 1209573516054959627) * 18446744073709551616 + 2671454199222119189) * 18446744073709551616 + 604714288835480097) * 18446744073709551616 + 10397304386589338694) * 18446744073709551616 + 941965235726063754) * 18446744073709551616 + 5055030004991299904) * 18446744073709551616 + 1587253916456739416) * 18446744073709551616 + 2922281072589366434) * 18446744073709551616 + 14510653095471940164) * 18446744073709551616 + 2481809513093697611) * 18446744073709551616 + 14232168051847400068) * 18446744073709551616 + 5270516312545301510) * 18446744073709551616 + 9731049278107816453), 64)
def s47Witnesses := unpackWitnesses s47StockWords [4105, 268302, 529422, 786953, 1049618, 1312323]
def s47Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((((((((((((((((((((((((((((973197326 * 18446744073709551616 + 9256027120369461255) * 18446744073709551616 + 4628013560184730627) * 18446744073709551616 + 11537378812785867139) * 18446744073709551616 + 14703795880509054144) * 18446744073709551616 + 16575269977109302880) * 18446744073709551616 + 8287634988554651440) * 18446744073709551616 + 4143817494277325720) * 18446744073709551616 + 2071908747138615238) * 18446744073709551616 + 1013715101294534881) * 18446744073709551616 + 506716813158912112) * 18446744073709551616 + 9476730443434231864) * 18446744073709551616 + 4738365221700860955) * 18446744073709551616 + 13969610656358577677) * 18446744073709551616 + 12712961806830720550) * 18446744073709551616 + 12697197292074166407) * 18446744073709551616 + 4069427546935063041) * 18446744073709551616 + 10240166178778273888) * 18446744073709551616 + 13843485466188979121) * 18446744073709551616 + 6738207577130733000) * 18446744073709551616 + 3333064201506325208) * 18446744073709551616 + 1639509334233465696) * 18446744073709551616 + 1936924451292946605) * 18446744073709551616 + 385245515456618580) * 18446744073709551616 + 765635029216084010) * 18446744073709551616 + 93496285465843732) * 18446744073709551616 + 13881788605804653241) * 18446744073709551616 + 199867197817453859) * 18446744073709551616 + 15050472383739866557) * 18446744073709551616 + 5271892479019945676) * 18446744073709551616 + 7246983989314355201) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((74 * 18446744073709551616 + 63702993898860690) * 18446744073709551616 + 3549874463135019242) * 18446744073709551616 + 14125849383969817161) * 18446744073709551616 + 10381415446516728963) * 18446744073709551616 + 1739485399197518051) * 18446744073709551616 + 1460856408961585612) * 18446744073709551616 + 6956429767446111040) * 18446744073709551616 + 4690822305842480408) * 18446744073709551616 + 11671080707008527616) * 18446744073709551616 + 9502599758033783811) * 18446744073709551616 + 2859794852764325066) * 18446744073709551616 + 1216007661754261518) * 18446744073709551616 + 2406242748901859336) * 18446744073709551616 + 4704434273968398352) * 18446744073709551616 + 9408797801000750241) * 18446744073709551616 + 1416252920692873) * 18446744073709551616 + 15853251146203149315) * 18446744073709551616 + 16831111845685700103) * 18446744073709551616 + 11753335860616071438) * 18446744073709551616 + 16595893900068196381) * 18446744073709551616 + 11025070434217762874) * 18446744073709551616 + 5287733421729933914) * 18446744073709551616 + 7062349666402980068) * 18446744073709551616 + 236175158669828497) * 18446744073709551616 + 9929324757552071185) * 18446744073709551616 + 10632801342623802131) * 18446744073709551616 + 1518443844856106464) * 18446744073709551616 + 2192746225702049292) * 18446744073709551616 + 5825975812130092594) * 18446744073709551616 + 98169953134977792) * 18446744073709551616 + 9417888874661729573) * 18446744073709551616 + 9693482731795207560) * 18446744073709551616 + 695338009011274125) * 18446744073709551616 + 10091533509128001836) * 18446744073709551616 + 3760788933563383824) * 18446744073709551616 + 6801001892119298080) * 18446744073709551616 + 14556937879150551489) * 18446744073709551616 + 10254005498523300707) * 18446744073709551616 + 578861261614319365) * 18446744073709551616 + 17954777704359627142) * 18446744073709551616 + 16587351375459916566) * 18446744073709551616 + 13855523426902027308) * 18446744073709551616 + 3555976227180003925) * 18446744073709551616 + 7062305664614046854) * 18446744073709551616 + 7197899111525820524) * 18446744073709551616 + 14198301883487089296) * 18446744073709551616 + 690300752973104374) * 18446744073709551616 + 3613911657006762374) * 18446744073709551616 + 7082808999717014400) * 18446744073709551616 + 2347716829695514264) * 18446744073709551616 + 11610297469670278657) * 18446744073709551616 + 13991725341326214754) * 18446744073709551616 + 9511629995290725134) * 18446744073709551616 + 588916295749163402) * 18446744073709551616 + 1135145133243882552) * 18446744073709551616 + 2182382067810520136) * 18446744073709551616 + 3891340219643752672) * 18446744073709551616 + 8153067243792177384) * 18446744073709551616 + 11872903278712062609) * 18446744073709551616 + 10958397537738000131) * 18446744073709551616 + 660929294305381765) * 18446744073709551616 + 11989756703934092042) * 18446744073709551616 + 10121930748786128403) * 18446744073709551616 + 9282088480076355620) * 18446744073709551616 + 7111495057304749122) * 18446744073709551616 + 14123854864867473528) * 18446744073709551616 + 14394531585337675993) * 18446744073709551616 + 9945778304156230016) * 18446744073709551616 + 2237023306597581472) * 18446744073709551616 + 2167518745349981336) * 18446744073709551616 + 12403692794481280945) * 18446744073709551616 + 15985531763428401) * 18446744073709551616 + 17319029433869537890) * 18446744073709551616 + 9259448127926573063) * 18446744073709551616 + 13880153442383566855) * 18446744073709551616 + 9259440424899051583) 13 5 12 8 1 6
def s47Data : (Nat → Nat × Nat) := fun i => decodeNode 8 20 ((((((((((((((((((((((((((((((((((((((((((((((26382549894 * 18446744073709551616 + 15438436910026338389) * 18446744073709551616 + 10575848512266765497) * 18446744073709551616 + 3479808636267809073) * 18446744073709551616 + 4938531535021418800) * 18446744073709551616 + 4725054395115307587) * 18446744073709551616 + 16801869392580186420) * 18446744073709551616 + 7134532216686805731) * 18446744073709551616 + 2030722122331728995) * 18446744073709551616 + 195383401786811968) * 18446744073709551616 + 2635382214054666753) * 18446744073709551616 + 13842399498200947476) * 18446744073709551616 + 67909347438694710) * 18446744073709551616 + 4616754565858726034) * 18446744073709551616 + 13904336148401025041) * 18446744073709551616 + 1009458173247787872) * 18446744073709551616 + 14066443684854642699) * 18446744073709551616 + 10574652251121541296) * 18446744073709551616 + 3894207542849243794) * 18446744073709551616 + 13881830225017349665) * 18446744073709551616 + 748161176013767152) * 18446744073709551616 + 11534574905418394633) * 18446744073709551616 + 7142874142069620883) * 18446744073709551616 + 3533409536115214387) * 18446744073709551616 + 5800706723199090716) * 18446744073709551616 + 617838068422357312) * 18446744073709551616 + 8950911277381921030) * 18446744073709551616 + 243300053366833241) * 18446744073709551616 + 3172050365648733635) * 18446744073709551616 + 9243968107490329373) * 18446744073709551616 + 289180629764145792) * 18446744073709551616 + 4613943055957437443) * 18446744073709551616 + 7061700522791870515) * 18446744073709551616 + 3027318763278959409) * 18446744073709551616 + 11542785231490660653) * 18446744073709551616 + 185421804838478448) * 18446744073709551616 + 2747479867605068546) * 18446744073709551616 + 3634443515375759395) * 18446744073709551616 + 1513826576237265410) * 18446744073709551616 + 8079491824981385235) * 18446744073709551616 + 144379247715259072) * 18446744073709551616 + 1597372015131894017) * 18446744073709551616 + 7061665291141541907) * 18446744073709551616 + 2234121522456625457) * 18446744073709551616 + 4616236901390618655) * 18446744073709551616 + 72532652099436784) * 18446744073709551616 + 1155455881057419008) i
def s47Tags := dagTraceTags s47Mask 64 (dagTagBases s47StockWords (((((109212281737215586 * 18446744073709551616 + 108771962368792254) * 18446744073709551616 + 1442870488444941934) * 18446744073709551616 + 732824384986256191) * 18446744073709551616 + 7238850795192213824) * 18446744073709551616 + 12382757169652566401) (((((2991199244859096678 * 18446744073709551616 + 4882816340966229686) * 18446744073709551616 + 10682115143962179407) * 18446744073709551616 + 1093110980769529276) * 18446744073709551616 + 7275451930870834690) * 18446744073709551616 + 13536948904061803007) 64) 9 s47Data
def s47States := dagTrace s47Mask s47StockWords 9 s47Data
def s47MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s47Moves := dagMoves s47MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Autos : DagMovesOK s47Mask s47Goal 128 s47Moves := dagMovesOfCheck (by decide +kernel)
def s47Check := dagCheckNode s47Mask s47Goal s47Chart (dagKnownCloses s47Goal s47Cuts) 149 s47States s47Moves s47Links s47Sample s47Tags
def s47RootAt (token : Nat) : Bool :=
  let s := rootState s47StockWords 9 token
  !dagAllowedRoot s47Witnesses s.2.1 || dagLocal s47Mask s47Goal s47Chart (dagKnownCloses s47Goal s47Cuts) s ||
  dagRef 149 s47States s47Moves s47Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47RootBlock0 : treeBlock 0 64 s47RootAt = true := by decide +kernel
theorem s47Roots : dagCheckRoots s47Mask s47Goal s47Chart (dagKnownCloses s47Goal s47Cuts) s47Witnesses (dagRef 149 s47States s47Moves s47Links 0) s47StockWords 9 = true := s47RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Block0 : treeBlock 0 16 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Block16 : treeBlock 16 16 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Block32 : treeBlock 32 16 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Block48 : treeBlock 48 16 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Block64 : treeBlock 64 16 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Block80 : treeBlock 80 16 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Block96 : treeBlock 96 16 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Block112 : treeBlock 112 16 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Block128 : treeBlock 128 16 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Block144 : treeBlock 144 5 s47Check = true := by decide +kernel
theorem s47Blocks : treeBlock 0 149 s47Check = true := (@treeBlock_merge 0 80 69 s47Check (@treeBlock_merge 0 32 48 s47Check (@treeBlock_merge 0 16 16 s47Check s47Block0 s47Block16) (@treeBlock_merge 32 16 32 s47Check s47Block32 (@treeBlock_merge 48 16 16 s47Check s47Block48 s47Block64))) (@treeBlock_merge 80 32 37 s47Check (@treeBlock_merge 80 16 16 s47Check s47Block80 s47Block96) (@treeBlock_merge 112 16 21 s47Check s47Block112 (@treeBlock_merge 128 16 5 s47Check s47Block128 s47Block144))))
theorem s47Known : Known s47Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s44Stock) s46Stock) s35Stock) s45Stock) s43Stock) s42Stock) s40Stock) s15Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47StockWords s47Goal 10 := by
  apply lowerDag _ _ _ _ s47Autos _ _ _ s47Known _ s47Roots s47Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s47StockWords; decide +kernel
  · decide +kernel
  · simp only [s47Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s48Mask : Nat := (71777214294589695 * 18446744073709551616 + 0)
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [0, 1, 2, 4, 5]
def s48Fact : (Nat × List Nat × Nat × Nat) := (s48Mask, s48StockWords, 6, s48Goal)
def s48Witnesses := unpackWitnesses s48StockWords [33859, 295491, 557637, 820306, 1083492]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : Lower s48Mask s48StockWords s48Goal 6 := by
  apply essentialLift (witnesses := s48Witnesses) (cut := s8Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s8StockWords) (by decide +kernel)
  · exact s8Stock
  · decide +kernel
def s49Mask : Nat := (16711935 * 18446744073709551616 + 0)
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [0, 1, 2, 4]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49StockWords, 5, s49Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : Lower s49Mask s49StockWords s49Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [8, 0, 5, 14, 3, 9, 6, 7]) s6Stock (by decide +kernel)
def s50Mask : Nat := (18446744073709551615 * 18446744073709551616 + 0)
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50StockWords : List Nat := projectDAGStock s50Mask sBase [0, 1, 2, 3, 4, 5]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50StockWords, 10, s50Goal)
def s50Cuts : List (Nat × List Nat × Nat × Nat) := [s41Fact, s16Fact, s40Fact, s30Fact, s48Fact, s36Fact, s49Fact]
def s50Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s50Sample : (Nat × Nat) := ((((((((((((((((((2418512869416567942 * 18446744073709551616 + 4767359876248793368) * 18446744073709551616 + 11261851824539591473) * 18446744073709551616 + 1780129273647711683) * 18446744073709551616 + 16244748186400722599) * 18446744073709551616 + 1425887251059349259) * 18446744073709551616 + 2815358143525299354) * 18446744073709551616 + 1037536940444246567) * 18446744073709551616 + 1372268176979581020) * 18446744073709551616 + 2961267820317466824) * 18446744073709551616 + 6067926013107648792) * 18446744073709551616 + 12419848692063093321) * 18446744073709551616 + 6968295928013547043) * 18446744073709551616 + 3569353815089614118) * 18446744073709551616 + 9467024476273054478) * 18446744073709551616 + 11894729342656199580) * 18446744073709551616 + 5721563159747908668) * 18446744073709551616 + 1516346943865926241), 64)
def s50Witnesses := unpackWitnesses s50StockWords [33859, 295491, 557637, 819785, 1082450, 1345636]
def s50Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks (((((1136016497207919600 * 18446744073709551616 + 18175999797137029902) * 18446744073709551616 + 14101030171691954412) * 18446744073709551616 + 4255553798064905795) * 18446744073709551616 + 9358539590742872480) * 18446744073709551616 + 5104146646690721793) ((((((((((((((((((9899918075427 * 18446744073709551616 + 7105638152098484530) * 18446744073709551616 + 151200716017877202) * 18446744073709551616 + 16472707915825572417) * 18446744073709551616 + 9811594733077409989) * 18446744073709551616 + 7302758985592955403) * 18446744073709551616 + 13857145074101633481) * 18446744073709551616 + 3183700475217605392) * 18446744073709551616 + 1310903125245577997) * 18446744073709551616 + 1900962327155901924) * 18446744073709551616 + 15615271084281177640) * 18446744073709551616 + 6272962436437653657) * 18446744073709551616 + 2703453732142911634) * 18446744073709551616 + 15128251102455574840) * 18446744073709551616 + 14276717324852567112) * 18446744073709551616 + 975190745442490762) * 18446744073709551616 + 16334903457918141441) * 18446744073709551616 + 10136522574858940518) * 18446744073709551616 + 3893578759090995263) 10 4 12 6 1 5
def s50Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 (((((((((142825544687674 * 18446744073709551616 + 5411083791383199962) * 18446744073709551616 + 3522081370408300966) * 18446744073709551616 + 1786395813259469513) * 18446744073709551616 + 7021358687017777179) * 18446744073709551616 + 1949366526777922241) * 18446744073709551616 + 3555759702870730272) * 18446744073709551616 + 1158419091823108498) * 18446744073709551616 + 13878220812779404819) * 18446744073709551616 + 1948240616660010976) i
def s50Tags := dagTraceTags s50Mask 64 (dagTagBases s50StockWords (((((410068646879681 * 18446744073709551616 + 1969239048587230) * 18446744073709551616 + 80933605349062694) * 18446744073709551616 + 497096951076493880) * 18446744073709551616 + 1977080463210512384) * 18446744073709551616 + 16141028882722587841) (((((298346162775123432 * 18446744073709551616 + 601218759056232415) * 18446744073709551616 + 2530931385039878527) * 18446744073709551616 + 5180910932285111474) * 18446744073709551616 + 11201597401462147794) * 18446744073709551616 + 17332242745034822853) 64) 9 s50Data
def s50States := dagTrace s50Mask s50StockWords 9 s50Data
def s50Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)
def s50Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)
def s50MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [18, 21]), s50Move0Map, s50Move0Inverse)]
def s50Moves := dagMoves s50MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Autos : DagMovesOK s50Mask s50Goal 128 s50Moves := dagMovesOfCheck (by decide +kernel)
def s50Check := dagCheckNode s50Mask s50Goal s50Chart (dagKnownCloses s50Goal s50Cuts) 37 s50States s50Moves s50Links s50Sample s50Tags
def s50RootAt (token : Nat) : Bool :=
  let s := rootState s50StockWords 9 token
  !dagAllowedRoot s50Witnesses s.2.1 || dagLocal s50Mask s50Goal s50Chart (dagKnownCloses s50Goal s50Cuts) s ||
  dagRef 37 s50States s50Moves s50Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50RootBlock0 : treeBlock 0 64 s50RootAt = true := by decide +kernel
theorem s50Roots : dagCheckRoots s50Mask s50Goal s50Chart (dagKnownCloses s50Goal s50Cuts) s50Witnesses (dagRef 37 s50States s50Moves s50Links 0) s50StockWords 9 = true := s50RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Block0 : treeBlock 0 16 s50Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Block16 : treeBlock 16 16 s50Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Block32 : treeBlock 32 5 s50Check = true := by decide +kernel
theorem s50Blocks : treeBlock 0 37 s50Check = true := (@treeBlock_merge 0 16 21 s50Check s50Block0 (@treeBlock_merge 16 16 5 s50Check s50Block16 s50Block32))
theorem s50Known : Known s50Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s49Stock) s36Stock) s48Stock) s30Stock) s40Stock) s16Stock) s41Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : Lower s50Mask s50StockWords s50Goal 10 := by
  apply lowerDag _ _ _ _ s50Autos _ _ _ s50Known _ s50Roots s50Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s50StockWords; decide +kernel
  · decide +kernel
  · simp only [s50Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s51Mask : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51StockWords : List Nat := projectDAGStock s51Mask sBase [1, 2, 3, 4, 5, 6]
def s51Fact : (Nat × List Nat × Nat × Nat) := (s51Mask, s51StockWords, 9, s51Goal)
def s51Witnesses := unpackWitnesses s51StockWords [6158, 267278, 527374, 787474, 1051686, 1329252]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : Lower s51Mask s51StockWords s51Goal 9 := by
  apply essentialLift (witnesses := s51Witnesses) (cut := s41Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s41StockWords) (by decide +kernel)
  · exact s41Stock
  · decide +kernel
def s52Mask : Nat := (17361641481138401520 * 18446744073709551616 + 17361641481138401520)
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52StockWords : List Nat := projectDAGStock s52Mask sBase [0, 1, 3, 4, 5, 6]
def s52Fact : (Nat × List Nat × Nat × Nat) := (s52Mask, s52StockWords, 8, s52Goal)
def s52Witnesses := unpackWitnesses s52StockWords [6157, 268302, 526861, 789013, 1051173, 1313349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : Lower s52Mask s52StockWords s52Goal 8 := by
  apply essentialLift (witnesses := s52Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s53Mask : Nat := 0xffffffffffffffff
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53StockWords : List Nat := projectDAGStock s53Mask sBase [0, 1, 2, 3, 4, 5]
def s53Fact : (Nat × List Nat × Nat × Nat) := (s53Mask, s53StockWords, 9, s53Goal)
def s53Witnesses := unpackWitnesses s53StockWords [4105, 268302, 529422, 786953, 1049618, 1312291]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : Lower s53Mask s53StockWords s53Goal 9 := by
  apply essentialLift (witnesses := s53Witnesses) (cut := s42Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s42StockWords) (by decide +kernel)
  · exact s42Stock
  · decide +kernel
def s54Mask : Nat := (18446744069414584320 * 18446744073709551616 + 18446744069414584320)
abbrev s54Goal : Nat := sGoal &&& s54Mask
abbrev s54StockWords : List Nat := projectDAGStock s54Mask sBase [0, 1, 2, 3, 4, 6]
def s54Fact : (Nat × List Nat × Nat × Nat) := (s54Mask, s54StockWords, 8, s54Goal)
def s54Witnesses := unpackWitnesses s54StockWords [17443, 279075, 541221, 803369, 1066034, 1329252]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : Lower s54Mask s54StockWords s54Goal 8 := by
  apply essentialLift (witnesses := s54Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s55Mask : Nat := (67555025218437360 * 18446744073709551616 + 67555025218437360)
abbrev s55Goal : Nat := sGoal &&& s55Mask
abbrev s55StockWords : List Nat := projectDAGStock s55Mask sBase [0, 1, 4, 5, 6]
def s55Fact : (Nat × List Nat × Nat × Nat) := (s55Mask, s55StockWords, 7, s55Goal)
def s55Witnesses := unpackWitnesses s55StockWords [10261, 272406, 526869, 789029, 1051205]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : Lower s55Mask s55StockWords s55Goal 7 := by
  apply essentialLift (witnesses := s55Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s56Mask : Nat := (14757395258967641292 * 18446744073709551616 + 14757395258967641292)
abbrev s56Goal : Nat := sGoal &&& s56Mask
abbrev s56StockWords : List Nat := projectDAGStock s56Mask sBase [0, 2, 3, 4, 5, 6]
def s56Fact : (Nat × List Nat × Nat × Nat) := (s56Mask, s56StockWords, 7, s56Goal)
def s56Witnesses := unpackWitnesses s56StockWords [5131, 267278, 525835, 787474, 1050147, 1312323]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Stock : Lower s56Mask s56StockWords s56Goal 7 := by
  apply essentialLift (witnesses := s56Witnesses) (cut := s7Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s7StockWords) (by decide +kernel)
  · exact s7Stock
  · decide +kernel
def s57Mask : Nat := 0xffffffff00000000
abbrev s57Goal : Nat := sGoal &&& s57Mask
abbrev s57StockWords : List Nat := projectDAGStock s57Mask sBase [0, 1, 2, 3, 4]
def s57Fact : (Nat × List Nat × Nat × Nat) := (s57Mask, s57StockWords, 7, s57Goal)
def s57Witnesses := unpackWitnesses s57StockWords [17443, 279075, 541221, 803369, 1066034]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Stock : Lower s57Mask s57StockWords s57Goal 7 := by
  apply essentialLift (witnesses := s57Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s58Mask : Nat := (71777214277877760 * 18446744073709551616 + 71777214277877760)
abbrev s58Goal : Nat := sGoal &&& s58Mask
abbrev s58StockWords : List Nat := projectDAGStock s58Mask sBase [0, 1, 2, 4, 6]
def s58Fact : (Nat × List Nat × Nat × Nat) := (s58Mask, s58StockWords, 7, s58Goal)
def s58Witnesses := unpackWitnesses s58StockWords [17443, 279075, 541221, 803890, 1067108]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Stock : Lower s58Mask s58StockWords s58Goal 7 := by
  apply essentialLift (witnesses := s58Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s59Mask : Nat := (5787213827046133840 * 18446744073709551616 + 5787213827046133840)
abbrev s59Goal : Nat := sGoal &&& s59Mask
abbrev s59StockWords : List Nat := projectDAGStock s59Mask sBase [1, 3, 4, 5, 6]
def s59Fact : (Nat × List Nat × Nat × Nat) := (s59Mask, s59StockWords, 6, s59Goal)
def s59Witnesses := unpackWitnesses s59StockWords [6158, 265230, 527382, 789542, 1067108]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59Stock : Lower s59Mask s59StockWords s59Goal 6 := by
  apply essentialLift (witnesses := s59Witnesses) (cut := s6Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact s6Stock
  · decide +kernel
def s60Mask : Nat := 0xff00ff00000000
abbrev s60Goal : Nat := sGoal &&& s60Mask
abbrev s60StockWords : List Nat := projectDAGStock s60Mask sBase [0, 1, 2, 4]
def s60Fact : (Nat × List Nat × Nat × Nat) := (s60Mask, s60StockWords, 6, s60Goal)
def s60Witnesses := unpackWitnesses s60StockWords [17443, 279075, 541221, 803890]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Stock : Lower s60Mask s60StockWords s60Goal 6 := by
  apply essentialLift (witnesses := s60Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s61Mask : Nat := (23925738092625920 * 18446744073709551616 + 23925738092625920)
abbrev s61Goal : Nat := sGoal &&& s61Mask
abbrev s61StockWords : List Nat := projectDAGStock s61Mask sBase [1, 2, 4, 6]
def s61Fact : (Nat × List Nat × Nat × Nat) := (s61Mask, s61StockWords, 5, s61Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Stock : Lower s61Mask s61StockWords s61Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [13, 9, 6, 7]) s6Stock (by decide +kernel)
def s62Mask : Nat := (6148914689804861440 * 18446744073709551616 + 6148914689804861440)
abbrev s62Goal : Nat := sGoal &&& s62Mask
abbrev s62StockWords : List Nat := projectDAGStock s62Mask sBase [1, 2, 3, 4, 6]
def s62Fact : (Nat × List Nat × Nat × Nat) := (s62Mask, s62StockWords, 6, s62Goal)
def s62Witnesses := unpackWitnesses s62StockWords [18470, 279590, 581752, 803890, 1067108]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Stock : Lower s62Mask s62StockWords s62Goal 6 := by
  apply essentialLift (witnesses := s62Witnesses) (cut := s61Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s61StockWords) (by decide +kernel)
  · exact s61Stock
  · decide +kernel
def s63Mask : Nat := (57421771435671756 * 18446744073709551616 + 57421771435671756)
abbrev s63Goal : Nat := sGoal &&& s63Mask
abbrev s63StockWords : List Nat := projectDAGStock s63Mask sBase [0, 2, 4, 5, 6]
def s63Fact : (Nat × List Nat × Nat × Nat) := (s63Mask, s63StockWords, 6, s63Goal)
def s63Witnesses := unpackWitnesses s63StockWords [17443, 279590, 525330, 788003, 1050179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Stock : Lower s63Mask s63StockWords s63Goal 6 := by
  apply essentialLift (witnesses := s63Witnesses) (cut := s7Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s7StockWords) (by decide +kernel)
  · exact s7Stock
  · decide +kernel
def s64Mask : Nat := (23925738098196565 * 18446744073709551616 + 23925738098196565)
abbrev s64Goal : Nat := sGoal &&& s64Mask
abbrev s64StockWords : List Nat := projectDAGStock s64Mask sBase [1, 2, 4, 5, 6]
def s64Fact : (Nat × List Nat × Nat × Nat) := (s64Mask, s64StockWords, 6, s64Goal)
def s64Witnesses := unpackWitnesses s64StockWords [8210, 279590, 525330, 789542, 1067108]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Stock : Lower s64Mask s64StockWords s64Goal 6 := by
  apply essentialLift (witnesses := s64Witnesses) (cut := s6Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact s6Stock
  · decide +kernel
def s65Mask : Nat := 0xff00ff00ff00ff
abbrev s65Goal : Nat := sGoal &&& s65Mask
abbrev s65StockWords : List Nat := projectDAGStock s65Mask sBase [0, 1, 2, 4, 5]
def s65Fact : (Nat × List Nat × Nat × Nat) := (s65Mask, s65StockWords, 7, s65Goal)
def s65Witnesses := unpackWitnesses s65StockWords [10261, 270354, 533013, 787474, 1050147]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Stock : Lower s65Mask s65StockWords s65Goal 7 := by
  apply essentialLift (witnesses := s65Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s66Mask : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
abbrev s66Goal : Nat := sGoal &&& s66Mask
abbrev s66StockWords : List Nat := projectDAGStock s66Mask sBase [0, 1, 2, 3, 4, 5, 6]
def s66Cuts : List (Nat × List Nat × Nat × Nat) := [s25Fact, s31Fact, s38Fact, s39Fact, s47Fact, s50Fact, s51Fact, s52Fact, s53Fact, s54Fact, s42Fact, s41Fact, s26Fact, s55Fact, s56Fact, s29Fact, s57Fact, s58Fact, s59Fact, s6Fact, s43Fact, s27Fact, s60Fact, s62Fact, s44Fact, s61Fact, s5Fact, s63Fact, s64Fact, s46Fact, s18Fact, s49Fact, s65Fact, s20Fact, s34Fact, s35Fact]
def s66Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s66Sample : (Nat × Nat) := ((((((((((((((((((324332016388017222 * 18446744073709551616 + 219129680808192020) * 18446744073709551616 + 16605059351666766761) * 18446744073709551616 + 14193160224294158433) * 18446744073709551616 + 17361618911934645440) * 18446744073709551616 + 7158938325632292623) * 18446744073709551616 + 252950640054647964) * 18446744073709551616 + 5712430923591864601) * 18446744073709551616 + 10110162540530023516) * 18446744073709551616 + 2815469970908094580) * 18446744073709551616 + 4042839414806784208) * 18446744073709551616 + 15593762759584916249) * 18446744073709551616 + 9812294752908773122) * 18446744073709551616 + 12761026656829196099) * 18446744073709551616 + 13859872479187767691) * 18446744073709551616 + 11944436286655957636) * 18446744073709551616 + 5234418211933786387) * 18446744073709551616 + 1264180544145763412), 64)
def s66Witnesses := unpackWitnesses s66StockWords [4105, 268302, 529422, 786953, 1049618, 1312291, 1574467]
def s66Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((84937921270608 * 18446744073709551616 + 695538767937225524) * 18446744073709551616 + 7105044469806173203) * 18446744073709551616 + 5046744098535532737) * 18446744073709551616 + 3774186019979011724) * 18446744073709551616 + 1388808130855535208) * 18446744073709551616 + 13921858563460632678) * 18446744073709551616 + 8967575233394691334) * 18446744073709551616 + 7368789230981500080) * 18446744073709551616 + 2761888727127360714) * 18446744073709551616 + 9395987883276980300) * 18446744073709551616 + 12116464288773281028) * 18446744073709551616 + 14557433635048298800) * 18446744073709551616 + 5519203451523172755) * 18446744073709551616 + 344950215720198297) * 18446744073709551616 + 3480323902303053321) * 18446744073709551616 + 10593813785355563554) * 18446744073709551616 + 11029399635071603490) * 18446744073709551616 + 689337477191975218) * 18446744073709551616 + 2348926601538192403) * 18446744073709551616 + 2452650921809830977) * 18446744073709551616 + 3612055196433655364) * 18446744073709551616 + 1377584230259196515) * 18446744073709551616 + 13921086700392310822) * 18446744073709551616 + 3193916530305057542) * 18446744073709551616 + 7025950497421970472) * 18446744073709551616 + 2742748274359405761) * 18446744073709551616 + 171278830082203724) * 18446744073709551616 + 605171418971865092) * 18446744073709551616 + 13765920219467913184) * 18446744073709551616 + 5471915294655777150) * 18446744073709551616 + 341994705915978135) * 18446744073709551616 + 13892401322689488457) * 18446744073709551616 + 8218146839825165730) * 18446744073709551616 + 10862905748595684042) * 18446744073709551616 + 1829601303141565228) * 18446744073709551616 + 2348082170165560338) * 18446744073709551616 + 13981813190909384643) * 18446744073709551616 + 3144240211698967904) * 18446744073709551616 + 5957727214428097109) * 18446744073709551616 + 84020920796743717) * 18446744073709551616 + 4625933598799996802) * 18446744073709551616 + 6035151020201364088) * 18446744073709551616 + 2683039947976279207) * 18446744073709551616 + 9391062033603293258) * 18446744073709551616 + 8657391909348134660) * 18446744073709551616 + 12070302040402728176) * 18446744073709551616 + 5366079829380041035) * 18446744073709551616 + 334817039248613524) * 18446744073709551616 + 9352358104384311305) * 18446744073709551616 + 5189451935337883744) * 18446744073709551616 + 10678116184056410754) * 18446744073709551616 + 1818922766688010535) * 18446744073709551616 + 11570820883490862098) * 18446744073709551616 + 8793626837466107713) * 18446744073709551616 + 2855444686555325680) * 18446744073709551616 + 3635030766294696526) * 18446744073709551616 + 227150939718008868) * 18446744073709551616 + 16146090798973492226) * 18446744073709551616 + 5620816693363231168) * 18446744073709551616 + 2657144052548895900) * 18446744073709551616 + 166071503284305993) * 18446744073709551616 + 13845437524237432836) * 18446744073709551616 + 11241633386726462336) * 18446744073709551616 + 5309925191955646773) * 18446744073709551616 + 331720790882295955) * 18446744073709551616 + 4668430047369126921) * 18446744073709551616 + 3604173836955756065) * 18446744073709551616 + 10592687875784970848) * 18446744073709551616 + 662034196143538470) * 18446744073709551616 + 41377137258971154) * 18446744073709551616 + 6361662216517077507) * 18446744073709551616 + 2648840473088156808) * 18446744073709551616 + 3621484675799680583) * 18446744073709551616 + 13917214190911152356) * 18446744073709551616 + 7796351187330829442) * 18446744073709551616 + 5062366078929225928) * 18446744073709551616 + 2620059440897262731) * 18446744073709551616 + 9387053183606546504) * 18446744073709551616 + 12692366484908348932) * 18446744073709551616 + 10016644942161547616) * 18446744073709551616 + 5237726327312484630) * 18446744073709551616 + 327357895457030289) * 18446744073709551616 + 6937988896107146249) * 18446744073709551616 + 1586544745453265536) * 18446744073709551616 + 10466445386650227240) * 18446744073709551616 + 654152832504856866) * 18446744073709551616 + 4652535385818413138) * 18446744073709551616 + 2020161320460108673) * 18446744073709551616 + 2432103091742450744) * 18446744073709551616 + 1304927947840718403) * 18446744073709551616 + 4693208830526908452) * 18446744073709551616 + 3752090065728472706) * 18446744073709551616 + 4846191647535417448) * 18446744073709551616 + 2607639254738338948) * 18446744073709551616 + 9962596936233029704) * 18446744073709551616 + 4081418026174973700) * 18446744073709551616 + 9406401987112636464) * 18446744073709551616 + 5194941804432460035) * 18446744073709551616 + 324411179665449103) * 18446744073709551616 + 15080268597042475064) * 18446744073709551616 + 17871542374904176006) * 18446744073709551616 + 10286299894009590214) * 18446744073709551616 + 2944840057476237083) * 18446744073709551616 + 111869564029187281) * 18446744073709551616 + 10680505441019113355) * 18446744073709551616 + 1702795661046997728) * 18446744073709551616 + 3561266163404637741) * 18446744073709551616 + 78186867279085730) * 18446744073709551616 + 10137952717749112070) * 18446744073709551616 + 2687261550783284313) * 18446744073709551616 + 7074047842771471424) * 18446744073709551616 + 1017610171692064835) * 18446744073709551616 + 12763711864756006180) * 18446744073709551616 + 3823021742679426688) * 18446744073709551616 + 4832821430984263770) * 18446744073709551616 + 876950772377076100) * 18446744073709551616 + 17420601349934974568) * 18446744073709551616 + 4479987160112236004) * 18446744073709551616 + 9422024347613163586) * 18446744073709551616 + 4043427681017430786) * 18446744073709551616 + 16393473456745760880) * 18446744073709551616 + 2317117487453700867) * 18446744073709551616 + 64598856122802188) * 18446744073709551616 + 1151892349039480318) * 18446744073709551616 + 359938872307589215) * 18446744073709551616 + 13875553171311163013) * 18446744073709551616 + 18104749234640404209) * 18446744073709551616 + 11483316672300919783) * 18446744073709551616 + 9939955619400007997) * 18446744073709551616 + 16852166681563739163) * 18446744073709551616 + 15464774827099191857) * 18446744073709551616 + 4400120757761509273) * 18446744073709551616 + 273327479667712377) * 18446744073709551616 + 3475760619145072663) * 18446744073709551616 + 9731085317281083297) * 18446744073709551616 + 8616014667934625494) * 18446744073709551616 + 9756533690574866668) * 18446744073709551616 + 4644867333076903982) * 18446744073709551616 + 12832823535529481792) * 18446744073709551616 + 16942670993915190588) * 18446744073709551616 + 12581957074480827858) * 18446744073709551616 + 4677305373009004573) * 18446744073709551616 + 2039723843136496385) * 18446744073709551616 + 15096321731084696096) * 18446744073709551616 + 6704785073465205662) * 18446744073709551616 + 130255737211555897) * 18446744073709551616 + 12744277298669628427) * 18446744073709551616 + 10774238749352096242) * 18446744073709551616 + 4102880897952782105) * 18446744073709551616 + 1408507130396451441) * 18446744073709551616 + 3546717868662856711) * 18446744073709551616 + 1009797585361363171) * 18446744073709551616 + 8097674580208913910) * 18446744073709551616 + 10879293156184933086) * 18446744073709551616 + 13938448121074531437) * 18446744073709551616 + 15859124836480694734) * 18446744073709551616 + 15907116651798600588) * 18446744073709551616 + 5601992889340854710) * 18446744073709551616 + 9285051810688970843) * 18446744073709551616 + 6344916595313960469) * 18446744073709551616 + 12793838829267203592) * 18446744073709551616 + 1946695791041119071) * 18446744073709551616 + 9921292366758268981) * 18446744073709551616 + 16724948504815253275) * 18446744073709551616 + 6593741308029070064) * 18446744073709551616 + 3852858859552515756) * 18446744073709551616 + 240381464075880042) * 18446744073709551616 + 2464894076997942790) * 18446744073709551616 + 11388280288339219072) * 18446744073709551616 + 7557942155879402760) * 18446744073709551616 + 6232747961061688527) * 18446744073709551616 + 389352682287646796) * 18446744073709551616 + 16430944583506304000) * 18446744073709551616 + 14826526036378786197) * 18446744073709551616 + 3227399101397108120) * 18446744073709551616 + 201502436025886809) * 18446744073709551616 + 7803806001777552385) * 18446744073709551616 + 10808862308251513520) * 18446744073709551616 + 6437909591984577320) * 18446744073709551616 + 690109338146349234) * 18446744073709551616 + 4096327654970900259) * 18446744073709551616 + 2200446336172712800) * 18446744073709551616 + 12799398143672329775) * 18446744073709551616 + 1375710644258816354) * 18446744073709551616 + 7075463807722339862) * 18446744073709551616 + 2164838414795719207) * 18446744073709551616 + 6972329000032562174) * 18446744073709551616 + 8501972551688080574) * 18446744073709551616 + 2620797218836687883) * 18446744073709551616 + 15003146442058069954) * 18446744073709551616 + 13537923699463722860) * 18446744073709551616 + 3149166061373987188) * 18446744073709551616 + 4952238153804965975) * 18446744073709551616 + 2354129324078719617) * 18446744073709551616 + 8108370632544136673) * 18446744073709551616 + 1651742899310764758) * 18446744073709551616 + 1543191734251037229) * 18446744073709551616 + 600812784187711498) * 18446744073709551616 + 14813858195683957088) * 18446744073709551616 + 3213553856362718597) * 18446744073709551616 + 3657082732731614295) * 18446744073709551616 + 5812916034344772117) * 18446744073709551616 + 8003658058523913317) * 18446744073709551616 + 6188696786089290418) * 18446744073709551616 + 4995664787994297001) * 18446744073709551616 + 7229511784667088970) * 18446744073709551616 + 9513082366916120324) * 18446744073709551616 + 12061012893719139504) * 18446744073709551616 + 12272930376469549383) * 18446744073709551616 + 14457305017946221076) * 18446744073709551616 + 327061231078897549) * 18446744073709551616 + 4270711525351630618) * 18446744073709551616 + 6009290290086939240) * 18446744073709551616 + 1815259166513263909) * 18446744073709551616 + 8796252903281301530) * 18446744073709551616 + 5337086918924585153) * 18446744073709551616 + 11822672518365353072) * 18446744073709551616 + 4771428682383009861) * 18446744073709551616 + 13052147026459396276) * 18446744073709551616 + 4132643220600030531) * 18446744073709551616 + 4796510734319405108) * 18446744073709551616 + 3751588667286606463) * 18446744073709551616 + 522225827049346343) * 18446744073709551616 + 13858661451417056078) * 18446744073709551616 + 8737893960991739605) * 18446744073709551616 + 2837359780653473001) * 18446744073709551616 + 9688375541700000142) * 18446744073709551616 + 1812415671906186292) * 18446744073709551616 + 15569060529648835026) * 18446744073709551616 + 10140283740784830864) * 18446744073709551616 + 1785473167338328216) * 18446744073709551616 + 9875291748289411905) * 18446744073709551616 + 8903822434323738085) * 18446744073709551616 + 1628837642761290441) * 18446744073709551616 + 100210250104709931) * 18446744073709551616 + 14021308224450681410) * 18446744073709551616 + 11489050473166426188) * 18446744073709551616 + 2838977995612660930) * 18446744073709551616 + 9390701373388064840) * 18446744073709551616 + 7143819592019268708) * 18446744073709551616 + 7080272249361040788) * 18446744073709551616 + 4696444924092565448) * 18446744073709551616 + 11804657965773690997) * 18446744073709551616 + 9816096886833940742) * 18446744073709551616 + 16502146029270388528) * 18446744073709551616 + 7335855449649384362) * 18446744073709551616 + 9635700745766189226) * 18446744073709551616 + 11264298888537027721) * 18446744073709551616 + 10539730594549535608) * 18446744073709551616 + 9489152181353123286) * 18446744073709551616 + 460566719000404130) * 18446744073709551616 + 8667393129324686086) * 18446744073709551616 + 8719704456333121888) * 18446744073709551616 + 2193263652875010049) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((8621623031002068870 * 18446744073709551616 + 3780679787904118903) * 18446744073709551616 + 7580815366372646965) * 18446744073709551616 + 8547841401172293414) * 18446744073709551616 + 3780577584851855479) * 18446744073709551616 + 2758585640432381768) * 18446744073709551616 + 8577453446669825734) * 18446744073709551616 + 5509773886853887094) * 18446744073709551616 + 10323501505213534020) * 18446744073709551616 + 8172969505631531340) * 18446744073709551616 + 4068600187569584246) * 18446744073709551616 + 10543051024975161676) * 18446744073709551616 + 8514407447835473513) * 18446744073709551616 + 3203863824604671094) * 18446744073709551616 + 2966876311180945708) * 18446744073709551616 + 8524250274853582348) * 18446744073709551616 + 5509569532297555061) * 18446744073709551616 + 7145371077327462429) * 18446744073709551616 + 8295639816669525251) * 18446744073709551616 + 1473803104540428405) * 18446744073709551616 + 17245538229629019680) * 18446744073709551616 + 8278483031860998854) * 18446744073709551616 + 2339000210254539893) * 18446744073709551616 + 7361544422283239441) * 18446744073709551616 + 8259611018680104361) * 18446744073709551616 + 5509502496441717877) * 18446744073709551616 + 7580813344114043212) * 18446744073709551616 + 8451370243000137033) * 18446744073709551616 + 4356430174047576178) * 18446744073709551616 + 9445302725885716000) * 18446744073709551616 + 8442363042033595695) * 18446744073709551616 + 6085780626725224820) * 18446744073709551616 + 14496086946116595540) * 18446744073709551616 + 8417883513591198854) * 18446744073709551616 + 2915025508647307380) * 18446744073709551616 + 9670481706879156232) * 18446744073709551616 + 8388328638788170866) * 18446744073709551616 + 6085569537655583860) * 18446744073709551616 + 2975881037071265620) * 18446744073709551616 + 8361280651672449856) * 18446744073709551616 + 1185505860056666227) * 18446744073709551616 + 11970692879140233280) * 18446744073709551616 + 8324433815803294610) * 18446744073709551616 + 6085323298582778995) * 18446744073709551616 + 4619694036967707220) * 18446744073709551616 + 8297364936940614307) * 18446744073709551616 + 2986593626748431474) * 18446744073709551616 + 7359008412336851276) * 18446744073709551616 + 8299945491320042217) * 18446744073709551616 + 4716052952543273074) * 18446744073709551616 + 17245535120793971020) * 18446744073709551616 + 8263916692153922153) * 18446744073709551616 + 3202699390188737650) * 18446744073709551616 + 8238335316297132352) * 18446744073709551616 + 8216312234520375791) * 18446744073709551616 + 4931842056632878193) * 18446744073709551616 + 5492265031123938360) * 18446744073709551616 + 8210713517116387776) * 18446744073709551616 + 4643672170793483377) * 18446744073709551616 + 12848894597030571844) * 18446744073709551616 + 8163962284416201004) * 18446744073709551616 + 4067157628311844977) * 18446744073709551616 + 5931365143986393680) * 18446744073709551616 + 8145947884832977167) * 18446744073709551616 + 4922504797659471984) * 18446744073709551616 + 17021476851017417492) * 18446744073709551616 + 8065740698697297260) * 18446744073709551616 + 4062644076938868560) * 18446744073709551616 + 2966870303125162317) * 18446744073709551616 + 7874874219736948998) * 18446744073709551616 + 3841577218548784240) * 18446744073709551616 + 8023813535919285022) * 18446744073709551616 + 8130506199983485059) * 18446744073709551616 + 2193452427159687280) * 18446744073709551616 + 7798103865176172064) * 18446744073709551616 + 6981469269369580806) * 18446744073709551616 + 2328223656183159912) * 18446744073709551616 + 4846241960990622504) * 18446744073709551616 + 8079489000245588009) * 18446744073709551616 + 5647024862380889199) * 18446744073709551616 + 17241027234503650360) * 18446744073709551616 + 7190352351771184937) * 18446744073709551616 + 3201717616402574415) * 18446744073709551616 + 441474436507150636) * 18446744073709551616 + 5685267244780645516) * 18446744073709551616 + 4061694047082327151) * 18446744073709551616 + 17460574967373359415) * 18446744073709551616 + 6307622568441180041) * 18446744073709551616 + 3202002402846717262) * 18446744073709551616 + 6919866864378979872) * 18446744073709551616 + 5622216848081571299) * 18446744073709551616 + 1463043296576295022) * 18446744073709551616 + 5498172680926242381) * 18446744073709551616 + 6595004117270163317) * 18446744073709551616 + 6660629623403325773) * 18446744073709551616 + 7359004340973815328) * 18446744073709551616 + 8019847082228936393) * 18446744073709551616 + 3196222153674658927) * 18446744073709551616 + 3186418409237324573) * 18446744073709551616 + 5540294435001888562) * 18446744073709551616 + 5793743762119398511) * 18446744073709551616 + 18136398606290010) * 18446744073709551616 + 6721131353098243238) * 18446744073709551616 + 2337075033700450650) * 18446744073709551616 + 16584871241719767828) * 18446744073709551616 + 7986391144719214403) * 18446744073709551616 + 4709290890970207342) * 18446744073709551616 + 8237205005357944644) * 18446744073709551616 + 6694109778420259430) * 18446744073709551616 + 2975760190142169191) * 18446744073709551616 + 21795069934428168) * 18446744073709551616 + 7959369459241143238) * 18446744073709551616 + 2336934296161757515) * 18446744073709551616 + 11970689122452778074) * 18446744073709551616 + 6486060098502553173) * 18446744073709551616 + 6650518214142155877) * 18446744073709551616 + 16159279676373472604) * 18446744073709551616 + 6477910516221111779) * 18446744073709551616 + 2192713554713780333) * 18446744073709551616 + 14059795987282383440) * 18446744073709551616 + 7885596708770639084) * 18446744073709551616 + 4063031105057011530) * 18446744073709551616 + 12190238315142498604) * 18446744073709551616 + 5370015258363915433) * 18446744073709551616 + 3191475575409614445) * 18446744073709551616 + 9457679555221031992) * 18446744073709551616 + 5343851281432734828) * 18446744073709551616 + 4059723679218084937) * 18446744073709551616 + 16582374041368472666) * 18446744073709551616 + 5306964864858343814) * 18446744073709551616 + 2336582452758335589) * 18446744073709551616 + 2540392354706944592) * 18446744073709551616 + 7839728378972759305) * 18446744073709551616 + 5720214978513415276) * 18446744073709551616 + 17460574967373637943) * 18446744073709551616 + 6244572150035672277) * 18446744073709551616 + 6659894007285828964) * 18446744073709551616 + 9674093627792200272) * 18446744073709551616 + 7813539110387934313) * 18446744073709551616 + 4852216476125965420) * 18446744073709551616 + 5492258657324975680) * 18446744073709551616 + 7594817659147414243) * 18446744073709551616 + 5506217069636704362) * 18446744073709551616 + 14072738673190363956) * 18446744073709551616 + 7566936244512910278) * 18446744073709551616 + 5506361105655748714) * 18446744073709551616 + 4849367185890233400) * 18446744073709551616 + 7747964227729516966) * 18446744073709551616 + 3921554646296305771) * 18446744073709551616 + 11751136251811194411) * 18446744073709551616 + 7747915857371098086) * 18446744073709551616 + 2336182024343530347) * 18446744073709551616 + 9664842899798009376) * 18446744073709551616 + 7730759071386593891) * 18446744073709551616 + 1471061983270549611) * 18446744073709551616 + 5272706938187728427) * 18446744073709551616 + 7648836661861968646) * 18446744073709551616 + 2335939083798716522) * 18446744073709551616 + 12409785910607636023) * 18446744073709551616 + 7657855951296293315) * 18446744073709551616 + 1470783948537080169) * 18446744073709551616 + 11970684410269394464) * 18446744073709551616 + 7621824953106590060) * 18446744073709551616 + 4064927732703443049) * 18446744073709551616 + 5275519639070770742) * 18446744073709551616 + 7585786258386610438) * 18446744073709551616 + 2335161677502622056) * 18446744073709551616 + 441466713954263839) * 18446744073709551616 + 7323719822122899872) * 18446744073709551616 + 1393406723937086566) * 18446744073709551616 + 16585461679465161515) * 18446744073709551616 + 6441026347423000780) * 18446744073709551616 + 4064684809298064741) * 18446744073709551616 + 7139436588422889501) * 18446744073709551616 + 6205969531590437100) * 18446744073709551616 + 4064614440539198559) * 18446744073709551616 + 6925786360106767712) * 18446744073709551616 + 7515465890676369545) * 18446744073709551616 + 4424902342060092517) * 18446744073709551616 + 16368725521994825757) * 18446744073709551616 + 6187955118045684966) * 18446744073709551616 + 2329982874646298983) * 18446744073709551616 + 16801917998324827680) * 18446744073709551616 + 7044521904515798435) * 18446744073709551616 + 1469485386620217960) * 18446744073709551616 + 1104621359652439584) * 18446744073709551616 + 6161791151852774505) * 18446744073709551616 + 3194571800055658599) * 18446744073709551616 + 12199237804930590240) * 18446744073709551616 + 6422191723926082880) * 18446744073709551616 + 605687284935445607) * 18446744073709551616 + 12633836693534139945) * 18446744073709551616 + 7441670999291024672) * 18446744073709551616 + 605581731814788198) * 18446744073709551616 + 12421040787379661901) * 18446744073709551616 + 7416364697801614793) * 18446744073709551616 + 3195585588285676888) * 18446744073709551616 + 9228250570088198752) * 18446744073709551616 + 7424558257377928949) * 18446744073709551616 + 6946393769395970150) * 18446744073709551616 + 13068432971150027062) * 18446744073709551616 + 7370471051703965792) * 18446744073709551616 + 1248869323367604326) * 18446744073709551616 + 888447079182357856) * 18446744073709551616 + 7280399084490347715) * 18446744073709551616 + 1469766951747791973) * 18446744073709551616 + 7362088817976779563) * 18446744073709551616 + 6837343107652281513) * 18446744073709551616 + 3199155887325718884) * 18446744073709551616 + 9664817722296734292) * 18446744073709551616 + 7235363017349686645) * 18446744073709551616 + 6946041925647027301) * 18446744073709551616 + 1539216164631401044) * 18446744073709551616 + 7255950331640374409) * 18446744073709551616 + 4712006749249740900) * 18446744073709551616 + 5931347689590737976) * 18446744073709551616 + 6749010603268662246) * 18446744073709551616 + 3847101164736951650) * 18446744073709551616 + 11751127645501492280) * 18446744073709551616 + 7100255095587759189) * 18446744073709551616 + 6657283663608753252) * 18446744073709551616 + 2313834351468737888) * 18446744073709551616 + 7193757562469375305) * 18446744073709551616 + 4711408615185276003) * 18446744073709551616 + 8017635668398319916) * 18446744073709551616 + 6063569560917795334) * 18446744073709551616 + 2329490293362351203) * 18446744073709551616 + 8237191372560613452) * 18446744073709551616 + 6359140274549056236) * 18446744073709551616 + 5216023051467316322) * 18446744073709551616 + 15374271595403168044) * 18446744073709551616 + 7121699963599610409) * 18446744073709551616 + 3194149587505209442) * 18446744073709551616 + 441444860808041820) * 18446744073709551616 + 7093820744516002389) * 18446744073709551616 + 6656938520030760545) * 18446744073709551616 + 17021446764619613749) * 18446744073709551616 + 7045354234282598819) * 18446744073709551616 + 1468689563432345697) * 18446744073709551616 + 8237190711705939780) * 18446744073709551616 + 6993050482356871273) * 18446744073709551616 + 3846154536727691361) * 18446744073709551616 + 9890011186104107085) * 18446744073709551616 + 6016818316840821109) * 18446744073709551616 + 6652773363814325345) * 18446744073709551616 + 6150882738651084124) * 18446744073709551616 + 7004606367484633324) * 18446744073709551616 + 6512510022430430304) * 18446744073709551616 + 17680112641883717697) * 18446744073709551616 + 5980789516449898677) * 18446744073709551616 + 6656471072715573344) * 18446744073709551616 + 8456740257471669021) * 18446744073709551616 + 5963632735550201941) * 18446744073709551616 + 6652562257562324319) * 18446744073709551616 + 17021460109452093740) * 18446744073709551616 + 6883248836415414051) * 18446744073709551616 + 2116378551423865440) * 18446744073709551616 + 3630006892847121972) * 18446744073709551616 + 6914538767615287221) * 18446744073709551616 + 6944433391578928223) * 18446744073709551616 + 5281701145853495636) * 18446744073709551616 + 6323071876857880274) * 18446744073709551616 + 5791118141520891484) * 18446744073709551616 + 17024271573602502990) * 18446744073709551616 + 6514811295756213030) * 18446744073709551616 + 4636878360939595870) * 18446744073709551616 + 15374266647600475192) * 18446744073709551616 + 6505804111787351535) * 18446744073709551616 + 4925966266095190610) * 18446744073709551616 + 7358972226095196488) * 18446744073709551616 + 6486956282187636405) * 18446744073709551616 + 6655918173178962014) * 18446744073709551616 + 4836393347375314268) * 18446744073709551616 + 6777711131717950572) * 18446744073709551616 + 4060849669657680989) * 18446744073709551616 + 17241007718154390584) * 18446744073709551616 + 6550840053044632262) * 18446744073709551616 + 3773477024240390236) * 18446744073709551616 + 3186386785191971116) * 18446744073709551616 + 5890717511705448835) * 18446744073709551616 + 1467528461903938653) * 18446744073709551616 + 5272692297264081196) * 18446744073709551616 + 5864553531936890121) * 18446744073709551616 + 3192246281248456797) * 18446744073709551616 + 6150893661759278136) * 18446744073709551616 + 5855546329997794549) * 18446744073709551616 + 6652101510594649180) * 18446744073709551616 + 12629320874925402434) * 18446744073709551616 + 6469762108514000085) * 18446744073709551616 + 6655351873115797595) * 18446744073709551616 + 16375753129080951376) * 18446744073709551616 + 6641745517182475381) * 18446744073709551616 + 6655284854444013658) * 18446744073709551616 + 9887190788488303964) * 18446744073709551616 + 6625446356912266150) * 18446744073709551616 + 2330683353538583643) * 18446744073709551616 + 8017633620117817665) * 18446744073709551616 + 6559823100087655317) * 18446744073709551616 + 6654887775938221147) * 18446744073709551616 + 8456722999085323612) * 18446744073709551616 + 6571403157088262304) * 18446744073709551616 + 4706437568350477402) * 18446744073709551616 + 17460555575964894752) * 18446744073709551616 + 5801503124805671558) * 18446744073709551616 + 2331304796630238298) * 18446744073709551616 + 883367348010599968) * 18446744073709551616 + 6518217578098481187) * 18446744073709551616 + 2976988292757937242) * 18446744073709551616 + 3625496747823461724) * 18446744073709551616 + 6473181572494088620) * 18446744073709551616 + 5573605003119635545) * 18446744073709551616 + 2753486105198781984) * 18446744073709551616 + 6396015649581848544) * 18446744073709551616 + 3051666349408801880) * 18446744073709551616 + 11760122887633720672) * 18446744073709551616 + 6428149978868242677) * 18446744073709551616 + 6942533435372686424) * 18446744073709551616 + 10763700318825332764) * 18446744073709551616 + 6359140227049871366) * 18446744073709551616 + 2907128880123024471) * 18446744073709551616 + 13857109814860562460) * 18446744073709551616 + 6279742290852599564) * 18446744073709551616 + 4058703422762333782) * 18446744073709551616 + 16582345389371500084) * 18446744073709551616 + 6314970636226417411) * 18446744073709551616 + 2906988142613897303) * 18446744073709551616 + 10323471543519422786) * 18446744073709551616 + 5911315720412091782) * 18446744073709551616 + 5501026343603419221) * 18446744073709551616 + 7588092484246406744) * 18446744073709551616 + 6296969438397485414) * 18446744073709551616 + 5499148205847619669) * 18446744073709551616 + 2543496551042467392) * 18446744073709551616 + 5802369498375803590) * 18446744073709551616 + 3769625211557854295) * 18446744073709551616 + 5931336432329600056) * 18446744073709551616 + 6046436897515262918) * 18446744073709551616 + 6364859835818923095) * 18446744073709551616 + 1319649851060021582) * 18446744073709551616 + 6260940638594553522) * 18446744073709551616 + 5788968544591498835) * 18446744073709551616 + 12193027350586508052) * 18446744073709551616 + 6226579798667056678) * 18446744073709551616 + 3122584574450936661) * 18446744073709551616 + 224991565789425492) * 18446744073709551616 + 6189680185166550307) * 18446744073709551616 + 2978149376969561173) * 18446744073709551616 + 7578525070563620192) * 18446744073709551616 + 6200423514945377746) * 18446744073709551616 + 6149016941501173077) * 18446744073709551616 + 9890280166885787213) * 18446744073709551616 + 6072576698432378153) * 18446744073709551616 + 5500326023388550228) * 18446744073709551616 + 15156113245880961357) * 18446744073709551616 + 6091471801792877638) * 18446744073709551616 + 2329285977214364753) * 18446744073709551616 + 7368262713204803104) * 18446744073709551616 + 6035690277460530188) * 18446744073709551616 + 5643369002922549331) * 18446744073709551616 + 17460547892267951648) * 18446744073709551616 + 6012099152115290921) * 18446744073709551616 + 4778607505708558674) * 18446744073709551616 + 11970659658841130548) * 18446744073709551616 + 6012956771286537010) * 18446744073709551616 + 5787980178104341586) * 18446744073709551616 + 15154703671906955076) * 18446744073709551616 + 5912162333140078857) * 18446744073709551616 + 3913881248676066898) * 18446744073709551616 + 9679450161013748304) * 18446744073709551616 + 5903155137594282534) * 18446744073709551616 + 4346556726547069009) * 18446744073709551616 + 9893934806265267766) * 18446744073709551616 + 5896725190810030470) * 18446744073709551616 + 2328768171544950865) * 18446744073709551616 + 5053127980601119312) * 18446744073709551616 + 5832812775352062121) * 18446744073709551616 + 5643157806441975888) * 18446744073709551616 + 3405935231798029368) * 18446744073709551616 + 5587070806581004969) * 18446744073709551616 + 3192956707253333069) * 18446744073709551616 + 447345677921388853) * 18446744073709551616 + 5686124713323350630) * 18446744073709551616 + 2328431506265549898) * 18446744073709551616 + 5053126958935616568) * 18446744073709551616 + 5460956814821314610) * 18446744073709551616 + 5786716744633104202) * 18446744073709551616 + 660984498049631776) * 18446744073709551616 + 5770619995931561900) * 18446744073709551616 + 6506441701633433680) * 18446744073709551616 + 1539192924276483649) * 18446744073709551616 + 5297957536450564085) * 18446744073709551616 + 6651766417021226575) * 18446744073709551616 + 13068407708553537836) * 18446744073709551616 + 5639422949903124835) * 18446744073709551616 + 1463478908698894415) * 18446744073709551616 + 3625484614322007096) * 18446744073709551616 + 5632119999678597417) * 18446744073709551616 + 3192825981325555788) * 18446744073709551616 + 9887451810662126940) * 18446744073709551616 + 5688697568386436582) * 18446744073709551616 + 4705212853825970254) * 18446744073709551616 + 14071865038454296388) * 18446744073709551616 + 5605085191131123241) * 18446744073709551616 + 3192499271748692301) * 18446744073709551616 + 16582339354405268564) * 18446744073709551616 + 5641123907044658706) * 18446744073709551616 + 5786115402004775245) * 18446744073709551616 + 14496046664303618348) * 18446744073709551616 + 5590476000099323148) * 18446744073709551616 + 6506445000218848333) * 18446744073709551616 + 10762562212352190785) * 18446744073709551616 + 5514987924212239462) * 18446744073709551616 + 2327645621715095628) * 18446744073709551616 + 14721789031994955100) * 18446744073709551616 + 5544582381969361734) * 18446744073709551616 + 2975830558324907084) * 18446744073709551616 + 10543010755728132430) * 18446744073709551616 + 5490539183424162767) * 18446744073709551616 + 4921181234187221068) * 18446744073709551616 + 1539188388791020610) * 18446744073709551616 + 5398751947063905257) * 18446744073709551616 + 6074029011398646859) * 18446744073709551616 + 12848852841758683728) * 18446744073709551616 + 5424953310714022677) * 18446744073709551616 + 6650394226432561226) * 18446744073709551616 + 12848851703374163000) * 18446744073709551616 + 5325875212132501801) * 18446744073709551616 + 3191559343854860361) * 18446744073709551616 + 9887451810661832028) * 18446744073709551616 + 5364438382328498406) * 18446744073709551616 + 2326746139546767434) * 18446744073709551616 + 1100084237853914460) * 18446744073709551616 + 5315172566151481746) * 18446744073709551616 + 5785270981291618633) * 18446744073709551616 + 3625478029952215363) * 18446744073709551616 + 5244771929591924716) * 18446744073709551616 + 4847716222213112643) * 18446744073709551616 + 7581600692548617795) * 18446744073709551616 + 3604629222568172390) * 18446744073709551616 + 2325908225723542596) * 18446744073709551616 + 9670709743500494368) * 18446744073709551616 + 3594764403655777091) * 18446744073709551616 + 1461181912894221380) * 18446744073709551616 + 7364864672516653855) * 18446744073709551616 + 1955428965365467264) * 18446744073709551616 + 1316219001269264456) * 18446744073709551616 + 6935622866373718608) * 18446744073709551616 + 5056478342198804777) * 18446744073709551616 + 3184509167442733850) * 18446744073709551616 + 16582333208910498872) * 18446744073709551616 + 4821445628543119750) * 18446744073709551616 + 3975911197121061146) * 18446744073709551616 + 14276482175890957087) * 18446744073709551616 + 1919399970290812928) * 18446744073709551616 + 1304463980834937927) * 18446744073709551616 + 12629297648311117377) * 18446744073709551616 + 4667453460306800867) * 18446744073709551616 + 2966960792880223303) * 18446744073709551616 + 17680084917800830529) * 18446744073709551616 + 4658446260515194595) * 18446744073709551616 + 4553353804881534754) * 18446744073709551616 + 11751327403220647989) * 18446744073709551616 + 1864499152420358069) * 18446744073709551616 + 6649444248322854459) * 18446744073709551616 + 2544280502698205202) * 18446744073709551616 + 5140116010569844489) * 18446744073709551616 + 3190135411743861056) * 18446744073709551616 + 9445239190783967271) * 18446744073709551616 + 3503832587058750080) * 18446744073709551616 + 655695993797696582) * 18446744073709551616 + 14725159585124356688) * 18446744073709551616 + 5074518042947896713) * 18446744073709551616 + 5711700360321117242) * 18446744073709551616 + 16595542139890050603) * 18446744073709551616 + 1821178586792478220) * 18446744073709551616 + 4054340513074588725) * 18446744073709551616 + 9671247129806521889) * 18446744073709551616 + 1812171387051984466) * 18446744073709551616 + 5783684381650862403) * 18446744073709551616 + 11973171616834470733) * 18446744073709551616 + 4207278133644042787) * 18446744073709551616 + 1520249734826184774) * 18446744073709551616 + 1100080252509489452) * 18446744073709551616 + 4604450382691904454) * 18446744073709551616 + 3108053432060485701) * 18446744073709551616 + 9884328622093288212) * 18446744073709551616 + 5001577447505467555) * 18446744073709551616 + 1460820023234144581) * 18446744073709551616 + 5053065720083327276) * 18446744073709551616 + 1757270569617999273) * 18446744073709551616 + 5483202950594911301) * 18446744073709551616 + 8237158250324511041) * 18446744073709551616 + 4983563025375905027) * 18446744073709551616 + 5419206026025178392) * 18446744073709551616 + 2527721196561429852) * 18446744073709551616 + 4958256775961395881) * 18446744073709551616 + 4702893996597527338) * 18446744073709551616 + 7152041402201269012) * 18446744073709551616 + 4968979213941228169) * 18446744073709551616 + 4702858811801813287) * 18446744073709551616 + 11753587586824127252) * 18446744073709551616 + 1702369746325870464) * 18446744073709551616 + 595835642985992260) * 18446744073709551616 + 5498402303280546639) * 18446744073709551616 + 2847151419198609251) * 18446744073709551616 + 1460456402692755524) * 18446744073709551616 + 5272662270290404896) * 18446744073709551616 + 4909006305781426016) * 18446744073709551616 + 1234373365037271108) * 18446744073709551616 + 1539179880661634126) * 18446744073709551616 + 4875514106835581379) * 18446744073709551616 + 5704340220472925473) * 18446744073709551616 + 4833795214483363944) * 18446744073709551616 + 2386916888331174735) * 18446744073709551616 + 6576116666741834306) * 18446744073709551616 + 5492203119350899523) * 18446744073709551616 + 2991293057831872227) * 18446744073709551616 + 2096112352758160450) * 18446744073709551616 + 17240978443655588920) * 18446744073709551616 + 3729898761430057443) * 18446744073709551616 + 3688416385723211041) * 18446744073709551616 + 222108783739099240) * 18446744073709551616 + 4839491918795912096) * 18446744073709551616 + 6429205458780688662) * 18446744073709551616 + 11531540604903420496) * 18446744073709551616 + 4108214311919097475) * 18446744073709551616 + 1459940512191484182) * 18446744073709551616 + 6919805291727074652) * 18446744073709551616 + 4796984799267797120) * 18446744073709551616 + 5703316420241131586) * 18446744073709551616 + 6150863974942925647) * 18446744073709551616 + 2748072178004279808) * 18446744073709551616 + 1315602342288235585) * 18446744073709551616 + 13860463037292579919) * 18446744073709551616 + 4696190362883932361) * 18446744073709551616 + 3981297709239127859) * 18446744073709551616 + 7365408243760612896) * 18446744073709551616 + 4733934398627922089) * 18446744073709551616 + 3981262524783146799) * 18446744073709551616 + 11973700069625275936) * 18446744073709551616 + 4725784820155695238) * 18446744073709551616 + 2972417673799093569) * 18446744073709551616 + 4849030735545279253) * 18446744073709551616 + 1550104966995132687) * 18446744073709551616 + 4917940878737558327) * 18446744073709551616 + 11980455194188408352) * 18446744073709551616 + 4680748681892533571) * 18446744073709551616 + 1459400871467176000) * 18446744073709551616 + 9893915127277126479) * 18446744073709551616 + 2324725013180334194) * 18446744073709551616 + 5782709076096533312) * 18446744073709551616 + 660972816458802755) * 18446744073709551616 + 3640644765854274822) * 18446744073709551616 + 2323835659074743359) * 18446744073709551616 + 2543476348118942506) * 18446744073709551616 + 4568374326974758400) * 18446744073709551616 + 5493617713561476671) * 18446744073709551616 + 17021424787655706924) * 18446744073709551616 + 4531549478754204963) * 18446744073709551616 + 3908142794133161023) * 18446744073709551616 + 12190187287220166732) * 18446744073709551616 + 4350547870780505120) * 18446744073709551616 + 2035240382467427388) * 18446744073709551616 + 7951170819549495) * 18446744073709551616 + 4560224744691744099) * 18446744073709551616 + 4628824339157429311) * 18446744073709551616 + 444518146330510123) * 18446744073709551616 + 4513485604902944364) * 18446744073709551616 + 4052757169050105662) * 18446744073709551616 + 444517046818816823) * 18446744073709551616 + 4441441200710303075) * 18446744073709551616 + 1458398997271420988) * 18446744073709551616 + 7148687067306582804) * 18446744073709551616 + 4380938370712812681) * 18446744073709551616 + 3187535019396964412) * 18446744073709551616 + 2537281424360925484) * 18446744073709551616 + 4154055226990541510) * 18446744073709551616 + 2322031252995249199) * 18446744073709551616 + 9232139130578665480) * 18446744073709551616 + 4308046243053714310) * 18446744073709551616 + 3114984749624666937) * 18446744073709551616 + 7142489119907799083) * 18446744073709551616 + 3413762763469823968) * 18446744073709551616 + 592937123985107767) * 18446744073709551616 + 16582305793511351071) * 18446744073709551616 + 4314481685251242758) * 18446744073709551616 + 2970799192800438585) * 18446744073709551616 + 2530802826602291231) * 18446744073709551616 + 2684166404999494578) * 18446744073709551616 + 6069243902119258935) * 18446744073709551616 + 11970619500206039839) * 18446744073709551616 + 2279688082521340780) * 18446744073709551616 + 6141586441503520827) * 18446744073709551616 + 669972580756062996) * 18446744073709551616 + 3377758194898902912) * 18446744073709551616 + 593056077425300794) * 18446744073709551616 + 12849960036880173389) * 18446744073709551616 + 4208967045345979110) * 18446744073709551616 + 5564696703508291634) * 18446744073709551616 + 4840002919877010196) * 18446744073709551616 + 4194364430394866153) * 18446744073709551616 + 5492287308738994212) * 18446744073709551616 + 16155859370723196936) * 18446744073709551616 + 4159188852405254517) * 18446744073709551616 + 6933666955805874489) * 18446744073709551616 + 3192270435521194326) * 18446744073709551616 + 4091895438290204809) * 18446744073709551616 + 3906988315059956014) * 18446744073709551616 + 9231574806202097672) * 18446744073709551616 + 4059252035576739858) * 18446744073709551616 + 6068585449170488631) * 18446744073709551616 + 14501933474840544811) * 18446744073709551616 + 3991913519421009507) * 18446744073709551616 + 2242514524816366646) * 18446744073709551616 + 17241247012288342339) * 18446744073709551616 + 3560448679140406470) * 18446744073709551616 + 4839793179792649011) * 18446744073709551616 + 7358942630882225988) * 18446744073709551616 + 3893717231799973257) * 18446744073709551616 + 3185353643860050227) * 18446744073709551616 + 14279563419788919595) * 18446744073709551616 + 2612966426324251747) * 18446744073709551616 + 4699263447582577719) * 18446744073709551616 + 1540290197973198368) * 18446744073709551616 + 3765912206623126854) * 18446744073709551616 + 2320377587418993710) * 18446744073709551616 + 2314608453670060040) * 18446744073709551616 + 3961030445461746374) * 18446744073709551616 + 2321277249987432501) * 18446744073709551616 + 2966801943615505183) * 18446744073709551616 + 3927234766119515724) * 18446744073709551616 + 6068099568163445813) * 18446744073709551616 + 17248845724632069468) * 18446744073709551616 + 3860236020990555468) * 18446744073709551616 + 5635459128641343284) * 18446744073709551616 + 447872756658374176) * 18446744073709551616 + 3621825540888927907) * 18446744073709551616 + 1456083610328506420) * 18446744073709551616 + 15593771663311015748) * 18446744073709551616 + 3777502164215804972) * 18446744073709551616 + 4049868699933345843) * 18446744073709551616 + 17899613710451978074) * 18446744073709551616 + 3713565559453659986) * 18446744073709551616 + 5779011499876699954) * 18446744073709551616 + 17027603093848763448) * 18446744073709551616 + 3640632748488466019) * 18446744073709551616 + 1455354685558240562) * 18446744073709551616 + 5053079340178350868) * 18446744073709551616 + 3608892045946204591) * 18446744073709551616 + 4913827699986544688) * 18446744073709551616 + 16808050112913311285) * 18446744073709551616 + 3460498648845005333) * 18446744073709551616 + 6643248448395821617) * 18446744073709551616 + 880507368107501109) * 18446744073709551616 + 3451491449053392451) * 18446744073709551616 + 4837889778773070897) * 18446744073709551616 + 17899611459754698292) * 18446744073709551616 + 3323754583939685920) * 18446744073709551616 + 590452433735536687) * 18446744073709551616 + 238442303845163016) * 18446744073709551616 + 3563856047037755104) * 18446744073709551616 + 5700923844738767921) * 18446744073709551616 + 1319606107201664348) * 18446744073709551616 + 3517962428858904224) * 18446744073709551616 + 5700888660356393008) * 18446744073709551616 + 8456687291831691604) * 18446744073709551616 + 2558142571583385621) * 18446744073709551616 + 6642794401586237219) * 18446744073709551616 + 4616503391322887516) * 18446744073709551616 + 3436897625801956675) * 18446744073709551616 + 1454545449304547375) * 18446744073709551616 + 6150841959090957389) * 18446744073709551616 + 3390146393635434185) * 18446744073709551616 + 3183664738051774756) * 18446744073709551616 + 14062822452106257172) * 18446744073709551616 + 2531042980792118831) * 18446744073709551616 + 6498154797994040109) * 18446744073709551616 + 8017582905157798979) * 18446744073709551616 + 3182980795209558729) * 18446744073709551616 + 4839796482452829993) * 18446744073709551616 + 9887135426205509932) * 18446744073709551616 + 2866050947706400277) * 18446744073709551616 + 6642052179667206956) * 18446744073709551616 + 880500221281921334) * 18446744073709551616 + 2938928780640659142) * 18446744073709551616 + 3901317132849461021) * 18446744073709551616 + 2527695835784664412) * 18446744073709551616 + 3209154672190041510) * 18446744073709551616 + 6137709563193204775) * 18446744073709551616 + 7148380990772355161) * 18446744073709551616 + 2684230164862741877) * 18446744073709551616 + 6642055529727014955) * 18446744073709551616 + 12202266285000001078) * 18446744073709551616 + 2676069589075635512) * 18446744073709551616 + 7506663116791764008) * 18446744073709551616 + 7358913402219845736) * 18446744073709551616 + 3221582454856494182) * 18446744073709551616 + 4407975359476539430) * 18446744073709551616 + 4845904672708113756) * 18446744073709551616 + 3175688836828048332) * 18446744073709551616 + 4047479697599713066) * 18446744073709551616 + 16811421365283973430) * 18446744073709551616 + 2965951480112883526) * 18446744073709551616 + 3901528290625795868) * 18446744073709551616 + 9445222350265748536) * 18446744073709551616 + 3065053768102324489) * 18446744073709551616 + 3182749995977884198) * 18446744073709551616 + 231420089560937824) * 18446744073709551616 + 3101058318803151590) * 18446744073709551616 + 2315835504504866858) * 18446744073709551616 + 15593760615849166434) * 18446744073709551616 + 2026628810767346258) * 18446744073709551616 + 5776478224935303209) * 18446744073709551616 + 16582294373796675592) * 18446744073709551616 + 3015274478618942432) * 18446744073709551616 + 588165449413447716) * 18446744073709551616 + 13857325090026903656) * 18446744073709551616 + 2966808003432556789) * 18446744073709551616 + 6640788892279394088) * 18446744073709551616 + 10103870196770425143) * 18446744073709551616 + 2893892781681812966) * 18446744073709551616 + 3036731609052296995) * 18446744073709551616 + 7145849215127117867) * 18446744073709551616 + 2870301663083636620) * 18446744073709551616 + 4046318574586180903) * 18446744073709551616 + 5053081814649209620) * 18446744073709551616 + 2630189162451969781) * 18446744073709551616 + 6640225942292418342) * 18446744073709551616 + 10103867997881256246) * 18446744073709551616 + 2749777589262820835) * 18446744073709551616 + 1451390872972174883) * 18446744073709551616 + 4619879029458449761) * 18446744073709551616 + 2708176464932250668) * 18446744073709551616 + 6423624337733728293) * 18446744073709551616 + 660943816486077994) * 18446744073709551616 + 2640833572691649635) * 18446744073709551616 + 3036305939148135460) * 18446744073709551616 + 3412079315672885548) * 18446744073709551616 + 2577783174454846342) * 18446744073709551616 + 6495147375814977571) * 18446744073709551616 + 2331214168153304131) * 18446744073709551616 + 2471412012744384777) * 18446744073709551616 + 3972396062674928158) * 18446744073709551616 + 5059263281150200117) * 18446744073709551616 + 2461547193294987430) * 18446744073709551616 + 2314502041772444702) * 18446744073709551616 + 2533869639577043028) * 18446744073709551616 + 2518163248817643657) * 18446744073709551616 + 3179442716388242972) * 18446744073709551616 + 16585104200742855512) * 18446744073709551616 + 2072533388125020853) * 18446744073709551616 + 6639023119413944351) * 18446744073709551616 + 9464910291304031016) * 18446744073709551616 + 2063526187258094162) * 18446744073709551616 + 5774226390627661857) * 18446744073709551616 + 16811692532338534700) * 18446744073709551616 + 2262581756344802438) * 18446744073709551616 + 3035963999486433309) * 18446744073709551616 + 9451403877919339868) * 18446744073709551616 + 2418226435263701321) * 18446744073709551616 + 3179333916328935964) * 18446744073709551616 + 234217567988815196) * 18446744073709551616 + 2243736114646228323) * 18446744073709551616 + 2890047742722191392) * 18446744073709551616 + 15154648670535715896) * 18446744073709551616 + 2335484881854210089) * 18446744073709551616 + 3179266794534090269) * 18446744073709551616 + 5055888794786460244) * 18446744073709551616 + 2218389090372493225) * 18446744073709551616 + 3178950130909195039) * 18446744073709551616 + 7358912866505671467) * 18446744073709551616 + 2243671257416736498) * 18446744073709551616 + 5773276408214598942) * 18446744073709551616 + 11970601358464910133) * 18446744073709551616 + 2189615964294749740) * 18446744073709551616 + 5701007613457157661) * 18446744073709551616 + 14498808650075571023) * 18446744073709551616 + 2000487865676275011) * 18446744073709551616 + 1449369974749286172) * 18446744073709551616 + 17021386442588072247) * 18446744073709551616 + 2056223205358509126) * 18446744073709551616 + 5628415652441503259) * 18446744073709551616 + 16585380590645912374) * 18446744073709551616 + 1982474558343486284) * 18446744073709551616 + 5700128004100411162) * 18446744073709551616 + 2969870281337259599) * 18446744073709551616 + 1722124479006184902) * 18446744073709551616 + 2313568521957423130) * 18446744073709551616 + 664027134684546615) * 18446744073709551616 + 1641046486204554069) * 18446744073709551616 + 6636953795471756569) * 18446744073709551616 + 9667285589226390349) * 18446744073709551616 + 1766327047026185891) * 18446744073709551616 + 2239840512062277914) * 18446744073709551616 + 17460485232818547011) * 18446744073709551616 + 1795014409790363270) * 18446744073709551616 + 3104499806214904858) * 18446744073709551616 + 10542955080047028524) * 18446744073709551616 + 1604210645989071424) * 18446744073709551616 + 5267581383853887513) * 18446744073709551616 + 17030108881199148088) * 18446744073709551616 + 1840087788872996387) * 18446744073709551616 + 3825002027753156889) * 18446744073709551616 + 5931268400043592003) * 18446744073709551616 + 1795014408716621606) * 18446744073709551616 + 3104394253067181080) * 18446744073709551616 + 12848795615359437121) * 18446744073709551616 + 1758985603645249606) * 18446744073709551616 + 3105273862355437847) * 18446744073709551616 + 17680032429204024399) * 18446744073709551616 + 1696817022118664009) * 18446744073709551616 + 5626726793909510167) * 18446744073709551616 + 13817516926620240) * 18446744073709551616 + 1633767723089008233) * 18446744073709551616 + 6275283730515441174) * 18446744073709551616 + 660927297755664976) * 18446744073709551616 + 1562542455008728425) * 18446744073709551616 + 3176522366111329045) * 18446744073709551616 + 441375794440490063) * 18446744073709551616 + 1471612837486859177) * 18446744073709551616 + 3968455412789169937) * 18446744073709551616 + 7365373746582865440) * 18446744073709551616 + 937680058824722883) * 18446744073709551616 + 3100731775184475156) * 18446744073709551616 + 17460478072906287415) * 18446744073709551616 + 1344654416450883654) * 18446744073709551616 + 3102740587355518729) * 18446744073709551616 + 11757499924240229141) * 18446744073709551616 + 253068083774362802) * 18446744073709551616 + 5770032844437334290) * 18446744073709551616 + 9664743506212684609) * 18446744073709551616 + 1207854274350878467) * 18446744073709551616 + 1444283620930898700) * 18446744073709551616 + 9241678356222033939) * 18446744073709551616 + 378312278799815794) * 18446744073709551616 + 5770324176378872594) * 18446744073709551616 + 7578451953622976043) * 18446744073709551616 + 1073580807341935715) * 18446744073709551616 + 4830501111794441989) * 18446744073709551616 + 2527930352472962396) * 18446744073709551616 + 1446306474103739369) * 18446744073709551616 + 3174970998047052809) * 18446744073709551616 + 2327538299034058795) * 18446744073709551616 + 540452867480814368) * 18446744073709551616 + 582008183930900499) * 18446744073709551616 + 7806729697518365752) * 18446744073709551616 + 1371713399709175715) * 18446744073709551616 + 3823172440217900812) * 18446744073709551616 + 4633932438082609203) * 18446744073709551616 + 630535865345705184) * 18446744073709551616 + 649362805946994706) * 18446744073709551616 + 12629239635798812972) * 18446744073709551616 + 1271777683565121158) * 18446744073709551616 + 2309822464120800010) * 18446744073709551616 + 9451656227831726869) * 18446744073709551616 + 208032076763238962) * 18446744073709551616 + 5769402824258044177) * 18446744073709551616 + 16801821654183429675) * 18446744073709551616 + 1271739158683783552) * 18446744073709551616 + 5407240040556273412) * 18446744073709551616 + 11531751344651203932) * 18446744073709551616 + 1248148081423094028) * 18446744073709551616 + 5625255660129701391) * 18446744073709551616 + 11976497089750106199) * 18446744073709551616 + 864778060744296096) * 18446744073709551616 + 3820741406960388354) * 18446744073709551616 + 11531484942123946576) * 18446744073709551616 + 1165393333925187561) * 18446744073709551616 + 6273454143057769999) * 18446744073709551616 + 9884290539355627599) * 18446744073709551616 + 729643640156655456) * 18446744073709551616 + 2812638829433852164) * 18446744073709551616 + 6920065051345769040) * 18446744073709551616 + 1094168065844907753) * 18446744073709551616 + 3174692778653657870) * 18446744073709551616 + 9664739932765930307) * 18446744073709551616 + 721467680332121155) * 18446744073709551616 + 1513881362542376974) * 18446744073709551616 + 5275701058483390007) * 18446744073709551616 + 1001535305295072672) * 18446744073709551616 + 5480177334170433037) * 18446744073709551616 + 4623522399043523932) * 18446744073709551616 + 932901586375806130) * 18446744073709551616 + 5767749158677594380) * 18446744073709551616 + 7578442333063759403) * 18446744073709551616 + 875422391525510147) * 18446744073709551616 + 3101822490855543817) * 18446744073709551616 + 16153013559985815571) * 18446744073709551616 + 297246421786823570) * 18446744073709551616 + 5767822868885557003) * 18446744073709551616 + 3192501332976790584) * 18446744073709551616 + 776394892924881158) * 18446744073709551616 + 3822014705948643082) * 18446744073709551616 + 4843347222299550495) * 18446744073709551616 + 721442397959948320) * 18446744073709551616 + 2235368793591253001) * 18446744073709551616 + 15374173889387662415) * 18446744073709551616 + 678979256362404137) * 18446744073709551616 + 5623035737431157768) * 18446744073709551616 + 14282612765750616873) * 18446744073709551616 + 613365896111720512) * 18446744073709551616 + 5694837149497561859) * 18446744073709551616 + 16143161752140902992) * 18446744073709551616 + 561910947887187849) * 18446744073709551616 + 5694635938899635207) * 18446744073709551616 + 2762684620092139086) * 18446744073709551616 + 488138111314167430) * 18446744073709551616 + 3100277724171084038) * 18446744073709551616 + 2747202383557026602) * 18446744073709551616 + 414418051299476864) * 18446744073709551616 + 3099532109244682245) * 18446744073709551616 + 5498619357519219023) * 18446744073709551616 + 353874539419796646) * 18446744073709551616 + 5693823399758277380) * 18446744073709551616 + 5053043331588948790) * 18446744073709551616 + 280113797473895346) * 18446744073709551616 + 5765609470242145027) * 18446744073709551616 + 5272592726611920427) * 18446744073709551616 + 208889628957278883) * 18446744073709551616 + 3099183662791595010) * 18446744073709551616 + 5931243111274645827) * 18446744073709551616 + 137689649744380326) * 18446744073709551616 + 3098905490627969793) * 18446744073709551616 + 4839963474895373076) * 18446744073709551616 + 63132861380886688) * 18446744073709551616 + 3098617414269539072) * 18446744073709551616 + 4614219430790955135) 17 5 13 10 1 6
def s66Data : (Nat → Nat × Nat) := fun i => decodeNode 10 23 ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((100253 * 18446744073709551616 + 13946587586705534792) * 18446744073709551616 + 16780009584788217905) * 18446744073709551616 + 12051743440728661132) * 18446744073709551616 + 10679798979197941972) * 18446744073709551616 + 10545645977556253350) * 18446744073709551616 + 9724763589463104661) * 18446744073709551616 + 3717627372635999262) * 18446744073709551616 + 12219713790748042827) * 18446744073709551616 + 2687683087049526576) * 18446744073709551616 + 8730896557907402409) * 18446744073709551616 + 9053628311615698725) * 18446744073709551616 + 842182026480397527) * 18446744073709551616 + 12274792045567977816) * 18446744073709551616 + 2662384370536097098) * 18446744073709551616 + 12820223476554684714) * 18446744073709551616 + 6094026329848630937) * 18446744073709551616 + 2493184968285751722) * 18446744073709551616 + 5337561403620927562) * 18446744073709551616 + 3625558660931108114) * 18446744073709551616 + 5143608343562614443) * 18446744073709551616 + 10512690311634765618) * 18446744073709551616 + 5804456698211750454) * 18446744073709551616 + 10557672018415453873) * 18446744073709551616 + 8649060600779167068) * 18446744073709551616 + 9864186180399145642) * 18446744073709551616 + 16447521633667256560) * 18446744073709551616 + 748066678546717829) * 18446744073709551616 + 7690189200814156516) * 18446744073709551616 + 2532439453680558288) * 18446744073709551616 + 2357960140438405546) * 18446744073709551616 + 13331439132368602119) * 18446744073709551616 + 6181201801779647520) * 18446744073709551616 + 1702994167770042968) * 18446744073709551616 + 18172272948235464338) * 18446744073709551616 + 14399350991986630486) * 18446744073709551616 + 2035074168283629815) * 18446744073709551616 + 10989327768937587207) * 18446744073709551616 + 13368670933714125595) * 18446744073709551616 + 13656650727534163504) * 18446744073709551616 + 16278596220591708064) * 18446744073709551616 + 14127582639030672444) * 18446744073709551616 + 11970700929259378817) * 18446744073709551616 + 16312534517502405098) * 18446744073709551616 + 10289123562025270057) * 18446744073709551616 + 3203818918380392916) * 18446744073709551616 + 10566473138672364174) * 18446744073709551616 + 9388629779927394636) * 18446744073709551616 + 8351011699457903275) * 18446744073709551616 + 257644192336678451) * 18446744073709551616 + 1016798233714306161) * 18446744073709551616 + 12304083433185167971) * 18446744073709551616 + 10040220192800111765) * 18446744073709551616 + 2011613936735252306) * 18446744073709551616 + 11015476423066561401) * 18446744073709551616 + 2686100627647516763) * 18446744073709551616 + 14165570792580808760) * 18446744073709551616 + 15768634691084836693) * 18446744073709551616 + 14318821238805830313) * 18446744073709551616 + 2897292632213078225) * 18446744073709551616 + 11912476946165618118) * 18446744073709551616 + 7974763116235417896) * 18446744073709551616 + 3662935462485478065) * 18446744073709551616 + 4149330122565355086) * 18446744073709551616 + 12397444746958253617) * 18446744073709551616 + 13068428978984113521) * 18446744073709551616 + 9775875583526705835) * 18446744073709551616 + 10093212282058059797) * 18446744073709551616 + 6656219921990898042) * 18446744073709551616 + 12322679081230576651) * 18446744073709551616 + 13643680798680729932) * 18446744073709551616 + 6749418899438138795) * 18446744073709551616 + 209793165176834844) * 18446744073709551616 + 10670772511658155608) * 18446744073709551616 + 16913462831366509186) * 18446744073709551616 + 13787213247764143447) * 18446744073709551616 + 1517748440079815716) * 18446744073709551616 + 11576556586435011225) * 18446744073709551616 + 6180379785742291988) * 18446744073709551616 + 6534204443361056880) * 18446744073709551616 + 11625322539571642978) * 18446744073709551616 + 10737922959010632682) * 18446744073709551616 + 12549198294760595614) * 18446744073709551616 + 6156767666032252132) * 18446744073709551616 + 17197991100708788910) * 18446744073709551616 + 2807251430205856469) * 18446744073709551616 + 8157051239437550786) * 18446744073709551616 + 5479008918472142885) * 18446744073709551616 + 6151998913346033025) * 18446744073709551616 + 2858380919675589929) * 18446744073709551616 + 9884653592632763520) * 18446744073709551616 + 3767230991539392795) * 18446744073709551616 + 12322468712634010120) * 18446744073709551616 + 11859122498889183824) * 18446744073709551616 + 4757675338186687770) * 18446744073709551616 + 11675638951104350227) * 18446744073709551616 + 1013353527792260159) * 18446744073709551616 + 12303973482009283169) * 18446744073709551616 + 18096962977755816528) * 18446744073709551616 + 5747884086825860818) * 18446744073709551616 + 10988173415785603573) * 18446744073709551616 + 2689746610250469455) * 18446744073709551616 + 10706779412730111136) * 18446744073709551616 + 8876938972195055812) * 18446744073709551616 + 16415836178832756521) * 18446744073709551616 + 2890803331002048631) * 18446744073709551616 + 2682155582409614595) * 18446744073709551616 + 12847088968362006824) * 18446744073709551616 + 2091451684180489033) * 18446744073709551616 + 4676251273062122384) * 18446744073709551616 + 758611930473113628) * 18446744073709551616 + 2747257621843036480) * 18446744073709551616 + 16110081464791693609) * 18446744073709551616 + 14335388682224671648) * 18446744073709551616 + 2177108478791086289) * 18446744073709551616 + 12313295638501174150) * 18446744073709551616 + 7823892559840260688) * 18446744073709551616 + 3685246752181504402) * 18446744073709551616 + 9336582784099681859) * 18446744073709551616 + 15063562369003768880) * 18446744073709551616 + 16913375367836879369) * 18446744073709551616 + 9552912203657907543) * 18446744073709551616 + 863193694857080576) * 18446744073709551616 + 2044165223544422774) * 18446744073709551616 + 10575277295471465483) * 18446744073709551616 + 11972563737999484064) * 18446744073709551616 + 6689376754062159189) * 18446744073709551616 + 14039490276617554729) * 18446744073709551616 + 2888576811107639385) * 18446744073709551616 + 6156615933409568002) * 18446744073709551616 + 14000008393164249384) * 18446744073709551616 + 1559170346720974397) * 18446744073709551616 + 1201523085391729326) * 18446744073709551616 + 12359377747198650133) * 18446744073709551616 + 4841697960952904976) * 18446744073709551616 + 12198590383126651907) * 18446744073709551616 + 14208861816718628000) * 18446744073709551616 + 2173378934907881633) * 18446744073709551616 + 12313186642150206340) * 18446744073709551616 + 15317878815545578844) * 18446744073709551616 + 2766512322153322922) * 18446744073709551616 + 16226686758602114244) * 18446744073709551616 + 10667174488274260005) * 18446744073709551616 + 7250877026198093969) * 18446744073709551616 + 2649596786234391895) * 18446744073709551616 + 642088478733050770) * 18446744073709551616 + 6361093339393745175) * 18446744073709551616 + 6179539340000319240) * 18446744073709551616 + 8730246471311540374) * 18446744073709551616 + 4887936693866400964) * 18446744073709551616 + 16292099049687484506) * 18446744073709551616 + 12542657350845245505) * 18446744073709551616 + 6156563156845068946) * 18446744073709551616 + 192392495572182183) * 18446744073709551616 + 1140919370510253696) * 18446744073709551616 + 5223519026030158322) * 18446744073709551616 + 5333340953503148047) * 18446744073709551616 + 2543159832114642192) * 18446744073709551616 + 8695009349132737098) * 18446744073709551616 + 266367169018203823) * 18446744073709551616 + 4908169905366675573) * 18446744073709551616 + 7043881554934048131) * 18446744073709551616 + 10019953868597487916) * 18446744073709551616 + 2004761777793691185) * 18446744073709551616 + 61980233760498544) * 18446744073709551616 + 14197287883494730779) * 18446744073709551616 + 5507399423676461312) * 18446744073709551616 + 15723035743689599175) * 18446744073709551616 + 14326383680869178124) * 18446744073709551616 + 4626899567497486552) * 18446744073709551616 + 14087727093879294726) * 18446744073709551616 + 11753002247390922348) * 18446744073709551616 + 3822615356966489333) * 18446744073709551616 + 4726046786099611190) * 18446744073709551616 + 3065944554782355505) * 18446744073709551616 + 11903123400706827601) * 18446744073709551616 + 9964921249916658848) * 18446744073709551616 + 10108659323065348272) * 18446744073709551616 + 16168285916675309959) * 18446744073709551616 + 937599024113561612) * 18446744073709551616 + 1539131666598998240) * 18446744073709551616 + 6938552517103026474) * 18446744073709551616 + 9440193006919879701) * 18446744073709551616 + 6636023995551010911) * 18446744073709551616 + 10556647069714294146) * 18446744073709551616 + 17981402109967070556) * 18446744073709551616 + 1677144658477603779) * 18446744073709551616 + 4662164328324661952) * 18446744073709551616 + 1568800847306707989) * 18446744073709551616 + 17352417010215451392) * 18446744073709551616 + 12449534155732200596) * 18446744073709551616 + 384538294736524632) * 18446744073709551616 + 8082467439837773993) * 18446744073709551616 + 9692114371615641861) * 18446744073709551616 + 3904913812390991984) * 18446744073709551616 + 2997286649261499733) * 18446744073709551616 + 13927921993774990634) * 18446744073709551616 + 12540891431886695976) * 18446744073709551616 + 12771172126554243985) * 18446744073709551616 + 5009975900188777136) * 18446744073709551616 + 722300060614273109) * 18446744073709551616 + 8092620262670156086) * 18446744073709551616 + 12358550914356391433) * 18446744073709551616 + 3625417949598468416) * 18446744073709551616 + 5236244422177398057) * 18446744073709551616 + 13996653298186062025) * 18446744073709551616 + 6201899412710846533) * 18446744073709551616 + 10556590726984124930) * 18446744073709551616 + 2690975796206007644) * 18446744073709551616 + 1213889569068434249) * 18446744073709551616 + 12720015555395240472) * 18446744073709551616 + 14358655980881140752) * 18446744073709551616 + 11435802004639761216) * 18446744073709551616 + 9175452007801158037) * 18446744073709551616 + 286732874907914160) * 18446744073709551616 + 14996592396273361019) * 18446744073709551616 + 9692013216533780099) * 18446744073709551616 + 14059824097300261560) * 18446744073709551616 + 2146317321218062019) * 18446744073709551616 + 9290337250624537507) * 18446744073709551616 + 2379968132030316572) * 18446744073709551616 + 11867047900744877696) * 18446744073709551616 + 15935285490648054446) * 18446744073709551616 + 491543328663149360) * 18446744073709551616 + 16156154591145525460) * 18446744073709551616 + 14718235646452377606) * 18446744073709551616 + 10982041815076152712) * 18446744073709551616 + 3723034766992263561) * 18446744073709551616 + 16254350886772901449) * 18446744073709551616 + 3966706278880827442) * 18446744073709551616 + 96938810969311745) * 18446744073709551616 + 10019949608182359584) * 18446744073709551616 + 884585797281395114) * 18446744073709551616 + 16168244822414057859) * 18446744073709551616 + 1009655876195792396) * 18446744073709551616 + 1321832936293537952) * 18446744073709551616 + 6918198366822301016) * 18446744073709551616 + 214675272716061656) * 18446744073709551616 + 8077105533325258846) * 18446744073709551616 + 7106887762014948738) * 18446744073709551616 + 17407826486039912116) * 18446744073709551616 + 1674512427437284450) * 18446744073709551616 + 52542917978784467) * 18446744073709551616 + 1154508271873209366) * 18446744073709551616 + 9317995537247765824) * 18446744073709551616 + 12009834956454002718) * 18446744073709551616 + 365442522989597616) * 18446744073709551616 + 16151959266528673946) * 18446744073709551616 + 12358207029168712964) * 18446744073709551616 + 12190128489853277552) * 18446744073709551616 + 2594495911983877513) * 18446744073709551616 + 16220573885541090409) * 18446744073709551616 + 3965650747597083682) * 18446744073709551616 + 10565520128534455681) * 18446744073709551616 + 1264036101279204139) * 18446744073709551616 + 614246642124595858) * 18446744073709551616 + 9242165853896835336) * 18446744073709551616 + 14826432207730659336) * 18446744073709551616 + 1773873105335241328) * 18446744073709551616 + 4653168946210472147) * 18446744073709551616 + 13979611415973201956) * 18446744073709551616 + 11533632042501783614) * 18446744073709551616 + 10732215517960620801) * 18446744073709551616 + 17521117900483054702) * 18446744073709551616 + 1123885735512391266) * 18446744073709551616 + 11564230922174366201) * 18446744073709551616 + 2883347593308708878) * 18446744073709551616 + 82222108741399616) * 18446744073709551616 + 7974609215694152854) * 18446744073709551616 + 234267473606085833) * 18446744073709551616 + 4618831436110422117) * 18446744073709551616 + 9727997655125072003) * 18446744073709551616 + 3625404428234532108) * 18446744073709551616 + 1750035695218482762) * 18446744073709551616 + 52442587727266534) * 18446744073709551616 + 3100108493957440535) * 18446744073709551616 + 12312891018173843936) * 18446744073709551616 + 12903799632903194958) * 18446744073709551616 + 399764882930800298) * 18446744073709551616 + 16153045171859742891) * 18446744073709551616 + 1009180887115976197) * 18446744073709551616 + 5939133711039922472) * 18446744073709551616 + 3108891469562290768) * 18446744073709551616 + 13926420885323056396) * 18446744073709551616 + 6199794775408934949) * 18446744073709551616 + 6179015972402762433) * 18446744073709551616 + 1812701114605513400) * 18446744073709551616 + 561050062984060420) * 18446744073709551616 + 12699776567431397606) * 18446744073709551616 + 3135011451066413063) * 18446744073709551616 + 2681908978108933376) * 18446744073709551616 + 3884495872716756118) * 18446744073709551616 + 123105733391681061) * 18446744073709551616 + 291688752947048496) * 18446744073709551616 + 14123394065094061569) * 18446744073709551616 + 8237086847848001848) * 18446744073709551616 + 820147810377673924) * 18446744073709551616 + 24784919367385426) * 18446744073709551616 + 5765338277447000074) * 18446744073709551616 + 5384075984169936576) * 18446744073709551616 + 5929834021885399632) * 18446744073709551616 + 170723389416933705) * 18446744073709551616 + 6922705735159996489) * 18446744073709551616 + 9799997836178831106) * 18446744073709551616 + 1321810995450491224) * 18446744073709551616 + 1180506189922844688) * 18446744073709551616 + 36058488130634240) * 18446744073709551616 + 4324675481834268687) * 18446744073709551616 + 2684178681093050432) * 18446744073709551616 + 8400903143470255168) * 18446744073709551616 + 255768425336933937) * 18446744073709551616 + 4620318834854985830) * 18446744073709551616 + 3134729980351126531) * 18446744073709551616 + 3522947825414202608) * 18446744073709551616 + 1785360805638726055) * 18446744073709551616 + 9278320137000059660) * 18446744073709551616 + 5766299087537553430) * 18446744073709551616 + 5332309322637908992) * 18446744073709551616 + 12202223169700013272) * 18446744073709551616 + 380941241222698089) * 18446744073709551616 + 16152379142624116896) * 18446744073709551616 + 5692902245211140100) * 18446744073709551616 + 10556447168490735360) * 18446744073709551616 + 2473532021255735596) * 18446744073709551616 + 75626617794987058) * 18446744073709551616 + 8072811665030561825) * 18446744073709551616 + 9998064930244665601) * 18446744073709551616 + 882707781151627600) * 18446744073709551616 + 577850603835760650) * 18446744073709551616 + 13855649710864269528) * 18446744073709551616 + 8070913684396423174) * 18446744073709551616 + 10574465986253655488) * 18446744073709551616 + 3680989446557189788) * 18446744073709551616 + 111701598598596145) * 18446744073709551616 + 16144923078362726436) * 18446744073709551616 + 11637381890461959681) * 18446744073709551616 + 1777798362381431856) * 18446744073709551616 + 604995350138200458) * 18446744073709551616 + 23168910606467237) * 18446744073709551616 + 865053280137654276) * 18446744073709551616 + 14222378102957384064) * 18446744073709551616 + 2534119517013970000) * 18446744073709551616 + 72717309674783749) * 18446744073709551616 + 6919789348938940448) * 18446744073709551616 + 648588783813524480) i
def s66Tags := dagTraceTags s66Mask 64 (dagTagBases s66StockWords ((((((81534095275237231 * 18446744073709551616 + 86472115241206530) * 18446744073709551616 + 86165150146774199) * 18446744073709551616 + 5415378050643236) * 18446744073709551616 + 1017488081987718249) * 18446744073709551616 + 8126148769809643848) * 18446744073709551616 + 13828305645146768018) ((((((2680115495493345125 * 18446744073709551616 + 1383587973826464298) * 18446744073709551616 + 5292326594803025335) * 18446744073709551616 + 9268194469999047942) * 18446744073709551616 + 1026779094850604777) * 18446744073709551616 + 8198769421577877789) * 18446744073709551616 + 13828500258807723730) 64) 12 s66Data
def s66States := dagTrace s66Mask s66StockWords 12 s66Data
def s66MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s66Moves := dagMoves s66MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Autos : DagMovesOK s66Mask s66Goal 128 s66Moves := dagMovesOfCheck (by decide +kernel)
def s66Check := dagCheckNode s66Mask s66Goal s66Chart (dagKnownCloses s66Goal s66Cuts) 958 s66States s66Moves s66Links s66Sample s66Tags
def s66RootAt (token : Nat) : Bool :=
  let s := rootState s66StockWords 12 token
  !dagAllowedRoot s66Witnesses s.2.1 || dagLocal s66Mask s66Goal s66Chart (dagKnownCloses s66Goal s66Cuts) s ||
  dagRef 958 s66States s66Moves s66Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RootBlock0 : treeBlock 0 64 s66RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RootBlock64 : treeBlock 64 64 s66RootAt = true := by decide +kernel
theorem s66Roots : dagCheckRoots s66Mask s66Goal s66Chart (dagKnownCloses s66Goal s66Cuts) s66Witnesses (dagRef 958 s66States s66Moves s66Links 0) s66StockWords 12 = true := (@treeBlock_merge 0 64 64 s66RootAt s66RootBlock0 s66RootBlock64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block0 : treeBlock 0 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block16 : treeBlock 16 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block32 : treeBlock 32 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block48 : treeBlock 48 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block64 : treeBlock 64 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block80 : treeBlock 80 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block96 : treeBlock 96 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block112 : treeBlock 112 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block128 : treeBlock 128 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block144 : treeBlock 144 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block160 : treeBlock 160 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block176 : treeBlock 176 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block192 : treeBlock 192 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block208 : treeBlock 208 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block224 : treeBlock 224 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block240 : treeBlock 240 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block256 : treeBlock 256 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block272 : treeBlock 272 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block288 : treeBlock 288 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block304 : treeBlock 304 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block320 : treeBlock 320 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block336 : treeBlock 336 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block352 : treeBlock 352 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block368 : treeBlock 368 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block384 : treeBlock 384 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block400 : treeBlock 400 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block416 : treeBlock 416 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block432 : treeBlock 432 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block448 : treeBlock 448 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block464 : treeBlock 464 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block480 : treeBlock 480 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block496 : treeBlock 496 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block512 : treeBlock 512 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block528 : treeBlock 528 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block544 : treeBlock 544 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block560 : treeBlock 560 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block576 : treeBlock 576 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block592 : treeBlock 592 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block608 : treeBlock 608 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block624 : treeBlock 624 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block640 : treeBlock 640 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block656 : treeBlock 656 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block672 : treeBlock 672 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block688 : treeBlock 688 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block704 : treeBlock 704 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block720 : treeBlock 720 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block736 : treeBlock 736 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block752 : treeBlock 752 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block768 : treeBlock 768 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block784 : treeBlock 784 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block800 : treeBlock 800 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block816 : treeBlock 816 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block832 : treeBlock 832 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block848 : treeBlock 848 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block864 : treeBlock 864 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block880 : treeBlock 880 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block896 : treeBlock 896 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block912 : treeBlock 912 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block928 : treeBlock 928 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block944 : treeBlock 944 14 s66Check = true := by decide +kernel
theorem s66Blocks : treeBlock 0 958 s66Check = true := (@treeBlock_merge 0 480 478 s66Check (@treeBlock_merge 0 240 240 s66Check (@treeBlock_merge 0 112 128 s66Check (@treeBlock_merge 0 48 64 s66Check (@treeBlock_merge 0 16 32 s66Check s66Block0 (@treeBlock_merge 16 16 16 s66Check s66Block16 s66Block32)) (@treeBlock_merge 48 32 32 s66Check (@treeBlock_merge 48 16 16 s66Check s66Block48 s66Block64) (@treeBlock_merge 80 16 16 s66Check s66Block80 s66Block96))) (@treeBlock_merge 112 64 64 s66Check (@treeBlock_merge 112 32 32 s66Check (@treeBlock_merge 112 16 16 s66Check s66Block112 s66Block128) (@treeBlock_merge 144 16 16 s66Check s66Block144 s66Block160)) (@treeBlock_merge 176 32 32 s66Check (@treeBlock_merge 176 16 16 s66Check s66Block176 s66Block192) (@treeBlock_merge 208 16 16 s66Check s66Block208 s66Block224)))) (@treeBlock_merge 240 112 128 s66Check (@treeBlock_merge 240 48 64 s66Check (@treeBlock_merge 240 16 32 s66Check s66Block240 (@treeBlock_merge 256 16 16 s66Check s66Block256 s66Block272)) (@treeBlock_merge 288 32 32 s66Check (@treeBlock_merge 288 16 16 s66Check s66Block288 s66Block304) (@treeBlock_merge 320 16 16 s66Check s66Block320 s66Block336))) (@treeBlock_merge 352 64 64 s66Check (@treeBlock_merge 352 32 32 s66Check (@treeBlock_merge 352 16 16 s66Check s66Block352 s66Block368) (@treeBlock_merge 384 16 16 s66Check s66Block384 s66Block400)) (@treeBlock_merge 416 32 32 s66Check (@treeBlock_merge 416 16 16 s66Check s66Block416 s66Block432) (@treeBlock_merge 448 16 16 s66Check s66Block448 s66Block464))))) (@treeBlock_merge 480 240 238 s66Check (@treeBlock_merge 480 112 128 s66Check (@treeBlock_merge 480 48 64 s66Check (@treeBlock_merge 480 16 32 s66Check s66Block480 (@treeBlock_merge 496 16 16 s66Check s66Block496 s66Block512)) (@treeBlock_merge 528 32 32 s66Check (@treeBlock_merge 528 16 16 s66Check s66Block528 s66Block544) (@treeBlock_merge 560 16 16 s66Check s66Block560 s66Block576))) (@treeBlock_merge 592 64 64 s66Check (@treeBlock_merge 592 32 32 s66Check (@treeBlock_merge 592 16 16 s66Check s66Block592 s66Block608) (@treeBlock_merge 624 16 16 s66Check s66Block624 s66Block640)) (@treeBlock_merge 656 32 32 s66Check (@treeBlock_merge 656 16 16 s66Check s66Block656 s66Block672) (@treeBlock_merge 688 16 16 s66Check s66Block688 s66Block704)))) (@treeBlock_merge 720 112 126 s66Check (@treeBlock_merge 720 48 64 s66Check (@treeBlock_merge 720 16 32 s66Check s66Block720 (@treeBlock_merge 736 16 16 s66Check s66Block736 s66Block752)) (@treeBlock_merge 768 32 32 s66Check (@treeBlock_merge 768 16 16 s66Check s66Block768 s66Block784) (@treeBlock_merge 800 16 16 s66Check s66Block800 s66Block816))) (@treeBlock_merge 832 64 62 s66Check (@treeBlock_merge 832 32 32 s66Check (@treeBlock_merge 832 16 16 s66Check s66Block832 s66Block848) (@treeBlock_merge 864 16 16 s66Check s66Block864 s66Block880)) (@treeBlock_merge 896 32 30 s66Check (@treeBlock_merge 896 16 16 s66Check s66Block896 s66Block912) (@treeBlock_merge 928 16 14 s66Check s66Block928 s66Block944))))))
theorem s66Known : Known s66Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s35Stock) s34Stock) s20Stock) s65Stock) s49Stock) s18Stock) s46Stock) s64Stock) s63Stock) s5Stock) s61Stock) s44Stock) s62Stock) s60Stock) s27Stock) s43Stock) s6Stock) s59Stock) s58Stock) s57Stock) s29Stock) s56Stock) s55Stock) s26Stock) s41Stock) s42Stock) s54Stock) s53Stock) s52Stock) s51Stock) s50Stock) s47Stock) s39Stock) s38Stock) s31Stock) s25Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Stock : Lower s66Mask s66StockWords s66Goal 13 := by
  apply lowerDag _ _ _ _ s66Autos _ _ _ s66Known _ s66Roots s66Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s66StockWords; decide +kernel
  · decide +kernel
  · simp only [s66Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((849952839505239 * 18446744073709551616 + 1230350312017171967) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  intro t h
  let raw : List (BitVec 128) := [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0)]
  let goal : BitVec 128 := (849952839505239 * 18446744073709551616 + 1230350312017171967)
  have root : Lower (fullMask 128) (raw.map BitVec.toNat) goal.toNat 13 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s66Stock
  exact hcsLower (n := 7) raw goal 13 _ (by decide +kernel) (by decide +kernel) root t h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [7, 14]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [13, 17]⟩, ⟨.not, [18]⟩], 19⟩
end PEqualNP.Outside.V_meta_97388__k13_aux

open PEqualNP.Outside.V_meta_97388__k13_aux in
theorem PEqualNP.Outside.V_meta_97388__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((849952839505239 * 18446744073709551616 + 1230350312017171967) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((849952839505239 * 18446744073709551616 + 1230350312017171967) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
