import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61032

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


def s0Mask : Nat := 12976128
def s0Goal : Nat := 4456448
def s0Words : List Nat := [393216, 4325376, 8650752, 12582912]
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
def s0Check := dagCheckNode s0Mask s0Goal none s0Cut 4 s0States s0Moves s0Links (0xb85822160b8482212,4) s0Tags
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


def s1Mask : Nat := 168960
def s1Goal : Nat := 36864
def s1Words : List Nat := [5120, 33792, 135168, 163840]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1Words, 3, s1Goal)
def s1Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x188bef6ab1549ca0e6ad28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1Words s1Goal 3 := by
  apply lowerRelabelMasked s1Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s2Mask : Nat := 5411840
def s2Goal : Nat := 5279744
def s2Words : List Nat := [5120, 163840, 1082368, 4329472, 5242880]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2Words, 4, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s2Links := dagLookupLinks 0x882 0xd87 4 2 4 2 1 2
def s2Data := fun i => decodeNode 2 6 0xb1c i
def s2States := dagTrace s2Mask s2Words 3 s2Data
def s2Moves := @dagMoves 25 []
theorem s2Autos : DagMovesOK s2Mask s2Goal 25 s2Moves :=
  @dagMovesOfCheck 25 s2Mask s2Goal [] rfl
def s2Cut := dagKnownCloses s2Goal s2Cuts
def s2Tags := dagTraceTags s2Mask 8 (dagTagBases s2Words 0xf0c33c0c03 0xaa55aa55 8) 3 s2Data
def s2Check := dagCheckNode s2Mask s2Goal none s2Cut 2 s2States s2Moves s2Links (0x885814160885014140883c140f08830140c,8) s2Tags
def s2Root (token : Nat) : Bool :=
  let state := rootState s2Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s2Mask s2Goal none s2Cut state ||
    dagRef 2 s2States s2Moves s2Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootsCheckBlock0 : treeBlock 0 32 s2Root = true := by decide +kernel
theorem s2RootsCheck : treeBlock 0 32 s2Root = true := s2RootsCheckBlock0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2NodesBlock0 : treeBlock 0 2 s2Check = true := by decide +kernel
theorem s2Nodes : treeBlock 0 2 s2Check = true := s2NodesBlock0

theorem s2Roots : dagCheckRoots s2Mask s2Goal none s2Cut []
    (dagRef 2 s2States s2Moves s2Links 0) s2Words 3 = true := s2RootsCheck
theorem s2Known : Known s2Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock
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

    subst b
    decide +kernel


def s3Mask : Nat := 22729728
def s3Goal : Nat := 5279744
def s3Words : List Nat := [21504, 688128, 1082368, 4329472, 17317888, 22020096]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3Words, 5, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s3Links := dagLookupLinks 0xe78c62820804 0x504141c6ca101c30bc82e10b400f 6 3 10 3 1 3
def s3Data := fun i => decodeNode 3 13 0x65101ca0e40bc05c02d0078 i
def s3States := dagTrace s3Mask s3Words 4 s3Data
def s3Moves := @dagMoves 25 []
theorem s3Autos : DagMovesOK s3Mask s3Goal 25 s3Moves :=
  @dagMovesOfCheck 25 s3Mask s3Goal [] rfl
def s3Cut := dagKnownCloses s3Goal s3Cuts
def s3Tags := dagTraceTags s3Mask 20 (dagTagBases s3Words 0xffc0000000f801f07fe0003e00001f 0x84210d6b5a21084084216318c18c63 20) 4 s3Data
def s3Check := dagCheckNode s3Mask s3Goal none s3Cut 7 s3States s3Moves s3Links (0xc0582616088581c160505830140985022140705014140c03c260f0883c1c0f0503c300c09830220c07030140c,20) s3Tags
def s3Root (token : Nat) : Bool :=
  let state := rootState s3Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s3Mask s3Goal none s3Cut state ||
    dagRef 7 s3States s3Moves s3Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootsCheckBlock0 : treeBlock 0 32 s3Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootsCheckBlock32 : treeBlock 32 32 s3Root = true := by decide +kernel
theorem s3RootsCheck : treeBlock 0 64 s3Root = true := (@treeBlock_merge 0 32 32 s3Root s3RootsCheckBlock0 s3RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock0 : treeBlock 0 7 s3Check = true := by decide +kernel
theorem s3Nodes : treeBlock 0 7 s3Check = true := s3NodesBlock0

theorem s3Roots : dagCheckRoots s3Mask s3Goal none s3Cut []
    (dagRef 7 s3States s3Moves s3Links 0) s3Words 4 = true := s3RootsCheck
theorem s3Known : Known s3Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3Words s3Goal 5 := by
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

    subst b
    decide +kernel


def s4Mask : Nat := 14057472
def s4Goal : Nat := 5537792
def s4Words : List Nat := [425984, 1081344, 4325376, 8650752, 13631488]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4Words, 4, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s4Links := dagLookupLinks 0x882 0x3c0d 4 2 5 2 1 2
def s4Data := fun i => decodeNode 2 7 0x3834 i
def s4States := dagTrace s4Mask s4Words 3 s4Data
def s4Moves := @dagMoves 25 []
theorem s4Autos : DagMovesOK s4Mask s4Goal 25 s4Moves :=
  @dagMovesOfCheck 25 s4Mask s4Goal [] rfl
def s4Cut := dagKnownCloses s4Goal s4Cuts
def s4Tags := dagTraceTags s4Mask 8 (dagTagBases s4Words 0xf00cc0330f 0xaaaa550055 8) 3 s4Data
def s4Check := dagCheckNode s4Mask s4Goal none s4Cut 2 s4States s4Moves s4Links (0xb85822160b85022140b84822120b83c220f,8) s4Tags
def s4Root (token : Nat) : Bool :=
  let state := rootState s4Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s4Mask s4Goal none s4Cut state ||
    dagRef 2 s4States s4Moves s4Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootsCheckBlock0 : treeBlock 0 32 s4Root = true := by decide +kernel
theorem s4RootsCheck : treeBlock 0 32 s4Root = true := s4RootsCheckBlock0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4NodesBlock0 : treeBlock 0 2 s4Check = true := by decide +kernel
theorem s4Nodes : treeBlock 0 2 s4Check = true := s4NodesBlock0

theorem s4Roots : dagCheckRoots s4Mask s4Goal none s4Cut []
    (dagRef 2 s4States s4Moves s4Links 0) s4Words 3 = true := s4RootsCheck
theorem s4Known : Known s4Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock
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

    subst b
    decide +kernel


def s5Mask : Nat := 10813440
def s5Goal : Nat := 2359296
def s5Words : List Nat := [327680, 2162688, 8650752, 10485760]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5Words, 3, s5Goal)
def s5Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6d49ca117b9ac5a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5Words s5Goal 3 := by
  apply lowerRelabelMasked s5Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s6Mask : Nat := 15138816
def s6Goal : Nat := 6553600
def s6Words : List Nat := [458752, 2162688, 4325376, 8650752, 14680064]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6Words, 4, s6Goal)
def s6Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s5Fact]
def s6Links := dagLookupLinks 0xccc3 0x593809 4 2 5 2 1 2
def s6Data := fun i => decodeNode 2 7 0x193024 i
def s6States := dagTrace s6Mask s6Words 3 s6Data
def s6Moves := @dagMoves 25 []
theorem s6Autos : DagMovesOK s6Mask s6Goal 25 s6Moves :=
  @dagMovesOfCheck 25 s6Mask s6Goal [] rfl
def s6Cut := dagKnownCloses s6Goal s6Cuts
def s6Tags := dagTraceTags s6Mask 9 (dagTagBases s6Words 0x1f803f007007 0x1249224892db 9) 3 s6Data
def s6Check := dagCheckNode s6Mask s6Goal none s6Cut 3 s6States s6Moves s6Links (0x2e160885820160b8542215080542e12088482012,9) s6Tags
def s6Root (token : Nat) : Bool :=
  let state := rootState s6Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s6Mask s6Goal none s6Cut state ||
    dagRef 3 s6States s6Moves s6Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootsCheckBlock0 : treeBlock 0 32 s6Root = true := by decide +kernel
theorem s6RootsCheck : treeBlock 0 32 s6Root = true := s6RootsCheckBlock0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6NodesBlock0 : treeBlock 0 3 s6Check = true := by decide +kernel
theorem s6Nodes : treeBlock 0 3 s6Check = true := s6NodesBlock0

theorem s6Roots : dagCheckRoots s6Mask s6Goal none s6Cut []
    (dagRef 3 s6States s6Moves s6Links 0) s6Words 3 = true := s6RootsCheck
theorem s6Known : Known s6Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s0Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6Words s6Goal 4 := by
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


def s7Mask : Nat := 439296
def s7Goal : Nat := 299008
def s7Words : List Nat := [13312, 33792, 135168, 270336, 425984]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7Words, 4, s7Goal)
def s7Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x188c9f7b31aaad27072d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7Words s7Goal 4 := by
  apply lowerRelabelMasked s7Rows s6Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s8Mask : Nat := 405504
def s8Goal : Nat := 266240
def s8Words : List Nat := [12288, 135168, 270336, 393216]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8Words, 3, s8Goal)
def s8Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x186b2f6aca349c1ee5a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8Words s8Goal 3 := by
  apply lowerRelabelMasked s8Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s9Mask : Nat := 12988416
def s9Goal : Nat := 4460544
def s9Words : List Nat := [12288, 393216, 4329472, 8658944, 12582912]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9Words, 4, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s8Fact]
def s9Links := dagLookupLinks 0xccc3 0xb8d06 4 2 4 2 1 2
def s9Data := fun i => decodeNode 2 6 0x38a18 i
def s9States := dagTrace s9Mask s9Words 3 s9Data
def s9Moves := @dagMoves 25 []
theorem s9Autos : DagMovesOK s9Mask s9Goal 25 s9Moves :=
  @dagMovesOfCheck 25 s9Mask s9Goal [] rfl
def s9Cut := dagKnownCloses s9Goal s9Cuts
def s9Tags := dagTraceTags s9Mask 9 (dagTagBases s9Words 0x1c01c71c7007 0x124b6a492449 9) 3 s9Data
def s9Check := dagCheckNode s9Mask s9Goal none s9Cut 3 s9States s9Moves s9Links (0x2e16088581a160b8482212068482e0c088301a0c,9) s9Tags
def s9Root (token : Nat) : Bool :=
  let state := rootState s9Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s9Mask s9Goal none s9Cut state ||
    dagRef 3 s9States s9Moves s9Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootsCheckBlock0 : treeBlock 0 32 s9Root = true := by decide +kernel
theorem s9RootsCheck : treeBlock 0 32 s9Root = true := s9RootsCheckBlock0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9NodesBlock0 : treeBlock 0 3 s9Check = true := by decide +kernel
theorem s9Nodes : treeBlock 0 3 s9Check = true := s9NodesBlock0

theorem s9Roots : dagCheckRoots s9Mask s9Goal none s9Cut []
    (dagRef 3 s9States s9Moves s9Links 0) s9Words 3 = true := s9RootsCheck
theorem s9Known : Known s9Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s0Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9Words s9Goal 4 := by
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

    rcases h with rfl | rfl <;> decide +kernel


def s10Mask : Nat := 14070784
def s10Goal : Nat := 5541888
def s10Words : List Nat := [13312, 425984, 1082368, 4329472, 8658944, 13631488]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10Words, 6, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s7Fact, s9Fact, s2Fact]
def s10Links := dagLookupLinks 0xf43e83a1f40e43c8380e84d01a0321640c43807005e1bc160ec0580a8550290cc398130250ca094120630c608c108a104207c4f81e0bc0780e85a1b40680c85902c3580b016028250098501810 0x1a9943593466050c4041980e3101c6d880d0ca1901a3001c5d268b58d1599a2831c50650a58d139942602846c40840450994243294465080074eb1a1a620326505cc70b00e14629260223807070081031c1e068340a053100b3291205020078218a0201e0402014c74198e0102a5e07eb00f9501ea503b3e074780e4e01b9b0363006a540bc90171102d1803e1c06c300b8000f 11 5 12 6 1 5
def s10Data := fun i => decodeNode 6 18 0x31030934d4ca3001ccc0d3001cc4073003f024d2d634b40f80334ac0f4063498ca28328980a2603b00ca606208cca2032884076003a000e40634740dc003601881a328640d4031c58071602f018a530114c0b8002d00c70d03434040e0283407c032921880a02820078801b0005c031d04c50431c04040202a0403c0 i
def s10States := dagTrace s10Mask s10Words 5 s10Data
def s10Moves := @dagMoves 25 []
theorem s10Autos : DagMovesOK s10Mask s10Goal 25 s10Moves :=
  @dagMovesOfCheck 25 s10Mask s10Goal [] rfl
def s10Cut := dagKnownCloses s10Goal s10Cuts
def s10Tags := dagTraceTags s10Mask 20 (dagTagBases s10Words 0xff00000f00f000f0f0f000ff00000f 0x88888aaaaa44444111114444433333 20) 5 s10Data
def s10Check := dagCheckNode s10Mask s10Goal none s10Cut 55 s10States s10Moves s10Links (0xb85822160685814160b85022140685014140b84822120684814120b83c220f0683c140f0b830220c06830140c,20) s10Tags
def s10Root (token : Nat) : Bool :=
  let state := rootState s10Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s10Mask s10Goal none s10Cut state ||
    dagRef 55 s10States s10Moves s10Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10RootsCheckBlock0 : treeBlock 0 32 s10Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10RootsCheckBlock32 : treeBlock 32 32 s10Root = true := by decide +kernel
theorem s10RootsCheck : treeBlock 0 64 s10Root = true := (@treeBlock_merge 0 32 32 s10Root s10RootsCheckBlock0 s10RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock0 : treeBlock 0 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock8 : treeBlock 8 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock16 : treeBlock 16 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock24 : treeBlock 24 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock32 : treeBlock 32 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock40 : treeBlock 40 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock48 : treeBlock 48 7 s10Check = true := by decide +kernel
theorem s10Nodes : treeBlock 0 55 s10Check = true := (@treeBlock_merge 0 24 31 s10Check (@treeBlock_merge 0 8 16 s10Check s10NodesBlock0 (@treeBlock_merge 8 8 8 s10Check s10NodesBlock8 s10NodesBlock16)) (@treeBlock_merge 24 16 15 s10Check (@treeBlock_merge 24 8 8 s10Check s10NodesBlock24 s10NodesBlock32) (@treeBlock_merge 40 8 7 s10Check s10NodesBlock40 s10NodesBlock48)))

theorem s10Roots : dagCheckRoots s10Mask s10Goal none s10Cut []
    (dagRef 55 s10States s10Moves s10Links 0) s10Words 5 = true := s10RootsCheck
theorem s10Known : Known s10Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s9Stock) s7Stock) s4Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10Words s10Goal 6 := by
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

    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


def s11Mask : Nat := 31388672
def s11Goal : Nat := 5541888
def s11Words : List Nat := [29696, 950272, 1082368, 4329472, 8658944, 17317888, 30408704]
def s11Fact : Nat × List Nat × Nat × Nat := (s11Mask, s11Words, 7, s11Goal)
def s11Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s10Fact]
def s11Links := dagLookupLinks 0x20247f89f267c05e847985de47781d83748dd20730dc826d29b216b89ae06b81ae06b81aa2690d9a5650d9026211861608980160017e15e897815e017615c89685598564158096005801600568d524540550053854a252054805109440510144051014024d951cd47011c042a506241050024000fe13f80fc13e84f243c80f203b88ea23a04e613980e41378cde03780da23680d813584d223404cc23300ca13280ca03188be427c09c126849a0260496125809412500940240890024008e122888a022048801b386c01a8464318845e217805a216805621580522140450013084a1120448012004801200480120048012004800d283400c843200c043000c002c20b002c00b002a10244004 0x8e328200200fc0d0cc0383e6304680e248ca9206528c3284b01b200098e403c6501c4a19822cca0e20687001c3f80c24b1010e0687e018318082431010c0686201c1e01a0ec0a0c20208d02a3f80d1bc048dc0506d0104749b2324d1166523a03644814a080a0fc0346c0123500897c040d2020893283400e2140a1080203c62a4198c9b80748126c713294380f218075040387f3283d81a1dc070f4050760103fc9a1f40d0f2050750103d3141ee4d0fa0387a01c3d3141ee4d0f20387601c3b3141de4d0ea03880c403f1941f0100f00687401c378141b8070ca0486d01c37c9a1b8ca0da05072c4038b1a1c0cd0d8050690283480e1a8ca0d00686101c32812180070c2c546001d3349b190ca4c603c6201d2f80e25f1092b880936354899523cca514650390424401aa040d0e604c6b01e3380e978070b7258586292b310130c788e63a443142100e8fc02458010589342598e128c70b12684931c2b31a140ca09e0504e6342a19a14cca0a40205031c27808138cc08c6384a328253141298a0992684b3342499411e4d08c650446341d80410a4d0740103c01c1f3120ec0707d2683c6341db141025007f2683d63c1d00e0130e0b926c5a9342cb1a95d8a4aac405133126994920c788a63a433141381b0040d48203a39009158040b00a0646383031c1798e0c8ca0606682f328163140340d0520202902801e1c0de4d86cc52356201a19a8ccca46263c2e31d1698a0ac0d82e06a2a0291400889c0204a638206281219802c0d0280501e6280c98e0818d0240681e6340881a0700d0200500f0340c99a0380d01a0500901c0ac9602d8a428c401332a0918f044c74206280f01d0700903402017268090340381a0180a00466023935114960858d43ec541d6290db10068ca43063c173140b01a8300d0140540801d0280d01004806022010082e82f8e01784c0ba0001f 14 5 12 8 1 5
def s11Data := fun i => decodeNode 8 20 0xc425e03696c405e330946355ec409232a5ec40903295e9368b02a8d9348b3298b3285e328890355e01e8201d8202884010843198301c820345ec40749347f3287401c7d04074934796287a01c7903474934756287601c7501c740265ec406c6346c3346c9346d3286d0286d0286c01e5e3286801c690346801d5e9365f024653295f01e5f01d5f62a6001d6001c5f01c5e05f009363992c5b9343963539934586293963456620393345232852010523313931c4f0104f3304e3293993449334496284a3284931e39934463284631d3963444314399344201d399403a9343a9343e63c3a6343b6283b01c3a0093905e0093627629276202733527329273283231e273342f3282f31d27314276282c036270292702829011270082705d0031c25330249350192c01635016342062a016341e629010341c62001329013341931e01314010350192c0d6200d32a0d31e0d31d0d3140d01d0d0120d0080d034019340b02a010340901d01034060280601a010120101101330020080101f00 i
def s11States := dagTrace s11Mask s11Words 6 s11Data
def s11Moves := @dagMoves 25 []
theorem s11Autos : DagMovesOK s11Mask s11Goal 25 s11Moves :=
  @dagMovesOfCheck 25 s11Mask s11Goal [] rfl
def s11Cut := dagKnownCloses s11Goal s11Cuts
def s11Tags := dagTraceTags s11Mask 35 (dagTagBases s11Words 0x1fff800000000000000001fc000fe00000fe03f80fe00000fffc000000007f 0x183060c182a54a952a224489122102040810040810204c183060c070e1c387 35) 6 s11Data
def s11Check := dagCheckNode s11Mask s11Goal none s11Cut 152 s11States s11Moves s11Links (0x30160b8582616088581c160685814160c0502e14098502214070501a140505030120b8482612088481c120684814120c03c2e0f0983c220f0703c1a0f0503c300c0b830260c088301c0c06830140c,35) s11Tags
def s11Root (token : Nat) : Bool :=
  let state := rootState s11Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s11Mask s11Goal none s11Cut state ||
    dagRef 152 s11States s11Moves s11Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11RootsCheckBlock0 : treeBlock 0 32 s11Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11RootsCheckBlock32 : treeBlock 32 32 s11Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11RootsCheckBlock64 : treeBlock 64 32 s11Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11RootsCheckBlock96 : treeBlock 96 32 s11Root = true := by decide +kernel
theorem s11RootsCheck : treeBlock 0 128 s11Root = true := (@treeBlock_merge 0 64 64 s11Root (@treeBlock_merge 0 32 32 s11Root s11RootsCheckBlock0 s11RootsCheckBlock32) (@treeBlock_merge 64 32 32 s11Root s11RootsCheckBlock64 s11RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock0 : treeBlock 0 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock8 : treeBlock 8 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock16 : treeBlock 16 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock24 : treeBlock 24 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock32 : treeBlock 32 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock40 : treeBlock 40 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock48 : treeBlock 48 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock56 : treeBlock 56 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock64 : treeBlock 64 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock72 : treeBlock 72 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock80 : treeBlock 80 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock88 : treeBlock 88 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock96 : treeBlock 96 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock104 : treeBlock 104 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock112 : treeBlock 112 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock120 : treeBlock 120 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock128 : treeBlock 128 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock136 : treeBlock 136 8 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NodesBlock144 : treeBlock 144 8 s11Check = true := by decide +kernel
theorem s11Nodes : treeBlock 0 152 s11Check = true := (@treeBlock_merge 0 72 80 s11Check (@treeBlock_merge 0 32 40 s11Check (@treeBlock_merge 0 16 16 s11Check (@treeBlock_merge 0 8 8 s11Check s11NodesBlock0 s11NodesBlock8) (@treeBlock_merge 16 8 8 s11Check s11NodesBlock16 s11NodesBlock24)) (@treeBlock_merge 32 16 24 s11Check (@treeBlock_merge 32 8 8 s11Check s11NodesBlock32 s11NodesBlock40) (@treeBlock_merge 48 8 16 s11Check s11NodesBlock48 (@treeBlock_merge 56 8 8 s11Check s11NodesBlock56 s11NodesBlock64)))) (@treeBlock_merge 72 40 40 s11Check (@treeBlock_merge 72 16 24 s11Check (@treeBlock_merge 72 8 8 s11Check s11NodesBlock72 s11NodesBlock80) (@treeBlock_merge 88 8 16 s11Check s11NodesBlock88 (@treeBlock_merge 96 8 8 s11Check s11NodesBlock96 s11NodesBlock104))) (@treeBlock_merge 112 16 24 s11Check (@treeBlock_merge 112 8 8 s11Check s11NodesBlock112 s11NodesBlock120) (@treeBlock_merge 128 8 16 s11Check s11NodesBlock128 (@treeBlock_merge 136 8 8 s11Check s11NodesBlock136 s11NodesBlock144)))))

theorem s11Roots : dagCheckRoots s11Mask s11Goal none s11Cut []
    (dagRef 152 s11States s11Moves s11Links 0) s11Words 6 = true := s11RootsCheck
theorem s11Known : Known s11Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s10Stock) s3Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11Words s11Goal 7 := by
  apply lowerDag _ _ _ _ s11Autos _ _ _ s11Known _ s11Roots s11Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11Words; decide +kernel
  · decide +kernel
  · simp only [s11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s12Mask : Nat := 29223936
def s12Goal : Nat := 3442688
def s12Words : List Nat := [27648, 884736, 1082368, 2164736, 8658944, 17317888, 28311552]
def s12Fact : Nat × List Nat × Nat × Nat := (s12Mask, s12Words, 7, s12Goal)
def s12Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6d49ca117b9ab62928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12Words s12Goal 7 := by
  apply lowerRelabelMasked s12Rows s11Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s13Mask : Nat := 16220160
def s13Goal : Nat := 7634944
def s13Words : List Nat := [491520, 1081344, 2162688, 4325376, 8650752, 15728640]
def s13Fact : Nat × List Nat × Nat × Nat := (s13Mask, s13Words, 5, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s4Fact]
def s13Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s13Data := fun i => decodeNode 1 2 0x0 i
def s13States := dagTrace s13Mask s13Words 4 s13Data
def s13Moves := @dagMoves 25 []
theorem s13Autos : DagMovesOK s13Mask s13Goal 25 s13Moves :=
  @dagMovesOfCheck 25 s13Mask s13Goal [] rfl
def s13Cut := dagKnownCloses s13Goal s13Cuts
def s13Tags := dagTraceTags s13Mask 15 (dagTagBases s13Words 0x3fe00038e00038000e3803f 0x249249244924492400036db 15) 4 s13Data
def s13Check := dagCheckNode s13Mask s13Goal none s13Cut 0 s13States s13Moves s13Links (0x2e160885820160b8542215080542e140885020140b8482212080482e0f0883c200f,15) s13Tags
def s13Root (token : Nat) : Bool :=
  let state := rootState s13Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s13Mask s13Goal none s13Cut state ||
    dagRef 0 s13States s13Moves s13Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootsCheckBlock0 : treeBlock 0 32 s13Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootsCheckBlock32 : treeBlock 32 32 s13Root = true := by decide +kernel
theorem s13RootsCheck : treeBlock 0 64 s13Root = true := (@treeBlock_merge 0 32 32 s13Root s13RootsCheckBlock0 s13RootsCheckBlock32)

theorem s13Nodes : treeBlock 0 0 s13Check = true := rfl

theorem s13Roots : dagCheckRoots s13Mask s13Goal none s13Cut []
    (dagRef 0 s13States s13Moves s13Links 0) s13Words 4 = true := s13RootsCheck
theorem s13Known : Known s13Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s6Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13Words s13Goal 5 := by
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


def s14Mask : Nat := 473088
def s14Goal : Nat := 268288
def s14Words : List Nat := [14336, 67584, 135168, 270336, 458752]
def s14Fact : Nat × List Nat × Nat × Nat := (s14Mask, s14Words, 4, s14Goal)
def s14Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x186b177b4a30ad26f72928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14Words s14Goal 4 := by
  apply lowerRelabelMasked s14Rows s6Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s15Mask : Nat := 506880
def s15Goal : Nat := 301056
def s15Words : List Nat := [15360, 33792, 67584, 135168, 270336, 491520]
def s15Fact : Nat × List Nat × Nat × Nat := (s15Mask, s15Words, 5, s15Goal)
def s15Cuts : List (Nat × List Nat × Nat × Nat) := [s14Fact, s7Fact]
def s15Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s15Data := fun i => decodeNode 1 2 0x0 i
def s15States := dagTrace s15Mask s15Words 4 s15Data
def s15Moves := @dagMoves 25 []
theorem s15Autos : DagMovesOK s15Mask s15Goal 25 s15Moves :=
  @dagMovesOfCheck 25 s15Mask s15Goal [] rfl
def s15Cut := dagKnownCloses s15Goal s15Cuts
def s15Tags := dagTraceTags s15Mask 16 (dagTagBases s15Words 0xff00f00000f0000f0f0000ff 0xcccc22228888444411113333 16) 4 s15Data
def s15Check := dagCheckNode s15Mask s15Goal none s15Cut 0 s15States s15Moves s15Links (0x884820120684814120883c200f0683c140f08830200c06830140c0882c200b0682c140b,16) s15Tags
def s15Root (token : Nat) : Bool :=
  let state := rootState s15Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s15Mask s15Goal none s15Cut state ||
    dagRef 0 s15States s15Moves s15Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15RootsCheckBlock0 : treeBlock 0 32 s15Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15RootsCheckBlock32 : treeBlock 32 32 s15Root = true := by decide +kernel
theorem s15RootsCheck : treeBlock 0 64 s15Root = true := (@treeBlock_merge 0 32 32 s15Root s15RootsCheckBlock0 s15RootsCheckBlock32)

theorem s15Nodes : treeBlock 0 0 s15Check = true := rfl

theorem s15Roots : dagCheckRoots s15Mask s15Goal none s15Cut []
    (dagRef 0 s15States s15Moves s15Links 0) s15Words 4 = true := s15RootsCheck
theorem s15Known : Known s15Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s14Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15Words s15Goal 5 := by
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


def s16Mask : Nat := 11906048
def s16Goal : Nat := 3442688
def s16Words : List Nat := [11264, 360448, 1082368, 2164736, 8658944, 11534336]
def s16Fact : Nat × List Nat × Nat × Nat := (s16Mask, s16Words, 6, s16Goal)
def s16Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6d49ca117b9ab62928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16Words s16Goal 6 := by
  apply lowerRelabelMasked s16Rows s10Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s17Mask : Nat := 236544
def s17Goal : Nat := 38912
def s17Words : List Nat := [7168, 33792, 67584, 135168, 229376]
def s17Fact : Nat × List Nat × Nat × Nat := (s17Mask, s17Words, 4, s17Goal)
def s17Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1853177b3e30ad27273528398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17Words s17Goal 4 := by
  apply lowerRelabelMasked s17Rows s6Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s18Mask : Nat := 3247104
def s18Goal : Nat := 3180544
def s18Words : List Nat := [3072, 98304, 1082368, 2164736, 3145728]
def s18Fact : Nat × List Nat × Nat × Nat := (s18Mask, s18Words, 4, s18Goal)
def s18Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6d49ca117b9ab62928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18Words s18Goal 4 := by
  apply lowerRelabelMasked s18Rows s2Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s19Mask : Nat := 7576576
def s19Goal : Nat := 7378944
def s19Words : List Nat := [7168, 229376, 1082368, 2164736, 4329472, 7340032]
def s19Fact : Nat × List Nat × Nat × Nat := (s19Mask, s19Words, 5, s19Goal)
def s19Cuts : List (Nat × List Nat × Nat × Nat) := [s17Fact, s2Fact, s18Fact]
def s19Links := dagLookupLinks 0xcc61 0x2c78834007 4 2 10 2 1 2
def s19Data := fun i => decodeNode 2 12 0xc7906901c i
def s19States := dagTrace s19Mask s19Words 4 s19Data
def s19Moves := @dagMoves 25 []
theorem s19Autos : DagMovesOK s19Mask s19Goal 25 s19Moves :=
  @dagMovesOfCheck 25 s19Mask s19Goal [] rfl
def s19Cut := dagKnownCloses s19Goal s19Cuts
def s19Tags := dagTraceTags s19Mask 18 (dagTagBases s19Words 0xff80380381c01c0fc000700003f 0x24924492489249db6d89249 18) 4 s19Data
def s19Check := dagCheckNode s19Mask s19Goal none s19Cut 3 s19States s19Moves s19Links (0x8858201605058221508054141508850201405050220f0803c140f08830200c05030220b0802c140b,18) s19Tags
def s19Root (token : Nat) : Bool :=
  let state := rootState s19Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s19Mask s19Goal none s19Cut state ||
    dagRef 3 s19States s19Moves s19Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock0 : treeBlock 0 32 s19Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock32 : treeBlock 32 32 s19Root = true := by decide +kernel
theorem s19RootsCheck : treeBlock 0 64 s19Root = true := (@treeBlock_merge 0 32 32 s19Root s19RootsCheckBlock0 s19RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19NodesBlock0 : treeBlock 0 3 s19Check = true := by decide +kernel
theorem s19Nodes : treeBlock 0 3 s19Check = true := s19NodesBlock0

theorem s19Roots : dagCheckRoots s19Mask s19Goal none s19Cut []
    (dagRef 3 s19States s19Moves s19Links 0) s19Words 4 = true := s19RootsCheck
theorem s19Known : Known s19Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s18Stock) s2Stock) s17Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19Words s19Goal 5 := by
  apply lowerDag _ _ _ _ s19Autos _ _ _ s19Known _ s19Roots s19Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s19Words; decide +kernel
  · decide +kernel
  · simp only [s19Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s20Mask : Nat := 16235520
def s20Goal : Nat := 7641088
def s20Words : List Nat := [15360, 491520, 1082368, 2164736, 4329472, 8658944, 15728640]
def s20Fact : Nat × List Nat × Nat × Nat := (s20Mask, s20Words, 7, s20Goal)
def s20Cuts : List (Nat × List Nat × Nat × Nat) := [s13Fact, s15Fact, s10Fact, s16Fact, s19Fact]
def s20Links := dagLookupLinks 0xacab0a8a92a4289a22889ea789e27898e609662784a1084202802007c9f0789d2741c9721c16ad856016b5a16856958529485213a4e1153d0e93a0e8368bc2e0b82a8a828499260982449022481190601805209804 0x3c31c393184192c393263b31c3501c3e9343c3343b3283963438334373283532842635406343f6293d6203a31e3631a3401e303142b011319343031c2e6292d6282b3282900c280282601c28010260102931c27034250283231d2f3152c3142a0132400f2292c1d31d1b314206211f6201d3291a3141b3341a31c213291e3281c31d1931518314156200a31e0d31d0831c130281331c0601015628143300531c12034103260f02a0d6340931c0931407018060280b6200a3290832805314033340201016629116210e6200c31f0431e0131b33067230661706500027 10 3 12 7 1 3
def s20Data := fun i => decodeNode 7 19 0xc6ad24b20b1a3462969268f9881a19a3b3287663cd18d1b99a373286e634d0ca1a80f340670063a924d1818e3031548c52b58a1698a243285602690c712808280344a020980a12807a40660125888ca4c3109f6203e65060ca4e98e983343463868c54c18a1806500c52058a091981231c260684988409930f02a1ec40058d0698f816200a65214c504994050180e05018c50298f013340402008c6c081380 i
def s20States := dagTrace s20Mask s20Words 6 s20Data
def s20Moves := @dagMoves 25 []
theorem s20Autos : DagMovesOK s20Mask s20Goal 25 s20Moves :=
  @dagMovesOfCheck 25 s20Mask s20Goal [] rfl
def s20Cut := dagKnownCloses s20Goal s20Cuts
def s20Tags := dagTraceTags s20Mask 35 (dagTagBases s20Words 0x1fffc000000007c0007c00003e007c00003e007c1f0000007fe000000003ff 0x10842108425294a5292108421082108421081084210858c6318c60c6318c63 35) 6 s20Data
def s20Check := dagCheckNode s20Mask s20Goal none s20Cut 67 s20States s20Moves s20Links (0x2e160885820160685814160b8542215080541a15050542e140885020140685014140b8482212080481a12050482e0f0883c200f0683c140f0b830220c080301a0c050302e0b0882c200b0682c140b,35) s20Tags
def s20Root (token : Nat) : Bool :=
  let state := rootState s20Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s20Mask s20Goal none s20Cut state ||
    dagRef 67 s20States s20Moves s20Links 0 token state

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
theorem s20NodesBlock64 : treeBlock 64 3 s20Check = true := by decide +kernel
theorem s20Nodes : treeBlock 0 67 s20Check = true := (@treeBlock_merge 0 32 35 s20Check (@treeBlock_merge 0 16 16 s20Check (@treeBlock_merge 0 8 8 s20Check s20NodesBlock0 s20NodesBlock8) (@treeBlock_merge 16 8 8 s20Check s20NodesBlock16 s20NodesBlock24)) (@treeBlock_merge 32 16 19 s20Check (@treeBlock_merge 32 8 8 s20Check s20NodesBlock32 s20NodesBlock40) (@treeBlock_merge 48 8 11 s20Check s20NodesBlock48 (@treeBlock_merge 56 8 3 s20Check s20NodesBlock56 s20NodesBlock64))))

theorem s20Roots : dagCheckRoots s20Mask s20Goal none s20Cut []
    (dagRef 67 s20States s20Moves s20Links 0) s20Words 6 = true := s20RootsCheck
theorem s20Known : Known s20Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s19Stock) s16Stock) s10Stock) s15Stock) s13Stock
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

    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel


def s21Mask : Nat := 33553408
def s21Goal : Nat := 7641088
def s21Words : List Nat := [31744, 1015808, 1082368, 2164736, 4329472, 8658944, 17317888, 32505856]
def s21Fact : Nat × List Nat × Nat × Nat := (s21Mask, s21Words, 8, s21Goal)
def s21Cuts : List (Nat × List Nat × Nat × Nat) := [s11Fact, s12Fact, s20Fact]
def s21Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s21Data := fun i => decodeNode 1 2 0x0 i
def s21States := dagTrace s21Mask s21Words 7 s21Data
def s21Moves := @dagMoves 25 []
theorem s21Autos : DagMovesOK s21Mask s21Goal 25 s21Moves :=
  @dagMovesOfCheck 25 s21Mask s21Goal [] rfl
def s21Cut := dagKnownCloses s21Goal s21Cuts
def s21Tags := dagTraceTags s21Mask 56 (dagTagBases s21Words 0xffffff0000000000000000000000000000ff000000ff00000000ff0000ff00000000ff0000ff00ff0000000000ffff00000000000000ffff 0xc0c0c0c0c0c0c0a4a4a4a4a4a4a4424242424242421010101010101008080808080808010101010101013838383838383807070707070707 56) 7 s21Data
def s21Check := dagCheckNode s21Mask s21Goal none s21Cut 0 s21States s21Moves s21Links (0xc0582e16098582216080581c160685814160c0542e15098542215080541c150685414150c0502e14098502214080501c140685014140c0482e12098482212080481c120684814120c03c2e0f0983c220f0803c1c0f0683c140f0c0302e0c09830220c080301c0c06830140c0c02c2e0b0982c220b0802c1c0b0682c140b,56) s21Tags
def s21Root (token : Nat) : Bool :=
  let state := rootState s21Words 7 token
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
theorem s21RootsCheck : treeBlock 0 256 s21Root = true := (@treeBlock_merge 0 128 128 s21Root (@treeBlock_merge 0 64 64 s21Root (@treeBlock_merge 0 32 32 s21Root s21RootsCheckBlock0 s21RootsCheckBlock32) (@treeBlock_merge 64 32 32 s21Root s21RootsCheckBlock64 s21RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s21Root (@treeBlock_merge 128 32 32 s21Root s21RootsCheckBlock128 s21RootsCheckBlock160) (@treeBlock_merge 192 32 32 s21Root s21RootsCheckBlock192 s21RootsCheckBlock224)))

theorem s21Nodes : treeBlock 0 0 s21Check = true := rfl

theorem s21Roots : dagCheckRoots s21Mask s21Goal none s21Cut []
    (dagRef 0 s21States s21Moves s21Links 0) s21Words 7 = true := s21RootsCheck
theorem s21Known : Known s21Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s20Stock) s12Stock) s11Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21Words s21Goal 8 := by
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

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s22Mask : Nat := 31457310
def s22Goal : Nat := 6291480
def s22Words : List Nat := [30, 2097154, 4194308, 8388616, 16777232, 31457280]
def s22Fact : Nat × List Nat × Nat × Nat := (s22Mask, s22Words, 5, s22Goal)
def s22Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x149ca307db17ab844185ac5a928398a0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22Words s22Goal 5 := by
  apply lowerRelabelMasked s22Rows s15Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s23Mask : Nat := 29360156
def s23Goal : Nat := 4194328
def s23Words : List Nat := [28, 4194308, 8388616, 16777232, 29360128]
def s23Fact : Nat × List Nat × Nat × Nat := (s23Mask, s23Words, 4, s23Goal)
def s23Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x15110749db179460f7358b5250731420 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23Words s23Goal 4 := by
  apply lowerRelabelMasked s23Rows s6Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s24Mask : Nat := 12976140
def s24Goal : Nat := 4456456
def s24Words : List Nat := [12, 393216, 4325380, 8650760, 12582912]
def s24Fact : Nat × List Nat × Nat × Nat := (s24Mask, s24Words, 4, s24Goal)
def s24Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x188cab49daf07b8436b16a4a0e629020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24Words s24Goal 4 := by
  apply lowerRelabelMasked s24Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s25Mask : Nat := 30277660
def s25Goal : Nat := 4456472
def s25Words : List Nat := [28, 917504, 4325380, 8650760, 17301520, 29360128]
def s25Fact : Nat × List Nat × Nat × Nat := (s25Mask, s25Words, 6, s25Goal)
def s25Cuts : List (Nat × List Nat × Nat × Nat) := [s23Fact, s24Fact]
def s25Links := dagLookupLinks 0xda1d62d41d40d21d20d01d00d00cc2c06c00c00bc2ba1ba0ba0b81b23b20b01b00aa3a81a80a04a00a009c29a19819049009008a38a08a08818808617877617607417406e36c16a16a06a06a06a06a06a06435675605605415405405405404e34e04e03c93c03a13a03813803233203202c32c02c02a12a0281204010 0x4a01c4c31c4901c4e3344e3304c6344a9344963451c40509404f63c4d3344b31c4801c4601c450104101041628439344201c400103e3282131d3902a3c0121301c0a92c1731d3a0123900837934360282b01c1d01c3462a2231d2a02a33012306202d0122b0082d6282b31c0792c3162a2f6281831d2e01d2c0122a0082731c27628289342631c250281e0101d0101e31e1d3141c0082362a22620213141002a2001e1f0121b010130100262014314130080192c1962a18620173141601e1501d1201c11012100080e3340c620046290b3280a01105629080290701102010020280592c0462003029010114703f4403e3f03d3d03b3b03a380393503732036290352402f1a02e0f02d0d01f0901b060170000f 12 5 12 7 1 5
def s25Data := fun i => decodeNode 7 19 0x310244a04863c9066138cd2431a4c31c91269258d2480e4803f0003914042281f0093480039018a208084003d00650f80ec00093c03a00024e4021c81c809346c050d80dc0315330126606c018a95310306285403aa98a168092a31c56010a80d4049a256284e638940a128178062a36c406cc50d80f1b0123663c70c50e0041c0103605c018a88310103142003c40074818a13008260384004880041002d006683807c03100c328140222806c0014870110e02e024b00b10010290205008044080780 i
def s25States := dagTrace s25Mask s25Words 5 s25Data
def s25Moves := @dagMoves 25 []
theorem s25Autos : DagMovesOK s25Mask s25Goal 25 s25Moves :=
  @dagMovesOfCheck 25 s25Mask s25Goal [] rfl
def s25Cut := dagKnownCloses s25Goal s25Cuts
def s25Tags := dagTraceTags s25Mask 20 (dagTagBases s25Words 0xf8000003e007c1ff800007c00003ff 0xc6318a52944210818c63318c608421 20) 5 s25Data
def s25Check := dagCheckNode s25Mask s25Goal none s25Cut 82 s25States s25Moves s25Links (0xc0582e160985822160105830120b84826120884804120c0102e040981022040101030030b80c26030880c0403,20) s25Tags
def s25Root (token : Nat) : Bool :=
  let state := rootState s25Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s25Mask s25Goal none s25Cut state ||
    dagRef 82 s25States s25Moves s25Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock0 : treeBlock 0 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock32 : treeBlock 32 32 s25Root = true := by decide +kernel
theorem s25RootsCheck : treeBlock 0 64 s25Root = true := (@treeBlock_merge 0 32 32 s25Root s25RootsCheckBlock0 s25RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25NodesBlock0 : treeBlock 0 8 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25NodesBlock8 : treeBlock 8 8 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25NodesBlock16 : treeBlock 16 8 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25NodesBlock24 : treeBlock 24 8 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25NodesBlock32 : treeBlock 32 8 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25NodesBlock40 : treeBlock 40 8 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25NodesBlock48 : treeBlock 48 8 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25NodesBlock56 : treeBlock 56 8 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25NodesBlock64 : treeBlock 64 8 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25NodesBlock72 : treeBlock 72 8 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25NodesBlock80 : treeBlock 80 2 s25Check = true := by decide +kernel
theorem s25Nodes : treeBlock 0 82 s25Check = true := (@treeBlock_merge 0 40 42 s25Check (@treeBlock_merge 0 16 24 s25Check (@treeBlock_merge 0 8 8 s25Check s25NodesBlock0 s25NodesBlock8) (@treeBlock_merge 16 8 16 s25Check s25NodesBlock16 (@treeBlock_merge 24 8 8 s25Check s25NodesBlock24 s25NodesBlock32))) (@treeBlock_merge 40 24 18 s25Check (@treeBlock_merge 40 8 16 s25Check s25NodesBlock40 (@treeBlock_merge 48 8 8 s25Check s25NodesBlock48 s25NodesBlock56)) (@treeBlock_merge 64 8 10 s25Check s25NodesBlock64 (@treeBlock_merge 72 8 2 s25Check s25NodesBlock72 s25NodesBlock80))))

theorem s25Roots : dagCheckRoots s25Mask s25Goal none s25Cut []
    (dagRef 82 s25States s25Moves s25Links 0) s25Words 5 = true := s25RootsCheck
theorem s25Known : Known s25Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s24Stock) s23Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25Words s25Goal 6 := by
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


def s26Mask : Nat := 28114970
def s26Goal : Nat := 2359320
def s26Words : List Nat := [26, 851968, 2162690, 8650760, 17301520, 27262976]
def s26Fact : Nat × List Nat × Nat × Nat := (s26Mask, s26Words, 6, s26Goal)
def s26Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6d49ca117b9ac5a928398a418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26Words s26Goal 6 := by
  apply lowerRelabelMasked s26Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s27Mask : Nat := 32440350
def s27Goal : Nat := 6553624
def s27Words : List Nat := [30, 983040, 2162690, 4325380, 8650760, 17301520, 31457280]
def s27Fact : Nat × List Nat × Nat × Nat := (s27Mask, s27Words, 7, s27Goal)
def s27Cuts : List (Nat × List Nat × Nat × Nat) := [s22Fact, s25Fact, s26Fact]
def s27Links := dagLookupLinks 0xd18b460d183403d0033e1ce8b3a0cd8b360cc8b320cb0f2a1ca83224c883220c883220c883220c4270e1c28b0a0c207061c183041c00afe1bf06fc0be86f43bd02f40bc0acf1b20ec42b102c21b082c01ae8eba0ad8ab60ad06aa5a892a01a8029e1a782983a586941a5028e3a382864a182822a0828019f867a29e827a09e827a09e827a09e826a89436500930a4a18d2e3218c822c38a862818986222861618086020c6818e04181020218081fc37f01fa17c91f207c05f007a11e807985e607905d297481d017021c007001ba36e81ba06e81ae66b81ae06a0da616981a6069059e36689962640d900630988262018616105840610182160057e15f057c05e857a05e817815e017615d816a65a8150d54014e153814e053054a152814a052054805201480508d4204ba92e04b812a24a81281488d22048051c247011c047011c0460918046010a737d8da23588d413500cc4318cc603088c202e90ba02e80ba02e80ba02aa0aa02a04a802a00a802984a4124a492024808a4218882220047e11e0c7801b946c11a8462417885c1158c54114084e113804c1120840410004000f843e00f043a10e803810d083400c842470238004 0xef628751943dd8a1ce668f63287a1943b58a1ca650f16347219a3bd8d1be038ed63470994364071c6638ea63473b18160091ba030e862973b12b99881ca652e43257098eb8cc51ba034d80126b8083858a1ac020df31c6e008370071ba650db01c6b80e35c071ae638d93286c014358041a8050d30107c49abd64c5e7258f263578318bb98a9d8c52eb6202519b3a4ca9c4650e031e6f015368099aa03cd201a54808b3d8917a638450286718e3300719c650cc32867c9a334c7196038bc3286480e2d4021686284402a6380f31807164024c33245d18e10c0d15e020c231c6119430d8d182650c0010570081040717a654bc314200152e8ca9706283f02a568092e0c7158020b600c5a8082d0c507c054b2620219952c4c7560628af02a5700f2b407558010d062b65313b218858ac40c432b5f993af8c7d7663cb931d5b98aaccc507a054ab0124898e1600c11ec50a792c51310240c792863a8e31c4118a1d8098fc03a7601a2d009114020ea018a531c3a01229007140038720243998c2818a11a038a293450b18230ca0e20489f01c06496275895026289c01e2c809110021326488831c2b008260c7130650996344b994258040aa02094634498121b8060a80207000c47b101c00691601c410084680822cca0172589132a48194a38ca1186288a01a3e8089bc038800105201005496220ca90a6288701a29809170044a00203f0084298e2100909e0200992c41194a04c51000346d00e1f0041f98d0fa6387b0183c8081e4070f66507a0343c00e1c0c70ca0206c01c320081d4c70d6050630103980e188040e4c486101038194148040d80206b31833808148070ce050640103118c015880ca63a6331a3098a148044c00100492c3b3149d1898e2c406f31e3718e9b4c50d40546902934009198044be0205e0082e194154040a20205501801b10148038a20100292c2d314965880b0634573142b015150078a603a5001c278041340d0980504701c23314108070920204701023192104040840484101c24192914c748862843029200090fc0447c010a992d00c962a18ad4cc52a36274f310a6d88134656953274918fa24c790c63a833153f98a1f007cee0365d01a2d8099380489601e4a0091e8040e18d06066833620060088b8ca070c402f31e1180e82c0446ac401901d050088d58a050650336201698f098c70120223192c183100bcc785c63a2d3140401488807440032273141398a01c06056c422a6201498f8a0c544c6282501f1000d86004c2c01e236280419a088ca03e048073280f00e01cca03a0380601c0300e078ca03a050050101031a07ccd0086381c0280d80e00c0402a018196340c19a050060040201531c088140400702a6501302807808040070226501301c08008040070226500f01c0b31a050ca0240680e01c0180e01c0600c0200601c03994014070066500c92c05b150298a412c400832a020130080787725a3a92c1cb158dd8a86cc5234621193100b0ca8486502102b0d01385c07c1a0360101168839aa81c8780e200033 14 5 12 8 1 5
def s27Data := fun i => decodeNode 8 20 0x935d2628f6328f6931d2328f492cd2635d2634f1631d2634ef62ad2634ed629d2620d2634ea32ad2629e3625e3620e3329e3325e3314e3328d2628e131ed231cdf02ad2328db01cdc01cdb026d2328d6028d631cd7010d601ed2028d3010d301ad20730062bab934cb328ce31ccb328cc01ccb627ab01cc9621ab01ec601cc6620ab32bab634c0328c2328c0010c0327ab31fab32abc314bc31eab32aba31dab31cb8315ab00cb6010b5314b4314ab620ac31dac314ac02aac01eac01dac008ac012ab0720092d3d62b3d92ca76293d31ca401ca46273d9349f6309f628a001c9f6213d6259c01e9c6203d32b3d634963289832896010963273d634930249331f3d32a8a3298a6208f3288a0108d3148a3288b01a8a31e3d32a8701a8731d3d31c84024843153d329803148001a803143d6347d31c7d01f3d328780347801c7901c7801b3d6295e31c756265e01c73624726205e3287031e5e31d5e3145e0106c3186b02a5e0295e0125e028670115e31d600106431a603186231460008600105e0085e01a3d3285c0133d6294f6204f31a4f3144f02a4f0185501e4f01d4f00e510085101c4f0084f0123d0344c0284c00f3d0093d010493253e010473244631d3e3143e0293e0244101c410123e0113e0083e0083d0710092d0192c0162b016203862a01629016283562101620336200192c2d6202d31e2d31d2d3142d32a01621256202531f2531525314273142501f2532801628223282202b016341b3341b3281d0281d0281b01c1b02701634183341801f016340e328153280e01c130340e3280f01c1001c0f01c0e01b0192c0262a02629026200232a023280501c0601c05026023280301e020110103300 i
def s27States := dagTrace s27Mask s27Words 6 s27Data
def s27Moves := @dagMoves 25 []
theorem s27Autos : DagMovesOK s27Mask s27Goal 25 s27Moves :=
  @dagMovesOfCheck 25 s27Mask s27Goal [] rfl
def s27Cut := dagKnownCloses s27Goal s27Cuts
def s27Tags := dagTraceTags s27Mask 35 (dagTagBases s27Words 0x1fff80000000001fc00001fc07ffe000000003f800000000fe000000003fff 0x183060c182850a1428204081020142850a14142850a14e1c3870e03060c183 35) 6 s27Data
def s27Check := dagCheckNode s27Mask s27Goal none s27Cut 249 s27States s27Moves s27Links (0x30160b85826160885820160105802160c0542e150985422150805404150085430120b84826120884820120104802120c0102e040981022040801004040081030030b80c26030880c20030100c0203,35) s27Tags
def s27Root (token : Nat) : Bool :=
  let state := rootState s27Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s27Mask s27Goal none s27Cut state ||
    dagRef 249 s27States s27Moves s27Links 0 token state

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
theorem s27RootsCheck : treeBlock 0 128 s27Root = true := (@treeBlock_merge 0 64 64 s27Root (@treeBlock_merge 0 32 32 s27Root s27RootsCheckBlock0 s27RootsCheckBlock32) (@treeBlock_merge 64 32 32 s27Root s27RootsCheckBlock64 s27RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock0 : treeBlock 0 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock8 : treeBlock 8 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock16 : treeBlock 16 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock24 : treeBlock 24 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock32 : treeBlock 32 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock40 : treeBlock 40 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock48 : treeBlock 48 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock56 : treeBlock 56 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock64 : treeBlock 64 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock72 : treeBlock 72 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock80 : treeBlock 80 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock88 : treeBlock 88 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock96 : treeBlock 96 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock104 : treeBlock 104 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock112 : treeBlock 112 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock120 : treeBlock 120 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock128 : treeBlock 128 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock136 : treeBlock 136 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock144 : treeBlock 144 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock152 : treeBlock 152 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock160 : treeBlock 160 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock168 : treeBlock 168 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock176 : treeBlock 176 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock184 : treeBlock 184 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock192 : treeBlock 192 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock200 : treeBlock 200 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock208 : treeBlock 208 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock216 : treeBlock 216 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock224 : treeBlock 224 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock232 : treeBlock 232 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock240 : treeBlock 240 8 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27NodesBlock248 : treeBlock 248 1 s27Check = true := by decide +kernel
theorem s27Nodes : treeBlock 0 249 s27Check = true := (@treeBlock_merge 0 128 121 s27Check (@treeBlock_merge 0 64 64 s27Check (@treeBlock_merge 0 32 32 s27Check (@treeBlock_merge 0 16 16 s27Check (@treeBlock_merge 0 8 8 s27Check s27NodesBlock0 s27NodesBlock8) (@treeBlock_merge 16 8 8 s27Check s27NodesBlock16 s27NodesBlock24)) (@treeBlock_merge 32 16 16 s27Check (@treeBlock_merge 32 8 8 s27Check s27NodesBlock32 s27NodesBlock40) (@treeBlock_merge 48 8 8 s27Check s27NodesBlock48 s27NodesBlock56))) (@treeBlock_merge 64 32 32 s27Check (@treeBlock_merge 64 16 16 s27Check (@treeBlock_merge 64 8 8 s27Check s27NodesBlock64 s27NodesBlock72) (@treeBlock_merge 80 8 8 s27Check s27NodesBlock80 s27NodesBlock88)) (@treeBlock_merge 96 16 16 s27Check (@treeBlock_merge 96 8 8 s27Check s27NodesBlock96 s27NodesBlock104) (@treeBlock_merge 112 8 8 s27Check s27NodesBlock112 s27NodesBlock120)))) (@treeBlock_merge 128 64 57 s27Check (@treeBlock_merge 128 32 32 s27Check (@treeBlock_merge 128 16 16 s27Check (@treeBlock_merge 128 8 8 s27Check s27NodesBlock128 s27NodesBlock136) (@treeBlock_merge 144 8 8 s27Check s27NodesBlock144 s27NodesBlock152)) (@treeBlock_merge 160 16 16 s27Check (@treeBlock_merge 160 8 8 s27Check s27NodesBlock160 s27NodesBlock168) (@treeBlock_merge 176 8 8 s27Check s27NodesBlock176 s27NodesBlock184))) (@treeBlock_merge 192 32 25 s27Check (@treeBlock_merge 192 16 16 s27Check (@treeBlock_merge 192 8 8 s27Check s27NodesBlock192 s27NodesBlock200) (@treeBlock_merge 208 8 8 s27Check s27NodesBlock208 s27NodesBlock216)) (@treeBlock_merge 224 16 9 s27Check (@treeBlock_merge 224 8 8 s27Check s27NodesBlock224 s27NodesBlock232) (@treeBlock_merge 240 8 1 s27Check s27NodesBlock240 s27NodesBlock248)))))

theorem s27Roots : dagCheckRoots s27Mask s27Goal none s27Cut []
    (dagRef 249 s27States s27Moves s27Links 0) s27Words 6 = true := s27RootsCheck
theorem s27Known : Known s27Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s26Stock) s25Stock) s22Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27Words s27Goal 7 := by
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

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s28Mask : Nat := 30408733
def s28Goal : Nat := 5242905
def s28Words : List Nat := [29, 1048577, 4194308, 8388616, 16777232, 30408704]
def s28Fact : Nat × List Nat × Nat × Nat := (s28Mask, s28Words, 5, s28Goal)
def s28Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x15110609db17a4a307b9ac5a928398a1 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28Words s28Goal 5 := by
  apply lowerRelabelMasked s28Rows s13Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s29Mask : Nat := 13631501
def s29Goal : Nat := 5242889
def s29Words : List Nat := [13, 1048577, 4194308, 8388616, 13631488]
def s29Fact : Nat × List Nat × Nat × Nat := (s29Mask, s29Words, 4, s29Goal)
def s29Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab498c520460f7358b5250731481 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29Words s29Goal 4 := by
  apply lowerRelabelMasked s29Rows s4Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s30Mask : Nat := 14057485
def s30Goal : Nat := 5537801
def s30Words : List Nat := [13, 425984, 1081345, 4325380, 8650760, 13631488]
def s30Fact : Nat × List Nat × Nat × Nat := (s30Mask, s30Words, 5, s30Goal)
def s30Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s29Fact, s24Fact]
def s30Links := dagLookupLinks 0xcc61 0x2c6883c038 4 2 10 2 1 2
def s30Data := fun i => decodeNode 2 12 0xc690790e0 i
def s30States := dagTrace s30Mask s30Words 4 s30Data
def s30Moves := @dagMoves 25 []
theorem s30Autos : DagMovesOK s30Mask s30Goal 25 s30Moves :=
  @dagMovesOfCheck 25 s30Mask s30Goal [] rfl
def s30Cut := dagKnownCloses s30Goal s30Cuts
def s30Tags := dagTraceTags s30Mask 18 (dagTagBases s30Words 0xfc0000e38e000071c703f00003f 0x9249249246db6c0000492489249 18) 4 s30Data
def s30Check := dagCheckNode s30Mask s30Goal none s30Cut 3 s30States s30Moves s30Links (0xb8582216010582e140885004140b8482212010482e0f0883c040f0b80c22030100c2e00088000400,18) s30Tags
def s30Root (token : Nat) : Bool :=
  let state := rootState s30Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s30Mask s30Goal none s30Cut state ||
    dagRef 3 s30States s30Moves s30Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30RootsCheckBlock0 : treeBlock 0 32 s30Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30RootsCheckBlock32 : treeBlock 32 32 s30Root = true := by decide +kernel
theorem s30RootsCheck : treeBlock 0 64 s30Root = true := (@treeBlock_merge 0 32 32 s30Root s30RootsCheckBlock0 s30RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30NodesBlock0 : treeBlock 0 3 s30Check = true := by decide +kernel
theorem s30Nodes : treeBlock 0 3 s30Check = true := s30NodesBlock0

theorem s30Roots : dagCheckRoots s30Mask s30Goal none s30Cut []
    (dagRef 3 s30States s30Moves s30Links 0) s30Words 4 = true := s30RootsCheck
theorem s30Known : Known s30Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s24Stock) s29Stock) s4Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30Words s30Goal 5 := by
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

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s31Mask : Nat := 31359005
def s31Goal : Nat := 5537817
def s31Words : List Nat := [29, 950272, 1081345, 4325380, 8650760, 17301520, 30408704]
def s31Fact : Nat × List Nat × Nat × Nat := (s31Mask, s31Words, 7, s31Goal)
def s31Cuts : List (Nat × List Nat × Nat × Nat) := [s28Fact, s25Fact, s30Fact]
def s31Links := dagLookupLinks 0x6a0d2398f30651ca190720631bcb782f05c2b636c2d0d73ae1586a8d32a4348290520a2344262cb1961286413cc780f01d1382700dc5a9350682d0198b30606bc570ae05a2b4160ac0580b01602c04ae94120a402be504a013126048490111220404800e21c034424804 0x4b9344831c460284401c4833446334443344a93c49640473284503443028416284001c3a31c330103831c3201c2d0103a3282e010383282f01c310102e010343143302a3201d2f011310082e01c2e0102f31c2d0283f6323e6293d6203c3363b3293931e3731d363140f0363501e3001c2c0122a6282901c2331c1b01c150101f31c1401c2332821628206301f3281101c130101901c1b328190280292c1731d163141502a1401d11011130081131c01c3828632276292662025336243292231e1e31d1d3141c0291a01e1801d1201c100120f0080a628086280a63408634040280403402010020280d9350c92c0b6350962a07629066200503503029010114207b2b07a0e0790003b 11 4 12 7 1 4
def s31Data := fun i => decodeNode 7 19 0x934972790d902199a4832886669180d2199a44028860f6018a2000e4063258c52b1881619b2c32958650e8c7961943831d58628b0079618a3102a6203ac4021880e2c31c5a020b80a168092c07a00c50a40714b190f6291ec403ccd879948f3284663c3d8a10b181f3283e63a3cc5078148f3283603c3c0a0c80e8f31d266284c0a8980e93008260383cc7088090f0081e0f2024d40c960163502c68298a80b1a0862902c40040d4081a040290205008044081d80 i
def s31States := dagTrace s31Mask s31Words 6 s31Data
def s31Moves := @dagMoves 25 []
theorem s31Autos : DagMovesOK s31Mask s31Goal 25 s31Moves :=
  @dagMovesOfCheck 25 s31Mask s31Goal [] rfl
def s31Cut := dagKnownCloses s31Goal s31Cuts
def s31Tags := dagTraceTags s31Mask 35 (dagTagBases s31Words 0x1ff800000000003e00001f003e0f800000000f83e007c00ffc000000007fff 0x18c6318c6294a5294a21084210818c6318c6000000000c6318c63042108421 35) 6 s31Data
def s31Check := dagCheckNode s31Mask s31Goal none s31Cut 76 s31States s31Moves s31Links (0x30160b85826160885804160c0502e140985022140105030120b84826120884804120c03c2e0f0983c220f0103c30040b81026040881004040c00c2e030980c22030100c30000b8002600088000400,35) s31Tags
def s31Root (token : Nat) : Bool :=
  let state := rootState s31Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s31Mask s31Goal none s31Cut state ||
    dagRef 76 s31States s31Moves s31Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RootsCheckBlock0 : treeBlock 0 32 s31Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RootsCheckBlock32 : treeBlock 32 32 s31Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RootsCheckBlock64 : treeBlock 64 32 s31Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RootsCheckBlock96 : treeBlock 96 32 s31Root = true := by decide +kernel
theorem s31RootsCheck : treeBlock 0 128 s31Root = true := (@treeBlock_merge 0 64 64 s31Root (@treeBlock_merge 0 32 32 s31Root s31RootsCheckBlock0 s31RootsCheckBlock32) (@treeBlock_merge 64 32 32 s31Root s31RootsCheckBlock64 s31RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31NodesBlock0 : treeBlock 0 8 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31NodesBlock8 : treeBlock 8 8 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31NodesBlock16 : treeBlock 16 8 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31NodesBlock24 : treeBlock 24 8 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31NodesBlock32 : treeBlock 32 8 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31NodesBlock40 : treeBlock 40 8 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31NodesBlock48 : treeBlock 48 8 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31NodesBlock56 : treeBlock 56 8 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31NodesBlock64 : treeBlock 64 8 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31NodesBlock72 : treeBlock 72 4 s31Check = true := by decide +kernel
theorem s31Nodes : treeBlock 0 76 s31Check = true := (@treeBlock_merge 0 40 36 s31Check (@treeBlock_merge 0 16 24 s31Check (@treeBlock_merge 0 8 8 s31Check s31NodesBlock0 s31NodesBlock8) (@treeBlock_merge 16 8 16 s31Check s31NodesBlock16 (@treeBlock_merge 24 8 8 s31Check s31NodesBlock24 s31NodesBlock32))) (@treeBlock_merge 40 16 20 s31Check (@treeBlock_merge 40 8 8 s31Check s31NodesBlock40 s31NodesBlock48) (@treeBlock_merge 56 8 12 s31Check s31NodesBlock56 (@treeBlock_merge 64 8 4 s31Check s31NodesBlock64 s31NodesBlock72))))

theorem s31Roots : dagCheckRoots s31Mask s31Goal none s31Cut []
    (dagRef 76 s31States s31Moves s31Links 0) s31Words 6 = true := s31RootsCheck
theorem s31Known : Known s31Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s30Stock) s25Stock) s28Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31Words s31Goal 7 := by
  apply lowerDag _ _ _ _ s31Autos _ _ _ s31Known _ s31Roots s31Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s31Words; decide +kernel
  · decide +kernel
  · simp only [s31Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s32Mask : Nat := 33521695
def s32Goal : Nat := 7634969
def s32Words : List Nat := [31, 1015808, 1081345, 2162690, 4325380, 8650760, 17301520, 32505856]
def s32Fact : Nat × List Nat × Nat × Nat := (s32Mask, s32Words, 8, s32Goal)
def s32Cuts : List (Nat × List Nat × Nat × Nat) := [s27Fact, s31Fact]
def s32Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s32Data := fun i => decodeNode 1 2 0x0 i
def s32States := dagTrace s32Mask s32Words 7 s32Data
def s32Moves := @dagMoves 25 []
theorem s32Autos : DagMovesOK s32Mask s32Goal 25 s32Moves :=
  @dagMovesOfCheck 25 s32Mask s32Goal [] rfl
def s32Cut := dagKnownCloses s32Goal s32Cuts
def s32Tags := dagTraceTags s32Mask 56 (dagTagBases s32Words 0xfffff800000000000000001fc000000007f0003f80fe00000000000001fc00000000000003f80fe0007f000007ffe00000000000001fffff 0xc183060c183060a142850a14285040810204081020142850a142850a0a142850a14285000000000000003870e1c3870e1c060c183060c183 56) 7 s32Data
def s32Check := dagCheckNode s32Mask s32Goal none s32Cut 0 s32States s32Moves s32Links (0xc0582e160985822160805804160085830150b85426150885420150105402150c0502e140985022140805004140085030120b84826120884820120104802120c03c2e0f0983c220f0803c040f0083c30040b81026040881020040101002040c00c2e030980c22030800c04030080c30000b8002600088002000010000200,56) s32Tags
def s32Root (token : Nat) : Bool :=
  let state := rootState s32Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s32Mask s32Goal none s32Cut state ||
    dagRef 0 s32States s32Moves s32Links 0 token state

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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32RootsCheckBlock128 : treeBlock 128 32 s32Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32RootsCheckBlock160 : treeBlock 160 32 s32Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32RootsCheckBlock192 : treeBlock 192 32 s32Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32RootsCheckBlock224 : treeBlock 224 32 s32Root = true := by decide +kernel
theorem s32RootsCheck : treeBlock 0 256 s32Root = true := (@treeBlock_merge 0 128 128 s32Root (@treeBlock_merge 0 64 64 s32Root (@treeBlock_merge 0 32 32 s32Root s32RootsCheckBlock0 s32RootsCheckBlock32) (@treeBlock_merge 64 32 32 s32Root s32RootsCheckBlock64 s32RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s32Root (@treeBlock_merge 128 32 32 s32Root s32RootsCheckBlock128 s32RootsCheckBlock160) (@treeBlock_merge 192 32 32 s32Root s32RootsCheckBlock192 s32RootsCheckBlock224)))

theorem s32Nodes : treeBlock 0 0 s32Check = true := rfl

theorem s32Roots : dagCheckRoots s32Mask s32Goal none s32Cut []
    (dagRef 0 s32States s32Moves s32Links 0) s32Words 7 = true := s32RootsCheck
theorem s32Known : Known s32Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s31Stock) s27Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32Words s32Goal 8 := by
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

    rcases h with rfl | rfl <;> decide +kernel


def s33Mask : Nat := 33553439
def s33Goal : Nat := 7641113
def s33Words : List Nat := [31, 31744, 1015808, 1082369, 2164738, 4329476, 8658952, 17317904, 32505856]
def s33Fact : Nat × List Nat × Nat × Nat := (s33Mask, s33Words, 9, s33Goal)
def s33Cuts : List (Nat × List Nat × Nat × Nat) := [s21Fact, s32Fact]
def s33Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s33Data := fun i => decodeNode 1 2 0x0 i
def s33States := dagTrace s33Mask s33Words 8 s33Data
def s33Moves := @dagMoves 25 []
theorem s33Autos : DagMovesOK s33Mask s33Goal 25 s33Moves :=
  @dagMovesOfCheck 25 s33Mask s33Goal [] rfl
def s33Cut := dagKnownCloses s33Goal s33Cuts
def s33Tags := dagTraceTags s33Mask 100 (dagTagBases s33Words 0xfffffffc00000000000000000000000000000000003ff0000000000003ff0000000000ffc00ffc0000000003ff0000000000003ff0000000000ffc000000000000ffc00ffc0000000003ff00000003ffffc0000000000000000000000003ffffc0000000000000000000000003fffffff 0xc0300c0300c0300c0300c0300a4290a4290a4290a4290a42904210842108421084210842108108421084210842108421084208421084210842108421084210100401004010040100401004380e0380e0380e0380e0380e00701c0701c0701c0701c0701c00c0300c0300c0300c0300c03 100) 8 s33Data
def s33Check := dagCheckNode s33Mask s33Goal none s33Cut 0 s33States s33Moves s33Links (0xc0582e16098582216080581c160685814160105802160c0542e15098542215080541c150685414150105402150c0502e14098502214080501c140685014140105002140c0482e12098482212080481c120684814120104802120c03c2e0f0983c220f0803c1c0f0683c140f0103c020f0c0302e0c09830220c080301c0c06830140c01030020c0c02c2e0b0982c220b0802c1c0b0682c140b0102c020b0c0102e04098102204080101c040681014040101002040c00c2e030980c22030800c1c030680c14030100c02030c0002e00098002200080001c00068001400010000200,100) s33Tags
def s33Root (token : Nat) : Bool :=
  let state := rootState s33Words 8 token
  !dagAllowedRoot [] state.2.1 || dagLocal s33Mask s33Goal none s33Cut state ||
    dagRef 0 s33States s33Moves s33Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootsCheckBlock0 : treeBlock 0 32 s33Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootsCheckBlock32 : treeBlock 32 32 s33Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootsCheckBlock64 : treeBlock 64 32 s33Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootsCheckBlock96 : treeBlock 96 32 s33Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootsCheckBlock128 : treeBlock 128 32 s33Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootsCheckBlock160 : treeBlock 160 32 s33Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootsCheckBlock192 : treeBlock 192 32 s33Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootsCheckBlock224 : treeBlock 224 32 s33Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootsCheckBlock256 : treeBlock 256 32 s33Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootsCheckBlock288 : treeBlock 288 32 s33Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootsCheckBlock320 : treeBlock 320 32 s33Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootsCheckBlock352 : treeBlock 352 32 s33Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootsCheckBlock384 : treeBlock 384 32 s33Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootsCheckBlock416 : treeBlock 416 32 s33Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootsCheckBlock448 : treeBlock 448 32 s33Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootsCheckBlock480 : treeBlock 480 32 s33Root = true := by decide +kernel
theorem s33RootsCheck : treeBlock 0 512 s33Root = true := (@treeBlock_merge 0 256 256 s33Root (@treeBlock_merge 0 128 128 s33Root (@treeBlock_merge 0 64 64 s33Root (@treeBlock_merge 0 32 32 s33Root s33RootsCheckBlock0 s33RootsCheckBlock32) (@treeBlock_merge 64 32 32 s33Root s33RootsCheckBlock64 s33RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s33Root (@treeBlock_merge 128 32 32 s33Root s33RootsCheckBlock128 s33RootsCheckBlock160) (@treeBlock_merge 192 32 32 s33Root s33RootsCheckBlock192 s33RootsCheckBlock224))) (@treeBlock_merge 256 128 128 s33Root (@treeBlock_merge 256 64 64 s33Root (@treeBlock_merge 256 32 32 s33Root s33RootsCheckBlock256 s33RootsCheckBlock288) (@treeBlock_merge 320 32 32 s33Root s33RootsCheckBlock320 s33RootsCheckBlock352)) (@treeBlock_merge 384 64 64 s33Root (@treeBlock_merge 384 32 32 s33Root s33RootsCheckBlock384 s33RootsCheckBlock416) (@treeBlock_merge 448 32 32 s33Root s33RootsCheckBlock448 s33RootsCheckBlock480))))

theorem s33Nodes : treeBlock 0 0 s33Check = true := rfl

theorem s33Roots : dagCheckRoots s33Mask s33Goal none s33Cut []
    (dagRef 0 s33States s33Moves s33Links 0) s33Words 8 = true := s33RootsCheck
theorem s33Known : Known s33Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s32Stock) s21Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33Words s33Goal 9 := by
  apply lowerDag _ _ _ _ s33Autos _ _ _ s33Known _ s33Roots s33Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s33Words; decide +kernel
  · decide +kernel
  · simp only [s33Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s34Mask : Nat := 33522687
def s34Goal : Nat := 7635161
def s34Words : List Nat := [31, 992, 1015808, 1081377, 2162754, 4325508, 8651016, 17302032, 32505856]
def s34Fact : Nat × List Nat × Nat × Nat := (s34Mask, s34Words, 9, s34Goal)
def s34Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307a507315cd62d4418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34Words s34Goal 9 := by
  apply lowerRelabelMasked s34Rows s33Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s35Mask : Nat := 14070784
def s35Goal : Nat := 5541888
def s35Words : List Nat := [13312, 425984, 1082368, 4329472, 8658944, 13631488]
def s35Fact : Nat × List Nat × Nat × Nat := (s35Mask, s35Words, 5, s35Goal)
def s35Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s7Fact]
def s35Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s35Data := fun i => decodeNode 1 2 0x0 i
def s35States := dagTrace s35Mask s35Words 4 s35Data
def s35Moves := @dagMoves 25 []
theorem s35Autos : DagMovesOK s35Mask s35Goal 25 s35Moves :=
  @dagMovesOfCheck 25 s35Mask s35Goal [] rfl
def s35Cut := dagKnownCloses s35Goal s35Cuts
def s35Tags := dagTraceTags s35Mask 20 (dagTagBases s35Words 0xff00000f00f000f0f0f000ff00000f 0x88888aaaaa44444111114444433333 20) 4 s35Data
def s35Check := dagCheckNode s35Mask s35Goal none s35Cut 0 s35States s35Moves s35Links (0xb85822160685814160b85022140685014140b84822120684814120b83c220f0683c140f0b830220c06830140c,20) s35Tags
def s35Root (token : Nat) : Bool :=
  let state := rootState s35Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s35Mask s35Goal none s35Cut state ||
    dagRef 0 s35States s35Moves s35Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35RootsCheckBlock0 : treeBlock 0 32 s35Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35RootsCheckBlock32 : treeBlock 32 32 s35Root = true := by decide +kernel
theorem s35RootsCheck : treeBlock 0 64 s35Root = true := (@treeBlock_merge 0 32 32 s35Root s35RootsCheckBlock0 s35RootsCheckBlock32)

theorem s35Nodes : treeBlock 0 0 s35Check = true := rfl

theorem s35Roots : dagCheckRoots s35Mask s35Goal none s35Cut []
    (dagRef 0 s35States s35Moves s35Links 0) s35Words 4 = true := s35RootsCheck
theorem s35Known : Known s35Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s4Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35Words s35Goal 5 := by
  apply lowerDag _ _ _ _ s35Autos _ _ _ s35Known _ s35Roots s35Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s35Words; decide +kernel
  · decide +kernel
  · simp only [s35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s36Mask : Nat := 31388672
def s36Goal : Nat := 5541888
def s36Words : List Nat := [29696, 950272, 1082368, 4329472, 8658944, 17317888, 30408704]
def s36Fact : Nat × List Nat × Nat × Nat := (s36Mask, s36Words, 6, s36Goal)
def s36Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s35Fact]
def s36Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s36Data := fun i => decodeNode 1 2 0x0 i
def s36States := dagTrace s36Mask s36Words 5 s36Data
def s36Moves := @dagMoves 25 []
theorem s36Autos : DagMovesOK s36Mask s36Goal 25 s36Moves :=
  @dagMovesOfCheck 25 s36Mask s36Goal [] rfl
def s36Cut := dagKnownCloses s36Goal s36Cuts
def s36Tags := dagTraceTags s36Mask 35 (dagTagBases s36Words 0x1fff800000000000000001fc000fe00000fe03f80fe00000fffc000000007f 0x183060c182a54a952a224489122102040810040810204c183060c070e1c387 35) 5 s36Data
def s36Check := dagCheckNode s36Mask s36Goal none s36Cut 0 s36States s36Moves s36Links (0x30160b8582616088581c160685814160c0502e14098502214070501a140505030120b8482612088481c120684814120c03c2e0f0983c220f0703c1a0f0503c300c0b830260c088301c0c06830140c,35) s36Tags
def s36Root (token : Nat) : Bool :=
  let state := rootState s36Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s36Mask s36Goal none s36Cut state ||
    dagRef 0 s36States s36Moves s36Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36RootsCheckBlock0 : treeBlock 0 32 s36Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36RootsCheckBlock32 : treeBlock 32 32 s36Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36RootsCheckBlock64 : treeBlock 64 32 s36Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36RootsCheckBlock96 : treeBlock 96 32 s36Root = true := by decide +kernel
theorem s36RootsCheck : treeBlock 0 128 s36Root = true := (@treeBlock_merge 0 64 64 s36Root (@treeBlock_merge 0 32 32 s36Root s36RootsCheckBlock0 s36RootsCheckBlock32) (@treeBlock_merge 64 32 32 s36Root s36RootsCheckBlock64 s36RootsCheckBlock96))

theorem s36Nodes : treeBlock 0 0 s36Check = true := rfl

theorem s36Roots : dagCheckRoots s36Mask s36Goal none s36Cut []
    (dagRef 0 s36States s36Moves s36Links 0) s36Words 5 = true := s36RootsCheck
theorem s36Known : Known s36Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s35Stock) s3Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36Words s36Goal 6 := by
  apply lowerDag _ _ _ _ s36Autos _ _ _ s36Known _ s36Roots s36Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s36Words; decide +kernel
  · decide +kernel
  · simp only [s36Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s37Mask : Nat := 31359904
def s37Goal : Nat := 5537920
def s37Words : List Nat := [928, 950272, 1081376, 4325504, 8651008, 17302016, 30408704]
def s37Fact : Nat × List Nat × Nat × Nat := (s37Mask, s37Words, 6, s37Goal)
def s37Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307a507715ac5a8c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37Words s37Goal 6 := by
  apply lowerRelabelMasked s37Rows s36Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s38Mask : Nat := 15138816
def s38Goal : Nat := 6553600
def s38Words : List Nat := [458752, 2162688, 4325376, 8650752, 14680064]
def s38Fact : Nat × List Nat × Nat × Nat := (s38Mask, s38Words, 3, s38Goal)
def s38Cuts : List (Nat × List Nat × Nat × Nat) := []
def s38Links := dagLookupLinks 0x882 0x3809 4 2 5 2 1 2
def s38Data := fun i => decodeNode 2 7 0x3024 i
def s38States := dagTrace s38Mask s38Words 2 s38Data
def s38Moves := @dagMoves 25 []
theorem s38Autos : DagMovesOK s38Mask s38Goal 25 s38Moves :=
  @dagMovesOfCheck 25 s38Mask s38Goal [] rfl
def s38Cut := dagKnownCloses s38Goal s38Cuts
def s38Tags := dagTraceTags s38Mask 9 (dagTagBases s38Words 0x1f803f007007 0x1249224892db 9) 2 s38Data
def s38Check := dagCheckNode s38Mask s38Goal none s38Cut 2 s38States s38Moves s38Links (0x2e160885820160b8542215080542e12088482012,9) s38Tags
def s38Root (token : Nat) : Bool :=
  let state := rootState s38Words 2 token
  !dagAllowedRoot [] state.2.1 || dagLocal s38Mask s38Goal none s38Cut state ||
    dagRef 2 s38States s38Moves s38Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38RootsCheckBlock0 : treeBlock 0 32 s38Root = true := by decide +kernel
theorem s38RootsCheck : treeBlock 0 32 s38Root = true := s38RootsCheckBlock0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38NodesBlock0 : treeBlock 0 2 s38Check = true := by decide +kernel
theorem s38Nodes : treeBlock 0 2 s38Check = true := s38NodesBlock0

theorem s38Roots : dagCheckRoots s38Mask s38Goal none s38Cut []
    (dagRef 2 s38States s38Moves s38Links 0) s38Words 2 = true := s38RootsCheck
theorem s38Known : Known s38Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38Words s38Goal 3 := by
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

    exact False.elim h


def s39Mask : Nat := 32440320
def s39Goal : Nat := 6553600
def s39Words : List Nat := [983040, 2162688, 4325376, 8650752, 17301504, 31457280]
def s39Fact : Nat × List Nat × Nat × Nat := (s39Mask, s39Words, 4, s39Goal)
def s39Cuts : List (Nat × List Nat × Nat × Nat) := [s38Fact]
def s39Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s39Data := fun i => decodeNode 1 2 0x0 i
def s39States := dagTrace s39Mask s39Words 3 s39Data
def s39Moves := @dagMoves 25 []
theorem s39Autos : DagMovesOK s39Mask s39Goal 25 s39Moves :=
  @dagMovesOfCheck 25 s39Mask s39Goal [] rfl
def s39Cut := dagKnownCloses s39Goal s39Cuts
def s39Tags := dagTraceTags s39Mask 15 (dagTagBases s39Words 0x3ff00000003ff0001f0001f 0x318c5294421021082109ce7 15) 3 s39Data
def s39Check := dagCheckNode s39Mask s39Goal none s39Cut 0 s39States s39Moves s39Links (0x30160b85826160885820160c0542e150985422150805430120b8482612088482012,15) s39Tags
def s39Root (token : Nat) : Bool :=
  let state := rootState s39Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s39Mask s39Goal none s39Cut state ||
    dagRef 0 s39States s39Moves s39Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RootsCheckBlock0 : treeBlock 0 32 s39Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RootsCheckBlock32 : treeBlock 32 32 s39Root = true := by decide +kernel
theorem s39RootsCheck : treeBlock 0 64 s39Root = true := (@treeBlock_merge 0 32 32 s39Root s39RootsCheckBlock0 s39RootsCheckBlock32)

theorem s39Nodes : treeBlock 0 0 s39Check = true := rfl

theorem s39Roots : dagCheckRoots s39Mask s39Goal none s39Cut []
    (dagRef 0 s39States s39Moves s39Links 0) s39Words 3 = true := s39RootsCheck
theorem s39Known : Known s39Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s38Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39Words s39Goal 4 := by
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

    subst b
    decide +kernel


def s40Mask : Nat := 979968
def s40Goal : Nat := 299008
def s40Words : List Nat := [29696, 33792, 135168, 270336, 540672, 950272]
def s40Fact : Nat × List Nat × Nat × Nat := (s40Mask, s40Words, 4, s40Goal)
def s40Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x138c9f8731aabdab482d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40Words s40Goal 4 := by
  apply lowerRelabelMasked s40Rows s39Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s41Mask : Nat := 951200
def s41Goal : Nat := 295040
def s41Words : List Nat := [928, 32800, 131200, 262400, 524800, 950272]
def s41Fact : Nat × List Nat × Nat × Nat := (s41Mask, s41Words, 4, s41Goal)
def s41Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x138c9f849d05bdab4839ac5a8c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41Words s41Goal 4 := by
  apply lowerRelabelMasked s41Rows s39Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s42Mask : Nat := 12988416
def s42Goal : Nat := 4460544
def s42Words : List Nat := [12288, 393216, 4329472, 8658944, 12582912]
def s42Fact : Nat × List Nat × Nat × Nat := (s42Mask, s42Words, 3, s42Goal)
def s42Cuts : List (Nat × List Nat × Nat × Nat) := []
def s42Links := dagLookupLinks 0x882 0xd06 4 2 4 2 1 2
def s42Data := fun i => decodeNode 2 6 0xa18 i
def s42States := dagTrace s42Mask s42Words 2 s42Data
def s42Moves := @dagMoves 25 []
theorem s42Autos : DagMovesOK s42Mask s42Goal 25 s42Moves :=
  @dagMovesOfCheck 25 s42Mask s42Goal [] rfl
def s42Cut := dagKnownCloses s42Goal s42Cuts
def s42Tags := dagTraceTags s42Mask 9 (dagTagBases s42Words 0x1c01c71c7007 0x124b6a492449 9) 2 s42Data
def s42Check := dagCheckNode s42Mask s42Goal none s42Cut 2 s42States s42Moves s42Links (0x2e16088581a160b8482212068482e0c088301a0c,9) s42Tags
def s42Root (token : Nat) : Bool :=
  let state := rootState s42Words 2 token
  !dagAllowedRoot [] state.2.1 || dagLocal s42Mask s42Goal none s42Cut state ||
    dagRef 2 s42States s42Moves s42Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42RootsCheckBlock0 : treeBlock 0 32 s42Root = true := by decide +kernel
theorem s42RootsCheck : treeBlock 0 32 s42Root = true := s42RootsCheckBlock0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42NodesBlock0 : treeBlock 0 2 s42Check = true := by decide +kernel
theorem s42Nodes : treeBlock 0 2 s42Check = true := s42NodesBlock0

theorem s42Roots : dagCheckRoots s42Mask s42Goal none s42Cut []
    (dagRef 2 s42States s42Moves s42Links 0) s42Words 2 = true := s42RootsCheck
theorem s42Known : Known s42Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42Words s42Goal 3 := by
  apply lowerDag _ _ _ _ s42Autos _ _ _ s42Known _ s42Roots s42Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s42Words; decide +kernel
  · decide +kernel
  · simp only [s42Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    exact False.elim h


def s43Mask : Nat := 30306304
def s43Goal : Nat := 4460544
def s43Words : List Nat := [28672, 917504, 4329472, 8658944, 17317888, 29360128]
def s43Fact : Nat × List Nat × Nat × Nat := (s43Mask, s43Words, 4, s43Goal)
def s43Cuts : List (Nat × List Nat × Nat × Nat) := [s42Fact]
def s43Links := dagLookupLinks 0x9 0xe 2 1 4 1 1 1
def s43Data := fun i => decodeNode 1 5 0x1c i
def s43States := dagTrace s43Mask s43Words 3 s43Data
def s43Moves := @dagMoves 25 []
theorem s43Autos : DagMovesOK s43Mask s43Goal 25 s43Moves :=
  @dagMovesOfCheck 25 s43Mask s43Goal [] rfl
def s43Cut := dagKnownCloses s43Goal s43Cuts
def s43Tags := dagTraceTags s43Mask 18 (dagTagBases s43Words 0xfc000000003f03f03f03f00003f 0xc30c2aaaa45144410430c3030c3 18) 3 s43Data
def s43Check := dagCheckNode s43Mask s43Goal none s43Cut 1 s43States s43Moves s43Links (0xc0582e16098582216070581a160c0482e12098482212070481a120c0302e0c09830220c070301a0c,18) s43Tags
def s43Root (token : Nat) : Bool :=
  let state := rootState s43Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s43Mask s43Goal none s43Cut state ||
    dagRef 1 s43States s43Moves s43Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43RootsCheckBlock0 : treeBlock 0 32 s43Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43RootsCheckBlock32 : treeBlock 32 32 s43Root = true := by decide +kernel
theorem s43RootsCheck : treeBlock 0 64 s43Root = true := (@treeBlock_merge 0 32 32 s43Root s43RootsCheckBlock0 s43RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43NodesBlock0 : treeBlock 0 1 s43Check = true := by decide +kernel
theorem s43Nodes : treeBlock 0 1 s43Check = true := s43NodesBlock0

theorem s43Roots : dagCheckRoots s43Mask s43Goal none s43Cut []
    (dagRef 1 s43States s43Moves s43Links 0) s43Words 3 = true := s43RootsCheck
theorem s43Known : Known s43Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s42Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43Words s43Goal 4 := by
  apply lowerDag _ _ _ _ s43Autos _ _ _ s43Known _ s43Roots s43Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s43Words; decide +kernel
  · decide +kernel
  · simp only [s43Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    subst b
    decide +kernel


def s44Mask : Nat := 947072
def s44Goal : Nat := 266368
def s44Words : List Nat := [896, 28672, 135296, 270592, 541184, 917504]
def s44Fact : Nat × List Nat × Nat × Nat := (s44Mask, s44Words, 4, s44Goal)
def s44Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6b3179ca36aa507a41eb518a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44Words s44Goal 4 := by
  apply lowerRelabelMasked s44Rows s43Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s45Mask : Nat := 710304
def s45Goal : Nat := 36992
def s45Words : List Nat := [672, 21504, 33824, 135296, 541184, 688128]
def s45Fact : Nat × List Nat × Nat × Nat := (s45Mask, s45Words, 4, s45Goal)
def s45Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe533179be36aa4a7a4a0d5a0c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45Words s45Goal 4 := by
  apply lowerRelabelMasked s45Rows s43Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s46Mask : Nat := 439296
def s46Goal : Nat := 299008
def s46Words : List Nat := [13312, 33792, 135168, 270336, 425984]
def s46Fact : Nat × List Nat × Nat × Nat := (s46Mask, s46Words, 3, s46Goal)
def s46Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x188c9f7b31aaad27072d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46Words s46Goal 3 := by
  apply lowerRelabelMasked s46Rows s38Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s47Mask : Nat := 426400
def s47Goal : Nat := 295040
def s47Words : List Nat := [416, 32800, 131200, 262400, 425984]
def s47Fact : Nat × List Nat × Nat × Nat := (s47Mask, s47Words, 3, s47Goal)
def s47Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x188c9f7b1d05ad2707358b524c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47Words s47Goal 3 := by
  apply lowerRelabelMasked s47Rows s38Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s48Mask : Nat := 405888
def s48Goal : Nat := 266368
def s48Words : List Nat := [384, 12288, 135296, 270592, 393216]
def s48Fact : Nat × List Nat × Nat × Nat := (s48Mask, s48Words, 3, s48Goal)
def s48Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x186b2f6aca349c1077b96a498a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : Lower s48Mask s48Words s48Goal 3 := by
  apply lowerRelabelMasked s48Rows s42Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s49Mask : Nat := 169120
def s49Goal : Nat := 36992
def s49Words : List Nat := [160, 5120, 33824, 135296, 163840]
def s49Fact : Nat × List Nat × Nat × Nat := (s49Mask, s49Words, 3, s49Goal)
def s49Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18532f6abe349c8a7839ab4a0c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : Lower s49Mask s49Words s49Goal 3 := by
  apply lowerRelabelMasked s49Rows s42Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s50Mask : Nat := 439712
def s50Goal : Nat := 299136
def s50Words : List Nat := [416, 13312, 33824, 135296, 270592, 425984]
def s50Fact : Nat × List Nat × Nat × Nat := (s50Mask, s50Words, 4, s50Goal)
def s50Cuts : List (Nat × List Nat × Nat × Nat) := [s46Fact, s47Fact, s48Fact, s49Fact]
def s50Links := dagLookupLinks 0x9 0x28 2 1 6 1 1 1
def s50Data := fun i => decodeNode 1 7 0x50 i
def s50States := dagTrace s50Mask s50Words 3 s50Data
def s50Moves := @dagMoves 25 []
theorem s50Autos : DagMovesOK s50Mask s50Goal 25 s50Moves :=
  @dagMovesOfCheck 25 s50Mask s50Goal [] rfl
def s50Cut := dagKnownCloses s50Goal s50Cuts
def s50Tags := dagTraceTags s50Mask 20 (dagTagBases s50Words 0xffc00f8000003ff07c00003e00001f 0x842105294a84210294a56318c18c63 20) 3 s50Data
def s50Check := dagCheckNode s50Mask s50Goal none s50Cut 1 s50States s50Moves s50Links (0x88481a1205048101202848220f0683c140f0403c0a0f088301a0c05030100c0283022070681c14070401c0a07,20) s50Tags
def s50Root (token : Nat) : Bool :=
  let state := rootState s50Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s50Mask s50Goal none s50Cut state ||
    dagRef 1 s50States s50Moves s50Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50RootsCheckBlock0 : treeBlock 0 32 s50Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50RootsCheckBlock32 : treeBlock 32 32 s50Root = true := by decide +kernel
theorem s50RootsCheck : treeBlock 0 64 s50Root = true := (@treeBlock_merge 0 32 32 s50Root s50RootsCheckBlock0 s50RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50NodesBlock0 : treeBlock 0 1 s50Check = true := by decide +kernel
theorem s50Nodes : treeBlock 0 1 s50Check = true := s50NodesBlock0

theorem s50Roots : dagCheckRoots s50Mask s50Goal none s50Cut []
    (dagRef 1 s50States s50Moves s50Links 0) s50Words 3 = true := s50RootsCheck
theorem s50Known : Known s50Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s49Stock) s48Stock) s47Stock) s46Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : Lower s50Mask s50Words s50Goal 4 := by
  apply lowerDag _ _ _ _ s50Autos _ _ _ s50Known _ s50Roots s50Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s50Words; decide +kernel
  · decide +kernel
  · simp only [s50Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


def s51Mask : Nat := 980896
def s51Goal : Nat := 299136
def s51Words : List Nat := [928, 29696, 33824, 135296, 270592, 541184, 950272]
def s51Fact : Nat × List Nat × Nat × Nat := (s51Mask, s51Words, 5, s51Goal)
def s51Cuts : List (Nat × List Nat × Nat × Nat) := [s40Fact, s41Fact, s44Fact, s45Fact, s50Fact]
def s51Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s51Data := fun i => decodeNode 1 2 0x0 i
def s51States := dagTrace s51Mask s51Words 4 s51Data
def s51Moves := @dagMoves 25 []
theorem s51Autos : DagMovesOK s51Mask s51Goal 25 s51Moves :=
  @dagMovesOfCheck 25 s51Mask s51Goal [] rfl
def s51Cut := dagKnownCloses s51Goal s51Cuts
def s51Tags := dagTraceTags s51Mask 32 (dagTagBases s51Words 0xffff000000000000ff0000000000ffff00ff00000000ff00000000ff 0xc0c0c0c0a4a4a4a41212121240404040090909093838383807070707 32) 4 s51Data
def s51Check := dagCheckNode s51Mask s51Goal none s51Cut 0 s51States s51Moves s51Links (0x98482212070481a12050481212040480a120983c220f0703c1a0f0503c120f0403c0a0f09830220c070301a0c05030120c040300a0c0981c22070701c1a070501c12070401c0a07,32) s51Tags
def s51Root (token : Nat) : Bool :=
  let state := rootState s51Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s51Mask s51Goal none s51Cut state ||
    dagRef 0 s51States s51Moves s51Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootsCheckBlock0 : treeBlock 0 32 s51Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootsCheckBlock32 : treeBlock 32 32 s51Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootsCheckBlock64 : treeBlock 64 32 s51Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootsCheckBlock96 : treeBlock 96 32 s51Root = true := by decide +kernel
theorem s51RootsCheck : treeBlock 0 128 s51Root = true := (@treeBlock_merge 0 64 64 s51Root (@treeBlock_merge 0 32 32 s51Root s51RootsCheckBlock0 s51RootsCheckBlock32) (@treeBlock_merge 64 32 32 s51Root s51RootsCheckBlock64 s51RootsCheckBlock96))

theorem s51Nodes : treeBlock 0 0 s51Check = true := rfl

theorem s51Roots : dagCheckRoots s51Mask s51Goal none s51Cut []
    (dagRef 0 s51States s51Moves s51Links 0) s51Words 4 = true := s51RootsCheck
theorem s51Known : Known s51Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s50Stock) s45Stock) s44Stock) s41Stock) s40Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : Lower s51Mask s51Words s51Goal 5 := by
  apply lowerDag _ _ _ _ s51Autos _ _ _ s51Known _ s51Roots s51Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s51Words; decide +kernel
  · decide +kernel
  · simp only [s51Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel


def s52Mask : Nat := 22730400
def s52Goal : Nat := 5279872
def s52Words : List Nat := [672, 21504, 688128, 1082400, 4329600, 17318400, 22020096]
def s52Fact : Nat × List Nat × Nat × Nat := (s52Mask, s52Words, 5, s52Goal)
def s52Cuts : List (Nat × List Nat × Nat × Nat) := [s45Fact]
def s52Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s52Data := fun i => decodeNode 1 2 0x0 i
def s52States := dagTrace s52Mask s52Words 4 s52Data
def s52Moves := @dagMoves 25 []
theorem s52Autos : DagMovesOK s52Mask s52Goal 25 s52Moves :=
  @dagMovesOfCheck 25 s52Mask s52Goal [] rfl
def s52Cut := dagKnownCloses s52Goal s52Cuts
def s52Tags := dagTraceTags s52Mask 35 (dagTagBases s52Words 0x1fff800000000000007f0003fff01fff80000007f000000001fc000000007f 0x102040810356ad5ab51020408100a142850ac183060c060c1830603060c183 35) 4 s52Data
def s52Check := dagCheckNode s52Mask s52Goal none s52Cut 0 s52States s52Moves s52Links (0x3016098582216070581416048580a160c0502614088501c1405050121402850300f0983c220f0703c140f0483c0a0f0c030260c088301c0c05030120c0283030070981c22070701c14070481c0a07,35) s52Tags
def s52Root (token : Nat) : Bool :=
  let state := rootState s52Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s52Mask s52Goal none s52Cut state ||
    dagRef 0 s52States s52Moves s52Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52RootsCheckBlock0 : treeBlock 0 32 s52Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52RootsCheckBlock32 : treeBlock 32 32 s52Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52RootsCheckBlock64 : treeBlock 64 32 s52Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52RootsCheckBlock96 : treeBlock 96 32 s52Root = true := by decide +kernel
theorem s52RootsCheck : treeBlock 0 128 s52Root = true := (@treeBlock_merge 0 64 64 s52Root (@treeBlock_merge 0 32 32 s52Root s52RootsCheckBlock0 s52RootsCheckBlock32) (@treeBlock_merge 64 32 32 s52Root s52RootsCheckBlock64 s52RootsCheckBlock96))

theorem s52Nodes : treeBlock 0 0 s52Check = true := rfl

theorem s52Roots : dagCheckRoots s52Mask s52Goal none s52Cut []
    (dagRef 0 s52States s52Moves s52Links 0) s52Words 4 = true := s52RootsCheck
theorem s52Known : Known s52Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s45Stock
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

    subst b
    decide +kernel


def s53Mask : Nat := 14057888
def s53Goal : Nat := 5537920
def s53Words : List Nat := [416, 425984, 1081376, 4325504, 8651008, 13631488]
def s53Fact : Nat × List Nat × Nat × Nat := (s53Mask, s53Words, 5, s53Goal)
def s53Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9076958b524c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : Lower s53Mask s53Words s53Goal 5 := by
  apply lowerRelabelMasked s53Rows s35Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s54Mask : Nat := 12976512
def s54Goal : Nat := 4456576
def s54Words : List Nat := [384, 393216, 4325504, 8651008, 12582912]
def s54Fact : Nat × List Nat × Nat × Nat := (s54Mask, s54Words, 3, s54Goal)
def s54Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9076b16a498a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : Lower s54Mask s54Words s54Goal 3 := by
  apply lowerRelabelMasked s54Rows s42Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s55Mask : Nat := 12988800
def s55Goal : Nat := 4460672
def s55Words : List Nat := [384, 12288, 393216, 4329600, 8659200, 12582912]
def s55Fact : Nat × List Nat × Nat × Nat := (s55Mask, s55Words, 4, s55Goal)
def s55Cuts : List (Nat × List Nat × Nat × Nat) := [s42Fact, s54Fact, s48Fact]
def s55Links := dagLookupLinks 0x2948c1a3 0x6814270a80c 5 2 5 3 1 2
def s55Data := fun i => decodeNode 3 8 0xe043a04160 i
def s55States := dagTrace s55Mask s55Words 3 s55Data
def s55Moves := @dagMoves 25 []
theorem s55Autos : DagMovesOK s55Mask s55Goal 25 s55Moves :=
  @dagMovesOfCheck 25 s55Mask s55Goal [] rfl
def s55Cut := dagKnownCloses s55Goal s55Cuts
def s55Tags := dagTraceTags s55Mask 16 (dagTagBases s55Words 0xf0000f00f0ff0f0000f0000f 0x8888bbbb4444444422221111 16) 3 s55Data
def s55Check := dagCheckNode s55Mask s55Goal none s55Cut 5 s55States s55Moves s55Links (0xb85822160685810160b84822120684810120b830220c06830100c0b81c22070681c1007,16) s55Tags
def s55Root (token : Nat) : Bool :=
  let state := rootState s55Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s55Mask s55Goal none s55Cut state ||
    dagRef 5 s55States s55Moves s55Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootsCheckBlock0 : treeBlock 0 32 s55Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootsCheckBlock32 : treeBlock 32 32 s55Root = true := by decide +kernel
theorem s55RootsCheck : treeBlock 0 64 s55Root = true := (@treeBlock_merge 0 32 32 s55Root s55RootsCheckBlock0 s55RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55NodesBlock0 : treeBlock 0 5 s55Check = true := by decide +kernel
theorem s55Nodes : treeBlock 0 5 s55Check = true := s55NodesBlock0

theorem s55Roots : dagCheckRoots s55Mask s55Goal none s55Cut []
    (dagRef 5 s55States s55Moves s55Links 0) s55Words 3 = true := s55RootsCheck
theorem s55Known : Known s55Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s48Stock) s54Stock) s42Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : Lower s55Mask s55Words s55Goal 4 := by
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

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s56Mask : Nat := 5406880
def s56Goal : Nat := 5275776
def s56Words : List Nat := [160, 163840, 1081376, 4325504, 5242880]
def s56Fact : Nat × List Nat × Nat × Nat := (s56Mask, s56Words, 4, s56Goal)
def s56Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9a76156a4a0c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Stock : Lower s56Mask s56Words s56Goal 4 := by
  apply lowerRelabelMasked s56Rows s2Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s57Mask : Nat := 169120
def s57Goal : Nat := 36992
def s57Words : List Nat := [160, 5120, 33824, 135296, 163840]
def s57Fact : Nat × List Nat × Nat × Nat := (s57Mask, s57Words, 4, s57Goal)
def s57Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18532f6abe349c8a7839ab4a0c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Stock : Lower s57Mask s57Words s57Goal 4 := by
  apply lowerRelabelMasked s57Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s58Mask : Nat := 5412000
def s58Goal : Nat := 5279872
def s58Words : List Nat := [160, 5120, 163840, 1082400, 4329600, 5242880]
def s58Fact : Nat × List Nat × Nat × Nat := (s58Mask, s58Words, 5, s58Goal)
def s58Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s56Fact, s57Fact]
def s58Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s58Data := fun i => decodeNode 1 2 0x0 i
def s58States := dagTrace s58Mask s58Words 4 s58Data
def s58Moves := @dagMoves 25 []
theorem s58Autos : DagMovesOK s58Mask s58Goal 25 s58Moves :=
  @dagMovesOfCheck 25 s58Mask s58Goal [] rfl
def s58Cut := dagKnownCloses s58Goal s58Cuts
def s58Tags := dagTraceTags s58Mask 15 (dagTagBases s58Words 0x3f00703f1f80070001c0007 0x49246db724912491249 15) 4 s58Data
def s58Check := dagCheckNode s58Mask s58Goal none s58Cut 0 s58States s58Moves s58Links (0x2216050580a1608850141402850220f0503c0a0f08830140c0283022070501c0a07,15) s58Tags
def s58Root (token : Nat) : Bool :=
  let state := rootState s58Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s58Mask s58Goal none s58Cut state ||
    dagRef 0 s58States s58Moves s58Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58RootsCheckBlock0 : treeBlock 0 32 s58Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58RootsCheckBlock32 : treeBlock 32 32 s58Root = true := by decide +kernel
theorem s58RootsCheck : treeBlock 0 64 s58Root = true := (@treeBlock_merge 0 32 32 s58Root s58RootsCheckBlock0 s58RootsCheckBlock32)

theorem s58Nodes : treeBlock 0 0 s58Check = true := rfl

theorem s58Roots : dagCheckRoots s58Mask s58Goal none s58Cut []
    (dagRef 0 s58States s58Moves s58Links 0) s58Words 4 = true := s58RootsCheck
theorem s58Known : Known s58Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s57Stock) s56Stock) s2Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Stock : Lower s58Mask s58Words s58Goal 5 := by
  apply lowerDag _ _ _ _ s58Autos _ _ _ s58Known _ s58Roots s58Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s58Words; decide +kernel
  · decide +kernel
  · simp only [s58Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s59Mask : Nat := 14071200
def s59Goal : Nat := 5542016
def s59Words : List Nat := [416, 13312, 425984, 1082400, 4329600, 8659200, 13631488]
def s59Fact : Nat × List Nat × Nat × Nat := (s59Mask, s59Words, 6, s59Goal)
def s59Cuts : List (Nat × List Nat × Nat × Nat) := [s35Fact, s53Fact, s50Fact, s55Fact, s58Fact]
def s59Links := dagLookupLinks 0x38c70a68301 0x6040c142e2940524044404005c 6 3 11 3 1 3
def s59Data := fun i => decodeNode 3 14 0xc524149050c08901042e0 i
def s59States := dagTrace s59Mask s59Words 5 s59Data
def s59Moves := @dagMoves 25 []
theorem s59Autos : DagMovesOK s59Mask s59Goal 25 s59Moves :=
  @dagMovesOfCheck 25 s59Mask s59Goal [] rfl
def s59Cut := dagKnownCloses s59Goal s59Cuts
def s59Tags := dagTraceTags s59Mask 36 (dagTagBases s59Words 0xfff000000000fc0000fc0000fff03f03f000000fff000000000fc000000003f 0x820820820aaaaaaaaa41041041014514514541041041030c30c30c0c30c30c3 36) 5 s59Data
def s59Check := dagCheckNode s59Mask s59Goal none s59Cut 6 s59States s59Moves s59Links (0xb8582216068581416040580a160b8502214068501414040500a140b8482212068481412040480a120b83c220f0683c140f0403c0a0f0b830220c06830140c040300a0c0b81c22070681c14070401c0a07,36) s59Tags
def s59Root (token : Nat) : Bool :=
  let state := rootState s59Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s59Mask s59Goal none s59Cut state ||
    dagRef 6 s59States s59Moves s59Links 0 token state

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
theorem s59RootsCheck : treeBlock 0 128 s59Root = true := (@treeBlock_merge 0 64 64 s59Root (@treeBlock_merge 0 32 32 s59Root s59RootsCheckBlock0 s59RootsCheckBlock32) (@treeBlock_merge 64 32 32 s59Root s59RootsCheckBlock64 s59RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59NodesBlock0 : treeBlock 0 6 s59Check = true := by decide +kernel
theorem s59Nodes : treeBlock 0 6 s59Check = true := s59NodesBlock0

theorem s59Roots : dagCheckRoots s59Mask s59Goal none s59Cut []
    (dagRef 6 s59States s59Moves s59Links 0) s59Words 5 = true := s59RootsCheck
theorem s59Known : Known s59Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s58Stock) s55Stock) s50Stock) s53Stock) s35Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59Stock : Lower s59Mask s59Words s59Goal 6 := by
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

    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel


def s60Mask : Nat := 31389600
def s60Goal : Nat := 5542016
def s60Words : List Nat := [928, 29696, 950272, 1082400, 4329600, 8659200, 17318400, 30408704]
def s60Fact : Nat × List Nat × Nat × Nat := (s60Mask, s60Words, 7, s60Goal)
def s60Cuts : List (Nat × List Nat × Nat × Nat) := [s36Fact, s37Fact, s51Fact, s52Fact, s59Fact]
def s60Links := dagLookupLinks 0xd42c9a8a919ca7098651906318c2217cdf07c1d2741c1701b1685825c5525414150140488e4380d107001 0x2092c3ac526d880c18f1331d20628300744804820083b2685cc70b18e1d9342a6386d8d0918e163282cc50598a0c49a173342a6504e4d09194106341c66014020649a040080c03821890280e089340cc68158a054a0099340ec781007013141f9343cc6a718a4d310193292863c44c74798a0d0351603a0c0240804000bc 10 4 12 6 1 4
def s60Data := fun i => decodeNode 6 18 0x24b20934058d41934758a416346d8801329064d15334558a1632854c78193448ca1231d058d1031404cc0e035064d0c01d065004934124d0863c118d05628140704009058a02008042f00 i
def s60States := dagTrace s60Mask s60Words 6 s60Data
def s60Moves := @dagMoves 25 []
theorem s60Autos : DagMovesOK s60Mask s60Goal 25 s60Moves :=
  @dagMovesOfCheck 25 s60Mask s60Goal [] rfl
def s60Cut := dagKnownCloses s60Goal s60Cuts
def s60Tags := dagTraceTags s60Mask 60 (dagTagBases s60Words 0xfffff000000000000000000000000000000ffc0000000ffc0000000fffff003ff003ff0000000000fffff000000000000000ffc000000000000003ff 0xc0300c0300c0300a92a4a92a4a92a4449124491244912100401004010040024090240902409300c0300c0300c00e0380e0380e03801c0701c0701c07 60) 6 s60Data
def s60Check := dagCheckNode s60Mask s60Goal none s60Cut 33 s60States s60Moves s60Links (0xc0582e16098582216070581a16050581216040580a160c0502e14098502214070501a14050501214040500a140c0482e12098482212070481a12050481212040480a120c03c2e0f0983c220f0703c1a0f0503c120f0403c0a0f0c0302e0c09830220c070301a0c05030120c040300a0c0c01c2e070981c22070701c1a070501c12070401c0a07,60) s60Tags
def s60Root (token : Nat) : Bool :=
  let state := rootState s60Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s60Mask s60Goal none s60Cut state ||
    dagRef 33 s60States s60Moves s60Links 0 token state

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
theorem s60RootsCheck : treeBlock 0 256 s60Root = true := (@treeBlock_merge 0 128 128 s60Root (@treeBlock_merge 0 64 64 s60Root (@treeBlock_merge 0 32 32 s60Root s60RootsCheckBlock0 s60RootsCheckBlock32) (@treeBlock_merge 64 32 32 s60Root s60RootsCheckBlock64 s60RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s60Root (@treeBlock_merge 128 32 32 s60Root s60RootsCheckBlock128 s60RootsCheckBlock160) (@treeBlock_merge 192 32 32 s60Root s60RootsCheckBlock192 s60RootsCheckBlock224)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60NodesBlock0 : treeBlock 0 8 s60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60NodesBlock8 : treeBlock 8 8 s60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60NodesBlock16 : treeBlock 16 8 s60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60NodesBlock24 : treeBlock 24 8 s60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60NodesBlock32 : treeBlock 32 1 s60Check = true := by decide +kernel
theorem s60Nodes : treeBlock 0 33 s60Check = true := (@treeBlock_merge 0 16 17 s60Check (@treeBlock_merge 0 8 8 s60Check s60NodesBlock0 s60NodesBlock8) (@treeBlock_merge 16 8 9 s60Check s60NodesBlock16 (@treeBlock_merge 24 8 1 s60Check s60NodesBlock24 s60NodesBlock32)))

theorem s60Roots : dagCheckRoots s60Mask s60Goal none s60Cut []
    (dagRef 33 s60States s60Moves s60Links 0) s60Words 6 = true := s60RootsCheck
theorem s60Known : Known s60Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s59Stock) s52Stock) s51Stock) s37Stock) s36Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Stock : Lower s60Mask s60Words s60Goal 7 := by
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

    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel


def s61Mask : Nat := 31388701
def s61Goal : Nat := 5541913
def s61Words : List Nat := [29, 29696, 950272, 1082369, 4329476, 8658952, 17317904, 30408704]
def s61Fact : Nat × List Nat × Nat × Nat := (s61Mask, s61Words, 8, s61Goal)
def s61Cuts : List (Nat × List Nat × Nat × Nat) := [s11Fact, s31Fact]
def s61Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s61Data := fun i => decodeNode 1 2 0x0 i
def s61States := dagTrace s61Mask s61Words 7 s61Data
def s61Moves := @dagMoves 25 []
theorem s61Autos : DagMovesOK s61Mask s61Goal 25 s61Moves :=
  @dagMovesOfCheck 25 s61Mask s61Goal [] rfl
def s61Cut := dagKnownCloses s61Goal s61Cuts
def s61Tags := dagTraceTags s61Mask 64 (dagTagBases s61Words 0xffff0000000000000000000000ff00000000ff000000ff00ff000000ff00000000ff00ff000000ff0000ffff0000000000000000ff0000000000000000ffffff 0xc0c0c0c0c0c0c0c0a8a8a8a8a8a8a8a844444444444444441111111111111111020202020202020230303030303030300e0e0e0e0e0e0e0e0101010101010101 64) 7 s61Data
def s61Check := dagCheckNode s61Mask s61Goal none s61Cut 0 s61States s61Moves s61Links (0xc0582e16098582216070581a160505804160c0502e14098502214070501a140505004140c0482e12098482212070481a120504804120c03c2e0f0983c220f0703c1a0f0503c040f0c0302e0c09830220c070301a0c05030040c0c0102e04098102204070101a040501004040c00c2e030980c22030700c1a030500c04030c0002e00098002200070001a00050000400,64) s61Tags
def s61Root (token : Nat) : Bool :=
  let state := rootState s61Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s61Mask s61Goal none s61Cut state ||
    dagRef 0 s61States s61Moves s61Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61RootsCheckBlock0 : treeBlock 0 32 s61Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61RootsCheckBlock32 : treeBlock 32 32 s61Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61RootsCheckBlock64 : treeBlock 64 32 s61Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61RootsCheckBlock96 : treeBlock 96 32 s61Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61RootsCheckBlock128 : treeBlock 128 32 s61Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61RootsCheckBlock160 : treeBlock 160 32 s61Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61RootsCheckBlock192 : treeBlock 192 32 s61Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61RootsCheckBlock224 : treeBlock 224 32 s61Root = true := by decide +kernel
theorem s61RootsCheck : treeBlock 0 256 s61Root = true := (@treeBlock_merge 0 128 128 s61Root (@treeBlock_merge 0 64 64 s61Root (@treeBlock_merge 0 32 32 s61Root s61RootsCheckBlock0 s61RootsCheckBlock32) (@treeBlock_merge 64 32 32 s61Root s61RootsCheckBlock64 s61RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s61Root (@treeBlock_merge 128 32 32 s61Root s61RootsCheckBlock128 s61RootsCheckBlock160) (@treeBlock_merge 192 32 32 s61Root s61RootsCheckBlock192 s61RootsCheckBlock224)))

theorem s61Nodes : treeBlock 0 0 s61Check = true := rfl

theorem s61Roots : dagCheckRoots s61Mask s61Goal none s61Cut []
    (dagRef 0 s61States s61Moves s61Links 0) s61Words 7 = true := s61RootsCheck
theorem s61Known : Known s61Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s31Stock) s11Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Stock : Lower s61Mask s61Words s61Goal 8 := by
  apply lowerDag _ _ _ _ s61Autos _ _ _ s61Known _ s61Roots s61Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s61Words; decide +kernel
  · decide +kernel
  · simp only [s61Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s62Mask : Nat := 31359933
def s62Goal : Nat := 5537945
def s62Words : List Nat := [29, 928, 950272, 1081377, 4325508, 8651016, 17302032, 30408704]
def s62Fact : Nat × List Nat × Nat × Nat := (s62Mask, s62Words, 8, s62Goal)
def s62Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307a507715ac5a8c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Stock : Lower s62Mask s62Words s62Goal 8 := by
  apply lowerRelabelMasked s62Rows s61Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s63Mask : Nat := 28700
def s63Goal : Nat := 4120
def s63Words : List Nat := [28, 4100, 8200, 16400, 28672]
def s63Fact : Nat × List Nat × Nat × Nat := (s63Mask, s63Words, 3, s63Goal)
def s63Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1811077b31cdad2728c1eb5250731420 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Stock : Lower s63Mask s63Words s63Goal 3 := by
  apply lowerRelabelMasked s63Rows s38Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s64Mask : Nat := 21525
def s64Goal : Nat := 4113
def s64Words : List Nat := [21, 1025, 4100, 16400, 21504]
def s64Fact : Nat × List Nat × Nat × Nat := (s64Mask, s64Words, 3, s64Goal)
def s64Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1811017b31caad2728c1ed5a50731461 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Stock : Lower s64Mask s64Words s64Goal 3 := by
  apply lowerRelabelMasked s64Rows s38Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s65Mask : Nat := 13325
def s65Goal : Nat := 4105
def s65Words : List Nat := [13, 1025, 4100, 8200, 13312]
def s65Fact : Nat × List Nat × Nat × Nat := (s65Mask, s65Words, 3, s65Goal)
def s65Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1810c17b31aaad2728c1ee5a50731481 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Stock : Lower s65Mask s65Words s65Goal 3 := by
  apply lowerRelabelMasked s65Rows s38Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s66Mask : Nat := 29725
def s66Goal : Nat := 4121
def s66Words : List Nat := [29, 1025, 4100, 8200, 16400, 29696]
def s66Fact : Nat × List Nat × Nat × Nat := (s66Mask, s66Words, 4, s66Goal)
def s66Cuts : List (Nat × List Nat × Nat × Nat) := [s63Fact, s64Fact, s65Fact]
def s66Links := dagLookupLinks 0x2948c1a3 0xc081c510252090005 5 2 10 3 1 2
def s66Data := fun i => decodeNode 3 13 0x1280218483142028 i
def s66States := dagTrace s66Mask s66Words 3 s66Data
def s66Moves := @dagMoves 25 []
theorem s66Autos : DagMovesOK s66Mask s66Goal 25 s66Moves :=
  @dagMovesOfCheck 25 s66Mask s66Goal [] rfl
def s66Cut := dagKnownCloses s66Goal s66Cuts
def s66Tags := dagTraceTags s66Mask 16 (dagTagBases s66Words 0xf0000f0000f0f000000f0fff 0xeeee88884444111122221111 16) 3 s66Data
def s66Check := dagCheckNode s66Mask s66Goal none s66Cut 5 s66States s66Moves s66Links (0x70301a0c05030040c070101a040501004040700c1a030500c0403070001a00050000400,16) s66Tags
def s66Root (token : Nat) : Bool :=
  let state := rootState s66Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s66Mask s66Goal none s66Cut state ||
    dagRef 5 s66States s66Moves s66Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RootsCheckBlock0 : treeBlock 0 32 s66Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RootsCheckBlock32 : treeBlock 32 32 s66Root = true := by decide +kernel
theorem s66RootsCheck : treeBlock 0 64 s66Root = true := (@treeBlock_merge 0 32 32 s66Root s66RootsCheckBlock0 s66RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66NodesBlock0 : treeBlock 0 5 s66Check = true := by decide +kernel
theorem s66Nodes : treeBlock 0 5 s66Check = true := s66NodesBlock0

theorem s66Roots : dagCheckRoots s66Mask s66Goal none s66Cut []
    (dagRef 5 s66States s66Moves s66Links 0) s66Words 3 = true := s66RootsCheck
theorem s66Known : Known s66Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s65Stock) s64Stock) s63Stock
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

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s67Mask : Nat := 28700
def s67Goal : Nat := 4120
def s67Words : List Nat := [28, 4100, 8200, 16400, 28672]
def s67Fact : Nat × List Nat × Nat × Nat := (s67Mask, s67Words, 4, s67Goal)
def s67Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1811077b31cdad2728c1eb5250731420 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Stock : Lower s67Mask s67Words s67Goal 4 := by
  apply lowerRelabelMasked s67Rows s6Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s68Mask : Nat := 405516
def s68Goal : Nat := 266248
def s68Words : List Nat := [12, 12288, 135172, 270344, 393216]
def s68Fact : Nat × List Nat × Nat × Nat := (s68Mask, s68Words, 4, s68Goal)
def s68Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x188caf6ab1b49c0437b96a4a0e629020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68Stock : Lower s68Mask s68Words s68Goal 4 := by
  apply lowerRelabelMasked s68Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s69Mask : Nat := 946204
def s69Goal : Nat := 266264
def s69Words : List Nat := [28, 28672, 135172, 270344, 540688, 917504]
def s69Fact : Nat × List Nat × Nat × Nat := (s69Mask, s69Words, 5, s69Goal)
def s69Cuts : List (Nat × List Nat × Nat × Nat) := [s67Fact, s68Fact]
def s69Links := dagLookupLinks 0x119 0xd00f 3 1 6 2 1 1
def s69Data := fun i => decodeNode 2 8 0xa13c i
def s69States := dagTrace s69Mask s69Words 4 s69Data
def s69Moves := @dagMoves 25 []
theorem s69Autos : DagMovesOK s69Mask s69Goal 25 s69Moves :=
  @dagMovesOfCheck 25 s69Mask s69Goal [] rfl
def s69Cut := dagKnownCloses s69Goal s69Cuts
def s69Tags := dagTraceTags s69Mask 20 (dagTagBases s69Words 0xf8000003e0f801f07c0007c00003ff 0xc6318a5294108424a529318c608421 20) 4 s69Data
def s69Check := dagCheckNode s69Mask s69Goal none s69Cut 2 s69States s69Moves s69Links (0x98482212070481a1201048260c088301c0c06830040c098102204070101a040101026030880c1c030680c0403,20) s69Tags
def s69Root (token : Nat) : Bool :=
  let state := rootState s69Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s69Mask s69Goal none s69Cut state ||
    dagRef 2 s69States s69Moves s69Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69RootsCheckBlock0 : treeBlock 0 32 s69Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69RootsCheckBlock32 : treeBlock 32 32 s69Root = true := by decide +kernel
theorem s69RootsCheck : treeBlock 0 64 s69Root = true := (@treeBlock_merge 0 32 32 s69Root s69RootsCheckBlock0 s69RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69NodesBlock0 : treeBlock 0 2 s69Check = true := by decide +kernel
theorem s69Nodes : treeBlock 0 2 s69Check = true := s69NodesBlock0

theorem s69Roots : dagCheckRoots s69Mask s69Goal none s69Cut []
    (dagRef 2 s69States s69Moves s69Links 0) s69Words 4 = true := s69RootsCheck
theorem s69Known : Known s69Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s68Stock) s67Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Stock : Lower s69Mask s69Words s69Goal 5 := by
  apply lowerDag _ _ _ _ s69Autos _ _ _ s69Known _ s69Roots s69Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s69Words; decide +kernel
  · decide +kernel
  · simp only [s69Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s70Mask : Nat := 709653
def s70Goal : Nat := 36881
def s70Words : List Nat := [21, 21504, 33793, 135172, 540688, 688128]
def s70Fact : Nat × List Nat × Nat × Nat := (s70Mask, s70Words, 5, s70Goal)
def s70Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49be328394c6ad28398a400861 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70Stock : Lower s70Mask s70Words s70Goal 5 := by
  apply lowerRelabelMasked s70Rows s69Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s71Mask : Nat := 473088
def s71Goal : Nat := 268288
def s71Words : List Nat := [14336, 67584, 135168, 270336, 458752]
def s71Fact : Nat × List Nat × Nat × Nat := (s71Mask, s71Words, 3, s71Goal)
def s71Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x186b177b4a30ad26f72928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71Stock : Lower s71Mask s71Words s71Goal 3 := by
  apply lowerRelabelMasked s71Rows s38Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s72Mask : Nat := 10823680
def s72Goal : Nat := 2361344
def s72Words : List Nat := [10240, 327680, 2164736, 8658944, 10485760]
def s72Fact : Nat × List Nat × Nat × Nat := (s72Mask, s72Words, 3, s72Goal)
def s72Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6d49ca117b9ab62928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72Stock : Lower s72Mask s72Words s72Goal 3 := by
  apply lowerRelabelMasked s72Rows s42Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s73Mask : Nat := 15153152
def s73Goal : Nat := 6559744
def s73Words : List Nat := [14336, 458752, 2164736, 4329472, 8658944, 14680064]
def s73Fact : Nat × List Nat × Nat × Nat := (s73Mask, s73Words, 4, s73Goal)
def s73Cuts : List (Nat × List Nat × Nat × Nat) := [s38Fact, s71Fact, s42Fact, s72Fact]
def s73Links := dagLookupLinks 0x9 0x12 2 1 5 1 1 1
def s73Data := fun i => decodeNode 1 6 0x24 i
def s73States := dagTrace s73Mask s73Words 3 s73Data
def s73Moves := @dagMoves 25 []
theorem s73Autos : DagMovesOK s73Mask s73Goal 25 s73Moves :=
  @dagMovesOfCheck 25 s73Mask s73Goal [] rfl
def s73Cut := dagKnownCloses s73Goal s73Cuts
def s73Tags := dagTraceTags s73Mask 20 (dagTagBases s73Words 0xff00000f00f00f00f00f00f00000ff 0x888889999944444222226666611111 20) 3 s73Data
def s73Check := dagCheckNode s73Mask s73Goal none s73Cut 1 s73States s73Moves s73Links (0xb8582216080581a160b8542215080541a150b8482212080481a120b830220c080301a0c0b82c220b0802c1a0b,20) s73Tags
def s73Root (token : Nat) : Bool :=
  let state := rootState s73Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s73Mask s73Goal none s73Cut state ||
    dagRef 1 s73States s73Moves s73Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73RootsCheckBlock0 : treeBlock 0 32 s73Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73RootsCheckBlock32 : treeBlock 32 32 s73Root = true := by decide +kernel
theorem s73RootsCheck : treeBlock 0 64 s73Root = true := (@treeBlock_merge 0 32 32 s73Root s73RootsCheckBlock0 s73RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73NodesBlock0 : treeBlock 0 1 s73Check = true := by decide +kernel
theorem s73Nodes : treeBlock 0 1 s73Check = true := s73NodesBlock0

theorem s73Roots : dagCheckRoots s73Mask s73Goal none s73Cut []
    (dagRef 1 s73States s73Moves s73Links 0) s73Words 3 = true := s73RootsCheck
theorem s73Known : Known s73Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s72Stock) s42Stock) s71Stock) s38Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73Stock : Lower s73Mask s73Words s73Goal 4 := by
  apply lowerDag _ _ _ _ s73Autos _ _ _ s73Known _ s73Roots s73Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s73Words; decide +kernel
  · decide +kernel
  · simp only [s73Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


def s74Mask : Nat := 439309
def s74Goal : Nat := 299017
def s74Words : List Nat := [13, 13312, 33793, 135172, 270344, 425984]
def s74Fact : Nat × List Nat × Nat × Nat := (s74Mask, s74Words, 4, s74Goal)
def s74Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x188c9f7b31aaad04304e0e5a50731481 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Stock : Lower s74Mask s74Words s74Goal 4 := by
  apply lowerRelabelMasked s74Rows s73Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s75Mask : Nat := 979997
def s75Goal : Nat := 299033
def s75Words : List Nat := [29, 29696, 33793, 135172, 270344, 540688, 950272]
def s75Fact : Nat × List Nat × Nat × Nat := (s75Mask, s75Words, 6, s75Goal)
def s75Cuts : List (Nat × List Nat × Nat × Nat) := [s40Fact, s66Fact, s69Fact, s70Fact, s74Fact]
def s75Links := dagLookupLinks 0xc0c0b2a9a8a1a0a08480807270696868685350492504 0x5194260a10638832845949ec74e628681d2d8e94c5046382e20118a04048205046291f100cca43650081e4835981a890d2002b 8 3 11 5 1 3
def s75Data := fun i => decodeNode 5 16 0x651305130d60652d651063ad628d03ad0d4063aa628a0d20c521c4016521c40462846501050203c10560 i
def s75States := dagTrace s75Mask s75Words 5 s75Data
def s75Moves := @dagMoves 25 []
theorem s75Autos : DagMovesOK s75Mask s75Goal 25 s75Moves :=
  @dagMovesOfCheck 25 s75Mask s75Goal [] rfl
def s75Cut := dagKnownCloses s75Goal s75Cuts
def s75Tags := dagTraceTags s75Mask 36 (dagTagBases s75Words 0xfff00000000003f000fc0000fc0000fc000003f00003f000fc000000003ffff 0xc30c30c30a28a28a2810410410445145145108208208238e38e38e041041041 36) 5 s75Data
def s75Check := dagCheckNode s75Mask s75Goal none s75Cut 21 s75States s75Moves s75Links (0x98482212070481a120504804120983c220f0703c1a0f0503c040f09830220c070301a0c05030040c098102204070101a040501004040980c22030700c1a030500c0403098002200070001a00050000400,36) s75Tags
def s75Root (token : Nat) : Bool :=
  let state := rootState s75Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s75Mask s75Goal none s75Cut state ||
    dagRef 21 s75States s75Moves s75Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75RootsCheckBlock0 : treeBlock 0 32 s75Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75RootsCheckBlock32 : treeBlock 32 32 s75Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75RootsCheckBlock64 : treeBlock 64 32 s75Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75RootsCheckBlock96 : treeBlock 96 32 s75Root = true := by decide +kernel
theorem s75RootsCheck : treeBlock 0 128 s75Root = true := (@treeBlock_merge 0 64 64 s75Root (@treeBlock_merge 0 32 32 s75Root s75RootsCheckBlock0 s75RootsCheckBlock32) (@treeBlock_merge 64 32 32 s75Root s75RootsCheckBlock64 s75RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75NodesBlock0 : treeBlock 0 8 s75Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75NodesBlock8 : treeBlock 8 8 s75Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75NodesBlock16 : treeBlock 16 5 s75Check = true := by decide +kernel
theorem s75Nodes : treeBlock 0 21 s75Check = true := (@treeBlock_merge 0 8 13 s75Check s75NodesBlock0 (@treeBlock_merge 8 8 5 s75Check s75NodesBlock8 s75NodesBlock16))

theorem s75Roots : dagCheckRoots s75Mask s75Goal none s75Cut []
    (dagRef 21 s75States s75Moves s75Links 0) s75Words 5 = true := s75RootsCheck
theorem s75Known : Known s75Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s74Stock) s70Stock) s69Stock) s66Stock) s40Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75Stock : Lower s75Mask s75Words s75Goal 6 := by
  apply lowerDag _ _ _ _ s75Autos _ _ _ s75Known _ s75Roots s75Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s75Words; decide +kernel
  · decide +kernel
  · simp only [s75Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel


def s76Mask : Nat := 951229
def s76Goal : Nat := 295065
def s76Words : List Nat := [29, 928, 32801, 131204, 262408, 524816, 950272]
def s76Fact : Nat × List Nat × Nat × Nat := (s76Mask, s76Words, 6, s76Goal)
def s76Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307a507715ac5a8c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76Stock : Lower s76Mask s76Words s76Goal 6 := by
  apply lowerRelabelMasked s76Rows s75Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s77Mask : Nat := 918428
def s77Goal : Nat := 262296
def s77Words : List Nat := [28, 896, 131204, 262408, 524816, 917504]
def s77Fact : Nat × List Nat × Nat × Nat := (s77Mask, s77Words, 5, s77Goal)
def s77Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307a5077358b518a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Stock : Lower s77Mask s77Words s77Goal 5 := by
  apply lowerRelabelMasked s77Rows s69Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s78Mask : Nat := 29596
def s78Goal : Nat := 4248
def s78Words : List Nat := [28, 896, 4228, 8456, 16912, 28672]
def s78Fact : Nat × List Nat × Nat × Nat := (s78Mask, s78Words, 4, s78Goal)
def s78Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4990521c5cc835e93ad0a31420 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78Stock : Lower s78Mask s78Words s78Goal 4 := by
  apply lowerRelabelMasked s78Rows s50Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s79Mask : Nat := 20992020
def s79Goal : Nat := 4198416
def s79Words : List Nat := [20, 20480, 4198404, 16793616, 20971520]
def s79Fact : Nat × List Nat × Nat × Nat := (s79Mask, s79Words, 3, s79Goal)
def s79Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c5ab4990528c1cc7b56a4a0e628c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79Stock : Lower s79Mask s79Words s79Goal 3 := by
  apply lowerRelabelMasked s79Rows s42Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s80Mask : Nat := 21647380
def s80Goal : Nat := 4198416
def s80Words : List Nat := [20, 20480, 655360, 4329476, 17317904, 20971520]
def s80Fact : Nat × List Nat × Nat × Nat := (s80Mask, s80Words, 4, s80Goal)
def s80Cuts : List (Nat × List Nat × Nat × Nat) := [s79Fact]
def s80Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s80Data := fun i => decodeNode 1 2 0x0 i
def s80States := dagTrace s80Mask s80Words 3 s80Data
def s80Moves := @dagMoves 25 []
theorem s80Autos : DagMovesOK s80Mask s80Goal 25 s80Moves :=
  @dagMovesOfCheck 25 s80Mask s80Goal [] rfl
def s80Cut := dagKnownCloses s80Goal s80Cuts
def s80Tags := dagTraceTags s80Mask 15 (dagTagBases s80Words 0x3e00001fffc000001f0001f 0x21086b5a294ac6304210421 15) 3 s80Data
def s80Check := dagCheckNode s80Mask s80Goal none s80Cut 0 s80States s80Moves s80Links (0x30160985822160705804160c030260c088301c0c010303004098102204070100404,15) s80Tags
def s80Root (token : Nat) : Bool :=
  let state := rootState s80Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s80Mask s80Goal none s80Cut state ||
    dagRef 0 s80States s80Moves s80Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80RootsCheckBlock0 : treeBlock 0 32 s80Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80RootsCheckBlock32 : treeBlock 32 32 s80Root = true := by decide +kernel
theorem s80RootsCheck : treeBlock 0 64 s80Root = true := (@treeBlock_merge 0 32 32 s80Root s80RootsCheckBlock0 s80RootsCheckBlock32)

theorem s80Nodes : treeBlock 0 0 s80Check = true := rfl

theorem s80Roots : dagCheckRoots s80Mask s80Goal none s80Cut []
    (dagRef 0 s80States s80Moves s80Links 0) s80Words 3 = true := s80RootsCheck
theorem s80Known : Known s80Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s79Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80Stock : Lower s80Mask s80Words s80Goal 4 := by
  apply lowerDag _ _ _ _ s80Autos _ _ _ s80Known _ s80Roots s80Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s80Words; decide +kernel
  · decide +kernel
  · simp only [s80Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    subst b
    decide +kernel


def s81Mask : Nat := 676500
def s81Goal : Nat := 4240
def s81Words : List Nat := [20, 640, 20480, 135300, 541200, 655360]
def s81Fact : Nat × List Nat × Nat × Nat := (s81Mask, s81Words, 4, s81Goal)
def s81Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xec32f69d634926077b56a418a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81Stock : Lower s81Mask s81Words s81Goal 4 := by
  apply lowerRelabelMasked s81Rows s80Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s82Mask : Nat := 12988428
def s82Goal : Nat := 4460552
def s82Words : List Nat := [12, 12288, 393216, 4329476, 8658952, 12582912]
def s82Fact : Nat × List Nat × Nat × Nat := (s82Mask, s82Words, 5, s82Goal)
def s82Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s24Fact]
def s82Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s82Data := fun i => decodeNode 1 2 0x0 i
def s82States := dagTrace s82Mask s82Words 4 s82Data
def s82Moves := @dagMoves 25 []
theorem s82Autos : DagMovesOK s82Mask s82Goal 25 s82Moves :=
  @dagMovesOfCheck 25 s82Mask s82Goal [] rfl
def s82Cut := dagKnownCloses s82Goal s82Cuts
def s82Tags := dagTraceTags s82Mask 16 (dagTagBases s82Words 0xf0000f0ff0f00f0000f0000f 0x8888aaaa5555444422221111 16) 4 s82Data
def s82Check := dagCheckNode s82Mask s82Goal none s82Cut 0 s82States s82Moves s82Links (0xb85822160685804160b84822120684804120b830220c06830040c0b80c22030680c0403,16) s82Tags
def s82Root (token : Nat) : Bool :=
  let state := rootState s82Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s82Mask s82Goal none s82Cut state ||
    dagRef 0 s82States s82Moves s82Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82RootsCheckBlock0 : treeBlock 0 32 s82Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82RootsCheckBlock32 : treeBlock 32 32 s82Root = true := by decide +kernel
theorem s82RootsCheck : treeBlock 0 64 s82Root = true := (@treeBlock_merge 0 32 32 s82Root s82RootsCheckBlock0 s82RootsCheckBlock32)

theorem s82Nodes : treeBlock 0 0 s82Check = true := rfl

theorem s82Roots : dagCheckRoots s82Mask s82Goal none s82Cut []
    (dagRef 0 s82States s82Moves s82Links 0) s82Words 4 = true := s82RootsCheck
theorem s82Known : Known s82Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s24Stock) s9Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Stock : Lower s82Mask s82Words s82Goal 5 := by
  apply lowerDag _ _ _ _ s82Autos _ _ _ s82Known _ s82Roots s82Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s82Words; decide +kernel
  · decide +kernel
  · simp only [s82Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s83Mask : Nat := 405900
def s83Goal : Nat := 266376
def s83Words : List Nat := [12, 384, 12288, 135300, 270600, 393216]
def s83Fact : Nat × List Nat × Nat × Nat := (s83Mask, s83Words, 5, s83Goal)
def s83Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x186b2f6aca349c1077b96a498a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Stock : Lower s83Mask s83Words s83Goal 5 := by
  apply lowerRelabelMasked s83Rows s82Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s84Mask : Nat := 947100
def s84Goal : Nat := 266392
def s84Words : List Nat := [28, 896, 28672, 135300, 270600, 541200, 917504]
def s84Fact : Nat × List Nat × Nat × Nat := (s84Mask, s84Words, 6, s84Goal)
def s84Cuts : List (Nat × List Nat × Nat × Nat) := [s44Fact, s69Fact, s77Fact, s78Fact, s81Fact, s83Fact]
def s84Links := dagLookupLinks 0x9 0x59 2 1 7 1 1 1
def s84Data := fun i => decodeNode 1 8 0xb2 i
def s84States := dagTrace s84Mask s84Words 5 s84Data
def s84Moves := @dagMoves 25 []
theorem s84Autos : DagMovesOK s84Mask s84Goal 25 s84Moves :=
  @dagMovesOfCheck 25 s84Mask s84Goal [] rfl
def s84Cut := dagKnownCloses s84Goal s84Cuts
def s84Tags := dagTraceTags s84Mask 35 (dagTagBases s84Words 0x1fc000000000001fc07f000007f01fff800003f800000000fe000000003fff 0x183060c182a54a952a0a142850a42850a14260c1830603060c183010204081 35) 5 s84Data
def s84Check := dagCheckNode s84Mask s84Goal none s84Cut 1 s84States s84Moves s84Links (0x2612088481c1206848121204048041209830220c070301a0c04830100c0103026070881c1c070681c12070401c0407098102204070101a040481010040101026030880c1c030680c12030400c0403,35) s84Tags
def s84Root (token : Nat) : Bool :=
  let state := rootState s84Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s84Mask s84Goal none s84Cut state ||
    dagRef 1 s84States s84Moves s84Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84RootsCheckBlock0 : treeBlock 0 32 s84Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84RootsCheckBlock32 : treeBlock 32 32 s84Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84RootsCheckBlock64 : treeBlock 64 32 s84Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84RootsCheckBlock96 : treeBlock 96 32 s84Root = true := by decide +kernel
theorem s84RootsCheck : treeBlock 0 128 s84Root = true := (@treeBlock_merge 0 64 64 s84Root (@treeBlock_merge 0 32 32 s84Root s84RootsCheckBlock0 s84RootsCheckBlock32) (@treeBlock_merge 64 32 32 s84Root s84RootsCheckBlock64 s84RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84NodesBlock0 : treeBlock 0 1 s84Check = true := by decide +kernel
theorem s84Nodes : treeBlock 0 1 s84Check = true := s84NodesBlock0

theorem s84Roots : dagCheckRoots s84Mask s84Goal none s84Cut []
    (dagRef 1 s84States s84Moves s84Links 0) s84Words 5 = true := s84RootsCheck
theorem s84Known : Known s84Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s83Stock) s81Stock) s78Stock) s77Stock) s69Stock) s44Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Stock : Lower s84Mask s84Words s84Goal 6 := by
  apply lowerDag _ _ _ _ s84Autos _ _ _ s84Known _ s84Roots s84Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s84Words; decide +kernel
  · decide +kernel
  · simp only [s84Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


def s85Mask : Nat := 710325
def s85Goal : Nat := 37009
def s85Words : List Nat := [21, 672, 21504, 33825, 135300, 541200, 688128]
def s85Fact : Nat × List Nat × Nat × Nat := (s85Mask, s85Words, 6, s85Goal)
def s85Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49be328394c6ad253a0c400861 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85Stock : Lower s85Mask s85Words s85Goal 6 := by
  apply lowerRelabelMasked s85Rows s84Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s86Mask : Nat := 439725
def s86Goal : Nat := 299145
def s86Words : List Nat := [13, 416, 13312, 33825, 135300, 270600, 425984]
def s86Fact : Nat × List Nat × Nat × Nat := (s86Mask, s86Words, 5, s86Goal)
def s86Cuts : List (Nat × List Nat × Nat × Nat) := [s50Fact, s74Fact]
def s86Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s86Data := fun i => decodeNode 1 2 0x0 i
def s86States := dagTrace s86Mask s86Words 4 s86Data
def s86Moves := @dagMoves 25 []
theorem s86Autos : DagMovesOK s86Mask s86Goal 25 s86Moves :=
  @dagMovesOfCheck 25 s86Mask s86Goal [] rfl
def s86Cut := dagKnownCloses s86Goal s86Cuts
def s86Tags := dagTraceTags s86Mask 36 (dagTagBases s86Words 0xfff000000fc0000fc0000fff00003f00003f000fc000000003f000000000fff 0x82082082051451451486186186128a28a28a618618618186186186041041041 36) 4 s86Data
def s86Check := dagCheckNode s86Mask s86Goal none s86Cut 0 s86States s86Moves s86Links (0x88481a120504810120284804120883c1a0f0503c100f0283c040f088301a0c05030100c02830040c0881c1a070501c10070281c04070880c1a030500c10030280c0403088001a00050001000028000400,36) s86Tags
def s86Root (token : Nat) : Bool :=
  let state := rootState s86Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s86Mask s86Goal none s86Cut state ||
    dagRef 0 s86States s86Moves s86Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86RootsCheckBlock0 : treeBlock 0 32 s86Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86RootsCheckBlock32 : treeBlock 32 32 s86Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86RootsCheckBlock64 : treeBlock 64 32 s86Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86RootsCheckBlock96 : treeBlock 96 32 s86Root = true := by decide +kernel
theorem s86RootsCheck : treeBlock 0 128 s86Root = true := (@treeBlock_merge 0 64 64 s86Root (@treeBlock_merge 0 32 32 s86Root s86RootsCheckBlock0 s86RootsCheckBlock32) (@treeBlock_merge 64 32 32 s86Root s86RootsCheckBlock64 s86RootsCheckBlock96))

theorem s86Nodes : treeBlock 0 0 s86Check = true := rfl

theorem s86Roots : dagCheckRoots s86Mask s86Goal none s86Cut []
    (dagRef 0 s86States s86Moves s86Links 0) s86Words 4 = true := s86RootsCheck
theorem s86Known : Known s86Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s74Stock) s50Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86Stock : Lower s86Mask s86Words s86Goal 5 := by
  apply lowerDag _ _ _ _ s86Autos _ _ _ s86Known _ s86Roots s86Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s86Words; decide +kernel
  · decide +kernel
  · simp only [s86Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s87Mask : Nat := 980925
def s87Goal : Nat := 299161
def s87Words : List Nat := [29, 928, 29696, 33825, 135300, 270600, 541200, 950272]
def s87Fact : Nat × List Nat × Nat × Nat := (s87Mask, s87Words, 7, s87Goal)
def s87Cuts : List (Nat × List Nat × Nat × Nat) := [s51Fact, s75Fact, s76Fact, s84Fact, s85Fact, s86Fact]
def s87Links := dagLookupLinks 0x310bcaf0b86a49ce52942419023180e007c5c3701b164945501314c121409003c4f03c0d23409406001 0x1f3280e06828c509b14896203a65270ca0c9920e31c0c05060c70b008183282c650658d0b99415010200383cca028141201c200203cc60200e1392c22c4c38ca8618a0302a1863828c704c960202a0802014c60200e076200c03a0c04410041e92d3725868caca1938d31d1662a20c500815000d1 10 4 12 6 1 4
def s87Data := fun i => decodeNode 6 18 0x3287e4b4132970ca1c92c04cac163454ca1832854ca1601054c9c192c3807126263804103183cca8e31d04c70c31504c70a92c24c50162008074231810070401108020202a043440 i
def s87States := dagTrace s87Mask s87Words 6 s87Data
def s87Moves := @dagMoves 25 []
theorem s87Autos : DagMovesOK s87Mask s87Goal 25 s87Moves :=
  @dagMovesOfCheck 25 s87Mask s87Goal [] rfl
def s87Cut := dagKnownCloses s87Goal s87Cuts
def s87Tags := dagTraceTags s87Mask 63 (dagTagBases s87Words 0xffffc00000000000000000001ff00003fe000000001ff0000001ffff8000000007fc000000003fe00007fc0000000000000007fc0000000000000007ffffff 0xc06030180c06030148a45229148a4520482412090482412205028140a050281090482412090482470381c0e070381c01c0e070381c0e070040201008040201 63) 6 s87Data
def s87Check := dagCheckNode s87Mask s87Goal none s87Cut 32 s87States s87Moves s87Links (0x2612088481c120684814120484810120284804120983c220f0703c1a0f0503c120f0403c0a0f0103c260c088301c0c06830140c04830100c02830040c0981c22070701c1a070501c12070401c0a070101c2604088101c040681014040481010040281004040980c22030700c1a030500c12030400c0a030100c2600088001c00068001400048001000028000400,63) s87Tags
def s87Root (token : Nat) : Bool :=
  let state := rootState s87Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s87Mask s87Goal none s87Cut state ||
    dagRef 32 s87States s87Moves s87Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87RootsCheckBlock0 : treeBlock 0 32 s87Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87RootsCheckBlock32 : treeBlock 32 32 s87Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87RootsCheckBlock64 : treeBlock 64 32 s87Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87RootsCheckBlock96 : treeBlock 96 32 s87Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87RootsCheckBlock128 : treeBlock 128 32 s87Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87RootsCheckBlock160 : treeBlock 160 32 s87Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87RootsCheckBlock192 : treeBlock 192 32 s87Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87RootsCheckBlock224 : treeBlock 224 32 s87Root = true := by decide +kernel
theorem s87RootsCheck : treeBlock 0 256 s87Root = true := (@treeBlock_merge 0 128 128 s87Root (@treeBlock_merge 0 64 64 s87Root (@treeBlock_merge 0 32 32 s87Root s87RootsCheckBlock0 s87RootsCheckBlock32) (@treeBlock_merge 64 32 32 s87Root s87RootsCheckBlock64 s87RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s87Root (@treeBlock_merge 128 32 32 s87Root s87RootsCheckBlock128 s87RootsCheckBlock160) (@treeBlock_merge 192 32 32 s87Root s87RootsCheckBlock192 s87RootsCheckBlock224)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87NodesBlock0 : treeBlock 0 8 s87Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87NodesBlock8 : treeBlock 8 8 s87Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87NodesBlock16 : treeBlock 16 8 s87Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87NodesBlock24 : treeBlock 24 8 s87Check = true := by decide +kernel
theorem s87Nodes : treeBlock 0 32 s87Check = true := (@treeBlock_merge 0 16 16 s87Check (@treeBlock_merge 0 8 8 s87Check s87NodesBlock0 s87NodesBlock8) (@treeBlock_merge 16 8 8 s87Check s87NodesBlock16 s87NodesBlock24))

theorem s87Roots : dagCheckRoots s87Mask s87Goal none s87Cut []
    (dagRef 32 s87States s87Moves s87Links 0) s87Words 6 = true := s87RootsCheck
theorem s87Known : Known s87Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s86Stock) s85Stock) s84Stock) s76Stock) s75Stock) s51Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87Stock : Lower s87Mask s87Words s87Goal 7 := by
  apply lowerDag _ _ _ _ s87Autos _ _ _ s87Known _ s87Roots s87Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s87Words; decide +kernel
  · decide +kernel
  · simp only [s87Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


def s88Mask : Nat := 30306332
def s88Goal : Nat := 4460568
def s88Words : List Nat := [28, 28672, 917504, 4329476, 8658952, 17317904, 29360128]
def s88Fact : Nat × List Nat × Nat × Nat := (s88Mask, s88Words, 6, s88Goal)
def s88Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x15a41eb9ca2a4e2f641dcd618a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88Stock : Lower s88Mask s88Words s88Goal 6 := by
  apply lowerRelabelMasked s88Rows s84Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s89Mask : Nat := 30278556
def s89Goal : Nat := 4456600
def s89Words : List Nat := [28, 896, 917504, 4325508, 8651016, 17302032, 29360128]
def s89Fact : Nat × List Nat × Nat × Nat := (s89Mask, s89Words, 6, s89Goal)
def s89Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x15a41ee9ca2d662f65a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s89Stock : Lower s89Mask s89Words s89Goal 6 := by
  apply lowerRelabelMasked s89Rows s84Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s90Mask : Nat := 21627540
def s90Goal : Nat := 4194448
def s90Words : List Nat := [20, 640, 655360, 4325508, 17302032, 20971520]
def s90Fact : Nat × List Nat × Nat × Nat := (s90Mask, s90Words, 4, s90Goal)
def s90Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307a5c76b16a418a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90Stock : Lower s90Mask s90Words s90Goal 4 := by
  apply lowerRelabelMasked s90Rows s80Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s91Mask : Nat := 20992660
def s91Goal : Nat := 4198544
def s91Words : List Nat := [20, 640, 20480, 4198532, 16794128, 20971520]
def s91Fact : Nat × List Nat × Nat × Nat := (s91Mask, s91Words, 4, s91Goal)
def s91Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c5ab4990528c1cc7b5693a90628c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91Stock : Lower s91Mask s91Words s91Goal 4 := by
  apply lowerRelabelMasked s91Rows s55Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s92Mask : Nat := 21648020
def s92Goal : Nat := 4198544
def s92Words : List Nat := [20, 640, 20480, 655360, 4329604, 17318416, 20971520]
def s92Fact : Nat × List Nat × Nat × Nat := (s92Mask, s92Words, 5, s92Goal)
def s92Cuts : List (Nat × List Nat × Nat × Nat) := [s80Fact, s90Fact, s91Fact]
def s92Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s92Data := fun i => decodeNode 1 2 0x0 i
def s92States := dagTrace s92Mask s92Words 4 s92Data
def s92Moves := @dagMoves 25 []
theorem s92Autos : DagMovesOK s92Mask s92Goal 25 s92Moves :=
  @dagMovesOfCheck 25 s92Mask s92Goal [] rfl
def s92Cut := dagKnownCloses s92Goal s92Cuts
def s92Tags := dagTraceTags s92Mask 24 (dagTagBases s92Words 0xfc000000003fffffc000000003f000000fc000003f 0x820820db6db6249249618618104104082082041041 24) 4 s92Data
def s92Check := dagCheckNode s92Mask s92Goal none s92Cut 0 s92States s92Moves s92Links (0xc0582616088581c160485804160c030260c088301c0c04830040c0c01c26070881c1c070481c04070c0102604088101c04048100404,24) s92Tags
def s92Root (token : Nat) : Bool :=
  let state := rootState s92Words 4 token
  !dagAllowedRoot [] state.2.1 || dagLocal s92Mask s92Goal none s92Cut state ||
    dagRef 0 s92States s92Moves s92Links 0 token state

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
theorem s92RootsCheck : treeBlock 0 128 s92Root = true := (@treeBlock_merge 0 64 64 s92Root (@treeBlock_merge 0 32 32 s92Root s92RootsCheckBlock0 s92RootsCheckBlock32) (@treeBlock_merge 64 32 32 s92Root s92RootsCheckBlock64 s92RootsCheckBlock96))

theorem s92Nodes : treeBlock 0 0 s92Check = true := rfl

theorem s92Roots : dagCheckRoots s92Mask s92Goal none s92Cut []
    (dagRef 0 s92States s92Moves s92Links 0) s92Words 4 = true := s92RootsCheck
theorem s92Known : Known s92Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s91Stock) s90Stock) s80Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92Stock : Lower s92Mask s92Words s92Goal 5 := by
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

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s93Mask : Nat := 405516
def s93Goal : Nat := 266248
def s93Words : List Nat := [12, 12288, 135172, 270344, 393216]
def s93Fact : Nat × List Nat × Nat × Nat := (s93Mask, s93Words, 3, s93Goal)
def s93Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x188caf6ab1b49c0437b96a4a0e629020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s93Stock : Lower s93Mask s93Words s93Goal 3 := by
  apply lowerRelabelMasked s93Rows s42Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s94Mask : Nat := 405900
def s94Goal : Nat := 266376
def s94Words : List Nat := [12, 384, 12288, 135300, 270600, 393216]
def s94Fact : Nat × List Nat × Nat × Nat := (s94Mask, s94Words, 4, s94Goal)
def s94Cuts : List (Nat × List Nat × Nat × Nat) := [s48Fact, s93Fact]
def s94Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s94Data := fun i => decodeNode 1 2 0x0 i
def s94States := dagTrace s94Mask s94Words 3 s94Data
def s94Moves := @dagMoves 25 []
theorem s94Autos : DagMovesOK s94Mask s94Goal 25 s94Moves :=
  @dagMovesOfCheck 25 s94Mask s94Goal [] rfl
def s94Cut := dagKnownCloses s94Goal s94Cuts
def s94Tags := dagTraceTags s94Mask 16 (dagTagBases s94Words 0xf000f00f0ff00f0000f0000f 0x888866669999444422221111 16) 3 s94Data
def s94Check := dagCheckNode s94Mask s94Goal none s94Cut 0 s94States s94Moves s94Links (0x88481a12040480412088301a0c04030040c0881c1a070401c04070880c1a030400c0403,16) s94Tags
def s94Root (token : Nat) : Bool :=
  let state := rootState s94Words 3 token
  !dagAllowedRoot [] state.2.1 || dagLocal s94Mask s94Goal none s94Cut state ||
    dagRef 0 s94States s94Moves s94Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s94RootsCheckBlock0 : treeBlock 0 32 s94Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s94RootsCheckBlock32 : treeBlock 32 32 s94Root = true := by decide +kernel
theorem s94RootsCheck : treeBlock 0 64 s94Root = true := (@treeBlock_merge 0 32 32 s94Root s94RootsCheckBlock0 s94RootsCheckBlock32)

theorem s94Nodes : treeBlock 0 0 s94Check = true := rfl

theorem s94Roots : dagCheckRoots s94Mask s94Goal none s94Cut []
    (dagRef 0 s94States s94Moves s94Links 0) s94Words 3 = true := s94RootsCheck
theorem s94Known : Known s94Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s93Stock) s48Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s94Stock : Lower s94Mask s94Words s94Goal 4 := by
  apply lowerDag _ _ _ _ s94Autos _ _ _ s94Known _ s94Roots s94Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s94Words; decide +kernel
  · decide +kernel
  · simp only [s94Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s95Mask : Nat := 12988428
def s95Goal : Nat := 4460552
def s95Words : List Nat := [12, 12288, 393216, 4329476, 8658952, 12582912]
def s95Fact : Nat × List Nat × Nat × Nat := (s95Mask, s95Words, 4, s95Goal)
def s95Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2707ca2e5aaf64a0ed618a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95Stock : Lower s95Mask s95Words s95Goal 4 := by
  apply lowerRelabelMasked s95Rows s94Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s96Mask : Nat := 12988812
def s96Goal : Nat := 4460680
def s96Words : List Nat := [12, 384, 12288, 393216, 4329604, 8659208, 12582912]
def s96Fact : Nat × List Nat × Nat × Nat := (s96Mask, s96Words, 5, s96Goal)
def s96Cuts : List (Nat × List Nat × Nat × Nat) := [s55Fact, s95Fact]
def s96Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s96Data := fun i => decodeNode 1 2 0x0 i
def s96States := dagTrace s96Mask s96Words 4 s96Data
def s96Moves := @dagMoves 25 []
theorem s96Autos : DagMovesOK s96Mask s96Goal 25 s96Moves :=
  @dagMovesOfCheck 25 s96Mask s96Goal [] rfl
def s96Cut := dagKnownCloses s96Goal s96Cuts
def s96Tags := dagTraceTags s96Mask 25 (dagTagBases s96Words 0x7c000001f003ff07fe007c000001f0000007c000001f 0x4210842d6b5ac94a5294210841084210421084108421 25) 4 s96Data
def s96Check := dagCheckNode s96Mask s96Goal none s96Cut 0 s96States s96Moves s96Links (0x2e16088581a160405804160b8482212068481012010482e0c088301a0c04030040c0b81c22070681c10070101c2e030880c1a030400c0403,25) s96Tags
def s96Root (token : Nat) : Bool :=
  let state := rootState s96Words 4 token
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
theorem s96RootsCheck : treeBlock 0 128 s96Root = true := (@treeBlock_merge 0 64 64 s96Root (@treeBlock_merge 0 32 32 s96Root s96RootsCheckBlock0 s96RootsCheckBlock32) (@treeBlock_merge 64 32 32 s96Root s96RootsCheckBlock64 s96RootsCheckBlock96))

theorem s96Nodes : treeBlock 0 0 s96Check = true := rfl

theorem s96Roots : dagCheckRoots s96Mask s96Goal none s96Cut []
    (dagRef 0 s96States s96Moves s96Links 0) s96Words 4 = true := s96RootsCheck
theorem s96Known : Known s96Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s95Stock) s55Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96Stock : Lower s96Mask s96Words s96Goal 5 := by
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

    rcases h with rfl | rfl <;> decide +kernel


def s97Mask : Nat := 30307228
def s97Goal : Nat := 4460696
def s97Words : List Nat := [28, 896, 28672, 917504, 4329604, 8659208, 17318416, 29360128]
def s97Fact : Nat × List Nat × Nat × Nat := (s97Mask, s97Words, 7, s97Goal)
def s97Cuts : List (Nat × List Nat × Nat × Nat) := [s88Fact, s89Fact, s84Fact, s92Fact, s96Fact]
def s97Links := dagLookupLinks 0xda2da0d37d21d20d02d00d00d00cd3cd0cc1ca2c91c81c53c50c32c30c30c12c10c10bf2be1be0bd1bd0ba3ba0b91acdac0a75a70a61a60a15a109f29e19e09d19d09d09d09a39a09829809809629609609519509238998728528508418408318038007e27e07d17947907907907277206f36e16e06e06d16a36a06916906906906636606516506506146106105f25f05e15d15c150c4f14e14774704704524324304304214113d43d03d03943813803803083002d32c12c02c02b12832802802622512502502502502322302211d51c11c01c01c01a21a015515015013213013011204d004 0x4998e244c612d258913263f814a280750e0228500d3d004208041266688101048b1a240cd11e0208d9343f99a2240a0fc0507e0284519a2240d0fa020873343e0082158d108038820284080e1f8070fc0507f3343e8141f0070f4050973354a99a250ca52463a8e3194618a22c0d5100528601d4180ca00048f6022790083bc961c4c50d60246e01131804188020eac42746203980f998024c20107132835008180020dc6686c314358149a8020d06286500833194194040c46286301d3080e180020ec652723283818a9bcc50da0266901233808990024be0105c3182180816cca0b20205b31c2c98e1718a0b4668580102b49a1080406e0105462a29b1413c0746c0105192c2819513cc509a03c460121f0088ec0209a0684b0181e808124040920384b3282501a1200708c068443142180f10802080c503f3141f0148f4078740103b0281d0080e0c606e638360082e98f95cc6caa62a523142701493007c8e03645013208090f004472012350080a80804c04064c4029314118148500483202211010018040c0cd05e0202a31c080080acc6054c502d934163180a4c701e0202762a13193088074040100b0101249608cc74446282001e0c00903004412020060081001a078060100201c0100e00e078ca03a0681b01c0c9940600d02402013314090040418a02c6281501e0a00e8440701e0100a01c05b100280201a6280c029048140200780a010060280280800c044040103331f1898e8b8c6c5062a253141081487c07c34036170130700901c04408012010083c03c9781a4680b200039 12 4 12 8 1 4
def s97Data := fun i => decodeNode 8 20 0x3357992c9633479329793349331d796348f3348f0108f319799348d31479035793348903489029793348701d796348401c84019790288101c81012793347c0287e0287c01c7c011790287a008790790092c773295f621736207301f733285f328713155f3145f3346e0135f3146a0296a0086a0125f314680115f32865010650095f01d603146201c60008600085f0690031f356285831c5b3345831c590105831b35934563153562a53628533143592c4f32a4f3144f029350344d01f35328480344801c4901c4801b3503446013353144201e420084201235628403143d0293d01e3d011350283a0103a009353183831c3700836008350590031f016203231d013342f0102f31b0193429630293182b6282a31c293150162a26326263140192c2231d2231422029010342001f013281b0341b01c1c01c1b01b013281803418013013140f01e0f01d0f314120081201c0f628100080f0120131408029086200a0080a0280801e080110102805010050090101102008020080103900 i
def s97States := dagTrace s97Mask s97Words 6 s97Data
def s97Moves := @dagMoves 25 []
theorem s97Autos : DagMovesOK s97Mask s97Goal 25 s97Moves :=
  @dagMovesOfCheck 25 s97Mask s97Goal [] rfl
def s97Cut := dagKnownCloses s97Goal s97Cuts
def s97Tags := dagTraceTags s97Mask 54 (dagTagBases s97Words 0xff800000000000000000003fe00007fc0000007fffe00ffffc0000007fc0000000000000ff80000000000001ff00000000000003ffff 0xc06030180c0602a954aa552a95445229148a45228422110884422130180c0603018030180c0603018030180c06030180201008040201 54) 6 s97Data
def s97Check := dagCheckNode s97Mask s97Goal none s97Cut 152 s97States s97Moves s97Links (0xc0582e16098582216070581a160485810160105830120b8482612088481c120684812120404804120c0302e0c09830220c070301a0c04830100c0103030070b81c26070881c1c070681c12070401c04070c0102e04098102204070101a040481010040101030030b80c26030880c1c030680c12030400c0403,54) s97Tags
def s97Root (token : Nat) : Bool :=
  let state := rootState s97Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s97Mask s97Goal none s97Cut state ||
    dagRef 152 s97States s97Moves s97Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97RootsCheckBlock0 : treeBlock 0 32 s97Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97RootsCheckBlock32 : treeBlock 32 32 s97Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97RootsCheckBlock64 : treeBlock 64 32 s97Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97RootsCheckBlock96 : treeBlock 96 32 s97Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97RootsCheckBlock128 : treeBlock 128 32 s97Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97RootsCheckBlock160 : treeBlock 160 32 s97Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97RootsCheckBlock192 : treeBlock 192 32 s97Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97RootsCheckBlock224 : treeBlock 224 32 s97Root = true := by decide +kernel
theorem s97RootsCheck : treeBlock 0 256 s97Root = true := (@treeBlock_merge 0 128 128 s97Root (@treeBlock_merge 0 64 64 s97Root (@treeBlock_merge 0 32 32 s97Root s97RootsCheckBlock0 s97RootsCheckBlock32) (@treeBlock_merge 64 32 32 s97Root s97RootsCheckBlock64 s97RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s97Root (@treeBlock_merge 128 32 32 s97Root s97RootsCheckBlock128 s97RootsCheckBlock160) (@treeBlock_merge 192 32 32 s97Root s97RootsCheckBlock192 s97RootsCheckBlock224)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock0 : treeBlock 0 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock8 : treeBlock 8 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock16 : treeBlock 16 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock24 : treeBlock 24 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock32 : treeBlock 32 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock40 : treeBlock 40 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock48 : treeBlock 48 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock56 : treeBlock 56 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock64 : treeBlock 64 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock72 : treeBlock 72 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock80 : treeBlock 80 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock88 : treeBlock 88 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock96 : treeBlock 96 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock104 : treeBlock 104 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock112 : treeBlock 112 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock120 : treeBlock 120 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock128 : treeBlock 128 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock136 : treeBlock 136 8 s97Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97NodesBlock144 : treeBlock 144 8 s97Check = true := by decide +kernel
theorem s97Nodes : treeBlock 0 152 s97Check = true := (@treeBlock_merge 0 72 80 s97Check (@treeBlock_merge 0 32 40 s97Check (@treeBlock_merge 0 16 16 s97Check (@treeBlock_merge 0 8 8 s97Check s97NodesBlock0 s97NodesBlock8) (@treeBlock_merge 16 8 8 s97Check s97NodesBlock16 s97NodesBlock24)) (@treeBlock_merge 32 16 24 s97Check (@treeBlock_merge 32 8 8 s97Check s97NodesBlock32 s97NodesBlock40) (@treeBlock_merge 48 8 16 s97Check s97NodesBlock48 (@treeBlock_merge 56 8 8 s97Check s97NodesBlock56 s97NodesBlock64)))) (@treeBlock_merge 72 40 40 s97Check (@treeBlock_merge 72 16 24 s97Check (@treeBlock_merge 72 8 8 s97Check s97NodesBlock72 s97NodesBlock80) (@treeBlock_merge 88 8 16 s97Check s97NodesBlock88 (@treeBlock_merge 96 8 8 s97Check s97NodesBlock96 s97NodesBlock104))) (@treeBlock_merge 112 16 24 s97Check (@treeBlock_merge 112 8 8 s97Check s97NodesBlock112 s97NodesBlock120) (@treeBlock_merge 128 8 16 s97Check s97NodesBlock128 (@treeBlock_merge 136 8 8 s97Check s97NodesBlock136 s97NodesBlock144)))))

theorem s97Roots : dagCheckRoots s97Mask s97Goal none s97Cut []
    (dagRef 152 s97States s97Moves s97Links 0) s97Words 6 = true := s97RootsCheck
theorem s97Known : Known s97Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s96Stock) s92Stock) s84Stock) s89Stock) s88Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97Stock : Lower s97Mask s97Words s97Goal 7 := by
  apply lowerDag _ _ _ _ s97Autos _ _ _ s97Known _ s97Roots s97Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s97Words; decide +kernel
  · decide +kernel
  · simp only [s97Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel


def s98Mask : Nat := 22041621
def s98Goal : Nat := 5246993
def s98Words : List Nat := [21, 21504, 1049601, 4198404, 16793616, 22020096]
def s98Fact : Nat × List Nat × Nat × Nat := (s98Mask, s98Words, 6, s98Goal)
def s98Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c5ab499052045cc829ed5a50731461 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s98Stock : Lower s98Mask s98Words s98Goal 6 := by
  apply lowerRelabelMasked s98Rows s10Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s99Mask : Nat := 709653
def s99Goal : Nat := 36881
def s99Words : List Nat := [21, 21504, 33793, 135172, 540688, 688128]
def s99Fact : Nat × List Nat × Nat × Nat := (s99Mask, s99Words, 6, s99Goal)
def s99Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe533179be36ad2506ad28398a400861 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s99Stock : Lower s99Mask s99Words s99Goal 6 := by
  apply lowerRelabelMasked s99Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s100Mask : Nat := 22729749
def s100Goal : Nat := 5279761
def s100Words : List Nat := [21, 21504, 688128, 1082369, 4329476, 17317904, 22020096]
def s100Fact : Nat × List Nat × Nat × Nat := (s100Mask, s100Words, 7, s100Goal)
def s100Cuts : List (Nat × List Nat × Nat × Nat) := [s98Fact, s99Fact]
def s100Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s100Data := fun i => decodeNode 1 2 0x0 i
def s100States := dagTrace s100Mask s100Words 6 s100Data
def s100Moves := @dagMoves 25 []
theorem s100Autos : DagMovesOK s100Mask s100Goal 25 s100Moves :=
  @dagMovesOfCheck 25 s100Mask s100Goal [] rfl
def s100Cut := dagKnownCloses s100Goal s100Cuts
def s100Tags := dagTraceTags s100Mask 36 (dagTagBases s100Words 0xfff000000000000fc0fc003f00003ffc003f000fc000000003f000000000fff 0x820820820d34d34d34249249249082082082618618618186186186041041041 36) 6 s100Data
def s100Check := dagCheckNode s100Mask s100Goal none s100Cut 0 s100States s100Moves s100Links (0xc0582616088581c160505804160c0502614088501c140505004140c03c260f0883c1c0f0503c040f0c030260c088301c0c05030040c0c0102604088101c040501004040c0002600088001c00050000400,36) s100Tags
def s100Root (token : Nat) : Bool :=
  let state := rootState s100Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s100Mask s100Goal none s100Cut state ||
    dagRef 0 s100States s100Moves s100Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s100RootsCheckBlock0 : treeBlock 0 32 s100Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s100RootsCheckBlock32 : treeBlock 32 32 s100Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s100RootsCheckBlock64 : treeBlock 64 32 s100Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s100RootsCheckBlock96 : treeBlock 96 32 s100Root = true := by decide +kernel
theorem s100RootsCheck : treeBlock 0 128 s100Root = true := (@treeBlock_merge 0 64 64 s100Root (@treeBlock_merge 0 32 32 s100Root s100RootsCheckBlock0 s100RootsCheckBlock32) (@treeBlock_merge 64 32 32 s100Root s100RootsCheckBlock64 s100RootsCheckBlock96))

theorem s100Nodes : treeBlock 0 0 s100Check = true := rfl

theorem s100Roots : dagCheckRoots s100Mask s100Goal none s100Cut []
    (dagRef 0 s100States s100Moves s100Links 0) s100Words 6 = true := s100RootsCheck
theorem s100Known : Known s100Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s99Stock) s98Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s100Stock : Lower s100Mask s100Words s100Goal 7 := by
  apply lowerDag _ _ _ _ s100Autos _ _ _ s100Known _ s100Roots s100Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s100Words; decide +kernel
  · decide +kernel
  · simp only [s100Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s101Mask : Nat := 22708917
def s101Goal : Nat := 5275793
def s101Words : List Nat := [21, 672, 688128, 1081377, 4325508, 17302032, 22020096]
def s101Fact : Nat × List Nat × Nat × Nat := (s101Mask, s101Words, 7, s101Goal)
def s101Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307a5c76958b520c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s101Stock : Lower s101Mask s101Words s101Goal 7 := by
  apply lowerRelabelMasked s101Rows s100Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s102Mask : Nat := 946204
def s102Goal : Nat := 266264
def s102Words : List Nat := [28, 28672, 135172, 270344, 540688, 917504]
def s102Fact : Nat × List Nat × Nat × Nat := (s102Mask, s102Words, 6, s102Goal)
def s102Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6b3179ca36ad20f5a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s102Stock : Lower s102Mask s102Words s102Goal 6 := by
  apply lowerRelabelMasked s102Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s103Mask : Nat := 30306332
def s103Goal : Nat := 4460568
def s103Words : List Nat := [28, 28672, 917504, 4329476, 8658952, 17317904, 29360128]
def s103Fact : Nat × List Nat × Nat × Nat := (s103Mask, s103Words, 7, s103Goal)
def s103Cuts : List (Nat × List Nat × Nat × Nat) := [s25Fact, s102Fact, s82Fact]
def s103Links := dagLookupLinks 0xd093420d083309cb872c1cb032a1c98b260c88b220c883220c70f1c0c687162c507121c30f0c0c303082c203042c103040c00b000c002fc2be86fa0be06f80bc8ef20bc06cf1b382be8af82bc1ae86ba0aa26a80a8129c2a60a980a586941a38e845a1028029f0a7a19c926e29b06663990660297865e09706582941250093864e093824e091924418f8e3e08f823a28e823a08e063808c1214e838e0a282820818202061800e0007f09fc07e85f057c01f007c01e087801d847585d607581d41738dce07305ca17281c437101c406f11bc06f01b826e01b616d05b0265b596065058e3638180760017e15c1d6a35a056805a01661580d5e15689581558556055815415485520540550051192ad4989260490520247851e047811a2412d0214004fa33e80fa03e80f623d04ee33a88e813908e403884de23780dc13684d053400d003400d003118c213004be12f04bc02f00a8a2a00a802908a40278c9c127009c026849432484901240090023848642180822208080120007e11f807c11f007c01f007c01d107401c8460918005e117045c017005c017005c0158c56011a04601180460100c4001000400100040010003460258004 0x3a930799923bcc71da630f792c79b133d8ca9da64cd80297300eb80045bc01ad30086d8083c8041e4650f3634788083bccd1b4020ed6347619a3ac041d3268d83347281435c0a1ae050e63347281a358041c6068e201c7019a354041bcc68dd01c6d814368071ae038d70286c19a3580a1aa038d30283a49a9e58d5f066af53347a194bc0c95dc63aea3197418a39c0d5c8052e10256f80eb70065b2024d4011690043424b0e6c52c931e6398d300c515e024b101153004294020d6630ce62166b10330c7d8e636cb01f5e809aec03d52012a400839c9a324cd18c630ae01035b14310040d6c50c30103198e18cc70c4c50c43286198e1aa4d18ec68c66286299a30804180650ad0101f98ea8c021740183b6345e99a2e406156020ba31c5b0142d407174650b80285a0082d40716c650b801c5a8082d40716c650b401c5db1a2e4ca16e068b301c5899a0918a55e052ae01e56804040ca02ac52ab01e540042a4ca150020a53140298ea9807548038a300839314b3cca594650c831f6098dafcc557c628bc01f5900dac004d58024aa01153804a88020b6c689f31843808278ca1380209e31c4e18e27d8a13a6689b0104cc9a218040fa0109762a4b314104c752403a7c0084a4961d98a526654923144800f22404908022810083b49a2400d11c03083010460082300711c6508d0344580e2240d03c650256294380f2180202cc52840294180f20002102050800103f18c1f4c700c63a7c0083ab14a80c7d34636983154a98a2440a51e03e8a01b44009a14049040227f0093d804174c70b8c502601c3c0081dcc94b663a413143b0148940482c022060083598c1ccca4d46323f3141d80e8900482a0220500838192164c70440206e010371941c18d0de6506d010318081ad8a0c402055318330081980a01e0386331c31310160c74a86344831407808984020d52585762929b1311d880d2654683293398a0840785603a6501232008980040080103a93010008174040b86481e0100e008074070b00205b92c2bb12969880b2654573252218a0e40a43e0242a0110d00800c020a2020500102ab141500709e0205131c2800813cc90a6c605233427008114c70320204a3242318e124040926304a62424008118c608ac504c93425b1811cc908863818010213151058808064c3f3141c00e8080202602011010080080a4040792583b6201d1928e4c74706283301e140090480441c0200a0081b0140d40706606831018068080bc0405e038313281801a0b8070520200f010149920b18c0566602a3281401a0980903c0381b3280e9940740903cc401d3190e18a06c06432c502592c1231008cc9444054210251000f07c07434038180080800e03c04022c40103140780c85a4b02ac4014325098150480a41c0500d01e0480402e4c0140500901003b130198800a6280401901808808020f325a7592c3a3109c9880e26566c3272f992978c7cac63a4d31b2198a8f8c507a056370291a0138c807c5a036270130b80903004410012010086881ea840d4f405a0001d 14 5 12 8 1 5
def s103Data := fun i => decodeNode 8 20 0x335d292cf632af6334d2329d2634f1328f2010f1325d2334ef31dd2634eb334eb010eb319d2934e9314d2035d2334e5034e5029d2034e201ce2025d2334e001dd2634dd01cdd019d2028da01cda012d2334d5028d7028d501cd5011d2028d3008d203d0092cd0329a2621cb620cb31fcb01fcb328a2334c931fa2634c2628c2334c2328c331cc3010c231ba2328c0315a2314a2334bd01fa2634b3328ba328b301cb8034b3328b401cb501cb401cb301ba2334b1013a2029ad01ead008ad012a201eab011a2328a8010a8009a201da3314a501ca3008a3008a20350031f7b6289b31c9e3349b31c9c0109b31b7b934993157b62a96628963147b92c9232a92314920297b0349001f7b3288b0348b01c8c01c8b01b7b034890137b01e86008860127b0298301e830117b02880010800097b3187e31c7d0087c0087b02d0092d0101078325760297692c0162101329736200132b016346d3286d3286e0106d327016286b92c6032a60329603146002866012600116031c636206100861010603250131f010105d3245c92c576205732a57010583255731d016285401c546304e3344e31c50010503244f0104e31b01934446304462448318490104832444318466284531c443150162a3f6203f3263f3143f3140102b0192c38620383253831d3831438029010283501c35027010343301f013282e0342e01c2f01c2e01b016302833028328283242903428013010242692c18620183251802a180251801e1801d186201b3191b3141b0191b01c1862819008180120192c0d6200d3250d02a0d0290d6200f3140f0190f0280d01e0d01101930090280901009009016260262002314020190201102008020080101d00 i
def s103States := dagTrace s103Mask s103Words 6 s103Data
def s103Moves := @dagMoves 25 []
theorem s103Autos : DagMovesOK s103Mask s103Goal 25 s103Moves :=
  @dagMovesOfCheck 25 s103Mask s103Goal [] rfl
def s103Cut := dagKnownCloses s103Goal s103Cuts
def s103Tags := dagTraceTags s103Mask 35 (dagTagBases s103Words 0x1fc000000000001fc000fe0007ffe03f800003f800000000fe000000003fff 0x183060c182a54a952a22448912212244891260c1830603060c183010204081 35) 6 s103Data
def s103Check := dagCheckNode s103Mask s103Goal none s103Cut 249 s103States s103Moves s103Links (0x30160b8582616088581c160685804160c0482e12098482212070481a1201048300c0b830260c088301c0c06830040c0c0102e04098102204070101a040101030030b80c26030880c1c030680c0403,35) s103Tags
def s103Root (token : Nat) : Bool :=
  let state := rootState s103Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s103Mask s103Goal none s103Cut state ||
    dagRef 249 s103States s103Moves s103Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103RootsCheckBlock0 : treeBlock 0 32 s103Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103RootsCheckBlock32 : treeBlock 32 32 s103Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103RootsCheckBlock64 : treeBlock 64 32 s103Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103RootsCheckBlock96 : treeBlock 96 32 s103Root = true := by decide +kernel
theorem s103RootsCheck : treeBlock 0 128 s103Root = true := (@treeBlock_merge 0 64 64 s103Root (@treeBlock_merge 0 32 32 s103Root s103RootsCheckBlock0 s103RootsCheckBlock32) (@treeBlock_merge 64 32 32 s103Root s103RootsCheckBlock64 s103RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock0 : treeBlock 0 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock8 : treeBlock 8 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock16 : treeBlock 16 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock24 : treeBlock 24 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock32 : treeBlock 32 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock40 : treeBlock 40 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock48 : treeBlock 48 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock56 : treeBlock 56 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock64 : treeBlock 64 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock72 : treeBlock 72 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock80 : treeBlock 80 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock88 : treeBlock 88 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock96 : treeBlock 96 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock104 : treeBlock 104 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock112 : treeBlock 112 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock120 : treeBlock 120 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock128 : treeBlock 128 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock136 : treeBlock 136 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock144 : treeBlock 144 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock152 : treeBlock 152 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock160 : treeBlock 160 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock168 : treeBlock 168 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock176 : treeBlock 176 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock184 : treeBlock 184 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock192 : treeBlock 192 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock200 : treeBlock 200 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock208 : treeBlock 208 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock216 : treeBlock 216 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock224 : treeBlock 224 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock232 : treeBlock 232 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock240 : treeBlock 240 8 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103NodesBlock248 : treeBlock 248 1 s103Check = true := by decide +kernel
theorem s103Nodes : treeBlock 0 249 s103Check = true := (@treeBlock_merge 0 128 121 s103Check (@treeBlock_merge 0 64 64 s103Check (@treeBlock_merge 0 32 32 s103Check (@treeBlock_merge 0 16 16 s103Check (@treeBlock_merge 0 8 8 s103Check s103NodesBlock0 s103NodesBlock8) (@treeBlock_merge 16 8 8 s103Check s103NodesBlock16 s103NodesBlock24)) (@treeBlock_merge 32 16 16 s103Check (@treeBlock_merge 32 8 8 s103Check s103NodesBlock32 s103NodesBlock40) (@treeBlock_merge 48 8 8 s103Check s103NodesBlock48 s103NodesBlock56))) (@treeBlock_merge 64 32 32 s103Check (@treeBlock_merge 64 16 16 s103Check (@treeBlock_merge 64 8 8 s103Check s103NodesBlock64 s103NodesBlock72) (@treeBlock_merge 80 8 8 s103Check s103NodesBlock80 s103NodesBlock88)) (@treeBlock_merge 96 16 16 s103Check (@treeBlock_merge 96 8 8 s103Check s103NodesBlock96 s103NodesBlock104) (@treeBlock_merge 112 8 8 s103Check s103NodesBlock112 s103NodesBlock120)))) (@treeBlock_merge 128 64 57 s103Check (@treeBlock_merge 128 32 32 s103Check (@treeBlock_merge 128 16 16 s103Check (@treeBlock_merge 128 8 8 s103Check s103NodesBlock128 s103NodesBlock136) (@treeBlock_merge 144 8 8 s103Check s103NodesBlock144 s103NodesBlock152)) (@treeBlock_merge 160 16 16 s103Check (@treeBlock_merge 160 8 8 s103Check s103NodesBlock160 s103NodesBlock168) (@treeBlock_merge 176 8 8 s103Check s103NodesBlock176 s103NodesBlock184))) (@treeBlock_merge 192 32 25 s103Check (@treeBlock_merge 192 16 16 s103Check (@treeBlock_merge 192 8 8 s103Check s103NodesBlock192 s103NodesBlock200) (@treeBlock_merge 208 8 8 s103Check s103NodesBlock208 s103NodesBlock216)) (@treeBlock_merge 224 16 9 s103Check (@treeBlock_merge 224 8 8 s103Check s103NodesBlock224 s103NodesBlock232) (@treeBlock_merge 240 8 1 s103Check s103NodesBlock240 s103NodesBlock248)))))

theorem s103Roots : dagCheckRoots s103Mask s103Goal none s103Cut []
    (dagRef 249 s103States s103Moves s103Links 0) s103Words 6 = true := s103RootsCheck
theorem s103Known : Known s103Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s82Stock) s102Stock) s25Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103Stock : Lower s103Mask s103Words s103Goal 7 := by
  apply lowerDag _ _ _ _ s103Autos _ _ _ s103Known _ s103Roots s103Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s103Words; decide +kernel
  · decide +kernel
  · simp only [s103Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s104Mask : Nat := 710325
def s104Goal : Nat := 37009
def s104Words : List Nat := [21, 672, 21504, 33825, 135300, 541200, 688128]
def s104Fact : Nat × List Nat × Nat × Nat := (s104Mask, s104Words, 7, s104Goal)
def s104Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe533179be36aa4a7a4a0d5a0c400861 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s104Stock : Lower s104Mask s104Words s104Goal 7 := by
  apply lowerRelabelMasked s104Rows s103Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s105Mask : Nat := 22730421
def s105Goal : Nat := 5279889
def s105Words : List Nat := [21, 672, 21504, 688128, 1082401, 4329604, 17318416, 22020096]
def s105Fact : Nat × List Nat × Nat × Nat := (s105Mask, s105Words, 8, s105Goal)
def s105Cuts : List (Nat × List Nat × Nat × Nat) := [s100Fact, s101Fact, s104Fact]
def s105Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s105Data := fun i => decodeNode 1 2 0x0 i
def s105States := dagTrace s105Mask s105Words 7 s105Data
def s105Moves := @dagMoves 25 []
theorem s105Autos : DagMovesOK s105Mask s105Goal 25 s105Moves :=
  @dagMovesOfCheck 25 s105Mask s105Goal [] rfl
def s105Cut := dagKnownCloses s105Goal s105Cuts
def s105Tags := dagTraceTags s105Mask 56 (dagTagBases s105Words 0xffff00000000000000000000ff00ff0000ffff000000ffff000000ff0000ff00000000000000ff00000000000000ff00000000000000ffff 0x80808080808080d4d4d4d4d4d4d4212121212121210a0a0a0a0a0a0a60606060606060181818181818180606060606060601010101010101 56) 7 s105Data
def s105Check := dagCheckNode s105Mask s105Goal none s105Cut 0 s105States s105Moves s105Links (0xc0582616088581c160505812160285804160c0502614088501c140505012140285004140c03c260f0883c1c0f0503c120f0283c040f0c030260c088301c0c05030120c02830040c0c01c26070881c1c070501c12070281c04070c0102604088101c040501012040281004040c0002600088001c00050001200028000400,56) s105Tags
def s105Root (token : Nat) : Bool :=
  let state := rootState s105Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s105Mask s105Goal none s105Cut state ||
    dagRef 0 s105States s105Moves s105Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootsCheckBlock0 : treeBlock 0 32 s105Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootsCheckBlock32 : treeBlock 32 32 s105Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootsCheckBlock64 : treeBlock 64 32 s105Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootsCheckBlock96 : treeBlock 96 32 s105Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootsCheckBlock128 : treeBlock 128 32 s105Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootsCheckBlock160 : treeBlock 160 32 s105Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootsCheckBlock192 : treeBlock 192 32 s105Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootsCheckBlock224 : treeBlock 224 32 s105Root = true := by decide +kernel
theorem s105RootsCheck : treeBlock 0 256 s105Root = true := (@treeBlock_merge 0 128 128 s105Root (@treeBlock_merge 0 64 64 s105Root (@treeBlock_merge 0 32 32 s105Root s105RootsCheckBlock0 s105RootsCheckBlock32) (@treeBlock_merge 64 32 32 s105Root s105RootsCheckBlock64 s105RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s105Root (@treeBlock_merge 128 32 32 s105Root s105RootsCheckBlock128 s105RootsCheckBlock160) (@treeBlock_merge 192 32 32 s105Root s105RootsCheckBlock192 s105RootsCheckBlock224)))

theorem s105Nodes : treeBlock 0 0 s105Check = true := rfl

theorem s105Roots : dagCheckRoots s105Mask s105Goal none s105Cut []
    (dagRef 0 s105States s105Moves s105Links 0) s105Words 7 = true := s105RootsCheck
theorem s105Known : Known s105Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s104Stock) s101Stock) s100Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105Stock : Lower s105Mask s105Words s105Goal 8 := by
  apply lowerDag _ _ _ _ s105Autos _ _ _ s105Known _ s105Roots s105Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s105Words; decide +kernel
  · decide +kernel
  · simp only [s105Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s106Mask : Nat := 14070797
def s106Goal : Nat := 5541897
def s106Words : List Nat := [13, 13312, 425984, 1082369, 4329476, 8658952, 13631488]
def s106Fact : Nat × List Nat × Nat × Nat := (s106Mask, s106Words, 6, s106Goal)
def s106Cuts : List (Nat × List Nat × Nat × Nat) := [s35Fact, s30Fact]
def s106Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s106Data := fun i => decodeNode 1 2 0x0 i
def s106States := dagTrace s106Mask s106Words 5 s106Data
def s106Moves := @dagMoves 25 []
theorem s106Autos : DagMovesOK s106Mask s106Goal 25 s106Moves :=
  @dagMovesOfCheck 25 s106Mask s106Goal [] rfl
def s106Cut := dagKnownCloses s106Goal s106Cuts
def s106Tags := dagTraceTags s106Mask 35 (dagTagBases s106Words 0x1ff800000000f801f07c0007c0007c1f003e007fe000000003e000000003ff 0x108421084294a5294a25294a529108421084842108420c6318c63042108421 35) 5 s106Data
def s106Check := dagCheckNode s106Mask s106Goal none s106Cut 0 s106States s106Moves s106Links (0x2e16088581a160505804160b8502214068501414010502e12088481a120504804120b83c220f0683c140f0103c2e0c088301a0c05030040c0b80c22030680c14030100c2e00088001a00050000400,35) s106Tags
def s106Root (token : Nat) : Bool :=
  let state := rootState s106Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s106Mask s106Goal none s106Cut state ||
    dagRef 0 s106States s106Moves s106Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s106RootsCheckBlock0 : treeBlock 0 32 s106Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s106RootsCheckBlock32 : treeBlock 32 32 s106Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s106RootsCheckBlock64 : treeBlock 64 32 s106Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s106RootsCheckBlock96 : treeBlock 96 32 s106Root = true := by decide +kernel
theorem s106RootsCheck : treeBlock 0 128 s106Root = true := (@treeBlock_merge 0 64 64 s106Root (@treeBlock_merge 0 32 32 s106Root s106RootsCheckBlock0 s106RootsCheckBlock32) (@treeBlock_merge 64 32 32 s106Root s106RootsCheckBlock64 s106RootsCheckBlock96))

theorem s106Nodes : treeBlock 0 0 s106Check = true := rfl

theorem s106Roots : dagCheckRoots s106Mask s106Goal none s106Cut []
    (dagRef 0 s106States s106Moves s106Links 0) s106Words 5 = true := s106RootsCheck
theorem s106Known : Known s106Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s30Stock) s35Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s106Stock : Lower s106Mask s106Words s106Goal 6 := by
  apply lowerDag _ _ _ _ s106Autos _ _ _ s106Known _ s106Roots s106Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s106Words; decide +kernel
  · decide +kernel
  · simp only [s106Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s107Mask : Nat := 14071213
def s107Goal : Nat := 5542025
def s107Words : List Nat := [13, 416, 13312, 425984, 1082401, 4329604, 8659208, 13631488]
def s107Fact : Nat × List Nat × Nat × Nat := (s107Mask, s107Words, 7, s107Goal)
def s107Cuts : List (Nat × List Nat × Nat × Nat) := [s59Fact, s106Fact]
def s107Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s107Data := fun i => decodeNode 1 2 0x0 i
def s107States := dagTrace s107Mask s107Words 6 s107Data
def s107Moves := @dagMoves 25 []
theorem s107Autos : DagMovesOK s107Mask s107Goal 25 s107Moves :=
  @dagMovesOfCheck 25 s107Mask s107Goal [] rfl
def s107Cut := dagKnownCloses s107Goal s107Cuts
def s107Tags := dagTraceTags s107Mask 56 (dagTagBases s107Words 0xfffc00000000000003f800003f80fe00000fffc00001fc07f000007f0003fff00000000000000fe00000000000001fc00000000000003fff 0x81020408102040a952a54a952a5442850a142850a1142850a142850a408102040810203060c183060c180c183060c1830602040810204081 56) 6 s107Data
def s107Check := dagCheckNode s107Mask s107Goal none s107Cut 0 s107States s107Moves s107Links (0xb8582216068581416040580a16010582e14088501a140505010140285004140b8482212068481412040480a12010482e0f0883c1a0f0503c100f0283c040f0b830220c06830140c040300a0c010302e070881c1a070501c10070281c04070b80c22030680c14030400c0a030100c2e00088001a00050001000028000400,56) s107Tags
def s107Root (token : Nat) : Bool :=
  let state := rootState s107Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s107Mask s107Goal none s107Cut state ||
    dagRef 0 s107States s107Moves s107Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107RootsCheckBlock0 : treeBlock 0 32 s107Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107RootsCheckBlock32 : treeBlock 32 32 s107Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107RootsCheckBlock64 : treeBlock 64 32 s107Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107RootsCheckBlock96 : treeBlock 96 32 s107Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107RootsCheckBlock128 : treeBlock 128 32 s107Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107RootsCheckBlock160 : treeBlock 160 32 s107Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107RootsCheckBlock192 : treeBlock 192 32 s107Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107RootsCheckBlock224 : treeBlock 224 32 s107Root = true := by decide +kernel
theorem s107RootsCheck : treeBlock 0 256 s107Root = true := (@treeBlock_merge 0 128 128 s107Root (@treeBlock_merge 0 64 64 s107Root (@treeBlock_merge 0 32 32 s107Root s107RootsCheckBlock0 s107RootsCheckBlock32) (@treeBlock_merge 64 32 32 s107Root s107RootsCheckBlock64 s107RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s107Root (@treeBlock_merge 128 32 32 s107Root s107RootsCheckBlock128 s107RootsCheckBlock160) (@treeBlock_merge 192 32 32 s107Root s107RootsCheckBlock192 s107RootsCheckBlock224)))

theorem s107Nodes : treeBlock 0 0 s107Check = true := rfl

theorem s107Roots : dagCheckRoots s107Mask s107Goal none s107Cut []
    (dagRef 0 s107States s107Moves s107Links 0) s107Words 6 = true := s107RootsCheck
theorem s107Known : Known s107Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s106Stock) s59Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107Stock : Lower s107Mask s107Words s107Goal 7 := by
  apply lowerDag _ _ _ _ s107Autos _ _ _ s107Known _ s107Roots s107Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s107Words; decide +kernel
  · decide +kernel
  · simp only [s107Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s108Mask : Nat := 31389629
def s108Goal : Nat := 5542041
def s108Words : List Nat := [29, 928, 29696, 950272, 1082401, 4329604, 8659208, 17318416, 30408704]
def s108Fact : Nat × List Nat × Nat × Nat := (s108Mask, s108Words, 9, s108Goal)
def s108Cuts : List (Nat × List Nat × Nat × Nat) := [s60Fact, s61Fact, s62Fact, s87Fact, s97Fact, s105Fact, s107Fact]
def s108Links := dagLookupLinks 0x20d1821607181c207081c20347d3df317c85e6c7945e417721db17685d917551c9c71c9c617181c517051c107041bc56dd5b706dc1b706ba5ac26b01ac06999a606981a426901a4068119a6668199163e98e162cd88361898606145823604576b5c917025b116935a4168158d55b8560d5625545550554153254c1521548152054094a6524548152014535105440504d4014fc53e14e913914e413904d8d2ca48311f1474917645851244391095424107241490234008fd33ec8fa13e08f623c90f113c04ec43ac4eb03a84ea03a80ea03a44e9038d8e213880e203844df237c0de13744dc13610ccc3288c823200c7131c0c7031c0c523104c222f54bd02e8cba02d90b512c8cb112bc8af02bc0ad22b04ab12ac0a922a40a8129109d7270492a23548a3228089120d88211fcc7d21ec87a11dcc7251c087001bc46f01b0c6b11a0c67119c06611980660194465019405e717085c0168859115c85251480511140450013884e013804d113404c113004c013004a212804460ee43920e043620d083400cc43210c442f20b842e00b442c10a4c2900a042800a00271098425107601d007040ee0074001 0x1d8c80d9c386ac9b2998a4bec404e01e6a3143b70e1d9258d86206998f3c70e5e1870ef9377249ab7a4b5af258d262a7719bbaccd974656b23274b18e9acc54bc6284d0126849a33d8a1d3e88e8c427262038e4d5bb258d162a673142e4d05706529331d2e18a13004994c50c993472e1c3724b19ac54c86285b994a40c74b66284b012663141280416c650b5634711a0124071c2020e6c417262038e505b7258cb62a63b14304d05c0662b43294798e968c5090024dc94063314372501b9280dec4c6eca636e4d18ac50d9c386c19b230c74b0628470126bca0300d051663a57314230093570e1a8c6ccd6356431a319881a666c893292a98a1140499b880cc6346861c33e4d9912688831d2998a1100499b880cc64064c96218c74a4628430126549ab224d17c66a8531d2898a1080498d280d2c4068b20b3990196c6ac763462b102f4d050865250314208091fcc70fcc50c33401c00e2f98a0fa638370103e18e0d80406a020bf93c5f31a0d0040f2020c2f445cca0b064d581258bd62a4018e9e0c70d2628bc0421c8090c40416f280896343b98e0c0040ec6382f0105be202218a0e66382e010433141c0c705a020b60105be202158a16a6606f31c160082ebd3173898b894c5a4a02118d1626486e31c158082bcd0158650aa0105719a2a40415f880afc40571942b310155880a9328597a62c58d160698ad340559942a00404a0382401052b1429007046020220105131a28407042020200100f8080780413ac406731415009074040380208e6204c98a1980211b2589f62a4f314a718a136c40653144d00f260070520241b0105361c2424d519258a363250318a5d8c112c54836203b995190c50500241a0103a80e1d0ca12a03890c404a31e2218a0ec680733280c8081c80710ec50713284900e06004122c60866283819405c04121880856283e9a01bcca02c0208e01c0a8082358c0280208c9403e1a004c0410ec5012010454982198d022020869340800803c0410ec480e0104349a034041138808864042b1a030040160207b33441ca020a4d0f46800a010138081fccd0f6c507ec383b31a9f58a4f8c407a3143c81b1c18d0ea020709343a1981c8040e2648709343be201da500e6c806f6344b62024e5051f26a8b92c4231520588100682783403719518cc504c024040103519a1a0c70c8638030103549a19cc70cc02065330344a01924d0d98986bc40349a018cc70040205d6292cb10158c78bf8705b6352c310154c78a86385b9402ec9a14cc70a46385b9342898e165900b0c68543282919a1498d0a8c50526282b4a01564d0a66685132830ca1182500bd2685c6352d31495d880a063c253282761c12e4d48f2584562a1f18e8ecc50600542801d0d00e00c0209788044628178200b80a032038436281681405c070940684bc40213140dc100920602c0280b00e0500708f280360400980e10d8d022050439340800e03807087268350340680e11710088c80426341a0200300a07a6380901c1fb180fb1007a68033040030080ee4d064068050101380e0d4c706a65038c3817b1a8dd8a46cc403431e198088c80205ac681132816c9a040c701c6382d9340698e0c31005f2802e6401631a030ca054c50296301462009c10048638223280f18a0200202ac402031e0f98e874c70386280700812c9605d8a428c40233261099286cc902263c0b3140300405e4d0206380f31c0c192038c702f2680d31c0a9920518d01e63812624071940398a01e6300e62808c9a040cd01a6500b6340400801c0900cc501a9340cb1a8598a426c400c31e0518a0240d40a0100393426e201325049126a4692c20b15100d047863a3a3141c8208c4100560542601d0200e008021d5880e79416fc9ab6a4b5ad258c462a5d9a0acccad4e64e6d31d3118a93cc5002024001b9 14 4 12 8 1 4
def s108Data := fun i => decodeNode 8 20 0xc39ebc38eb937eb337ebc38ec92cec336ebc4001f44e8c42e894101c41e0c38e5c40e0941e0340e1010e1331e093501c4cdb94cdb940dc934db92d01c38d8336d8940d792c01c38d3636d3336d3c40c5641c5c38cf936cf640c5c40cc640cc635c5935c892cc9934c8634c5940c6620c562a01340c3f44bc935bc92cbc93cbe634be62abc042bc34101f4cb4c4cb494cb4c40b5010b6330b5940b432b01f4ca8634a834ca8c40ae328ae340a8c40ac328a8c40a9328a9010a832701c3897628a401ca463297634a101ca16319762a98629986209d628986209801e983149901c9863097c406e01c9563c949416e01c9263091c40909356e01c8e6308d9408c92c6e9308ac40856408562487934866348562a6e94082934826206e3416e3347fc387962979620796287b31479036793406ec406f9406f01075330746406f0107232471934706346f32a6e31d01c4c63c40639346a340639406431c6601066330659346431c63315019425094050c385f934509345d635509345b6295064058634586205094051934516285433451628523285131e5031401c384ec400294102c40490344a03049935029404792c02c404264042934436344262a02341026303fc403d3403d31d029343b3140204102c383262932620323283531e32011320083204002c402c9402c6402c9342d6342c02a026282a63029c40270402701d0292c1b31c243261b328223251b31e1c31d1c3141e31c1c3141c3241b9340563505324189341762905324156341462005624129340d3340d3180f6280e3280d31e056340b31405035050100802407628060080501c029340300802012011b900 i
def s108States := dagTrace s108Mask s108Words 8 s108Data
def s108Moves := @dagMoves 25 []
theorem s108Autos : DagMovesOK s108Mask s108Goal 25 s108Moves :=
  @dagMovesOfCheck 25 s108Mask s108Goal [] rfl
def s108Cut := dagKnownCloses s108Goal s108Cuts
def s108Tags := dagTraceTags s108Mask 99 (dagTagBases s108Words 0x7ffffe000000000000000000000000000000000003ff800000000007ff00000000000ffe003ff800000003fffff00000000000ffe003ff800000000007ff000003fffff0000000000000000000000001ffc0000000000000000000000007ff0000000000000000000000001ffffffff 0x600c0180300600c0180300600a91522a4548a91522a4548a9089112224448891122244488904088110220440881102204408120240480901202404809012300600c0180300600c01803001c0380700e01c0380700e01c00700e01c0380700e01c038070010020040080100200400801 99) 8 s108Data
def s108Check := dagCheckNode s108Mask s108Goal none s108Cut 242 s108States s108Moves s108Links (0x30160b8582616088581c160685814160485810160285804160c0502e14098502214070501a14050501214040500a140105030120b8482612088481c120684814120484810120284804120c03c2e0f0983c220f0703c1a0f0503c120f0403c0a0f0103c300c0b830260c088301c0c06830140c04830100c02830040c0c01c2e070981c22070701c1a070501c12070401c0a070101c30040b8102604088101c040681014040481010040281004040c00c2e030980c22030700c1a030500c12030400c0a030100c30000b8002600088001c00068001400048001000028000400,99) s108Tags
def s108Root (token : Nat) : Bool :=
  let state := rootState s108Words 8 token
  !dagAllowedRoot [] state.2.1 || dagLocal s108Mask s108Goal none s108Cut state ||
    dagRef 242 s108States s108Moves s108Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootsCheckBlock0 : treeBlock 0 32 s108Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootsCheckBlock32 : treeBlock 32 32 s108Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootsCheckBlock64 : treeBlock 64 32 s108Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootsCheckBlock96 : treeBlock 96 32 s108Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootsCheckBlock128 : treeBlock 128 32 s108Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootsCheckBlock160 : treeBlock 160 32 s108Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootsCheckBlock192 : treeBlock 192 32 s108Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootsCheckBlock224 : treeBlock 224 32 s108Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootsCheckBlock256 : treeBlock 256 32 s108Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootsCheckBlock288 : treeBlock 288 32 s108Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootsCheckBlock320 : treeBlock 320 32 s108Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootsCheckBlock352 : treeBlock 352 32 s108Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootsCheckBlock384 : treeBlock 384 32 s108Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootsCheckBlock416 : treeBlock 416 32 s108Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootsCheckBlock448 : treeBlock 448 32 s108Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootsCheckBlock480 : treeBlock 480 32 s108Root = true := by decide +kernel
theorem s108RootsCheck : treeBlock 0 512 s108Root = true := (@treeBlock_merge 0 256 256 s108Root (@treeBlock_merge 0 128 128 s108Root (@treeBlock_merge 0 64 64 s108Root (@treeBlock_merge 0 32 32 s108Root s108RootsCheckBlock0 s108RootsCheckBlock32) (@treeBlock_merge 64 32 32 s108Root s108RootsCheckBlock64 s108RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s108Root (@treeBlock_merge 128 32 32 s108Root s108RootsCheckBlock128 s108RootsCheckBlock160) (@treeBlock_merge 192 32 32 s108Root s108RootsCheckBlock192 s108RootsCheckBlock224))) (@treeBlock_merge 256 128 128 s108Root (@treeBlock_merge 256 64 64 s108Root (@treeBlock_merge 256 32 32 s108Root s108RootsCheckBlock256 s108RootsCheckBlock288) (@treeBlock_merge 320 32 32 s108Root s108RootsCheckBlock320 s108RootsCheckBlock352)) (@treeBlock_merge 384 64 64 s108Root (@treeBlock_merge 384 32 32 s108Root s108RootsCheckBlock384 s108RootsCheckBlock416) (@treeBlock_merge 448 32 32 s108Root s108RootsCheckBlock448 s108RootsCheckBlock480))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock0 : treeBlock 0 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock8 : treeBlock 8 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock16 : treeBlock 16 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock24 : treeBlock 24 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock32 : treeBlock 32 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock40 : treeBlock 40 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock48 : treeBlock 48 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock56 : treeBlock 56 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock64 : treeBlock 64 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock72 : treeBlock 72 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock80 : treeBlock 80 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock88 : treeBlock 88 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock96 : treeBlock 96 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock104 : treeBlock 104 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock112 : treeBlock 112 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock120 : treeBlock 120 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock128 : treeBlock 128 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock136 : treeBlock 136 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock144 : treeBlock 144 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock152 : treeBlock 152 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock160 : treeBlock 160 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock168 : treeBlock 168 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock176 : treeBlock 176 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock184 : treeBlock 184 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock192 : treeBlock 192 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock200 : treeBlock 200 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock208 : treeBlock 208 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock216 : treeBlock 216 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock224 : treeBlock 224 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock232 : treeBlock 232 8 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108NodesBlock240 : treeBlock 240 2 s108Check = true := by decide +kernel
theorem s108Nodes : treeBlock 0 242 s108Check = true := (@treeBlock_merge 0 120 122 s108Check (@treeBlock_merge 0 56 64 s108Check (@treeBlock_merge 0 24 32 s108Check (@treeBlock_merge 0 8 16 s108Check s108NodesBlock0 (@treeBlock_merge 8 8 8 s108Check s108NodesBlock8 s108NodesBlock16)) (@treeBlock_merge 24 16 16 s108Check (@treeBlock_merge 24 8 8 s108Check s108NodesBlock24 s108NodesBlock32) (@treeBlock_merge 40 8 8 s108Check s108NodesBlock40 s108NodesBlock48))) (@treeBlock_merge 56 32 32 s108Check (@treeBlock_merge 56 16 16 s108Check (@treeBlock_merge 56 8 8 s108Check s108NodesBlock56 s108NodesBlock64) (@treeBlock_merge 72 8 8 s108Check s108NodesBlock72 s108NodesBlock80)) (@treeBlock_merge 88 16 16 s108Check (@treeBlock_merge 88 8 8 s108Check s108NodesBlock88 s108NodesBlock96) (@treeBlock_merge 104 8 8 s108Check s108NodesBlock104 s108NodesBlock112)))) (@treeBlock_merge 120 64 58 s108Check (@treeBlock_merge 120 32 32 s108Check (@treeBlock_merge 120 16 16 s108Check (@treeBlock_merge 120 8 8 s108Check s108NodesBlock120 s108NodesBlock128) (@treeBlock_merge 136 8 8 s108Check s108NodesBlock136 s108NodesBlock144)) (@treeBlock_merge 152 16 16 s108Check (@treeBlock_merge 152 8 8 s108Check s108NodesBlock152 s108NodesBlock160) (@treeBlock_merge 168 8 8 s108Check s108NodesBlock168 s108NodesBlock176))) (@treeBlock_merge 184 32 26 s108Check (@treeBlock_merge 184 16 16 s108Check (@treeBlock_merge 184 8 8 s108Check s108NodesBlock184 s108NodesBlock192) (@treeBlock_merge 200 8 8 s108Check s108NodesBlock200 s108NodesBlock208)) (@treeBlock_merge 216 16 10 s108Check (@treeBlock_merge 216 8 8 s108Check s108NodesBlock216 s108NodesBlock224) (@treeBlock_merge 232 8 2 s108Check s108NodesBlock232 s108NodesBlock240)))))

theorem s108Roots : dagCheckRoots s108Mask s108Goal none s108Cut []
    (dagRef 242 s108States s108Moves s108Links 0) s108Words 8 = true := s108RootsCheck
theorem s108Known : Known s108Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s107Stock) s105Stock) s97Stock) s87Stock) s62Stock) s61Stock) s60Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108Stock : Lower s108Mask s108Words s108Goal 9 := by
  apply lowerDag _ _ _ _ s108Autos _ _ _ s108Known _ s108Roots s108Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s108Words; decide +kernel
  · decide +kernel
  · simp only [s108Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


def s109Mask : Nat := 29224827
def s109Goal : Nat := 3442777
def s109Words : List Nat := [27, 864, 27648, 884736, 1082401, 2164802, 8659208, 17318416, 28311552]
def s109Fact : Nat × List Nat × Nat × Nat := (s109Mask, s109Words, 9, s109Goal)
def s109Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6d49ca117b9ab6292831ca418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s109Stock : Lower s109Mask s109Words s109Goal 9 := by
  apply lowerRelabelMasked s109Rows s108Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s110Mask : Nat := 24140823
def s110Goal : Nat := 7346193
def s110Words : List Nat := [23, 23552, 1049601, 2099202, 4198404, 16793616, 24117248]
def s110Fact : Nat × List Nat × Nat × Nat := (s110Mask, s110Words, 7, s110Goal)
def s110Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c5ab499041049cc5aa307b528398a3 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s110Stock : Lower s110Mask s110Words s110Goal 7 := by
  apply lowerRelabelMasked s110Rows s20Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s111Mask : Nat := 777239
def s111Goal : Nat := 38929
def s111Words : List Nat := [23, 23552, 33793, 67586, 135172, 540688, 753664]
def s111Fact : Nat × List Nat × Nat × Nat := (s111Mask, s111Words, 7, s111Goal)
def s111Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe531789be30bdab493528398a400823 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s111Stock : Lower s111Mask s111Words s111Goal 7 := by
  apply lowerRelabelMasked s111Rows s27Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s112Mask : Nat := 24894487
def s112Goal : Nat := 7378961
def s112Words : List Nat := [23, 23552, 753664, 1082369, 2164738, 4329476, 17317904, 24117248]
def s112Fact : Nat × List Nat × Nat × Nat := (s112Mask, s112Words, 8, s112Goal)
def s112Cuts : List (Nat × List Nat × Nat × Nat) := [s110Fact, s111Fact]
def s112Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s112Data := fun i => decodeNode 1 2 0x0 i
def s112States := dagTrace s112Mask s112Words 7 s112Data
def s112Moves := @dagMoves 25 []
theorem s112Autos : DagMovesOK s112Mask s112Goal 25 s112Moves :=
  @dagMovesOfCheck 25 s112Mask s112Goal [] rfl
def s112Cut := dagKnownCloses s112Goal s112Cuts
def s112Tags := dagTraceTags s112Mask 64 (dagTagBases s112Words 0xffffff0000000000000000000000ff00ff000000ff00000000ff000000ff00000000ffff000000ff000000ff0000000000000000ffff0000000000000000ffff 0x8080808080808080c8c8c8c8c8c8c8c822222222222222221111111111111111040404040404040470707070707070700c0c0c0c0c0c0c0c0303030303030303 64) 7 s112Data
def s112Check := dagCheckNode s112Mask s112Goal none s112Cut 0 s112States s112Moves s112Links (0xc05826160885820160705814160105802160c05426150885420150705414150105402150c05026140885020140705014140105002140c03c260f0883c200f0703c140f0103c020f0c030260c08830200c07030140c01030020c0c02c260b0882c200b0702c140b0102c020b0c01026040881020040701014040101002040c0002600088002000070001400010000200,64) s112Tags
def s112Root (token : Nat) : Bool :=
  let state := rootState s112Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s112Mask s112Goal none s112Cut state ||
    dagRef 0 s112States s112Moves s112Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s112RootsCheckBlock0 : treeBlock 0 32 s112Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s112RootsCheckBlock32 : treeBlock 32 32 s112Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s112RootsCheckBlock64 : treeBlock 64 32 s112Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s112RootsCheckBlock96 : treeBlock 96 32 s112Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s112RootsCheckBlock128 : treeBlock 128 32 s112Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s112RootsCheckBlock160 : treeBlock 160 32 s112Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s112RootsCheckBlock192 : treeBlock 192 32 s112Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s112RootsCheckBlock224 : treeBlock 224 32 s112Root = true := by decide +kernel
theorem s112RootsCheck : treeBlock 0 256 s112Root = true := (@treeBlock_merge 0 128 128 s112Root (@treeBlock_merge 0 64 64 s112Root (@treeBlock_merge 0 32 32 s112Root s112RootsCheckBlock0 s112RootsCheckBlock32) (@treeBlock_merge 64 32 32 s112Root s112RootsCheckBlock64 s112RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s112Root (@treeBlock_merge 128 32 32 s112Root s112RootsCheckBlock128 s112RootsCheckBlock160) (@treeBlock_merge 192 32 32 s112Root s112RootsCheckBlock192 s112RootsCheckBlock224)))

theorem s112Nodes : treeBlock 0 0 s112Check = true := rfl

theorem s112Roots : dagCheckRoots s112Mask s112Goal none s112Cut []
    (dagRef 0 s112States s112Moves s112Links 0) s112Words 7 = true := s112RootsCheck
theorem s112Known : Known s112Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s111Stock) s110Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s112Stock : Lower s112Mask s112Words s112Goal 8 := by
  apply lowerDag _ _ _ _ s112Autos _ _ _ s112Known _ s112Roots s112Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s112Words; decide +kernel
  · decide +kernel
  · simp only [s112Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s113Mask : Nat := 24871671
def s113Goal : Nat := 7373009
def s113Words : List Nat := [23, 736, 753664, 1081377, 2162754, 4325508, 17302032, 24117248]
def s113Fact : Nat × List Nat × Nat × Nat := (s113Mask, s113Words, 8, s113Goal)
def s113Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307a5c7315ac5a90418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s113Stock : Lower s113Mask s113Words s113Goal 8 := by
  apply lowerRelabelMasked s113Rows s112Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s114Mask : Nat := 1013790
def s114Goal : Nat := 268312
def s114Words : List Nat := [30, 30720, 67586, 135172, 270344, 540688, 983040]
def s114Fact : Nat × List Nat × Nat × Nat := (s114Mask, s114Words, 7, s114Goal)
def s114Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6b1789ca30bdab47a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s114Stock : Lower s114Mask s114Words s114Goal 7 := by
  apply lowerRelabelMasked s114Rows s27Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s115Mask : Nat := 28141594
def s115Goal : Nat := 2361368
def s115Words : List Nat := [26, 26624, 851968, 2164738, 8658952, 17317904, 27262976]
def s115Fact : Nat × List Nat × Nat × Nat := (s115Mask, s115Words, 7, s115Goal)
def s115Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6d49ca117b9ab62928398a418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s115Stock : Lower s115Mask s115Words s115Goal 7 := by
  apply lowerRelabelMasked s115Rows s103Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s116Mask : Nat := 32471070
def s116Goal : Nat := 6559768
def s116Words : List Nat := [30, 30720, 983040, 2164738, 4329476, 8658952, 17317904, 31457280]
def s116Fact : Nat × List Nat × Nat × Nat := (s116Mask, s116Words, 8, s116Goal)
def s116Cuts : List (Nat × List Nat × Nat × Nat) := [s27Fact, s114Fact, s103Fact, s115Fact]
def s116Links := dagLookupLinks 0x9b414da026cc336039af0cd5926a8335219a334cb366489324099014be525ec32e8797404b9865cc12e6097304b80e5a4f2cc39650cb28259032c4294f9ca782538329a194c0ca31a510527a7929a494824a0324c29260492864941248192404920248c323c591c14892a444322209110486924303218090c0483963ce91e228f00c78023b091d618eb047506394b1a348d1046806340118e98c60c620a310118618be2c5f022f0517808b91c534e298114828a214500a280113e1899344b8a258312c08912c478a238311c088a243b521d430e628730439821b4d0d81858a42b8615c10ae084c5c250a128109218490420260fc307e083e0c1e0a0dcb06e082d5416820b03058082c04129e08c501b680d040606030101808015bff89ff82ffc07f833fb09fd80fec07ed4bf605f5acfac07d603eb01f314f9617cb03e505f242f9207c80bdeadef02f7807b823d6adeb40f5a07ad03d681eb40f5a07a353d105e880f4217a103cf0de742f3a079c0bc8ade402f20078c23c585e016ee8c77023b709db04ec697601baf85d782ebc075e03ab21d580ea637520ba711d342e98174c03a1a5d006e80073b2b9d05ce42e7207361b9911cc80e64072f1b9781cbc0e5e072d139681cb40e5a072c0b91a5c3e8e18370a138409c1c2dfaa6f9237c81be02de846f11b7881bb86dd636ea0b738db9c0dcc16e6037301b714d8b76c313600daf46d7816b15b570dab04d5046a51b5205a8c2d441698534b85a544d2246900b4709a2c6d1416890b4405a200d0c26803340019f84ce4c6720337119b04cd0466803338599c0cce065c5b2d859682cb21659032c059584ca636520b28859440c9e264e0b258d91c8c8a26440b220190c2c7c563d0b1d898e44c7206333319058c42c5e262d1316818b40c5a06273313818982c4826240311858844c4206210310818840c3e261f030c998602c2e1617030b0584c6c08f5eeb2f6097ac2bd605e81af38578c8bc415e10af00577c2bb265cc6ae6017246b8a45c502e18970c0b8035be12de096dcab6a25b21ad9016c04b5e15ac1ad5096a80b5405aa02d5016852b3e259f02cf816782b34459a02cc856602b30059802cb856506b01457f0abc1d5e00aee15760abb015d80aec057412b7195b42ada056a1ab5015a80ace35622ab0855786aba155d02ae055684ab405590aac815640aae255702a81d5384a9c054e02a609518ca8c05450aa2815140a8a05440aa0114b66a5435262292854848a3e251d128d8945c8a2c15150a8a814312a1235090283894144a0814ff2a7f813f069f804f91a7c813e409ee24f70276a93b029d804eb0a740d346e99c34cc12648d314898434be225e852f0297614b15257892b4495434a6225301290494614a20a5085255892814930a47152342916248722430520c6902247f123f811f828fc0478323b851d828e824721239011c428e20471023599171e8b8045c022c1115848aa14521a2711138089c044e022685134089a044d02250d1280894043f5a1f050f4287624381a1159080483e141a2a0b1104c6824140f1a0515024281014070a038101827f8a3fa11fd00fe047ea33ef31f498fa027d003e709f190f8827c213e009ef84f6c87b603da09eb8cf4c8790b3c611e208f10078613be29de08eec277413b811d994ecc076223af11d60ceac275413a719d304e9427405389b9c388e144708138119bf0cdec66f4137909bc04db946d8236b09b40cd9c26c8336309b104d7886b8235a11ad00d6806b0235801a918d442688d34401a108d04267e233a299c08cd466681334019a00ccc26641331099804cbc265e032e099700cb80650631a718c84c5c462e0316098a08c50061e530e098700c304616130911830cc14260a0305018204c0c26041301098080becc5f412fa017c84be405f012f8017b84bdc05ee02f7017b80bd445ea02ef317780b85c5c012df096f80b7825b822da1162d4b14058812c1195e90af0257422b9095c04ac8c56212af115688a98e54c02a6015018a80054002a0014f84a7c053e029b2148a8a440522028f114688a3025142289094388a0c85041282013f8c9fc04fc127d093d889ec04f4127a013c849d484e812721139009c424de226c1935089a424cc326509310c98424c0125d192e0497004b6125b012d0495c64a452520128088f284780239191c808e4046e22313118048b4645a022c09129c894043c721d090e8087024323218090b8485c042452110908048400420020c21058482c0416020b010314818040a1205010014800040001fe10fe087f003f801fb08fd807ec03f411fa00fd007e043ec21f318f5247a803d401e810f38479c03ca21e408f20079003c421e200f10078803c401d948ec8076403ae21d700eb0475423a621d300e90474803a211d100e88074403a201d008e59472c039411c810e40071c238e01c608e208710038611bb40d3d0694434811a210ce9466c4336019b00cc88650a324218e20c6846340318118a10c50060ce304117b38bd805ec02f0317800bc005cca2e2217008b8005c002de116d10b60458942c4016108b08057482b8115b08ad8056822aa515500aa0454462a0114e10a7005342296214818a38451c028c114508a20450c2286014110a0804ecc2760139109c804e022700137089b804dc026e0137009a884bcc25e012e0896844896244012108908047c423c111d088d8846c0236011b008c0c460022e1117008b04450422801130889804482210a1080083843ce81e410f10876143ac21d220e900730c39421c430e2006f8c37441ba00dd006b9835821ac00d6006b0035801ac00d6006b00331419800cc006600324619010c8006384318218630c3006180304418010bf085f802f8217630bb005d042e8017400b8105c002e0017000b7085b802dc016e00b0384ecc26c4134109a004a9424c41203090004800230811420890844802148108108400420020c20fc507e003c941e400ee20770039141c420de206f0037801bc00de006f00378019d00ce006700309818020c0005f082f8017440b8105c002d8416820b4005a002c08139409c004e00270012c6094104a00238c118208a104500220410c207e403f001f800f4407a003b101d040e040700037081b800d8206c0035081a040d00068002e300d5000720001 0x3aa33414b0104023284016344293344280104006283ff9343bc63423b3344260103fe6283fd6280e762040531e40d31d3fc31c3d831400d0083bb92c40462a40c6293fb6283d762023032a3bc32922d32826c31442401242301142201004c0083fa6343ba3342873240ea01039963441f01c40363640b6353f96343d66203bd3363c73353b933437633142a3294273264253254213242a631428503526703142002941e02514a0120e901104b0081490102c692c3d56202ae31414801219001114701004a00841a0100eb6203d431441600828792c3d36202a83144180124170114150100490083bb3304120240e501041101041102841233441001c3e66213d262041c32b41b32941932741432634f31f33a31b2d43152a231441302b40f02722401f1ed01b18f0131460120e401108400904800840d01040c32434931c3c56343486281ff33427732814501c40a01017432821f01c38e63428133421e3280e331c28203422002840801c40b92c3e562034e3354093313b732a3c43293b232837432534731d33931929a31422303540703128002926502521d01d1ec0191440120e20110430084050103b532840431840201040001000700826b3143fe0123fd0113fc01004100827f3180df0101c96261d262040131a3ff3193fb3182963143fa01d1430120de0110400083f73243f763427832414201c3f60103f30243f333427d3280dd31c1ca0283f201c4036213f96203f832b3f53273c631f3b431e37531b3733192cf3152953143f402b3f102728301f27c01d26601b18e0131410120dc01107f00903f0083ee3243373181fb3183ee63420232414001c3ed0103ea02421901c3ea3342183280db31c21b0283e901c3e46213e36203ef32b34b3293ec32734631f33831b3363192cc3152903143eb02b3e802721c01f21701d1eb01b18d01313f0120da01107d00903d0083b131c1d26261c96203453293e131928f3143dd01d13e0120d901103c00838c32813d01c3e00103e06283e19343a36343a433413c01c3df0103dd6283883283876340d831c3db01c3e692c3e562a3e46293e36283e23353de3313b032a3a232938632834431d33531928e3143dc0353da03121601d1ea01913b0120d701103b00822e31c3d80103ae3283d73182d862413a0103d40103d531d3d331a28a3141390120d601103a0083d032438531c38431c3d063439f6283a132813801c3cf01038031c3cc02437f31c37e6283cc3340d531c3cb01c3d66213d26203d132b3ce3273c331f3ad31e39e31d37d31c37231b2ca3152893143cd02b3ca02727b01f26401b18c0131370120d401107c00903900836f3303aa3283bc3243429341ff93020262433f3343c533033431836e3183c8c383c792c34e6351fe6313c662a3c46293c362037132637032536d32434331e33331a2c831418b03522203127202926202512c0121810110380082c96282a492c26c62a3c06292306203b632a3b33293af3142710292610253bf01d0360082876303b53280e70102a492c3bc6263bb6252306203ae3140d10293ba01d39901903400832632426b31c20032427f3183b66203b53140d001d27501103300833f6293186253b362033431a3b131421502938e0250ce01d2130110320083b131c23092c3af6203ae3140cd01d26e01126000d0310080b502425f0183c192d3be92c3bd6213b96203b832b3333273b731f3b431e3b231d3b03153ad3143ac02b0cc02926302727401f26d01d26301b25e0192120131e900f0790090300083aa32823b92c3a86293a06203a732a2db32934031e33131a2a531412b01217f01102f00832a6243303182003283a493034562838c3343a333033d31c32f31838432822e31c23b92c3a16263a062038532a39f3262c131412a01217e01102e0081630243a992d3a692c3a562b34b6293326273a262139e62034131f33c31e33231b32e31a2c53152c031439d02b26202721101f1e801b18001312901217901107800902d00838f32933132539b31d2c231938231437b02926102539a01d39901902900839631839662839301839332822d62039731f39531b38a31538131439401f39201b2100131e700f0750090280083236240cf32820931c17402820b01c39092c38f62033031a32d31932231838931420e02938e02537a01d20801102400838c62938b62538a62038931e32f31a3880293870252070111e600d02300838431838462822f62022e31402200837f01837f32822d62038531f38331b38231538131438001f37e01b37901326000f0720090210080b20241746241723180cf0242050100b100c37c92c37b62020e32917a32537a31d37931425f01a0bf0190b001820401207100839862139162038d31f32e31b38631537d31437801f25e01b2030131e400f0700090200082db33436832812501c35901012401c35801012301c3570102bf62036431412801e17801d12201c36101235c01135601001f00836e62812101c35501036631c35401036f92c36e62036c31e36a31d36331436001235b01101e0081c993436c33412001035f01027893436a63411f01c35e01011e01011d01036892c1d262a36762036632a2be31412701217701111c01001d0082c762427f32411b0102c693036462828733036332811a01011031c35f01c16862835f32811101036193436063411331c35e02835c93435b63419931c2bd31435300835331c35992c35862a3576293566283556203543292bc3141b8012352008376c3837593637493537393437292c37163637063536d6342bb62036b32a36932936532836231412601e17601d11901c35d01235a01135101001c0082db93432731811501033f32832631832531811401032332434c92c34562032d31a32a3193223182ba3141fd01d11801217501101b0082c693033e32832031811201034901027763027862434833010f01034293432c31810e01034562833d32810d01033f6282736241fa3301fb3183429343293181170101fb31834092c33f62a23b62633e62032932633d31417b01d26f0191fc01101a00834fc3834e93634d93534b93427693234a92c34763634663534462034333634133533c33432b31a32831931f3182b93141870292840251f901d11601217001110a01001900832762830201032663433462830101032d63432c6283000102ff01033762a32a6293226282b862031531410901e16f01d30e0123070112fe01001800832f6283193282fd0101fb6282fc0103266343346283183282fb01032a9343296282fa0102f90102f80102f701033192c33062a32d62932262832f62031431430d0123060112f60100170082f50101fb6282f401032d93432c6343173342f30102f20101fb6282f101032a9343296342f00102ef0102ee0102ed01032431c2ec01032362031131430c0123050112eb0100160083213282ea01032792c32662a32562932262832062031e32a31c32931031430b0123040112e90100150081d263423033431832831e31c1fb62830a01020293420163431c62830901022e31c31a92c1c962931962031832a23b32922d32831731e2b731410801216e01101400831131c31131c31231c31231831332431131c31562831432831031c30c62830c62830c62830a02815231c15c62815832830a31c30e93430d63430b62830903430562808f01c30562830562830793430663430462819931c08e01c2ef31c2ee3282fc31c2f53282f431c2ff31e2f231d2eb31c2b631408f0112e80082f731c15231c2ee3282fc31c2f26282f131c2f96202f831e2f531d2eb31c2f73142e700815231c2f56282f432815231c2f26282f13282ec3142e60082ef6202ee31e2ed31d2eb31c2ea3142e50082e60102e60102e60102e831c2e701c2e501030292c30162a3006292fe6282fd6202fb32a2fa3292f63282f331e2f031d2e931c2b53141b801208e0112e400833ac3833993633893533693433592c33363633263532e63432b62a32862931f6282b462031d33631b33531633430f31410701e16d01d3080123030112e30100130082d06282c93281020102e06282df3281010101000102dd6282c43342303280ff0100fe0100fd0100fc0100fb0102d862029331410601216c0110fa0100120082db92c2da62a2d96292d76282cb6202c432a23b32922d3282a131410501216b0110f90100100082d59302ae3280f80102c69302cd6282c33280f60102d26342c23342d06342bf3180f50102c76280f40102c76240f20102ce9302cd6342ba3282b83180f101022e31c0f00102cb6302c131c0ef0102c96342c46300f30102c76282003280f70102c693010401023b92c2a16262c46252a56202c33292c23252ba31d2c131400f00826b3282bd0102bd31c2bf62826c3342be31c2bc0102ba6282b60102b631c2b86282b73282b50102e19352de9322dc9312d69302d492c2d36352d16312cf62a2cc6292ca6202c832a2c53292c03282bb3262b931e2b431a10301216a0110ee01000e00829931c28792c2a862029831e29b31d29731c28d31400c0082b031c22f6242ab31400b0082ae6202ad31e2ac31d2aa31c28c31400a00822f6242a89342a763029632820062028b3140090082a56262a46252a362428a31400800829331c2a163029f32429131c29e31c29e32829f63429d32829b63427f6200060081d292c29932a29832929732829631426a01100500829232829331c2933242923181c992c29462629132a28f3141f801100400828f31c28b32428d32928c32628a3140030082b262b2b16292af6272a96262a66212a26202a032b29c32729a31f29531e29031d28e31528931426901f25d01b1f70131e300f06f00900200827f6282003280eb01027e6342703342873242580300d133426f6341f532828203417301c0d032827531c1743281f401c0cf3281f301c2829300ce3282810301f201c0e001027f3181ca62627e62027a31e27831926a31427d0261690120c201106e0080cd32826e31c25701827a31c25601811001c16801011101027893427363427732811301c1670100c193427531c25c01817d3282733241f60301f131c17402827192c17d62a23062627062021531d26f31926e31425c0261f001206d00826b31c26b32826c93426a31c255018286c3828592c22363528463128362a28062927c62827b62027933618b3350cc33427633127432a27232926d32826931425b02625a0252540241ef01e1640120c001106c0080b931c24d02823401c0b831c23301c0b731c21b02823201c2606282573280b631c23101c0b533425c32824b01c16333416231c24a02817c01c24901c0b131c24701026192c26062025f32a0bf3290b032806b31425301e25001d24601c22900825532824501c0936282440100b533425c32824301c0bf6340be31c24202822b01c25902824101c0b131c23f01023e01025892c25762025632a1633290b032825531425201e24f01d23d01c23a0122380112270080af0280af0281c993421b6342533342520340ae0100ad3280ad32823701025063424f3340ac31c23601c0ab01024831c24001c0aa0100a902824401c1610281600100a601024962024831424701e0bd01d0a501c06a00823e01c09231c0a902824401c0bd3280bc0100a601024162024031423f01e16101d0a501c23e00824d92c1d262a21b62924c62024b32a24a32924632824531424302a24202923d02815f0120bb0110a401006900823b63417c33423a0341b801c09332823701c09201c20b32823702809a01021463423833409c31c23602822e31c22f62022e31401100823492c23362a23262923162023032a17c32922d32822c31422b0291990110680080a201c0a301c2286240a201c2293282270280a1010267c3826693626593526492c26363626263525e63425d62025b33625a33525433415e31e0ba31d0a031c06731425102a24e02923c02823901e23501d22a01c2260081de01809d0102153282146341f633409c31c22002818301c21a62820c3281dc01809b01020b3281f302809a01015401c2093281f402821f01022063021332821e0301f202809901009801009701009601021901021b62621a6201fd3292023191f831421802615d01209f01109501006600820732809401009332820b01c20b32420902409101c2156282146242133280900341f00281db00c1fd63417b3282013241fc31c1da0181560101d900c20f92c20a62820b31c2060281580101d700c09201c15201015401c20b32420a31820902420501c09201015431809201815200c15832420631815702420501c21092c20e62a20d62620c62020832a20731420402a1e200e1e000d1d500c0650081fb62815c0101fb6281580102003282029342016341fa6281ff33415b0101fb3181550101f10181520101fb6281510101fd9341fc3341fa3181f50241500101f83281d400c0933281f301c1f13281f402815301015401c09201c1f46241f332409101c15401c1f10181f66241f53301f23280900341f0028224c3822393622293222192c21d63621c6352176342166202123362113352033341873291fe3251f931d1f73141ef0361e101a1df0191d301814f01209e01108b0100640081de3281b001c1ca0281af01c1ae01c1e66281c80281ad01c1db31c1ac0341d10281da3281bd0341bc01c1d931c1a901c1d60101e792c1e66201e231e1e031d1d531c0633141e502a1b60291a80281970081d431c1c60281a60281e23341c50341a50101a40281e06341c40341a301c1a20101d80101d731c1dd0281c201c1a10101a00281d001c1bb0281ba0101d801c19d0101d96201d73141d601e1b501d19c01c1940081c001c1de92c1dc6201db32a1da3291d53281d43141cf02a1cd0291bf0281b90121b401119a0101930081746281d001015431c1a00281d001c1d26341ca6281ac3341d13281cf01c1b53281b30101b66341cd3281b201c1c301c1a931c1c10101c00101a60281a432819d0101c36201c23141c101e1bb01d19c01c1c00081cb92c1ca62a1c96291c86201c732a1bd3291a83281c63141c501e1c401d1bf01c14e01208a0110620081bb01c1743281ba01c15401c1bb3281ba0281bd6341bc3341b90281b801c10c0101b531c1b53281b302815401c1743281b301c1b66341b43281b20341a201c1a931c1a001019f01c19e0101aa6201a93141a60121a401119c01006100819b0101a60281a432819d01019e31419d0081a26201a13141a001e19f01d19c01c19b0081b092c1af62a1ae6291ad6201ac32a1ab3291a83281a73141a501e1a301d19a01c10c01219901106000819401019501c19501819632419401c19732819301c1edc381ec9361eb9351ea92c1e96361e86351e46341e36201e132a1df3291d332814d31e08931d05f3141ce0361cc0351be0341b701e1b101d19801c19200819033418a62417832416902818662417533416f32415d02817e32817d32816302416801016602818a93418263418932818331c16503416701017b33417262815c01017432815a01c18693417a63417162818533417331c15902815b0100c133418333017d32818232409c03016202409301817262817432815701c15801017f92c17562917e62017d32a17c32617b31e17a31a16202615601e05e00817893417732817231815501c15401017432815301c15201017262815101017593417332417131815001c08f01016f93416e33408e01016c62816b93016831811001816862816601c16962816733016532411303016101c09332816001c09201c16132816002816363416233415f02815c31815502815231c15c62815832815131c15401c15732815a02815301015231c15401c15532815801815700c15200c15401c15231c15562815301815100c15d63415b32415931815603415001c14e03410c01018fc3818e93618d93518c92c18b63618863218762a18462618133618033517933417633217032a16d32616a31416403615e03214f02a14d02605d00814363412503014b0280f762013a31413962014902a14802914702811501e0f800811101c14503012302410f01c11001814362013531914202612401a1280191220180f500813e62013031911802914002610e01e1090190f100813d01813d62813e62813c03010d01c0fb31813a01c13962013802612a01d12101a0ef00813432411000c13593413463413302811300c12f31813093412f62810b32812e03410c0100fe02812b92c11862912a62011701e1040081289341270280fe02811e01c11b00811062811e62011d3140f33180e00180f762411b31c0eb02412592c12462a12362912262812162012001e11f01d11c01c11a0081189341170340fe62811062811101c0f762411132411031811592c11462911362611262010f32a10e32910d31410c01910b00d1099341080341066280f762410593010402810231c10031c0fb3140fe6200fd31e0fc31d0fa31c0f03140f331c0f76240f231c0f331c0f33180f46240f23280f03241016260ff6250f96240f86200f63290f531e0f131d0ef31414a92d14692c14462b14162a13f62913b62113762013632b13232713131f12d31b12c02b12902912602711902611601f10a01e10701b1030090ee0080e16280eb0100e031c0df3280eb0180de6340d13340ec3240b90300ea0280e60280e70100e70240e60180d66200e83260e502a09d01e0590080cf32809a01c0ce3280e30300b702409901c0e00100e000c0e13180df01c0de6200d031e0cb3190dd0260c201d0b801a05600809701c0d96200c63190db02609801e09f01d09501c0550080d96280d803009401c0d66200cd31e0d50260b601a0540080ca3240b40240b20240920100cf0240910100b100c0d292c0d16200d031e0ce31d0cd3140b501a0bf0190b001809001205300809300c0cb9340ca6340c932809c00c0c531808f01008d01c0c69340c56280c433408c02808e0100930180c26280c13340be0240bd01c0933280bc01c09201c0bd3280bc0280bf6340be3340bb0280ab01c09701c0b131c0a90100a801c0b301c0a70100b26200b13140af0120ad0110a50100a20080973280af0280ad3280a60100a73140a60080ab62009731d0aa3140a901e0a801d0a501c0a33180a201c0b992c0b862a0b76290b66200b532a0b43290b03280ae01e0ac01d0a401c0a100809f63409332809a01c09631c09201c09a32409101c09731a09631408f00d09201009201809331809101c08f62808d02809d92c09c62609b62009932a09832909532809431409002a08e01908c00d08a0340e992d0e492c0e262b0dc62a0da6290d76210d46200d332b0cc32a0c83270c731f0c331b0c002b0ba0270a002609e01f08b01e08901b05c00905200807732805b01008063408662807a33407b32805a01005901007432805801007e93408263407333405701008063006e01c05601007e63006601c05501007231c05401007b93007763407a63005302806d01c06b01805e01007762907662507562007432907332507231407101e06b01a06501206300e06e31c05302806d01c06a01006a01c01101c06b32806901c06801006632806502806101c06101c06101c06332806202806001005e02805732805b31c05732405a62505962005832905631e05531d05431405301e08793508593108492c08363508163107f62a07d62907c62007932a07832907032806f31406c02a06702606401e05f01a05d01205c01105201004f62402c01c02b01c04f93404232804e31c03502803701c04131c01101c04032803402804c01803a31404a01d04901a00800804632402701c02601c04663403e62804532802502803201c04100c04232604031403301201f00d00500803e32603c31401b01d01800d00400803c31c02301c03a31403101202e01102101000300801e01802b32801131c03762603662002c32a03532603431403301203201103100802f62001b31d02e31401a01201700e00f00802b31802b62801131402200802601802632801600c01131402200802c31f02a31b02931502831402701f02501b02401301700f02300902100801f62801e32801d01c01600c01b62801a02801500c01631c01631c01631c01101c01862801732801531c01402801231c01101c01062400f01c00701000d62400601000b01000931800731800601c00c31d00a31a00831400501200401100300805062b04d62704b62104862004732b04432704331f03f31e03d31d03b31503931403801f03001e02d01d02001c01c01b01901301300f00e00900200841d92d40e92c40662b3f062a3e76293d96213c96203c232b3ab32a39c32937732835032733b31f2e231b2b331528831426802b2250271ee01f19101b14c0130ed012088011051009001008000065 17 5 12 11 1 5
def s116Data := fun i => decodeNode 11 23 0x653078cd21400842832683c021098c960f009422011844021088c920f014c1e01c83e04b07a4b400995c0f32981e021068c9e0780941501182a0110580420a99340f02b81e6690400a20880e41002781f2580040420699240c92c80e021028cc60380e40803180ec560040420298c4046217e2021008c69fd0084003197f4024ff0045fe0083fc3187f403afe9881f8995bf16347ec020fd8c9df8815bf13347e4038fc809df8b1500132b7d0c68fb4041f6993be802b7d0668fa4071f4813be8629003258f698a9ed314bda6287b466af6a4d1efb143e00107be662f698a1ee81abda01c7b6062f69884008083d83187aec42f28c75e98083d431a7a6c40f28cade531a3cf01079e64ef280ade519a3cb01c79604ef2988000e1c3c392c786c54f0ccc1e2b14bc36207866560064b5d6314bbf01d77f258eb1885d63133ba62577403aee9881d6195bac31f758c40ed4c51da98f3ac62076663aeb0c71d898abac62075c628eb8c51d6015bac32a002650eaa4b5ceb14ba732a74f258e758adcec983a3330746c42e75899cfb1039f32673ec40e740adce99480131d73203ae64065ccb10b7831f724c50e58c6dc900fb92328726036e49881bc49638e62071c04ae38c7dbc314b8762570ec40e1cc79c3814b8702570e62ade0c7dbf31438431b6fc62adf8c51bf00fb7e3286fe036df8c51bc4963796206f263ade4c51bc80fb78328003870d464d9a8c9ab519346a3258d458d9a8b1ab5192c6dcc40db98d1a899a36c32a6a2c68da8ca5a8c963666206cc654d98ca1a8b143633286c6628d464d1af31a35e3286be050d78049a8c9a35b6346b6022d464b1a93153526296a4c50d49881a9194b5231c6a6010d48041a8993801c3867926ccf24d59e49634c934679258cf0041a4998348636678c6acf18a1a2b1033c336679268d08cd59e49633d62a67ac40cf4c519e99a33c31f003870b8e4d971c9aae362a66f268b8e4b171b143346365c6c6ab8e4b197b1532f62065ec68b8e4d19631a32c62a5c7268ca58d194b14ae392c640c54c818a59018e324620646c50c80ca190b103206285c6638c78cd971b1431c3355c7258c5d8818b99531731e62e668b8d8a188194310324622630c48c718898e3103145c7268c258d184b1430c628612638c280d1848092e3934608c68c118a182b143040115c7258b918a972314ae431e5fec50b918817218e2fc32a5c8652b918817b98f2f73145ee650b918a17a1942f431e5c8c50bc4ca17898eae46205d463cba8c757518a2ec31c5d4628ba8c717218e2e501c5ca020b98041728042e40105c66360064d55a3142df3285bf264ad18a16ec98ab492c5aec54b5d8a56bb102d86285af260ad24c16ac962b4635568c68b498c55a31a2d062a569260b358d166b14ab4630596c40ad18d1649952b462858f260b18ca55a312ac132958264ab04c51609942b4628578638af0c715e8082bc326568c50ae8c795a3142b532856a638ad80415a98d2b4315002c56a258a54498e2b0627512c40aa8c795518eaaa314556638aa989944c9a2a763054ec42a2589951b12aa3624546c40a258c150995a8963453a650a78ca14e993a8963453663ea24ca94b194a9632852c628a58c7944b13291324524630a48ca94898ea8931c51e62aa24ca54519328a324516628a28c514498a00132450f8709a64b134b18a6962a4d3260a040c140b14a693184fec409f40993eb142696204d26389e8cd934c9a2773284ee6629a4c713a9952693244e66529a64b13731026e3194dc6289b8ca134c9a26a3284d66389a8c5134815801c3844d26c89a4d51349622663644cc6a89a4b12fb1025f32a4bec688998811319425c33644c66a8980a12cc962556204aa654954c512a99a2263344a40689480a91331a24f33449e05289a4b11eb1023d32a47a6528f58812398a24701e48e6508f4c511e80e24402a47a0528f58811f18a23e01e47c0108f80a11e8142266344740688e80791319a23602846e0508d80751349622b62a456c528ad8811599522b62045c6288b8ca11598a22b029456038898ca113b1222802844e01089809c00e1c1ef9363df2647be4b0f7b1821e01043e0608798d8f7b1a9ef626430c408600410c8132186343dec407bd8a109b1221332842666c7bccd4f7c9620492c41ec548118990231020432441263082409104995204314408630814071028152043343df2687fd8d0ff9942003343fe64a7be4d0fd19a1fa6283f66307e8c74f79941f83143dec487c0cc0f83121f33243e66507c0060f88141f00363de03e0070e0c949b1929353252586498d8c931a99292c3cac407940a8f2b1a192620324668788ca8c931a1e03293252587500a0eeb101d432a3a8652751880eb00e1d83143ac03c758ca0ea18a1d4328324c6873cca0e780e1d001c39e06c648ca0e681a99292c37ec546fd8a4dfb101bf32a37e6286fc078df80e9bf620380628700078e00041c001c37e0686498d0dc19a1b83283740506e80a0dc00e1b801e324c686c8ca0da9941b201c3660686c8074c949619962a332c52665880cc995199329332c406a4c50d4994199314332050698078cc9941a401d332c4066cc50cd80f19b01d336628674020ce80e19b008336038664044cc80e192328326648650060ca80e19401c32601064806c0099a190c3829b26c5364d4a6c9614d63629b268624ca0c4b1914d62a29b268614cd0c2b1314d330304648608cd8a699a94d92c2f4c405e8ca8bd19317a31e2f46345e8cd0a6c9a1773282ee6645364d0b89941743242e2c505c8c60b899514d9342dc6685b8c98a6b1416c9302d66285358a0b2b141683302ca038598c90b281b14d6342be66857cca0b00141600282be0645358d0a831415c3242a0050568c60a800c15700c2ae0685418a0a880e1540182a2638548030a880e15002a29a068538098a680980102829725a3b80a8a381494702828f2583b80c0a2b158ee62028404c5098a8770131406291dcc504f18a09e81813c6211dc0384e98809c0131386201dc6563ba4d099b1a13302826664e3b8c7c7749a12e62825c0684b8c6c770158ee92c254c404a80a47749a12702824e04e3ba4b08d31511a629234c504698808d00f11a01d234c40474c508e80e11a31c2360104680987749a11703422e03e3ba4b085b1490b626216c4042cc908818c11032a21665242cc508580c90b00d21603c3ba4d08401a10801b1dcc5041a4c0820141040091dc6384098987798e1006251dec403e8c787d18e8fa3141f66383e989077b100ef6241ee6523bcc7877b120f23181e66503c8c74779920f03141de0103b8048009920ea0181d60503aa4b4449930e50241cc0303980a872c960890301c6c56224c606f8060e001c1bec403740986eb150890261b6c522258a06c0180d8621112c403540986ab1008932b1132583358806698f0cd02419e63a334c5066995089934192c68324ca06499388931f1132683118a06219a0c431b112c50304cd0608158896341766682ecca05e0140bc02817604e2264b050b150a1629142c40284ca8509948a101c166c402c4c50589940a102815e03c284ca05680e8a162014a6282940785280e8a531414c0102980705280e0a13181460382880205081308963413e03e2264b04631308c620118648268ca84619488c31a12c628258ca04618a08c3181220302480704881508c62811e0322300a04680688c01e11206822806c448088019350a4c5021a4c4294960526350a4c682098c42931808062a0a4c601f98a4293100529300f4c601e8ca8291948526290e2c4a1c5880389948713250e26281c4078389940523140a46381b4070368150523280d00381a8070340080680260a46501940a03280f0523280c00501800703080806001a0a40501780482900885231c0b6c4a14d880299948533240ae63c14cc742998a05301e0a602014802400b1580293409c63813989c0100c04c62100403a12406824b1000232b004c68114ca02299380231f00464c1000302098a04031e00464c0f8c740118e03c3150046280e8c500100f802626062c400c4c981898a0310120620220c40201880f00262005c6280b80740118f821628056636084c541098a02101f04265009806c108098210090420100880201080e00262803a6500740700e80d80262803405006804c01314014328028638058c700a01401400f00463804407008b1200f01c01e0120098900698e80301001663400cc600498a00331800e0380180480180880300800601000802000832800 i
def s116States := dagTrace s116Mask s116Words 7 s116Data
def s116Moves := @dagMoves 25 []
theorem s116Autos : DagMovesOK s116Mask s116Goal 25 s116Moves :=
  @dagMovesOfCheck 25 s116Mask s116Goal [] rfl
def s116Cut := dagKnownCloses s116Goal s116Cuts
def s116Tags := dagTraceTags s116Mask 63 (dagTagBases s116Words 0xffffc0000000000000000000000ff8000000ff8000000ffffc0000ff8000000007fc0000ff8000000007fc0000000000000007fffe0000000000000003ffff 0xc06030180c06030148a45229148a45210884422110884420884422110884422088442211088442270381c0e070381c0180c06030180c0600c06030180c0603 63) 7 s116Data
def s116Check := dagCheckNode s116Mask s116Goal none s116Cut 1067 s116States s116Moves s116Links (0x30160b8582616088582016070581a160105802160c0542e15098542215080541c150685404150085430120b8482612088482012070481a120104802120c0302e0c09830220c080301c0c06830040c00830300b0b82c260b0882c200b0702c1a0b0102c020b0c0102e04098102204080101c040681004040081030030b80c26030880c20030700c1a030100c0203,63) s116Tags
def s116Root (token : Nat) : Bool :=
  let state := rootState s116Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s116Mask s116Goal none s116Cut state ||
    dagRef 1067 s116States s116Moves s116Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116RootsCheckBlock0 : treeBlock 0 32 s116Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116RootsCheckBlock32 : treeBlock 32 32 s116Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116RootsCheckBlock64 : treeBlock 64 32 s116Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116RootsCheckBlock96 : treeBlock 96 32 s116Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116RootsCheckBlock128 : treeBlock 128 32 s116Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116RootsCheckBlock160 : treeBlock 160 32 s116Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116RootsCheckBlock192 : treeBlock 192 32 s116Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116RootsCheckBlock224 : treeBlock 224 32 s116Root = true := by decide +kernel
theorem s116RootsCheck : treeBlock 0 256 s116Root = true := (@treeBlock_merge 0 128 128 s116Root (@treeBlock_merge 0 64 64 s116Root (@treeBlock_merge 0 32 32 s116Root s116RootsCheckBlock0 s116RootsCheckBlock32) (@treeBlock_merge 64 32 32 s116Root s116RootsCheckBlock64 s116RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s116Root (@treeBlock_merge 128 32 32 s116Root s116RootsCheckBlock128 s116RootsCheckBlock160) (@treeBlock_merge 192 32 32 s116Root s116RootsCheckBlock192 s116RootsCheckBlock224)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock0 : treeBlock 0 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock8 : treeBlock 8 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock16 : treeBlock 16 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock24 : treeBlock 24 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock32 : treeBlock 32 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock40 : treeBlock 40 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock48 : treeBlock 48 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock56 : treeBlock 56 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock64 : treeBlock 64 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock72 : treeBlock 72 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock80 : treeBlock 80 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock88 : treeBlock 88 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock96 : treeBlock 96 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock104 : treeBlock 104 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock112 : treeBlock 112 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock120 : treeBlock 120 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock128 : treeBlock 128 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock136 : treeBlock 136 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock144 : treeBlock 144 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock152 : treeBlock 152 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock160 : treeBlock 160 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock168 : treeBlock 168 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock176 : treeBlock 176 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock184 : treeBlock 184 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock192 : treeBlock 192 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock200 : treeBlock 200 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock208 : treeBlock 208 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock216 : treeBlock 216 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock224 : treeBlock 224 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock232 : treeBlock 232 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock240 : treeBlock 240 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock248 : treeBlock 248 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock256 : treeBlock 256 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock264 : treeBlock 264 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock272 : treeBlock 272 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock280 : treeBlock 280 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock288 : treeBlock 288 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock296 : treeBlock 296 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock304 : treeBlock 304 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock312 : treeBlock 312 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock320 : treeBlock 320 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock328 : treeBlock 328 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock336 : treeBlock 336 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock344 : treeBlock 344 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock352 : treeBlock 352 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock360 : treeBlock 360 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock368 : treeBlock 368 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock376 : treeBlock 376 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock384 : treeBlock 384 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock392 : treeBlock 392 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock400 : treeBlock 400 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock408 : treeBlock 408 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock416 : treeBlock 416 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock424 : treeBlock 424 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock432 : treeBlock 432 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock440 : treeBlock 440 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock448 : treeBlock 448 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock456 : treeBlock 456 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock464 : treeBlock 464 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock472 : treeBlock 472 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock480 : treeBlock 480 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock488 : treeBlock 488 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock496 : treeBlock 496 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock504 : treeBlock 504 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock512 : treeBlock 512 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock520 : treeBlock 520 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock528 : treeBlock 528 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock536 : treeBlock 536 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock544 : treeBlock 544 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock552 : treeBlock 552 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock560 : treeBlock 560 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock568 : treeBlock 568 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock576 : treeBlock 576 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock584 : treeBlock 584 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock592 : treeBlock 592 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock600 : treeBlock 600 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock608 : treeBlock 608 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock616 : treeBlock 616 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock624 : treeBlock 624 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock632 : treeBlock 632 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock640 : treeBlock 640 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock648 : treeBlock 648 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock656 : treeBlock 656 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock664 : treeBlock 664 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock672 : treeBlock 672 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock680 : treeBlock 680 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock688 : treeBlock 688 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock696 : treeBlock 696 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock704 : treeBlock 704 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock712 : treeBlock 712 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock720 : treeBlock 720 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock728 : treeBlock 728 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock736 : treeBlock 736 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock744 : treeBlock 744 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock752 : treeBlock 752 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock760 : treeBlock 760 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock768 : treeBlock 768 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock776 : treeBlock 776 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock784 : treeBlock 784 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock792 : treeBlock 792 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock800 : treeBlock 800 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock808 : treeBlock 808 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock816 : treeBlock 816 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock824 : treeBlock 824 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock832 : treeBlock 832 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock840 : treeBlock 840 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock848 : treeBlock 848 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock856 : treeBlock 856 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock864 : treeBlock 864 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock872 : treeBlock 872 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock880 : treeBlock 880 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock888 : treeBlock 888 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock896 : treeBlock 896 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock904 : treeBlock 904 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock912 : treeBlock 912 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock920 : treeBlock 920 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock928 : treeBlock 928 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock936 : treeBlock 936 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock944 : treeBlock 944 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock952 : treeBlock 952 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock960 : treeBlock 960 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock968 : treeBlock 968 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock976 : treeBlock 976 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock984 : treeBlock 984 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock992 : treeBlock 992 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock1000 : treeBlock 1000 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock1008 : treeBlock 1008 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock1016 : treeBlock 1016 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock1024 : treeBlock 1024 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock1032 : treeBlock 1032 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock1040 : treeBlock 1040 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock1048 : treeBlock 1048 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock1056 : treeBlock 1056 8 s116Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116NodesBlock1064 : treeBlock 1064 3 s116Check = true := by decide +kernel
theorem s116Nodes : treeBlock 0 1067 s116Check = true := (@treeBlock_merge 0 536 531 s116Check (@treeBlock_merge 0 264 272 s116Check (@treeBlock_merge 0 128 136 s116Check (@treeBlock_merge 0 64 64 s116Check (@treeBlock_merge 0 32 32 s116Check (@treeBlock_merge 0 16 16 s116Check (@treeBlock_merge 0 8 8 s116Check s116NodesBlock0 s116NodesBlock8) (@treeBlock_merge 16 8 8 s116Check s116NodesBlock16 s116NodesBlock24)) (@treeBlock_merge 32 16 16 s116Check (@treeBlock_merge 32 8 8 s116Check s116NodesBlock32 s116NodesBlock40) (@treeBlock_merge 48 8 8 s116Check s116NodesBlock48 s116NodesBlock56))) (@treeBlock_merge 64 32 32 s116Check (@treeBlock_merge 64 16 16 s116Check (@treeBlock_merge 64 8 8 s116Check s116NodesBlock64 s116NodesBlock72) (@treeBlock_merge 80 8 8 s116Check s116NodesBlock80 s116NodesBlock88)) (@treeBlock_merge 96 16 16 s116Check (@treeBlock_merge 96 8 8 s116Check s116NodesBlock96 s116NodesBlock104) (@treeBlock_merge 112 8 8 s116Check s116NodesBlock112 s116NodesBlock120)))) (@treeBlock_merge 128 64 72 s116Check (@treeBlock_merge 128 32 32 s116Check (@treeBlock_merge 128 16 16 s116Check (@treeBlock_merge 128 8 8 s116Check s116NodesBlock128 s116NodesBlock136) (@treeBlock_merge 144 8 8 s116Check s116NodesBlock144 s116NodesBlock152)) (@treeBlock_merge 160 16 16 s116Check (@treeBlock_merge 160 8 8 s116Check s116NodesBlock160 s116NodesBlock168) (@treeBlock_merge 176 8 8 s116Check s116NodesBlock176 s116NodesBlock184))) (@treeBlock_merge 192 32 40 s116Check (@treeBlock_merge 192 16 16 s116Check (@treeBlock_merge 192 8 8 s116Check s116NodesBlock192 s116NodesBlock200) (@treeBlock_merge 208 8 8 s116Check s116NodesBlock208 s116NodesBlock216)) (@treeBlock_merge 224 16 24 s116Check (@treeBlock_merge 224 8 8 s116Check s116NodesBlock224 s116NodesBlock232) (@treeBlock_merge 240 8 16 s116Check s116NodesBlock240 (@treeBlock_merge 248 8 8 s116Check s116NodesBlock248 s116NodesBlock256)))))) (@treeBlock_merge 264 136 136 s116Check (@treeBlock_merge 264 64 72 s116Check (@treeBlock_merge 264 32 32 s116Check (@treeBlock_merge 264 16 16 s116Check (@treeBlock_merge 264 8 8 s116Check s116NodesBlock264 s116NodesBlock272) (@treeBlock_merge 280 8 8 s116Check s116NodesBlock280 s116NodesBlock288)) (@treeBlock_merge 296 16 16 s116Check (@treeBlock_merge 296 8 8 s116Check s116NodesBlock296 s116NodesBlock304) (@treeBlock_merge 312 8 8 s116Check s116NodesBlock312 s116NodesBlock320))) (@treeBlock_merge 328 32 40 s116Check (@treeBlock_merge 328 16 16 s116Check (@treeBlock_merge 328 8 8 s116Check s116NodesBlock328 s116NodesBlock336) (@treeBlock_merge 344 8 8 s116Check s116NodesBlock344 s116NodesBlock352)) (@treeBlock_merge 360 16 24 s116Check (@treeBlock_merge 360 8 8 s116Check s116NodesBlock360 s116NodesBlock368) (@treeBlock_merge 376 8 16 s116Check s116NodesBlock376 (@treeBlock_merge 384 8 8 s116Check s116NodesBlock384 s116NodesBlock392))))) (@treeBlock_merge 400 64 72 s116Check (@treeBlock_merge 400 32 32 s116Check (@treeBlock_merge 400 16 16 s116Check (@treeBlock_merge 400 8 8 s116Check s116NodesBlock400 s116NodesBlock408) (@treeBlock_merge 416 8 8 s116Check s116NodesBlock416 s116NodesBlock424)) (@treeBlock_merge 432 16 16 s116Check (@treeBlock_merge 432 8 8 s116Check s116NodesBlock432 s116NodesBlock440) (@treeBlock_merge 448 8 8 s116Check s116NodesBlock448 s116NodesBlock456))) (@treeBlock_merge 464 32 40 s116Check (@treeBlock_merge 464 16 16 s116Check (@treeBlock_merge 464 8 8 s116Check s116NodesBlock464 s116NodesBlock472) (@treeBlock_merge 480 8 8 s116Check s116NodesBlock480 s116NodesBlock488)) (@treeBlock_merge 496 16 24 s116Check (@treeBlock_merge 496 8 8 s116Check s116NodesBlock496 s116NodesBlock504) (@treeBlock_merge 512 8 16 s116Check s116NodesBlock512 (@treeBlock_merge 520 8 8 s116Check s116NodesBlock520 s116NodesBlock528))))))) (@treeBlock_merge 536 264 267 s116Check (@treeBlock_merge 536 128 136 s116Check (@treeBlock_merge 536 64 64 s116Check (@treeBlock_merge 536 32 32 s116Check (@treeBlock_merge 536 16 16 s116Check (@treeBlock_merge 536 8 8 s116Check s116NodesBlock536 s116NodesBlock544) (@treeBlock_merge 552 8 8 s116Check s116NodesBlock552 s116NodesBlock560)) (@treeBlock_merge 568 16 16 s116Check (@treeBlock_merge 568 8 8 s116Check s116NodesBlock568 s116NodesBlock576) (@treeBlock_merge 584 8 8 s116Check s116NodesBlock584 s116NodesBlock592))) (@treeBlock_merge 600 32 32 s116Check (@treeBlock_merge 600 16 16 s116Check (@treeBlock_merge 600 8 8 s116Check s116NodesBlock600 s116NodesBlock608) (@treeBlock_merge 616 8 8 s116Check s116NodesBlock616 s116NodesBlock624)) (@treeBlock_merge 632 16 16 s116Check (@treeBlock_merge 632 8 8 s116Check s116NodesBlock632 s116NodesBlock640) (@treeBlock_merge 648 8 8 s116Check s116NodesBlock648 s116NodesBlock656)))) (@treeBlock_merge 664 64 72 s116Check (@treeBlock_merge 664 32 32 s116Check (@treeBlock_merge 664 16 16 s116Check (@treeBlock_merge 664 8 8 s116Check s116NodesBlock664 s116NodesBlock672) (@treeBlock_merge 680 8 8 s116Check s116NodesBlock680 s116NodesBlock688)) (@treeBlock_merge 696 16 16 s116Check (@treeBlock_merge 696 8 8 s116Check s116NodesBlock696 s116NodesBlock704) (@treeBlock_merge 712 8 8 s116Check s116NodesBlock712 s116NodesBlock720))) (@treeBlock_merge 728 32 40 s116Check (@treeBlock_merge 728 16 16 s116Check (@treeBlock_merge 728 8 8 s116Check s116NodesBlock728 s116NodesBlock736) (@treeBlock_merge 744 8 8 s116Check s116NodesBlock744 s116NodesBlock752)) (@treeBlock_merge 760 16 24 s116Check (@treeBlock_merge 760 8 8 s116Check s116NodesBlock760 s116NodesBlock768) (@treeBlock_merge 776 8 16 s116Check s116NodesBlock776 (@treeBlock_merge 784 8 8 s116Check s116NodesBlock784 s116NodesBlock792)))))) (@treeBlock_merge 800 136 131 s116Check (@treeBlock_merge 800 64 72 s116Check (@treeBlock_merge 800 32 32 s116Check (@treeBlock_merge 800 16 16 s116Check (@treeBlock_merge 800 8 8 s116Check s116NodesBlock800 s116NodesBlock808) (@treeBlock_merge 816 8 8 s116Check s116NodesBlock816 s116NodesBlock824)) (@treeBlock_merge 832 16 16 s116Check (@treeBlock_merge 832 8 8 s116Check s116NodesBlock832 s116NodesBlock840) (@treeBlock_merge 848 8 8 s116Check s116NodesBlock848 s116NodesBlock856))) (@treeBlock_merge 864 32 40 s116Check (@treeBlock_merge 864 16 16 s116Check (@treeBlock_merge 864 8 8 s116Check s116NodesBlock864 s116NodesBlock872) (@treeBlock_merge 880 8 8 s116Check s116NodesBlock880 s116NodesBlock888)) (@treeBlock_merge 896 16 24 s116Check (@treeBlock_merge 896 8 8 s116Check s116NodesBlock896 s116NodesBlock904) (@treeBlock_merge 912 8 16 s116Check s116NodesBlock912 (@treeBlock_merge 920 8 8 s116Check s116NodesBlock920 s116NodesBlock928))))) (@treeBlock_merge 936 64 67 s116Check (@treeBlock_merge 936 32 32 s116Check (@treeBlock_merge 936 16 16 s116Check (@treeBlock_merge 936 8 8 s116Check s116NodesBlock936 s116NodesBlock944) (@treeBlock_merge 952 8 8 s116Check s116NodesBlock952 s116NodesBlock960)) (@treeBlock_merge 968 16 16 s116Check (@treeBlock_merge 968 8 8 s116Check s116NodesBlock968 s116NodesBlock976) (@treeBlock_merge 984 8 8 s116Check s116NodesBlock984 s116NodesBlock992))) (@treeBlock_merge 1000 32 35 s116Check (@treeBlock_merge 1000 16 16 s116Check (@treeBlock_merge 1000 8 8 s116Check s116NodesBlock1000 s116NodesBlock1008) (@treeBlock_merge 1016 8 8 s116Check s116NodesBlock1016 s116NodesBlock1024)) (@treeBlock_merge 1032 16 19 s116Check (@treeBlock_merge 1032 8 8 s116Check s116NodesBlock1032 s116NodesBlock1040) (@treeBlock_merge 1048 8 11 s116Check s116NodesBlock1048 (@treeBlock_merge 1056 8 3 s116Check s116NodesBlock1056 s116NodesBlock1064))))))))

theorem s116Roots : dagCheckRoots s116Mask s116Goal none s116Cut []
    (dagRef 1067 s116States s116Moves s116Links 0) s116Words 7 = true := s116RootsCheck
theorem s116Known : Known s116Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s115Stock) s103Stock) s114Stock) s27Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116Stock : Lower s116Mask s116Words s116Goal 8 := by
  apply lowerDag _ _ _ _ s116Autos _ _ _ s116Known _ s116Roots s116Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s116Words; decide +kernel
  · decide +kernel
  · simp only [s116Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


def s117Mask : Nat := 777975
def s117Goal : Nat := 39121
def s117Words : List Nat := [23, 736, 23552, 33825, 67650, 135300, 541200, 753664]
def s117Fact : Nat × List Nat × Nat × Nat := (s117Mask, s117Words, 8, s117Goal)
def s117Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe531789be30ba4a735ab49350400823 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s117Stock : Lower s117Mask s117Words s117Goal 8 := by
  apply lowerRelabelMasked s117Rows s116Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s118Mask : Nat := 24895223
def s118Goal : Nat := 7379153
def s118Words : List Nat := [23, 736, 23552, 753664, 1082401, 2164802, 4329604, 17318416, 24117248]
def s118Fact : Nat × List Nat × Nat × Nat := (s118Mask, s118Words, 9, s118Goal)
def s118Cuts : List (Nat × List Nat × Nat × Nat) := [s112Fact, s113Fact, s117Fact]
def s118Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s118Data := fun i => decodeNode 1 2 0x0 i
def s118States := dagTrace s118Mask s118Words 8 s118Data
def s118Moves := @dagMoves 25 []
theorem s118Autos : DagMovesOK s118Mask s118Goal 25 s118Moves :=
  @dagMovesOfCheck 25 s118Mask s118Goal [] rfl
def s118Cut := dagKnownCloses s118Goal s118Cuts
def s118Tags := dagTraceTags s118Mask 100 (dagTagBases s118Words 0xfffffffc0000000000000000000000000000000000000ffc00ffc0000000ffc00ffc0000000003ff00000003ff003ff0000000000fffff0000000000003ff00000003ff0000000000000000000000000fffff0000000000000000000000000fffff0000000000000000000000000fffff 0x8020080200802008020080200ca328ca328ca328ca328ca328208822088220882208822088210441104411044110441104410501405014050140501405014701c0701c0701c0701c0701c00c0300c0300c0300c0300c0300300c0300c0300c0300c0300c00c0300c0300c0300c0300c03 100) 8 s118Data
def s118Check := dagCheckNode s118Mask s118Goal none s118Cut 0 s118States s118Moves s118Links (0xc0582616088582016070581416048580a160105802160c0542615088542015070541415048540a150105402150c0502614088502014070501414048500a140105002140c03c260f0883c200f0703c140f0483c0a0f0103c020f0c030260c08830200c07030140c048300a0c01030020c0c02c260b0882c200b0702c140b0482c0a0b0102c020b0c01c26070881c20070701c14070481c0a070101c02070c0182606088182006070181406048180a060101802060c0102604088102004070101404048100a040101002040c0002600088002000070001400048000a00010000200,100) s118Tags
def s118Root (token : Nat) : Bool :=
  let state := rootState s118Words 8 token
  !dagAllowedRoot [] state.2.1 || dagLocal s118Mask s118Goal none s118Cut state ||
    dagRef 0 s118States s118Moves s118Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RootsCheckBlock0 : treeBlock 0 32 s118Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RootsCheckBlock32 : treeBlock 32 32 s118Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RootsCheckBlock64 : treeBlock 64 32 s118Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RootsCheckBlock96 : treeBlock 96 32 s118Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RootsCheckBlock128 : treeBlock 128 32 s118Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RootsCheckBlock160 : treeBlock 160 32 s118Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RootsCheckBlock192 : treeBlock 192 32 s118Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RootsCheckBlock224 : treeBlock 224 32 s118Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RootsCheckBlock256 : treeBlock 256 32 s118Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RootsCheckBlock288 : treeBlock 288 32 s118Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RootsCheckBlock320 : treeBlock 320 32 s118Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RootsCheckBlock352 : treeBlock 352 32 s118Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RootsCheckBlock384 : treeBlock 384 32 s118Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RootsCheckBlock416 : treeBlock 416 32 s118Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RootsCheckBlock448 : treeBlock 448 32 s118Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RootsCheckBlock480 : treeBlock 480 32 s118Root = true := by decide +kernel
theorem s118RootsCheck : treeBlock 0 512 s118Root = true := (@treeBlock_merge 0 256 256 s118Root (@treeBlock_merge 0 128 128 s118Root (@treeBlock_merge 0 64 64 s118Root (@treeBlock_merge 0 32 32 s118Root s118RootsCheckBlock0 s118RootsCheckBlock32) (@treeBlock_merge 64 32 32 s118Root s118RootsCheckBlock64 s118RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s118Root (@treeBlock_merge 128 32 32 s118Root s118RootsCheckBlock128 s118RootsCheckBlock160) (@treeBlock_merge 192 32 32 s118Root s118RootsCheckBlock192 s118RootsCheckBlock224))) (@treeBlock_merge 256 128 128 s118Root (@treeBlock_merge 256 64 64 s118Root (@treeBlock_merge 256 32 32 s118Root s118RootsCheckBlock256 s118RootsCheckBlock288) (@treeBlock_merge 320 32 32 s118Root s118RootsCheckBlock320 s118RootsCheckBlock352)) (@treeBlock_merge 384 64 64 s118Root (@treeBlock_merge 384 32 32 s118Root s118RootsCheckBlock384 s118RootsCheckBlock416) (@treeBlock_merge 448 32 32 s118Root s118RootsCheckBlock448 s118RootsCheckBlock480))))

theorem s118Nodes : treeBlock 0 0 s118Check = true := rfl

theorem s118Roots : dagCheckRoots s118Mask s118Goal none s118Cut []
    (dagRef 0 s118States s118Moves s118Links 0) s118Words 8 = true := s118RootsCheck
theorem s118Known : Known s118Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s117Stock) s113Stock) s112Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118Stock : Lower s118Mask s118Words s118Goal 9 := by
  apply lowerDag _ _ _ _ s118Autos _ _ _ s118Known _ s118Roots s118Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s118Words; decide +kernel
  · decide +kernel
  · simp only [s118Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s119Mask : Nat := 33554431
def s119Goal : Nat := 7641305
def s119Words : List Nat := [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856]
def s119Fact : Nat × List Nat × Nat × Nat := (s119Mask, s119Words, 10, s119Goal)
def s119Cuts : List (Nat × List Nat × Nat × Nat) := [s33Fact, s34Fact, s108Fact, s109Fact, s118Fact]
def s119Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s119Data := fun i => decodeNode 1 2 0x0 i
def s119States := dagTrace s119Mask s119Words 9 s119Data
def s119Moves := @dagMoves 25 []
theorem s119Autos : DagMovesOK s119Mask s119Goal 25 s119Moves :=
  @dagMovesOfCheck 25 s119Mask s119Goal [] rfl
def s119Cut := dagKnownCloses s119Goal s119Cuts
def s119Tags := dagTraceTags s119Mask 156 (dagTagBases s119Words 0xfffffffffe00000000000000000000000000000000000000000000000000000000007ffc0000000000000001fff00000000000000000003ffe000fff80000000000007ffc001fff00000000000000007ffc0000000000003ffe000fff80000000000000003ffe000fff80000000000000000001fff0000000001ffffff8000000000000000000000000000000000000007fffffe000000000000000000000000000000000000001ffffff8000000000000000000000000000000000000007fffffffff 0xc006003001800c006003001800c006003001800a485242921490a485242921490a4852429214904242121090848424212109084842421210908481010808404202101080840420210108084042020808404202101080840420210108084042021010120090048024012009004802401200900480243801c00e007003801c00e007003801c00e0070007003801c00e007003801c00e007003801c00e000e007003801c00e007003801c00e007003801c001800c006003001800c006003001800c006003 156) 9 s119Data
def s119Check := dagCheckNode s119Mask s119Goal none s119Cut 0 s119States s119Moves s119Links (0xc0582e16098582216080581c160685814160485810160285804160085830150b8542615088542015070541a15050541215040540a150105402150c0502e14098502214080501c140685014140485010140285004140085030120b8482612088482012070481a12050481212040480a120104802120c03c2e0f0983c220f0803c1c0f0683c140f0483c100f0283c040f0083c300c0b830260c08830200c070301a0c05030120c040300a0c01030020c0c02c2e0b0982c220b0802c1c0b0682c140b0482c100b0282c040b0082c30070b81c26070881c20070701c1a070501c12070401c0a070101c02070c0182e06098182206080181c060681814060481810060281804060081830040b8102604088102004070101a04050101204040100a040101002040c00c2e030980c22030800c1c030680c14030480c10030280c04030080c30000b8002600088002000070001a00050001200040000a00010000200,156) s119Tags
def s119Root (token : Nat) : Bool :=
  let state := rootState s119Words 9 token
  !dagAllowedRoot [] state.2.1 || dagLocal s119Mask s119Goal none s119Cut state ||
    dagRef 0 s119States s119Moves s119Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock0 : treeBlock 0 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock32 : treeBlock 32 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock64 : treeBlock 64 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock96 : treeBlock 96 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock128 : treeBlock 128 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock160 : treeBlock 160 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock192 : treeBlock 192 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock224 : treeBlock 224 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock256 : treeBlock 256 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock288 : treeBlock 288 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock320 : treeBlock 320 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock352 : treeBlock 352 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock384 : treeBlock 384 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock416 : treeBlock 416 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock448 : treeBlock 448 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock480 : treeBlock 480 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock512 : treeBlock 512 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock544 : treeBlock 544 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock576 : treeBlock 576 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock608 : treeBlock 608 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock640 : treeBlock 640 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock672 : treeBlock 672 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock704 : treeBlock 704 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock736 : treeBlock 736 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock768 : treeBlock 768 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock800 : treeBlock 800 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock832 : treeBlock 832 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock864 : treeBlock 864 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock896 : treeBlock 896 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock928 : treeBlock 928 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock960 : treeBlock 960 32 s119Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootsCheckBlock992 : treeBlock 992 32 s119Root = true := by decide +kernel
theorem s119RootsCheck : treeBlock 0 1024 s119Root = true := (@treeBlock_merge 0 512 512 s119Root (@treeBlock_merge 0 256 256 s119Root (@treeBlock_merge 0 128 128 s119Root (@treeBlock_merge 0 64 64 s119Root (@treeBlock_merge 0 32 32 s119Root s119RootsCheckBlock0 s119RootsCheckBlock32) (@treeBlock_merge 64 32 32 s119Root s119RootsCheckBlock64 s119RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s119Root (@treeBlock_merge 128 32 32 s119Root s119RootsCheckBlock128 s119RootsCheckBlock160) (@treeBlock_merge 192 32 32 s119Root s119RootsCheckBlock192 s119RootsCheckBlock224))) (@treeBlock_merge 256 128 128 s119Root (@treeBlock_merge 256 64 64 s119Root (@treeBlock_merge 256 32 32 s119Root s119RootsCheckBlock256 s119RootsCheckBlock288) (@treeBlock_merge 320 32 32 s119Root s119RootsCheckBlock320 s119RootsCheckBlock352)) (@treeBlock_merge 384 64 64 s119Root (@treeBlock_merge 384 32 32 s119Root s119RootsCheckBlock384 s119RootsCheckBlock416) (@treeBlock_merge 448 32 32 s119Root s119RootsCheckBlock448 s119RootsCheckBlock480)))) (@treeBlock_merge 512 256 256 s119Root (@treeBlock_merge 512 128 128 s119Root (@treeBlock_merge 512 64 64 s119Root (@treeBlock_merge 512 32 32 s119Root s119RootsCheckBlock512 s119RootsCheckBlock544) (@treeBlock_merge 576 32 32 s119Root s119RootsCheckBlock576 s119RootsCheckBlock608)) (@treeBlock_merge 640 64 64 s119Root (@treeBlock_merge 640 32 32 s119Root s119RootsCheckBlock640 s119RootsCheckBlock672) (@treeBlock_merge 704 32 32 s119Root s119RootsCheckBlock704 s119RootsCheckBlock736))) (@treeBlock_merge 768 128 128 s119Root (@treeBlock_merge 768 64 64 s119Root (@treeBlock_merge 768 32 32 s119Root s119RootsCheckBlock768 s119RootsCheckBlock800) (@treeBlock_merge 832 32 32 s119Root s119RootsCheckBlock832 s119RootsCheckBlock864)) (@treeBlock_merge 896 64 64 s119Root (@treeBlock_merge 896 32 32 s119Root s119RootsCheckBlock896 s119RootsCheckBlock928) (@treeBlock_merge 960 32 32 s119Root s119RootsCheckBlock960 s119RootsCheckBlock992)))))

theorem s119Nodes : treeBlock 0 0 s119Check = true := rfl

theorem s119Roots : dagCheckRoots s119Mask s119Goal none s119Cut []
    (dagRef 0 s119States s119Moves s119Links 0) s119Words 9 = true := s119RootsCheck
theorem s119Known : Known s119Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s118Stock) s109Stock) s108Stock) s34Stock) s33Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119Stock : Lower s119Mask s119Words s119Goal 10 := by
  apply lowerDag _ _ _ _ s119Autos _ _ _ s119Known _ s119Roots s119Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s119Words; decide +kernel
  · decide +kernel
  · simp only [s119Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel


end PEqualNP.Outside.L_meta_61032

open PEqualNP.Outside.L_meta_61032 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_61032 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (7641305 : ℕ).testBit (5 * u.val + v.val)) C) := by
  let raw : List (BitVec (5 * 5)) := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
  let target : BitVec (5 * 5) := 7641305
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) s119Stock
  refine promiseLower raw target _ ?_ ?_ root (by decide +kernel)
  · decide +kernel
  · decide +kernel
