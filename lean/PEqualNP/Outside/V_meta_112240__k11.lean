import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112240__k11_aux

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
    rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    rectW (chartWord chart w))
  have partition : Part (ws.map part) := by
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
      have bit := rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := avOK1_sound partition
  simpa only [rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : rectOK1 (ws.map (chartWord chart)) = true := by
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
           chart.any (fun c => !rectOK1 (ws.map (chartWord c)))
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
    have noChart : chart.any (fun c => !rectOK1 (ws.map (chartWord c))) = false := by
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

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x9999999999999999, 0), (0x2222222222222222, 1)], [(0x4444444444444444, 1)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xc3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c, 2)], [(0x3030303030303030, 2)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1]

abbrev Forest := Nat → Nat × Nat
abbrev Word := Nat
abbrev Bound := Nat × List Word × Nat × Word
abbrev RowChart := { rows : List Nat // rows.length = 24 }
abbrev DagLink := Nat × Nat
abbrev DagLinks := Nat → Nat → Option DagLink
abbrev DagSample := Nat × Nat
abbrev WordMoveStep := List (Word × Nat) × List (Word × Nat)
abbrev WordMove := List WordMoveStep
abbrev DagMoveRecord (width : Nat) := WordMove × (Fin width → Fin width) × (Fin width → Fin width)

def d0Mask : Word := 0x44444444444444444444444444444444
def d0Goal : Word := 0x44444444444444404444444040404000
def d0Stock : List Word := [0x40404040404040404040404040404040, 0x44004400440044004400440044004400, 0x44440000444400004444000044440000, 0x44444444000000004444444400000000, 0x44444444444444440000000000000000]
def d0Witnesses := unpackWitnesses d0Stock [7178, 269318, 535558, 805894, 1084422]
def d0Cuts : List Bound := []
def d0Chart : Option RowChart := some ⟨[14, 22, 38, 42, 50, 70, 74, 82, 98, 30, 90, 58, 6, 34, 66, 26, 10, 18, 2, 6, 34, 66, 26, 10], rfl⟩
def d0Sample : DagSample := (0x344a0d0a834520d0c8340e0d05884621118884460d168343a110982452090c8845221128341e05128142a110c8442a090580c46030980c1603038140e, 27)
def d0Links : DagLinks := dagLookupLinks 0xb5816b02d605ac0b5816b02d605ac0b5816b02d605ac0b5816b02d605ac0b5036906d00da00b4016802d005a00b4016802d005982b2836406c8058c1b0856006be0d781ae835b0ab40d641ac815902b00d5c1aa855406a60d4c0a9035106a00d382a6834c06960d281a48348068e0d181a28344068415041a0033f067c0cf419e813d027a04f409e813d027a04f409c89370a6a14cc299033106600cbc197032d06580cac195812b025604ac095032906500c9c1930325064a049409281250246148c0908521024204840908121023e147c08e851d023224505888711021a2420582870015fa1bf407c88f415e21bc407880f005e003c007782ef01de03b42740ae50dc2237c26e84db09b2135056904cf0d96232426384c5098a030c26102c105800b0005f04bd05780aec15d80ba05720ae405c80b9016a22d405a02b30556429c4510aa10532426014a0893051e22342430e850502220013e087b04e05994b28a850049c111c721883e147420d451a0230105e08ac4150222200308001 0x328c7194638c90106518e32407194650c93286318e320c718e020c832863814318ca18c650c532862008314c7188038c10285f00e30c0a184038c3010610082f407182020c10286000e2fc04180050c00105f8082fc0a17e020bd0285f0082f80717a020bd3285e0142ec04178038bc0105d8082ec07176020ba6285c9942bcc7170050ba634571942e58d15c650b8634568082b24d16e6387f31c5b0082d4c70fe638b40103f80e2ccc70fe638b201c5898e1fcc7160038b73285b0082d4cd168020b3328590082c4cd160020ac92c51310208c50fe010af62455994a9cc75340529101d57c9a2b8c715a038ac92c50b10204c50fe010ab62955192298c7932052a00115531a2a4ca150020a76365319b294c612003a9f01152b14290cd146020a292c50b10200c50fe010a03364f9952600d91e0549e00c4f18e2740d1380507f01c4d806268c711c0509a6294c994a5c0911a03c980124b99a2580a1260389731c4a814250071240209631c4a81a24cc71280689331c4901a244c711c068916364818ea340d9180308f0124731a234041186508b0344400e230c71140688901c4380822cc71140508831c44814220c710e0508603442814218c710a6387f31c4201a20c0a1086388331c3f98e2098a102c508292c40b10200c50fe0107f31c2cb141eb0e0e52586862a303149618a090c4029314110041fa4c0ae638430351e0149fb100fac507c3282b18e1ec0a0aac507ac3838c9619d8a8bec525462823b100a0c50440106531c3cb1a190ca0f06387701c3198e1d9900c46507531c3a00e1858a0e603072c3838c961198804e6287001e3780c888020ba6385c6283719a1b4ca0d80205b31c2d3141acd00d4650690102598c1a30e0cf258666203299b190cc8c6654623263098a0d00446601a260083061c17e4b0bcc405d3362e19916cca8b464c4a314178088b80344a0105992d2c49615d8acacc4e556212a31014ccaca464e5131f2818d93cc549c6284202b208138ec07c720364d013260078a8024480104b62825314124090918704792c2331008cc508a03c440191100410e4d484638400301d0151058a0806803f0341f0140f4070792843b31c1d0210e009072c50383341b8200d80a06a0383431c19b140c8100620683001c179940b98a05a0802c034158140a98a0538702892c13b10098c784a63a2431c1198a0880204387220c380fc9b87a4cc3b25a1c92c0db1b8698cc32c56186270bb108598802a66e1433309995848c9c2263e1031e0798e838c701a6360c3150598a0280dc120660802b0381381807c0a0360401301807808024020100001f 15 6 12 8 1 8
def d0Data : Forest := fun i => decodeNode 8 20 0x328af328ae328aa028a9328a731ca501ca40109e0109d02899010960109301c903288e0108b010886347e6347d6347c328650106533463010633285d0105d3345b0105b9345731c5701c5792c5562954634533285301053636523365262851334510105192c4f6204f3364e32a4e31c4d0344d0284d00c4762943329430124331c4131c40034400343f31c3e0343e6363c31d3c0123c6343b0103b31c3931c38028380283731c360283631c3331c3231c2e31c2d92c25620253142531c23c401f6281f3281f0281fc381d6341b31c1b01c1b6401931c1901c1901818c381792c1701e1701917334153281501015340133281301013c381192c1162011336113321132a113261131411c381092c1062010336103321032a103261092d0f92c0f62b0f6270f6210f6200f32b0f3270f31f0f31b0f3150f3140f0130f00f0f6280e6280d0240dc380c92c0c6200c01e0c0190c9350b31c0b6280a3400a0340a0280a01c0a9420931c09042096280833408040080280801c0831c0762806040060340601c06328056280404004034040280462803c380292c026200231e0231d0231c023140200802c3901c3801937019330192d0192c01637016330162b01627016210162001337013330132b013270131f0131e0131d0131c0131b013150131401037010330102b010270101f0101b010130100f01009010080101f00 i
def d0Tags := dagTraceTags d0Mask 27 (dagTagBases d0Stock 0x51e5a10533439068dd2932187a1864843f 0x1418000110181f8d9083f18380800001e 27) 7 d0Data
def d0States := dagTrace d0Mask d0Stock 7 d0Data
def d0MoveCert : List (DagMoveRecord 128) := []
def d0Moves := dagMoves d0MoveCert
theorem d0Autos : DagMovesOK d0Mask d0Goal 128 d0Moves := dagMovesOfCheck (by decide +kernel)
def d0Check := dagCheckNode d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) 203 d0States d0Moves d0Links d0Sample d0Tags
def d0RootAt (token : Nat) : Bool :=
  let s := rootState d0Stock 7 token
  !dagAllowedRoot d0Witnesses s.2.1 || dagLocal d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) s ||
  dagRef 203 d0States d0Moves d0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0RootAll : treeBlock 0 32 d0RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Blk_0 : treeBlock 0 32 d0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Blk_32 : treeBlock 32 32 d0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Blk_64 : treeBlock 64 32 d0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Blk_96 : treeBlock 96 32 d0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Blk_128 : treeBlock 128 32 d0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Blk_160 : treeBlock 160 32 d0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Blk_192 : treeBlock 192 11 d0Check = true := by decide +kernel
theorem d0Mrg_0_0 : treeBlock 0 64 d0Check = true := @treeBlock_merge 0 32 32 d0Check d0Blk_0 d0Blk_32
theorem d0Mrg_0_64 : treeBlock 64 64 d0Check = true := @treeBlock_merge 64 32 32 d0Check d0Blk_64 d0Blk_96
theorem d0Mrg_0_128 : treeBlock 128 64 d0Check = true := @treeBlock_merge 128 32 32 d0Check d0Blk_128 d0Blk_160
theorem d0Mrg_1_0 : treeBlock 0 128 d0Check = true := @treeBlock_merge 0 64 64 d0Check d0Mrg_0_0 d0Mrg_0_64
theorem d0Mrg_1_128 : treeBlock 128 75 d0Check = true := @treeBlock_merge 128 64 11 d0Check d0Mrg_0_128 d0Blk_192
theorem d0Mrg_2_0 : treeBlock 0 203 d0Check = true := @treeBlock_merge 0 128 75 d0Check d0Mrg_1_0 d0Mrg_1_128
theorem d0Roots : dagCheckRoots d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) d0Witnesses (dagRef 203 d0States d0Moves d0Links 0) d0Stock 7 = true := d0RootAll
theorem d0Known : Known d0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Lower : Lower d0Mask d0Stock d0Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ d0Autos _ _ _ d0Known _ d0Roots d0Mrg_2_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d0Fact : Bound := (d0Mask, d0Stock, 8, d0Goal)

def d1Mask : Word := 0x50505050505050505050505050505050
def d1Goal : Word := 0x50505050505050405050504040404000
def d1Stock : List Word := [0x40404040404040404040404040404040, 0x50005000500050005000500050005000, 0x50500000505000005050000050500000, 0x50505050000000005050505000000000, 0x50505050505050500000000000000000]
def d1Witnesses := unpackWitnesses d1Stock [7180, 269318, 535558, 805894, 1084422]
def d1Cuts : List Bound := []
def d1Chart : Option RowChart := some ⟨[14, 22, 38, 44, 52, 70, 76, 84, 100, 30, 92, 60, 6, 36, 68, 28, 12, 20, 4, 6, 36, 68, 28, 12], rfl⟩
def d1Sample : DagSample := (0x384c0e0b038540e0d0380e0e05888641219088460e170383c1209828540a0d0885422130381e06130182c120d0482c0a0580c46030980c1603038180e, 27)
def d1Links : DagLinks := dagLookupLinks 0xb5816b02d605ac0b5816b02d605ac0b5816b02d605ac0b5816b02d605ac0b5036906d00da00b4016802d005a00b4016802d005982b2836406c8058c1b0856006be0d781ae835b0ab40d641ac815902b00d5c1aa855406a60d4c0a9035106a00d382a6834c06960d281a48348068e0d181a28344068415041a0033f067c0cf419e813d027a04f409e813d027a04f409c89370a6a14cc299033106600cbc197032d06580cac195812b025604ac095032906500c9c1930325064a049409281250246148c0908521024204840908121023e147c08e851d023224505888711021a2420582870015fa1bf407c88f415e21bc407880f005e003c007782ef01de03b42740ae50dc2237c26e84db09b2135056904cf0d96232426384c5098a030c26102c105800b0005f04bd05780aec15d80ba05720ae405c80b9016a22d405a02b30556429c4510aa10532426014a0893051e22342430e850502220013e087b04e05994b28a850049c111c721883e147420d451a0230105e08ac4150222200308001 0x328c7194638c90106518e32407194650c93286318e320c718e020c832863814318ca18c650c532862008314c7188038c10285f00e30c0a184038c3010610082f407182020c10286000e2fc04180050c00105f8082fc0a17e020bd0285f0082f80717a020bd3285e0142ec04178038bc0105d8082ec07176020ba6285c9942bcc7170050ba634571942e58d15c650b8634568082b24d16e6387f31c5b0082d4c70fe638b40103f80e2ccc70fe638b201c5898e1fcc7160038b73285b0082d4cd168020b3328590082c4cd160020ac92c51310208c50fe010af62455994a9cc75340529101d57c9a2b8c715a038ac92c50b10204c50fe010ab62955192298c7932052a00115531a2a4ca150020a76365319b294c612003a9f01152b14290cd146020a292c50b10200c50fe010a03364f9952600d91e0549e00c4f18e2740d1380507f01c4d806268c711c0509a6294c994a5c0911a03c980124b99a2580a1260389731c4a814250071240209631c4a81a24cc71280689331c4901a244c711c068916364818ea340d9180308f0124731a234041186508b0344400e230c71140688901c4380822cc71140508831c44814220c710e0508603442814218c710a6387f31c4201a20c0a1086388331c3f98e2098a102c508292c40b10200c50fe0107f31c2cb141eb0e0e52586862a303149618a090c4029314110041fa4c0ae638430351e0149fb100fac507c3282b18e1ec0a0aac507ac3838c9619d8a8bec525462823b100a0c50440106531c3cb1a190ca0f06387701c3198e1d9900c46507531c3a00e1858a0e603072c3838c961198804e6287001e3780c888020ba6385c6283719a1b4ca0d80205b31c2d3141acd00d4650690102598c1a30e0cf258666203299b190cc8c6654623263098a0d00446601a260083061c17e4b0bcc405d3362e19916cca8b464c4a314178088b80344a0105992d2c49615d8acacc4e556212a31014ccaca464e5131f2818d93cc549c6284202b208138ec07c720364d013260078a8024480104b62825314124090918704792c2331008cc508a03c440191100410e4d484638400301d0151058a0806803f0341f0140f4070792843b31c1d0210e009072c50383341b8200d80a06a0383431c19b140c8100620683001c179940b98a05a0802c034158140a98a0538702892c13b10098c784a63a2431c1198a0880204387220c380fc9b87a4cc3b25a1c92c0db1b8698cc32c56186270bb108598802a66e1433309995848c9c2263e1031e0798e838c701a6360c3150598a0280dc120660802b0381381807c0a0360401301807808024020100001f 15 6 12 8 1 8
def d1Data : Forest := fun i => decodeNode 8 20 0x328af328ae328aa028a9328a731ca501ca40109e0109d02899010960109301c903288e0108b010886347e6347d6347c328650106533463010633285d0105d3345b0105b9345731c5701c5792c5562954634533285301053636523365262851334510105192c4f6204f3364e32a4e31c4d0344d0284d00c4762943329430124331c4131c40034400343f31c3e0343e6363c31d3c0123c6343b0103b31c3931c38028380283731c360283631c3331c3231c2e31c2d92c25620253142531c23c401f6281f3281f0281fc381d6341b31c1b01c1b6401931c1901c1901818c381792c1701e1701917334153281501015340133281301013c381192c1162011336113321132a113261131411c381092c1062010336103321032a103261092d0f92c0f62b0f6270f6210f6200f32b0f3270f31f0f31b0f3150f3140f0130f00f0f6280e6280d0240dc380c92c0c6200c01e0c0190c9350b31c0b6280a3400a0340a0280a01c0a9420931c09042096280833408040080280801c0831c0762806040060340601c06328056280404004034040280462803c380292c026200231e0231d0231c023140200802c3901c3801937019330192d0192c01637016330162b01627016210162001337013330132b013270131f0131e0131d0131c0131b013150131401037010330102b010270101f0101b010130100f01009010080101f00 i
def d1Tags := dagTraceTags d1Mask 27 (dagTagBases d1Stock 0x51e5a10533439068dd2932187a1864843f 0x1418000110181f8d9083f18380800001e 27) 7 d1Data
def d1States := dagTrace d1Mask d1Stock 7 d1Data
def d1MoveCert : List (DagMoveRecord 128) := []
def d1Moves := dagMoves d1MoveCert
theorem d1Autos : DagMovesOK d1Mask d1Goal 128 d1Moves := dagMovesOfCheck (by decide +kernel)
def d1Check := dagCheckNode d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) 203 d1States d1Moves d1Links d1Sample d1Tags
def d1RootAt (token : Nat) : Bool :=
  let s := rootState d1Stock 7 token
  !dagAllowedRoot d1Witnesses s.2.1 || dagLocal d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) s ||
  dagRef 203 d1States d1Moves d1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1RootAll : treeBlock 0 32 d1RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Blk_0 : treeBlock 0 32 d1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Blk_32 : treeBlock 32 32 d1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Blk_64 : treeBlock 64 32 d1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Blk_96 : treeBlock 96 32 d1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Blk_128 : treeBlock 128 32 d1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Blk_160 : treeBlock 160 32 d1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Blk_192 : treeBlock 192 11 d1Check = true := by decide +kernel
theorem d1Mrg_0_0 : treeBlock 0 64 d1Check = true := @treeBlock_merge 0 32 32 d1Check d1Blk_0 d1Blk_32
theorem d1Mrg_0_64 : treeBlock 64 64 d1Check = true := @treeBlock_merge 64 32 32 d1Check d1Blk_64 d1Blk_96
theorem d1Mrg_0_128 : treeBlock 128 64 d1Check = true := @treeBlock_merge 128 32 32 d1Check d1Blk_128 d1Blk_160
theorem d1Mrg_1_0 : treeBlock 0 128 d1Check = true := @treeBlock_merge 0 64 64 d1Check d1Mrg_0_0 d1Mrg_0_64
theorem d1Mrg_1_128 : treeBlock 128 75 d1Check = true := @treeBlock_merge 128 64 11 d1Check d1Mrg_0_128 d1Blk_192
theorem d1Mrg_2_0 : treeBlock 0 203 d1Check = true := @treeBlock_merge 0 128 75 d1Check d1Mrg_1_0 d1Mrg_1_128
theorem d1Roots : dagCheckRoots d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) d1Witnesses (dagRef 203 d1States d1Moves d1Links 0) d1Stock 7 = true := d1RootAll
theorem d1Known : Known d1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Lower : Lower d1Mask d1Stock d1Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ d1Autos _ _ _ d1Known _ d1Roots d1Mrg_2_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d1Fact : Bound := (d1Mask, d1Stock, 8, d1Goal)

def d2Mask : Word := 0x550055005500550055005500550055
def d2Goal : Word := 0x550055005500400055004000400000
def d2Stock : List Word := [0x440044004400440044004400440044, 0x500050005000500050005000500050, 0x550000005500000055000000550000, 0x550055000000000055005500000000, 0x550055005500550000000000000000]
def d2Witnesses := unpackWitnesses d2Stock [11284, 273426, 535558, 805894, 1084422]
def d2Cuts : List Bound := []
def d2Chart : Option RowChart := some ⟨[22, 38, 70, 50, 52, 48, 80, 82, 84, 96, 98, 100, 6, 18, 20, 34, 36, 66, 68, 64, 16, 32, 2, 4], rfl⟩
def d2Sample : DagSample := (0x28502219088540a0c04864120c02450211888452090c04462110c040602018080500a1502834120d02452090c84432211188846081402030100c04426120980c46030980c16090582816, 33)
def d2Links : DagLinks := dagLookupLinks 0x9a8135026a04d409a8135026a04d409a8135026a04d409a8135026a04d409a0334026804cc199813302640cc41988131025e14b8196832d02580ca82948328064e0c98192052306440c88091012106400c7828e831c06360c6818c83170a2c0c5418a031306240c44187850e061a0c34086810d021a043408585090a100c1c18303040a04140027f82fe05f813e827c04f609ea0bd017982f205e20bc017782ee05dc03b807700ee01dc03b417602eb05d603ac07580eb01d603ac07580eb01d603ac07580eb01d603ac07580eb01d603ac07580eb01d603ac07580e711c42b7c36f80db11ac2b4c3670acb0d96031c4610abf0d742adc3590aaf0d5e02ac45580aa055402a805500a9055202a405402a7053e426c44b0a95051a42244420a8010f629e8139107008de09b4236026a08d2099c2300e5e08ba096c22d025808ae095812a824a2c7e58ad41484221c0308001 0xb200c580062b80315a018b231c5880e2c8ca162650ae31c5818e2bc04160650af028571942b8ca15a650ac0105698e2b007152038a60105580e2a804156050aa0285481429404152650a8028538082a00714e038a60285280e2980a14a038a40285180e29004146020a26284c0062898d12e018a10245001225589138c509400c4fb1424c0313ec689200c4f00c27406138c689000c4e31a23c03136c688e00c4db14234031340309901845b12229890e60187300c398061cc030e60187300c398062564b116c407731439804261891286529031d44814a10075312689731c4b00e2564b114c4076314398042518a5266488f31e440149f804526c6892328488082418d91e66c8e3184180e9f40451cc508d3344600822e4b114c4075314398042258a510652870244100f1f00490e668860284280e2118d90663a820364080c1ec04902650800343f80e1f8cd8fa6547c0363d8151e8030f4638790343c0141de4b0ecc4075314398041cc030e80207300c1f18c1bb0e0c52585c6202998d120c647a63028314110041ca4c0dac6a686291e0061cb100e2c5070328378140ec030746306ec3830c9616d880a4634473191c98c09cc50440106d9353631819d8a8700186c94035b1a1a8c70d20383700c344a119d908ccc483600c3349a195900c86386301c1a8060d0c60c58706192c2d310144c688c632333181318a088020c00785000c2780c17c0c09c0184d0182f012130030960304a3182e8081730e0b72585a6201298a164044b001c220082b99e114030886305633021806108c60aa6484100c2018c150030a863853c3829496145880a066c4f33227195134c989863c4b31a2518a124020918704792c23310114cd8886644332a21193104c78806342a3141f8040fa4b47b2583c62b1db138e988472c403832b1b9938d8c7c6a636343151998a0c80ac6204e3001f1780d8b804c5a01e2c009158040a8c605203828c3813c960998804a62824011118070880204387220c380fc9b87a4cc3b25a1c92c0db1b8698cc32c56186270bb108598802a66e1433309995848c9c2263e1031b0798a838c501a06e0c0330581582809c1203e0801b0380981803c0a01c0400d01806008024020100001f 15 6 12 8 1 8
def d2Data : Forest := fun i => decodeNode 8 20 0x328983289732893028923289031c8e01c8d02887028863288301c8101c800287d01c7c0107a010796347202471024706346c0186b0186a634686286601865018649343c31c3c01c3c92c3a62939634383283801038636373363762836334360103692c34620346293332933334320283201c326363131d3103631328300343001c303362f32a2f0362f02a2f31c2e0342e0282e92c2c6202c3142c0102600c23c401f6281f3281f0281fc381d9351c9401b6341b31c1b01c1b9421a6421a934196401931c1901c19c381792c1703c16030140241201010c380f92c0f6200f0110f00e0f33c0e3300c3240a31c07c380692c0662006336063320632a063260631e0631a063140600806c380592c0562005336053320532a053260531e0531a050080592d0492c0462b0462704621046200432b043270431f0431b04315043140402b040270401f0401b040130400f0400904008043180301c03c380292c0262002314020110200e0200802c3901c3801937019330192d0192c01637016330162b01627016210162001337013330132b013270131f0131b013150131401037010330102b010270101f0101b010130100f0100e0100d0100c01009010080101f00 i
def d2Tags := dagTraceTags d2Mask 33 (dagTagBases d2Stock 0x1d75e4e105d7cd8f45b69fce1da00718fe03407c7f 0xc30c0c000c3848704920d8c0ff007087a07e0785e 33) 7 d2Data
def d2States := dagTrace d2Mask d2Stock 7 d2Data
def d2MoveCert : List (DagMoveRecord 128) := []
def d2Moves := dagMoves d2MoveCert
theorem d2Autos : DagMovesOK d2Mask d2Goal 128 d2Moves := dagMovesOfCheck (by decide +kernel)
def d2Check := dagCheckNode d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) 179 d2States d2Moves d2Links d2Sample d2Tags
def d2RootAt (token : Nat) : Bool :=
  let s := rootState d2Stock 7 token
  !dagAllowedRoot d2Witnesses s.2.1 || dagLocal d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) s ||
  dagRef 179 d2States d2Moves d2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2RootAll : treeBlock 0 32 d2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Blk_0 : treeBlock 0 32 d2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Blk_32 : treeBlock 32 32 d2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Blk_64 : treeBlock 64 32 d2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Blk_96 : treeBlock 96 32 d2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Blk_128 : treeBlock 128 32 d2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Blk_160 : treeBlock 160 19 d2Check = true := by decide +kernel
theorem d2Mrg_0_0 : treeBlock 0 64 d2Check = true := @treeBlock_merge 0 32 32 d2Check d2Blk_0 d2Blk_32
theorem d2Mrg_0_64 : treeBlock 64 64 d2Check = true := @treeBlock_merge 64 32 32 d2Check d2Blk_64 d2Blk_96
theorem d2Mrg_0_128 : treeBlock 128 51 d2Check = true := @treeBlock_merge 128 32 19 d2Check d2Blk_128 d2Blk_160
theorem d2Mrg_1_0 : treeBlock 0 128 d2Check = true := @treeBlock_merge 0 64 64 d2Check d2Mrg_0_0 d2Mrg_0_64
theorem d2Mrg_2_0 : treeBlock 0 179 d2Check = true := @treeBlock_merge 0 128 51 d2Check d2Mrg_1_0 d2Mrg_0_128
theorem d2Roots : dagCheckRoots d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) d2Witnesses (dagRef 179 d2States d2Moves d2Links 0) d2Stock 7 = true := d2RootAll
theorem d2Known : Known d2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Lower : Lower d2Mask d2Stock d2Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ d2Autos _ _ _ d2Known _ d2Roots d2Mrg_2_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d2Fact : Bound := (d2Mask, d2Stock, 8, d2Goal)

def d3Mask : Word := 0x5555000055550000555500005555
def d3Goal : Word := 0x5555000055400000554000004000
def d3Stock : List Word := [0x4444000044440000444400004444, 0x5050000050500000505000005050, 0x5500000055000000550000005500, 0x5555000000000000555500000000, 0x5555000055550000000000000000]
def d3Witnesses := unpackWitnesses d3Stock [7180, 269322, 531462, 805894, 1084422]
def d3Cuts : List Bound := []
def d3Chart : Option RowChart := some ⟨[14, 38, 70, 42, 44, 40, 72, 74, 76, 96, 98, 100, 6, 10, 12, 34, 36, 66, 68, 64, 8, 32, 2, 4], rfl⟩
def d3Sample : DagSample := (0x184822190884c060a04864120a0144821188844a050a04462110a0406020180804806130182c120b0144a050a8442a211188846041201028100a04426120980c46030980c0e05038180e, 33)
def d3Links : DagLinks := dagLookupLinks 0x9a8135026a04d409a8135026a04d409a8135026a04d409a8135026a04d409a0334026804cc199813302640cc41988131025e14b8196832d02580ca82948328064e0c98192052306440c88091012106400c7828e831c06360c6818c83170a2c0c5418a031306240c44187850e061a0c34086810d021a043408585090a100c1c18303040a04140027f82fe05f813e827c04f609ea0bd017982f205e20bc017782ee05dc03b807700ee01dc03b417602eb05d603ac07580eb01d603ac07580eb01d603ac07580eb01d603ac07580eb01d603ac07580eb01d603ac07580e711c42b7c36f80db11ac2b4c3670acb0d96031c4610abf0d742adc3590aaf0d5e02ac45580aa055402a805500a9055202a405402a7053e426c44b0a95051a42244420a8010f629e8139107008de09b4236026a08d2099c2300e5e08ba096c22d025808ae095812a824a2c7e58ad41484221c0308001 0xb200c580062b80315a018b231c5880e2c8ca162650ae31c5818e2bc04160650af028571942b8ca15a650ac0105698e2b007152038a60105580e2a804156050aa0285481429404152650a8028538082a00714e038a60285280e2980a14a038a40285180e29004146020a26284c0062898d12e018a10245001225589138c509400c4fb1424c0313ec689200c4f00c27406138c689000c4e31a23c03136c688e00c4db14234031340309901845b12229890e60187300c398061cc030e60187300c398062564b116c407731439804261891286529031d44814a10075312689731c4b00e2564b114c4076314398042518a5266488f31e440149f804526c6892328488082418d91e66c8e3184180e9f40451cc508d3344600822e4b114c4075314398042258a510652870244100f1f00490e668860284280e2118d90663a820364080c1ec04902650800343f80e1f8cd8fa6547c0363d8151e8030f4638790343c0141de4b0ecc4075314398041cc030e80207300c1f18c1bb0e0c52585c6202998d120c647a63028314110041ca4c0dac6a686291e0061cb100e2c5070328378140ec030746306ec3830c9616d880a4634473191c98c09cc50440106d9353631819d8a8700186c94035b1a1a8c70d20383700c344a119d908ccc483600c3349a195900c86386301c1a8060d0c60c58706192c2d310144c688c632333181318a088020c00785000c2780c17c0c09c0184d0182f012130030960304a3182e8081730e0b72585a6201298a164044b001c220082b99e114030886305633021806108c60aa6484100c2018c150030a863853c3829496145880a066c4f33227195134c989863c4b31a2518a124020918704792c23310114cd8886644332a21193104c78806342a3141f8040fa4b47b2583c62b1db138e988472c403832b1b9938d8c7c6a636343151998a0c80ac6204e3001f1780d8b804c5a01e2c009158040a8c605203828c3813c960998804a62824011118070880204387220c380fc9b87a4cc3b25a1c92c0db1b8698cc32c56186270bb108598802a66e1433309995848c9c2263e1031b0798a838c501a06e0c0330581582809c1203e0801b0380981803c0a01c0400d01806008024020100001f 15 6 12 8 1 8
def d3Data : Forest := fun i => decodeNode 8 20 0x328983289732893028923289031c8e01c8d02887028863288301c8101c800287d01c7c0107a010796347202471024706346c0186b0186a634686286601865018649343c31c3c01c3c92c3a62939634383283801038636373363762836334360103692c34620346293332933334320283201c326363131d3103631328300343001c303362f32a2f0362f02a2f31c2e0342e0282e92c2c6202c3142c0102600c23c401f6281f3281f0281fc381d9351c9401b6341b31c1b01c1b9421a6421a934196401931c1901c19c381792c1703c16030140241201010c380f92c0f6200f0110f00e0f33c0e3300c3240a31c07c380692c0662006336063320632a063260631e0631a063140600806c380592c0562005336053320532a053260531e0531a050080592d0492c0462b0462704621046200432b043270431f0431b04315043140402b040270401f0401b040130400f0400904008043180301c03c380292c0262002314020110200e0200802c3901c3801937019330192d0192c01637016330162b01627016210162001337013330132b013270131f0131b013150131401037010330102b010270101f0101b010130100f0100e0100d0100c01009010080101f00 i
def d3Tags := dagTraceTags d3Mask 33 (dagTagBases d3Stock 0x1d75e4e105d7cd8f45b69fce1da00718fe03407c7f 0xc30c0c000c3848704920d8c0ff007087a07e0785e 33) 7 d3Data
def d3States := dagTrace d3Mask d3Stock 7 d3Data
def d3MoveCert : List (DagMoveRecord 128) := []
def d3Moves := dagMoves d3MoveCert
theorem d3Autos : DagMovesOK d3Mask d3Goal 128 d3Moves := dagMovesOfCheck (by decide +kernel)
def d3Check := dagCheckNode d3Mask d3Goal d3Chart (dagKnownCloses d3Goal d3Cuts) 179 d3States d3Moves d3Links d3Sample d3Tags
def d3RootAt (token : Nat) : Bool :=
  let s := rootState d3Stock 7 token
  !dagAllowedRoot d3Witnesses s.2.1 || dagLocal d3Mask d3Goal d3Chart (dagKnownCloses d3Goal d3Cuts) s ||
  dagRef 179 d3States d3Moves d3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3RootAll : treeBlock 0 32 d3RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3Blk_0 : treeBlock 0 32 d3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3Blk_32 : treeBlock 32 32 d3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3Blk_64 : treeBlock 64 32 d3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3Blk_96 : treeBlock 96 32 d3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3Blk_128 : treeBlock 128 32 d3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3Blk_160 : treeBlock 160 19 d3Check = true := by decide +kernel
theorem d3Mrg_0_0 : treeBlock 0 64 d3Check = true := @treeBlock_merge 0 32 32 d3Check d3Blk_0 d3Blk_32
theorem d3Mrg_0_64 : treeBlock 64 64 d3Check = true := @treeBlock_merge 64 32 32 d3Check d3Blk_64 d3Blk_96
theorem d3Mrg_0_128 : treeBlock 128 51 d3Check = true := @treeBlock_merge 128 32 19 d3Check d3Blk_128 d3Blk_160
theorem d3Mrg_1_0 : treeBlock 0 128 d3Check = true := @treeBlock_merge 0 64 64 d3Check d3Mrg_0_0 d3Mrg_0_64
theorem d3Mrg_2_0 : treeBlock 0 179 d3Check = true := @treeBlock_merge 0 128 51 d3Check d3Mrg_1_0 d3Mrg_0_128
theorem d3Roots : dagCheckRoots d3Mask d3Goal d3Chart (dagKnownCloses d3Goal d3Cuts) d3Witnesses (dagRef 179 d3States d3Moves d3Links 0) d3Stock 7 = true := d3RootAll
theorem d3Known : Known d3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3Lower : Lower d3Mask d3Stock d3Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ d3Autos _ _ _ d3Known _ d3Roots d3Mrg_2_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d3Fact : Bound := (d3Mask, d3Stock, 8, d3Goal)

def d4Mask : Word := 0x555555550000000055555555
def d4Goal : Word := 0x555555400000000040404000
def d4Stock : List Word := [0x444444440000000044444444, 0x505050500000000050505050, 0x550055000000000055005500, 0x555500000000000055550000, 0x555555550000000000000000]
def d4Witnesses := unpackWitnesses d4Stock [7180, 269322, 531462, 797702, 1084422]
def d4Cuts : List Bound := []
def d4Chart : Option RowChart := some ⟨[14, 22, 70, 30, 72, 74, 76, 80, 82, 84, 88, 90, 6, 66, 68, 18, 20, 26, 28, 64, 10, 12, 24, 8], rfl⟩
def d4Sample : DagSample := (0x6130885422130844622118144a21148844a0d078381e0412080502012024160a0580c46030580c0e05038180e, 20)
def d4Links : DagLinks := dagLookupLinks 0x148b4c1 0x180c363858a0406001f 5 2 11 3 1 4
def d4Data : Forest := fun i => decodeNode 2 13 0x639628406207c i
def d4Tags := dagTraceTags d4Mask 20 (dagTagBases d4Stock 0xff39042d68a5e87f8c7f1fc7f 0x7b18000c6084e03e843d1785e 20) 5 d4Data
def d4States := dagTrace d4Mask d4Stock 5 d4Data
def d4MoveCert : List (DagMoveRecord 128) := []
def d4Moves := dagMoves d4MoveCert
theorem d4Autos : DagMovesOK d4Mask d4Goal 128 d4Moves := dagMovesOfCheck (by decide +kernel)
def d4Check := dagCheckNode d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) 4 d4States d4Moves d4Links d4Sample d4Tags
def d4RootAt (token : Nat) : Bool :=
  let s := rootState d4Stock 5 token
  !dagAllowedRoot d4Witnesses s.2.1 || dagLocal d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) s ||
  dagRef 4 d4States d4Moves d4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4RootAll : treeBlock 0 32 d4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_0 : treeBlock 0 4 d4Check = true := by decide +kernel
theorem d4Roots : dagCheckRoots d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) d4Witnesses (dagRef 4 d4States d4Moves d4Links 0) d4Stock 5 = true := d4RootAll
theorem d4Known : Known d4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Lower : Lower d4Mask d4Stock d4Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d4Autos _ _ _ d4Known _ d4Roots d4Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d4Fact : Bound := (d4Mask, d4Stock, 6, d4Goal)

def d5Mask : Word := 0x5555555555555555
def d5Goal : Word := 0x5555554040404000
def d5Stock : List Word := [0x4444444444444444, 0x5050505050505050, 0x5500550055005500, 0x5555000055550000, 0x5555555500000000]
def d5Witnesses := unpackWitnesses d5Stock [7180, 269322, 531462, 797702, 1068038]
def d5Cuts : List Bound := []
def d5Chart : Option RowChart := some ⟨[14, 22, 38, 30, 40, 42, 44, 48, 50, 52, 56, 58, 6, 34, 36, 18, 20, 26, 28, 32, 10, 12, 24, 8], rfl⟩
def d5Sample : DagSample := (0x60b04834120b0442612098142a110c8442a0d078381e040a04030100a024160a0580c26030580c0e05038180e, 20)
def d5Links : DagLinks := dagLookupLinks 0x148b4c1 0x180c363858a0406001f 5 2 11 3 1 4
def d5Data : Forest := fun i => decodeNode 2 13 0x639628406207c i
def d5Tags := dagTraceTags d5Mask 20 (dagTagBases d5Stock 0xff39042d68a5e87f8c7f1fc7f 0x7b18000c6084e03e843d1785e 20) 5 d5Data
def d5States := dagTrace d5Mask d5Stock 5 d5Data
def d5MoveCert : List (DagMoveRecord 128) := []
def d5Moves := dagMoves d5MoveCert
theorem d5Autos : DagMovesOK d5Mask d5Goal 128 d5Moves := dagMovesOfCheck (by decide +kernel)
def d5Check := dagCheckNode d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) 4 d5States d5Moves d5Links d5Sample d5Tags
def d5RootAt (token : Nat) : Bool :=
  let s := rootState d5Stock 5 token
  !dagAllowedRoot d5Witnesses s.2.1 || dagLocal d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) s ||
  dagRef 4 d5States d5Moves d5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5RootAll : treeBlock 0 32 d5RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5Blk_0 : treeBlock 0 4 d5Check = true := by decide +kernel
theorem d5Roots : dagCheckRoots d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) d5Witnesses (dagRef 4 d5States d5Moves d5Links 0) d5Stock 5 = true := d5RootAll
theorem d5Known : Known d5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5Lower : Lower d5Mask d5Stock d5Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d5Autos _ _ _ d5Known _ d5Roots d5Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d5Fact : Bound := (d5Mask, d5Stock, 6, d5Goal)

def c0Mask : Word := 0x55555555555555555555555555555555
def c0Goal : Word := 0x55555555555555405555554040404000
def c0Stock : List Word := [0x44444444444444444444444444444444, 0x50505050505050505050505050505050, 0x55005500550055005500550055005500, 0x55550000555500005555000055550000, 0x55555555000000005555555500000000, 0x55555555555555550000000000000000]
def c0Witnesses := unpackWitnesses c0Stock [7180, 269322, 531462, 797702, 1068038, 1346566]
def c0Cuts : List Bound := [d0Fact, d1Fact, d2Fact, d3Fact, d4Fact, d5Fact]
def c0Chart : Option RowChart := some ⟨[14, 22, 38, 70, 40, 42, 44, 48, 50, 52, 30, 72, 6, 34, 36, 66, 68, 26, 28, 32, 10, 12, 64, 18], rfl⟩
def c0Sample : DagSample := (0x6130182c120d0482c11098482605128142a110c8442a0d078381e041201028100c04028090582816031180c26030580c0e05038180e, 24)
def c0Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c0Data : Forest := fun i => decodeNode 1 2 0x0 i
def c0Tags := dagTraceTags c0Mask 24 (dagTagBases c0Stock 0x8208207dc71020b2c8d37d07fc30ff0ff0ff 0x3cc3000030c0c33c03f4107d0be0be 24) 8 c0Data
def c0States := dagTrace c0Mask c0Stock 8 c0Data
def c0MoveCert : List (DagMoveRecord 128) := []
def c0Moves := dagMoves c0MoveCert
theorem c0Autos : DagMovesOK c0Mask c0Goal 128 c0Moves := dagMovesOfCheck (by decide +kernel)
def c0Check := dagCheckNode c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) 0 c0States c0Moves c0Links c0Sample c0Tags
def c0RootAt (token : Nat) : Bool :=
  let s := rootState c0Stock 8 token
  !dagAllowedRoot c0Witnesses s.2.1 || dagLocal c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) s ||
  dagRef 0 c0States c0Moves c0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0RootAll : treeBlock 0 64 c0RootAt = true := by decide +kernel
theorem c0Blk_0 : treeBlock 0 0 c0Check = true := rfl
theorem c0Roots : dagCheckRoots c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) c0Witnesses (dagRef 0 c0States c0Moves c0Links 0) c0Stock 8 = true := c0RootAll
theorem c0Known : Known c0Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d5Lower) d4Lower) d3Lower) d2Lower) d1Lower) d0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Lower : Lower c0Mask c0Stock c0Goal 9 := by
  apply lowerDag (width := 128) _ _ _ _ c0Autos _ _ _ c0Known _ c0Roots c0Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c0Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c0Fact : Bound := (c0Mask, c0Stock, 9, c0Goal)

def d6Mask : Word := 0x22222222222222222222222222222222
def d6Goal : Word := 0x22222222222222202222220000000000
def d6Stock : List Word := [0x20202020202020202020202020202020, 0x22002200220022002200220022002200, 0x22220000222200002222000022220000, 0x22222222000000002222222200000000, 0x22222222222222220000000000000000]
def d6Witnesses := unpackWitnesses d6Stock [35393, 283169, 549409, 807433, 1083909]
def d6Cuts : List Bound := []
def d6Chart : Option RowChart := some ⟨[41, 45, 49, 53, 69, 73, 81, 97, 77, 57, 85, 89, 65, 37, 33, 21, 25, 29, 9, 13, 17, 5, 1, 65], rfl⟩
def d6Sample : DagSample := (0x82611291422510a8d41a4d088c48251209241249068b44a35128b40a45048a44231108a48245, 17)
def d6Links : DagLinks := dagLookupLinks 0x119 0xe3801f 3 1 10 2 1 3
def d6Data : Forest := fun i => decodeNode 1 11 0x31c83e i
def d6Tags := dagTraceTags d6Mask 17 (dagTagBases d6Stock 0x1d71194771b1102754b0f1 0x1060140331a0002310b0f0 17) 5 d6Data
def d6States := dagTrace d6Mask d6Stock 5 d6Data
def d6MoveCert : List (DagMoveRecord 128) := []
def d6Moves := dagMoves d6MoveCert
theorem d6Autos : DagMovesOK d6Mask d6Goal 128 d6Moves := dagMovesOfCheck (by decide +kernel)
def d6Check := dagCheckNode d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) 2 d6States d6Moves d6Links d6Sample d6Tags
def d6RootAt (token : Nat) : Bool :=
  let s := rootState d6Stock 5 token
  !dagAllowedRoot d6Witnesses s.2.1 || dagLocal d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) s ||
  dagRef 2 d6States d6Moves d6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6RootAll : treeBlock 0 32 d6RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6Blk_0 : treeBlock 0 2 d6Check = true := by decide +kernel
theorem d6Roots : dagCheckRoots d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) d6Witnesses (dagRef 2 d6States d6Moves d6Links 0) d6Stock 5 = true := d6RootAll
theorem d6Known : Known d6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6Lower : Lower d6Mask d6Stock d6Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d6Autos _ _ _ d6Known _ d6Roots d6Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d6Fact : Bound := (d6Mask, d6Stock, 6, d6Goal)

def d7Mask : Word := 0x88888888888888888888888888888888
def d7Goal : Word := 0x88888888888888808888888080808000
def d7Stock : List Word := [0x80808080808080808080808080808080, 0x88008800880088008800880088008800, 0x88880000888800008888000088880000, 0x88888888000000008888888800000000, 0x88888888888888880000000000000000]
def d7Witnesses := unpackWitnesses d7Stock [7691, 269831, 536071, 806407, 1084935]
def d7Cuts : List Bound := []
def d7Chart : Option RowChart := some ⟨[15, 23, 39, 43, 51, 71, 75, 83, 99, 31, 91, 59, 7, 35, 67, 27, 11, 19, 3, 7, 35, 67, 27, 11], rfl⟩
def d7Sample : DagSample := (0x364b0d8ac36530d8cc360f0d85c86631198c86470d96c363b1189c2653098cc86532192c361f0592c162b118cc462b0985c0e470389c0e170383c160f, 27)
def d7Links : DagLinks := dagLookupLinks 0xb5816b02d605ac0b5816b02d605ac0b5816b02d605ac0b5816b02d605ac0b5036906d00da00b4016802d005a00b4016802d005982b2836406c8058c1b0856006be0d781ae835b0ab40d641ac815902b00d5c1aa855406a60d4c0a9035106a00d382a6834c06960d281a48348068e0d181a28344068415041a0033f067c0cf419e813d027a04f409e813d027a04f409c89370a6a14cc299033106600cbc197032d06580cac195812b025604ac095032906500c9c1930325064a049409281250246148c0908521024204840908121023e147c08e851d023224505888711021a2420582870015fa1bf407c88f415e21bc407880f005e003c007782ef01de03b42740ae50dc2237c26e84db09b2135056904cf0d96232426384c5098a030c26102c105800b0005f04bd05780aec15d80ba05720ae405c80b9016a22d405a02b30556429c4510aa10532426014a0893051e22342430e850502220013e087b04e05994b28a850049c111c721883e147420d451a0230105e08ac4150222200308001 0x328c7194638c90106518e32407194650c93286318e320c718e020c832863814318ca18c650c532862008314c7188038c10285f00e30c0a184038c3010610082f407182020c10286000e2fc04180050c00105f8082fc0a17e020bd0285f0082f80717a020bd3285e0142ec04178038bc0105d8082ec07176020ba6285c9942bcc7170050ba634571942e58d15c650b8634568082b24d16e6387f31c5b0082d4c70fe638b40103f80e2ccc70fe638b201c5898e1fcc7160038b73285b0082d4cd168020b3328590082c4cd160020ac92c51310208c50fe010af62455994a9cc75340529101d57c9a2b8c715a038ac92c50b10204c50fe010ab62955192298c7932052a00115531a2a4ca150020a76365319b294c612003a9f01152b14290cd146020a292c50b10200c50fe010a03364f9952600d91e0549e00c4f18e2740d1380507f01c4d806268c711c0509a6294c994a5c0911a03c980124b99a2580a1260389731c4a814250071240209631c4a81a24cc71280689331c4901a244c711c068916364818ea340d9180308f0124731a234041186508b0344400e230c71140688901c4380822cc71140508831c44814220c710e0508603442814218c710a6387f31c4201a20c0a1086388331c3f98e2098a102c508292c40b10200c50fe0107f31c2cb141eb0e0e52586862a303149618a090c4029314110041fa4c0ae638430351e0149fb100fac507c3282b18e1ec0a0aac507ac3838c9619d8a8bec525462823b100a0c50440106531c3cb1a190ca0f06387701c3198e1d9900c46507531c3a00e1858a0e603072c3838c961198804e6287001e3780c888020ba6385c6283719a1b4ca0d80205b31c2d3141acd00d4650690102598c1a30e0cf258666203299b190cc8c6654623263098a0d00446601a260083061c17e4b0bcc405d3362e19916cca8b464c4a314178088b80344a0105992d2c49615d8acacc4e556212a31014ccaca464e5131f2818d93cc549c6284202b208138ec07c720364d013260078a8024480104b62825314124090918704792c2331008cc508a03c440191100410e4d484638400301d0151058a0806803f0341f0140f4070792843b31c1d0210e009072c50383341b8200d80a06a0383431c19b140c8100620683001c179940b98a05a0802c034158140a98a0538702892c13b10098c784a63a2431c1198a0880204387220c380fc9b87a4cc3b25a1c92c0db1b8698cc32c56186270bb108598802a66e1433309995848c9c2263e1031e0798e838c701a6360c3150598a0280dc120660802b0381381807c0a0360401301807808024020100001f 15 6 12 8 1 8
def d7Data : Forest := fun i => decodeNode 8 20 0x328af328ae328aa028a9328a731ca501ca40109e0109d02899010960109301c903288e0108b010886347e6347d6347c328650106533463010633285d0105d3345b0105b9345731c5701c5792c5562954634533285301053636523365262851334510105192c4f6204f3364e32a4e31c4d0344d0284d00c4762943329430124331c4131c40034400343f31c3e0343e6363c31d3c0123c6343b0103b31c3931c38028380283731c360283631c3331c3231c2e31c2d92c25620253142531c23c401f6281f3281f0281fc381d6341b31c1b01c1b6401931c1901c1901818c381792c1701e1701917334153281501015340133281301013c381192c1162011336113321132a113261131411c381092c1062010336103321032a103261092d0f92c0f62b0f6270f6210f6200f32b0f3270f31f0f31b0f3150f3140f0130f00f0f6280e6280d0240dc380c92c0c6200c01e0c0190c9350b31c0b6280a3400a0340a0280a01c0a9420931c09042096280833408040080280801c0831c0762806040060340601c06328056280404004034040280462803c380292c026200231e0231d0231c023140200802c3901c3801937019330192d0192c01637016330162b01627016210162001337013330132b013270131f0131e0131d0131c0131b013150131401037010330102b010270101f0101b010130100f01009010080101f00 i
def d7Tags := dagTraceTags d7Mask 27 (dagTagBases d7Stock 0x51e5a10533439068dd2932187a1864843f 0x1418000110181f8d9083f18380800001e 27) 7 d7Data
def d7States := dagTrace d7Mask d7Stock 7 d7Data
def d7MoveCert : List (DagMoveRecord 128) := []
def d7Moves := dagMoves d7MoveCert
theorem d7Autos : DagMovesOK d7Mask d7Goal 128 d7Moves := dagMovesOfCheck (by decide +kernel)
def d7Check := dagCheckNode d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) 203 d7States d7Moves d7Links d7Sample d7Tags
def d7RootAt (token : Nat) : Bool :=
  let s := rootState d7Stock 7 token
  !dagAllowedRoot d7Witnesses s.2.1 || dagLocal d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) s ||
  dagRef 203 d7States d7Moves d7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7RootAll : treeBlock 0 32 d7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Blk_0 : treeBlock 0 32 d7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Blk_32 : treeBlock 32 32 d7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Blk_64 : treeBlock 64 32 d7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Blk_96 : treeBlock 96 32 d7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Blk_128 : treeBlock 128 32 d7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Blk_160 : treeBlock 160 32 d7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Blk_192 : treeBlock 192 11 d7Check = true := by decide +kernel
theorem d7Mrg_0_0 : treeBlock 0 64 d7Check = true := @treeBlock_merge 0 32 32 d7Check d7Blk_0 d7Blk_32
theorem d7Mrg_0_64 : treeBlock 64 64 d7Check = true := @treeBlock_merge 64 32 32 d7Check d7Blk_64 d7Blk_96
theorem d7Mrg_0_128 : treeBlock 128 64 d7Check = true := @treeBlock_merge 128 32 32 d7Check d7Blk_128 d7Blk_160
theorem d7Mrg_1_0 : treeBlock 0 128 d7Check = true := @treeBlock_merge 0 64 64 d7Check d7Mrg_0_0 d7Mrg_0_64
theorem d7Mrg_1_128 : treeBlock 128 75 d7Check = true := @treeBlock_merge 128 64 11 d7Check d7Mrg_0_128 d7Blk_192
theorem d7Mrg_2_0 : treeBlock 0 203 d7Check = true := @treeBlock_merge 0 128 75 d7Check d7Mrg_1_0 d7Mrg_1_128
theorem d7Roots : dagCheckRoots d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) d7Witnesses (dagRef 203 d7States d7Moves d7Links 0) d7Stock 7 = true := d7RootAll
theorem d7Known : Known d7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Lower : Lower d7Mask d7Stock d7Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ d7Autos _ _ _ d7Known _ d7Roots d7Mrg_2_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d7Fact : Bound := (d7Mask, d7Stock, 8, d7Goal)

def d8Mask : Word := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def d8Goal : Word := 0xa0a0a0a0a0a0a0a0a0a0a08080808000
def d8Stock : List Word := [0x80808080808080808080808080808080, 0xa000a000a000a000a000a000a000a000, 0xa0a00000a0a00000a0a00000a0a00000, 0xa0a0a0a000000000a0a0a0a000000000, 0xa0a0a0a0a0a0a0a00000000000000000]
def d8Witnesses := unpackWitnesses d8Stock [7693, 269831, 536071, 806407, 1083909]
def d8Cuts : List Bound := []
def d8Chart : Option RowChart := some ⟨[15, 23, 39, 45, 53, 31, 61, 69, 71, 77, 85, 93, 7, 37, 21, 29, 13, 5, 7, 37, 21, 29, 13, 5], rfl⟩
def d8Sample : DagSample := (0x4a450a9543a3d1289c1a4d0a8d43a1f0391c1a2d128d44a2d0a85c0a450389c0e170383c1a0f, 17)
def d8Links : DagLinks := dagLookupLinks 0x119 0xe3801f 3 1 10 2 1 3
def d8Data : Forest := fun i => decodeNode 1 11 0x31c83e i
def d8Tags := dagTraceTags d8Mask 17 (dagTagBases d8Stock 0x1921034e433290aa86262f 0x906033080aa02020e 17) 5 d8Data
def d8States := dagTrace d8Mask d8Stock 5 d8Data
def d8MoveCert : List (DagMoveRecord 128) := []
def d8Moves := dagMoves d8MoveCert
theorem d8Autos : DagMovesOK d8Mask d8Goal 128 d8Moves := dagMovesOfCheck (by decide +kernel)
def d8Check := dagCheckNode d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) 2 d8States d8Moves d8Links d8Sample d8Tags
def d8RootAt (token : Nat) : Bool :=
  let s := rootState d8Stock 5 token
  !dagAllowedRoot d8Witnesses s.2.1 || dagLocal d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) s ||
  dagRef 2 d8States d8Moves d8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8RootAll : treeBlock 0 32 d8RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8Blk_0 : treeBlock 0 2 d8Check = true := by decide +kernel
theorem d8Roots : dagCheckRoots d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) d8Witnesses (dagRef 2 d8States d8Moves d8Links 0) d8Stock 5 = true := d8RootAll
theorem d8Known : Known d8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8Lower : Lower d8Mask d8Stock d8Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d8Autos _ _ _ d8Known _ d8Roots d8Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d8Fact : Bound := (d8Mask, d8Stock, 6, d8Goal)

def d9Mask : Word := 0xaa00aa00aa00aa00aa00aa00aa00aa
def d9Goal : Word := 0xaa00aa00aa00a000aa008000800000
def d9Stock : List Word := [0x880088008800880088008800880088, 0xa000a000a000a000a000a000a000a0, 0xaa000000aa000000aa000000aa0000, 0xaa00aa0000000000aa00aa00000000, 0xaa00aa00aa00aa0000000000000000]
def d9Witnesses := unpackWitnesses d9Stock [11797, 273939, 536071, 806407, 1083909]
def d9Cuts : List Bound := []
def d9Chart : Option RowChart := some ⟨[23, 39, 49, 51, 53, 69, 71, 81, 83, 97, 99, 85, 7, 19, 21, 35, 37, 65, 67, 17, 33, 5, 1, 3], rfl⟩
def d9Sample : DagSample := (0x2a450a9442a31129944a310a9540e452198c8653098c44663118c486452098442611291482510994c2a35128d48647089442633118cc82450391c2231108c446271289c0a450389c0e170985c2a17, 35)
def d9Links : DagLinks := dagLookupLinks 0x87021c087021c087021c087021818506140830a0c083020c083020c083020c083020c083020818106040810204081020408005fc17e05f807e01f807e01f807e01f807e01f807d05f017b05ec07b01dc47701dc07701dc07701cc47301cc07301c427101c407101c407101c407101c406f09a07680194365017875e016c3580d50454013474c05204460918044091004208ec73a04c883200c803200c803200c803200a0a28008470180001 0x600285f0286001c5f0105e6345e6285900c5800c5700c5d3305c3305b3305d92c5c6205b3145a008593285831c56034570105703056024383405500c50c384792c3e6203131a273145400d2100853628523285102850c384692c3d620373363031a26314210084f6344e31c4d01c4b6244c0302f00e4b9344a6404931c4801c47c384692c3c620363362e31a25314210084503c44334433282d01842010410302c00c400242b00c2a3183f0103ec383d92c3c62032336243143b011210083a33c39c383892c37620363143503234031330303200831c383092c2f62b2e6202d3322c32a2b31e2a314290362800827c382692c2562024314230362200e2100820c391fc381e9371d9331c92d1b92c1a637196331862b17627166211562014337133331232b113271031f0f31b0e3150d3140c0370b0360a0330902b080270701f0601b050130400f0300e02009010080001f 14 6 12 7 1 8
def d9Data : Forest := fun i => decodeNode 7 19 0xe57010aec512e4b1a3103431468010d0ca1718e2e03054048a80310806a06283c650780a0f61c1c6343463868070d0181993430c8060c70c00e18c382d258580f0a99a1432828020500c09812110101f8703a4b073100e0111c678370e064960c62018628300c860188c03018010330e024960462b08c4010cc821950431e08628100d8200404c380525809880118a020360401c08020161c81c380326e064cc0c968192c02c6e058cc0b158162702c4205880099b813330265604c9c098f8131b0262a04c50081b8103602066040ac08138101f020360404c08078100e0201204020080f80 i
def d9Tags := dagTraceTags d9Mask 35 (dagTagBases d9Stock 0x6bd7e66103976333d0d9a1ee61e5824e33f80d025a6f 0xc6444001833111c1c880cc40ff804c11e81fc25a4e 35) 7 d9Data
def d9States := dagTrace d9Mask d9Stock 7 d9Data
def d9MoveCert : List (DagMoveRecord 128) := []
def d9Moves := dagMoves d9MoveCert
theorem d9Autos : DagMovesOK d9Mask d9Goal 128 d9Moves := dagMovesOfCheck (by decide +kernel)
def d9Check := dagCheckNode d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) 97 d9States d9Moves d9Links d9Sample d9Tags
def d9RootAt (token : Nat) : Bool :=
  let s := rootState d9Stock 7 token
  !dagAllowedRoot d9Witnesses s.2.1 || dagLocal d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) s ||
  dagRef 97 d9States d9Moves d9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9RootAll : treeBlock 0 32 d9RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9Blk_0 : treeBlock 0 32 d9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9Blk_32 : treeBlock 32 32 d9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9Blk_64 : treeBlock 64 32 d9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9Blk_96 : treeBlock 96 1 d9Check = true := by decide +kernel
theorem d9Mrg_0_0 : treeBlock 0 64 d9Check = true := @treeBlock_merge 0 32 32 d9Check d9Blk_0 d9Blk_32
theorem d9Mrg_0_64 : treeBlock 64 33 d9Check = true := @treeBlock_merge 64 32 1 d9Check d9Blk_64 d9Blk_96
theorem d9Mrg_1_0 : treeBlock 0 97 d9Check = true := @treeBlock_merge 0 64 33 d9Check d9Mrg_0_0 d9Mrg_0_64
theorem d9Roots : dagCheckRoots d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) d9Witnesses (dagRef 97 d9States d9Moves d9Links 0) d9Stock 7 = true := d9RootAll
theorem d9Known : Known d9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9Lower : Lower d9Mask d9Stock d9Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ d9Autos _ _ _ d9Known _ d9Roots d9Mrg_1_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d9Fact : Bound := (d9Mask, d9Stock, 8, d9Goal)

def d10Mask : Word := 0xaaaa0000aaaa0000aaaa0000aaaa
def d10Goal : Word := 0xaaaa0000aaa00000aa8000008000
def d10Stock : List Word := [0x8888000088880000888800008888, 0xa0a00000a0a00000a0a00000a0a0, 0xaa000000aa000000aa000000aa00, 0xaaaa000000000000aaaa00000000, 0xaaaa0000aaaa0000000000000000]
def d10Witnesses := unpackWitnesses d10Stock [7693, 269835, 531975, 806407, 1083909]
def d10Cuts : List Bound := []
def d10Chart : Option RowChart := some ⟨[15, 39, 41, 43, 45, 69, 71, 73, 75, 97, 99, 77, 7, 11, 13, 35, 37, 65, 67, 9, 33, 5, 1, 3], rfl⟩
def d10Sample : DagSample := (0x1a45069241a29129944a29069340e452198c864b058a44663118a486452098442611291482490592c1a2d128b4864704924162b118ac82450391c1229108a446271289c0a450389c0e0f0583c1a0f, 35)
def d10Links : DagLinks := dagLookupLinks 0x87021c087021c087021c087021818506140830a0c083020c083020c083020c083020c083020818106040810204081020408005fc17e05f807e01f807e01f807e01f807e01f807d05f017b05ec07b01dc47701dc07701dc07701cc47301cc07301c427101c407101c407101c407101c406f09a07680194365017875e016c3580d50454013474c05204460918044091004208ec73a04c883200c803200c803200c803200a0a28008470180001 0x600285f0286001c5f0105e6345e6285900c5800c5700c5d3305c3305b3305d92c5c6205b3145a008593285831c56034570105703056024383405500c50c384792c3e6203131a273145400d2100853628523285102850c384692c3d620373363031a26314210084f6344e31c4d01c4b6244c0302f00e4b9344a6404931c4801c47c384692c3c620363362e31a25314210084503c44334433282d01842010410302c00c400242b00c2a3183f0103ec383d92c3c62032336243143b011210083a33c39c383892c37620363143503234031330303200831c383092c2f62b2e6202d3322c32a2b31e2a314290362800827c382692c2562024314230362200e2100820c391fc381e9371d9331c92d1b92c1a637196331862b17627166211562014337133331232b113271031f0f31b0e3150d3140c0370b0360a0330902b080270701f0601b050130400f0300e02009010080001f 14 6 12 7 1 8
def d10Data : Forest := fun i => decodeNode 7 19 0xe57010aec512e4b1a3103431468010d0ca1718e2e03054048a80310806a06283c650780a0f61c1c6343463868070d0181993430c8060c70c00e18c382d258580f0a99a1432828020500c09812110101f8703a4b073100e0111c678370e064960c62018628300c860188c03018010330e024960462b08c4010cc821950431e08628100d8200404c380525809880118a020360401c08020161c81c380326e064cc0c968192c02c6e058cc0b158162702c4205880099b813330265604c9c098f8131b0262a04c50081b8103602066040ac08138101f020360404c08078100e0201204020080f80 i
def d10Tags := dagTraceTags d10Mask 35 (dagTagBases d10Stock 0x6bd7e66103976333d0d9a1ee61e5824e33f80d025a6f 0xc6444001833111c1c880cc40ff804c11e81fc25a4e 35) 7 d10Data
def d10States := dagTrace d10Mask d10Stock 7 d10Data
def d10MoveCert : List (DagMoveRecord 128) := []
def d10Moves := dagMoves d10MoveCert
theorem d10Autos : DagMovesOK d10Mask d10Goal 128 d10Moves := dagMovesOfCheck (by decide +kernel)
def d10Check := dagCheckNode d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) 97 d10States d10Moves d10Links d10Sample d10Tags
def d10RootAt (token : Nat) : Bool :=
  let s := rootState d10Stock 7 token
  !dagAllowedRoot d10Witnesses s.2.1 || dagLocal d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) s ||
  dagRef 97 d10States d10Moves d10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10RootAll : treeBlock 0 32 d10RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10Blk_0 : treeBlock 0 32 d10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10Blk_32 : treeBlock 32 32 d10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10Blk_64 : treeBlock 64 32 d10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10Blk_96 : treeBlock 96 1 d10Check = true := by decide +kernel
theorem d10Mrg_0_0 : treeBlock 0 64 d10Check = true := @treeBlock_merge 0 32 32 d10Check d10Blk_0 d10Blk_32
theorem d10Mrg_0_64 : treeBlock 64 33 d10Check = true := @treeBlock_merge 64 32 1 d10Check d10Blk_64 d10Blk_96
theorem d10Mrg_1_0 : treeBlock 0 97 d10Check = true := @treeBlock_merge 0 64 33 d10Check d10Mrg_0_0 d10Mrg_0_64
theorem d10Roots : dagCheckRoots d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) d10Witnesses (dagRef 97 d10States d10Moves d10Links 0) d10Stock 7 = true := d10RootAll
theorem d10Known : Known d10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10Lower : Lower d10Mask d10Stock d10Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ d10Autos _ _ _ d10Known _ d10Roots d10Mrg_1_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d10Fact : Bound := (d10Mask, d10Stock, 8, d10Goal)

def d11Mask : Word := 0xaaaaaaaa00000000aaaaaaaa
def d11Goal : Word := 0xaaaaaaa00000000080808000
def d11Stock : List Word := [0x888888880000000088888888, 0xa0a0a0a000000000a0a0a0a0, 0xaa00aa0000000000aa00aa00, 0xaaaa000000000000aaaa0000, 0xaaaaaaaa0000000000000000]
def d11Witnesses := unpackWitnesses d11Stock [7693, 269835, 531975, 798215, 1083909]
def d11Cuts : List Bound := []
def d11Chart : Option RowChart := some ⟨[15, 23, 31, 69, 71, 73, 75, 81, 83, 77, 85, 89, 7, 65, 67, 19, 21, 27, 29, 11, 13, 17, 5, 9], rfl⟩
def d11Sample : DagSample := (0x164b2091412492194c864b0d87c3a1f0391c82512092426170a85c0a450385c0e0f0583c1a0f, 17)
def d11Links : DagLinks := dagLookupLinks 0x119 0x38a001f 3 1 11 2 1 3
def d11Data : Forest := fun i => decodeNode 1 12 0xc5103e i
def d11Tags := dagTraceTags d11Mask 17 (dagTagBases d11Stock 0x1f39016b45721d1cff3e6f 0xb18006305300c0c7b3a4e 17) 5 d11Data
def d11States := dagTrace d11Mask d11Stock 5 d11Data
def d11MoveCert : List (DagMoveRecord 128) := []
def d11Moves := dagMoves d11MoveCert
theorem d11Autos : DagMovesOK d11Mask d11Goal 128 d11Moves := dagMovesOfCheck (by decide +kernel)
def d11Check := dagCheckNode d11Mask d11Goal d11Chart (dagKnownCloses d11Goal d11Cuts) 2 d11States d11Moves d11Links d11Sample d11Tags
def d11RootAt (token : Nat) : Bool :=
  let s := rootState d11Stock 5 token
  !dagAllowedRoot d11Witnesses s.2.1 || dagLocal d11Mask d11Goal d11Chart (dagKnownCloses d11Goal d11Cuts) s ||
  dagRef 2 d11States d11Moves d11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11RootAll : treeBlock 0 32 d11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11Blk_0 : treeBlock 0 2 d11Check = true := by decide +kernel
theorem d11Roots : dagCheckRoots d11Mask d11Goal d11Chart (dagKnownCloses d11Goal d11Cuts) d11Witnesses (dagRef 2 d11States d11Moves d11Links 0) d11Stock 5 = true := d11RootAll
theorem d11Known : Known d11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11Lower : Lower d11Mask d11Stock d11Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d11Autos _ _ _ d11Known _ d11Roots d11Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d11Fact : Bound := (d11Mask, d11Stock, 6, d11Goal)

def d12Mask : Word := 0xaaaaaaaaaaaaaaaa
def d12Goal : Word := 0xaaaaaa8080808000
def d12Stock : List Word := [0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00, 0xaaaa0000aaaa0000, 0xaaaaaaaa00000000]
def d12Witnesses := unpackWitnesses d12Stock [7693, 269835, 531975, 798215, 1068551]
def d12Cuts : List Bound := []
def d12Chart : Option RowChart := some ⟨[15, 23, 39, 31, 41, 43, 45, 49, 51, 53, 57, 59, 7, 35, 37, 19, 21, 27, 29, 33, 11, 13, 25, 9], rfl⟩
def d12Sample : DagSample := (0x68b44a35128b446271289c162b118cc462b0d87c3a1f048a44231108a426170a85c0e270385c0e0f0583c1a0f, 20)
def d12Links : DagLinks := dagLookupLinks 0x148b4c1 0x180c363858a0406001f 5 2 11 3 1 4
def d12Data : Forest := fun i => decodeNode 2 13 0x639628406207c i
def d12Tags := dagTraceTags d12Mask 20 (dagTagBases d12Stock 0xff39042d68a5e87f8c7f1fc7f 0x7b18000c6084e03e843d1785e 20) 5 d12Data
def d12States := dagTrace d12Mask d12Stock 5 d12Data
def d12MoveCert : List (DagMoveRecord 128) := []
def d12Moves := dagMoves d12MoveCert
theorem d12Autos : DagMovesOK d12Mask d12Goal 128 d12Moves := dagMovesOfCheck (by decide +kernel)
def d12Check := dagCheckNode d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) 4 d12States d12Moves d12Links d12Sample d12Tags
def d12RootAt (token : Nat) : Bool :=
  let s := rootState d12Stock 5 token
  !dagAllowedRoot d12Witnesses s.2.1 || dagLocal d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) s ||
  dagRef 4 d12States d12Moves d12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12RootAll : treeBlock 0 32 d12RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12Blk_0 : treeBlock 0 4 d12Check = true := by decide +kernel
theorem d12Roots : dagCheckRoots d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) d12Witnesses (dagRef 4 d12States d12Moves d12Links 0) d12Stock 5 = true := d12RootAll
theorem d12Known : Known d12Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12Lower : Lower d12Mask d12Stock d12Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d12Autos _ _ _ d12Known _ d12Roots d12Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d12Fact : Bound := (d12Mask, d12Stock, 6, d12Goal)

def c1Mask : Word := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c1Goal : Word := 0xaaaaaaaaaaaaaaa0aaaaaa8080808000
def c1Stock : List Word := [0x88888888888888888888888888888888, 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xaaaa0000aaaa0000aaaa0000aaaa0000, 0xaaaaaaaa00000000aaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa0000000000000000]
def c1Witnesses := unpackWitnesses c1Stock [7693, 269835, 531975, 798215, 1068551, 1346053]
def c1Cuts : List Bound := [d6Fact, d7Fact, d8Fact, d9Fact, d10Fact, d11Fact, d12Fact]
def c1Chart : Option RowChart := some ⟨[15, 23, 39, 31, 41, 43, 45, 49, 51, 53, 69, 71, 7, 35, 37, 65, 67, 27, 29, 33, 11, 13, 19, 21], rfl⟩
def c1Sample : DagSample := (0x592c1a2d128d44a2d1189c4a2704924162b118cc462b0d87c3a1f0391c1229108c442290985c2a17029140e270385c0e0f0583c1a0f, 24)
def c1Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c1Data : Forest := fun i => decodeNode 1 2 0x0 i
def c1Tags := dagTraceTags c1Mask 24 (dagTagBases c1Stock 0x8208207dc71020b2c8d375077c38ff8df8df 0x3cc3000030c0c3340374187d89e89e 24) 8 c1Data
def c1States := dagTrace c1Mask c1Stock 8 c1Data
def c1MoveCert : List (DagMoveRecord 128) := []
def c1Moves := dagMoves c1MoveCert
theorem c1Autos : DagMovesOK c1Mask c1Goal 128 c1Moves := dagMovesOfCheck (by decide +kernel)
def c1Check := dagCheckNode c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) 0 c1States c1Moves c1Links c1Sample c1Tags
def c1RootAt (token : Nat) : Bool :=
  let s := rootState c1Stock 8 token
  !dagAllowedRoot c1Witnesses s.2.1 || dagLocal c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) s ||
  dagRef 0 c1States c1Moves c1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1RootAll : treeBlock 0 64 c1RootAt = true := by decide +kernel
theorem c1Blk_0 : treeBlock 0 0 c1Check = true := rfl
theorem c1Roots : dagCheckRoots c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) c1Witnesses (dagRef 0 c1States c1Moves c1Links 0) c1Stock 8 = true := c1RootAll
theorem c1Known : Known c1Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d12Lower) d11Lower) d10Lower) d9Lower) d8Lower) d7Lower) d6Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Lower : Lower c1Mask c1Stock c1Goal 9 := by
  apply lowerDag (width := 128) _ _ _ _ c1Autos _ _ _ c1Known _ c1Roots c1Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c1Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c1Fact : Bound := (c1Mask, c1Stock, 9, c1Goal)

def c2Mask : Word := 0x33333333333333333333333333333333
def c2Goal : Word := 0x33333333333333203333330000000000
def c2Stock : List Word := [0x22222222222222222222222222222222, 0x30303030303030303030303030303030, 0x33003300330033003300330033003300, 0x33330000333300003333000033330000, 0x33333333000000003333333300000000, 0x33333333333333330000000000000000]
def c2Witnesses := unpackWitnesses c2Stock [35396, 297537, 544800, 811040, 1069064, 1346053]
def c2Cuts : List Bound := []
def c2Chart : Option RowChart := some ⟨[69, 41, 44, 45, 48, 49, 52, 53, 40, 72, 73, 76, 65, 68, 36, 37, 64, 32, 33, 21, 24, 25, 28, 29], rfl⟩
def c2Sample : DagSample := (0x48600a9408048221208248209804a450a9143030061301a2d128d44a2d04924182c120d0482c041201229108c44229029141028100c04028209148845, 27)
def c2Links : DagLinks := dagLookupLinks 0xf0f0e9e1d9d8d1c9c1b29b9189736252340d01 0x11020881044081e030f01860103c1320048f638701c34081807090185b32281910030bc50380c2b140e030963a431c1c190c0485c5226280d9f040f81018003f 8 3 11 5 1 5
def c2Data : Forest := fun i => decodeNode 4 15 0x8701296390072008401c7c5098a0d8e931c20644048b148e28167c20f8406083f0 i
def c2Tags := dagTraceTags c2Mask 27 (dagTagBases c2Stock 0x3fd1111c25dddc409111070ddd500dee11819e1e3 0xf00001c10cccc418000001ccc434dee10a79e1e2 27) 6 c2Data
def c2States := dagTrace c2Mask c2Stock 6 c2Data
def c2MoveCert : List (DagMoveRecord 128) := []
def c2Moves := dagMoves c2MoveCert
theorem c2Autos : DagMovesOK c2Mask c2Goal 128 c2Moves := dagMovesOfCheck (by decide +kernel)
def c2Check := dagCheckNode c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) 18 c2States c2Moves c2Links c2Sample c2Tags
def c2RootAt (token : Nat) : Bool :=
  let s := rootState c2Stock 6 token
  !dagAllowedRoot c2Witnesses s.2.1 || dagLocal c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) s ||
  dagRef 18 c2States c2Moves c2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2RootAll : treeBlock 0 64 c2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Blk_0 : treeBlock 0 18 c2Check = true := by decide +kernel
theorem c2Roots : dagCheckRoots c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) c2Witnesses (dagRef 18 c2States c2Moves c2Links 0) c2Stock 6 = true := c2RootAll
theorem c2Known : Known c2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Lower : Lower c2Mask c2Stock c2Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ c2Autos _ _ _ c2Known _ c2Roots c2Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c2Fact : Bound := (c2Mask, c2Stock, 7, c2Goal)

def c3Mask : Word := 0xcccccccccccccccccccccccccccccccc
def c3Goal : Word := 0xccccccccccccccc0ccccccc0c0c0c000
def c3Stock : List Word := [0x88888888888888888888888888888888, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00cc00cc00cc00cc00, 0xcccc0000cccc0000cccc0000cccc0000, 0xcccccccc00000000cccccccc00000000, 0xcccccccccccccccc0000000000000000]
def c3Witnesses := unpackWitnesses c3Stock [269322, 531462, 797702, 1068038, 1346566]
def c3Cuts : List Bound := []
def c3Chart : Option RowChart := some ⟨[14, 15, 22, 23, 38, 39, 42, 43, 50, 51, 70, 71, 6, 7, 34, 35, 66, 67, 26, 27, 10, 11, 18, 19], rfl⟩
def c3Sample : DagSample := (0x866221948864a21918466209948263211898342a0d14834320d168343a0d078340e0d058846211188845209148344a090c8844a2111844260592c162b118cc462b0985c144a050a84432110a824160391c0e270385c0e0f0583c0c46030980c1603038140e, 45)
def c3Links : DagLinks := dagLookupLinks 0x8ea0475023a811d408ea0475023a811d408ea0475023a811d408ea0475023a811d408ea0475023a811d408ea0475023a811d408ea0475023a811d408ea0475023a811d018e60c730239031c418e204710238811c018de0c6e0637011b808d8146a0a35011a808d0146802338319818c8146402320119008c60c6206310118028be0c5f022f0317418ba045d022e8117408b80c5a0a2c8315c28ae0456062b0115808ac0456022a8315018a80454022a0114c18a40c5106280313c189e044e0626831301894144906248112408900c4706230311418880c430620850fc287e043d0a1e030ec18740c380a1b830d4286614300e17830b8185a0c2b0a15030a8085404290614810a4085204290214810a0184e0c27021381098184a0c24061183088184404220211010880844042106100307c183c0c1d060e0306c18340c180a0b83058182a0c1406090504418200c0f0607030341816140a060501024180e140606028300c28040c01060002ffc17fc0bfb0dfc06fdc17ec0bf505f984fc427de13ed09f602fa437cc1be409f104f7c37b81bd90dec02f6007ac13d601eb00f5027a21bd101e880f3c279a13cb09e502f28079013c801e400f1c178a13c20de100f08078013be09de04ee0476823b209d882ec0176003ac11d408e90474413a105d002e7c173a139b09cb0ae5417280b8f15c780e3427180b8a09c482e18370c038601c08adfc26f6237909bb84dc466e00b6e09b586da816d013650db280d8c26c2135f09ae06d6436ac1b5505a906d3c369a134b09a502d2416900b4705a302d08467c233a119c82ce0166e0b3509980acb046502324119104c80263e0b1d098d84c60362a1b0f198702c34161613080d8382c1816061b02058082bf835f812fa097b86bd425e80af3057902bbc35dc0aec097504ba025ca1ae3097084b8015be0adc0d6d82b6815ae1ad5096984b44259c1acb0d6406b1045860ac2056100b08058012be095e04ae4356c1ab5055906ab8455a0aac055600ab0055802ac015600ab0055802ac015582aa0355002a7055206a90054802a3055006a7045341298094b04a58052c0296014b00a58052c0296014a82a54052a0294054a00a500528028e194508a20250c1284094182a0815020a80053d8a9e814f20a78053b829dc04ee0277013b809d814ea0a7405378a9b814da0a6c05358299854c81262092e8a97404ba025c052c0896004b0025609290894024a0024f05258892c0496024a052308918048c02440920088f8247a0a39111c808d444584a290d148089444384a190d081281c940e020310fd127c493e201f100f8027c003e001ef04f7807bc03d429e610ee9276833ac21d408e904740239e09cc0ce486718338619c00cdb926d0336021ac10d19267c4336218f30c684624430631800cbe085d862e6196f10b48c59052c4116008ae0856432ae115604aa82550129e294e04a604528228c21430ca084500127e093e049f004f41278093c009e004f002702138009b824d8126a09350099844c4223c991e008e0445c522c0915048a0244c122409110487844381218110b04850242412100900207d0c3d451e808ec20758239c41c230dd106d8435071a608cf10648c314417848ab444d22219410a0883083e0e1d860e22864342a9e13c60962045182088100107040235401420002 0x22501c44a0388940711580e22501044a0388a80711a81423401c45c0508a40711b19423301046c0388d4041168142310104680208cc0411400e2300104640208c80a11900e22701c4400508c40711280823002843e0388bc0711781422f01045c0208b80411200822301c45c0208b00411000822d01c4400508b0071103122290104520208ac0410e80822a01043a0208ac0a10e80822a02843a02088c0a11480822601043e0208940411401421d01044a03889cca10e80822602843e03887cc610e80c22500c4480388900711180822332844802088d8911100821d0104440208740411101422201c4440208740411000821f0104420388800410f80822101043a0208740411081421d01044002087c0410f00e21d01c44005087c0711000821f01043c0208740410e80821e02843a020870c710e19421b33443465086cc710d18e219334430638864ca10c98e21831c430650860c710498e1e30343ac050824c70f101a1d5028410638820c710380821331c3a8050674c70e981420d31c3a4050674c70e881420531c41ec50814cd0e400821732842c0507200410799421701c41e650858070ce18e1dc034396050770c70d480e1a00103966386a0070cf80821501c42a6508500a107b142140103a065084c0d0ce80e212034422050848070d300821101c34a0208400710819420e02841e63083d8a1070081cf32841a0686740710601a20b02841803866c0410580e19a010406c687f98a10299a20a0103be668734ca0f001a20901c41063881c071041942073284092688158d0fe99420601c40b260811891019981fc31c3b66687c4c70ee01a202028402638800041009942000283fe0607f8cc0fe1941fd3303f8650724ca0f798e1fb034396050674070fa8081f40103f46527e4ca0fc0091f60113e60207e98a0fb8081f931c3f06507dc0d0fb1941f501e3e803a7cc070f931a1f032833a63871c0a0e400e1f10303b2050674c90f818c1ef02438a0387b00d0f30141eb0343ca0507b80a8f68149ea0283d203c7a0074f200e1ee0103da63879c0a0f60091eb0113d40207a4040f418e1e70343cc024794044f20081e1328388038784ca0e180e1e031c38405077cc70f180e1e20103c0c68784c70e08141e09303be060700070ef3181dc3343ba650768070ee4981db0303b20207680c0ec8141d801c3ae0207600a0ec0081d70103ae05075c040e698e1c20343ac038754040e818e1d403434403874c040e798e1d20343a203865c040e80121cf02439c6607340c0e00141ca62839866872cca0e300e1c8010396c48728c60e48121c501039064871cc60e30121c501c384c68710c70e180e1c1010385260700040e09981c032837e0506f00d0d70081bb03435a0386e80d0d600e1b70103720686d0070d98081be02a37a0526e00a0df8091b20113540206f8070df0081bd3283620386f4c70db00e1b00103740506e40a0de00f1bb01d3700386f0040dd98e1ba0123720226e0040ce98e1b70283580386dc040d918e1b603435e0206c4c70db0141b502835c0206b4c70da8091b40113540206d00a0ce98e1b30283686386cc070d91941b10343646386c00d0d780e1b131c360050674c70d78141ac0283560506b8078d680e9aa01c35c0206b4c70d60091ab01135402069cc70d201419d31c346050674c70d101419c31c3520686a00a0d399a19d31c342050670c70d301a1a5028348c68688c70d180e1a1010344648684060cf18e19902833a6386600a0ce98e1970283386386800d0cf81419e33433a6386580a0ce00619c31c3360686680a0cc99a19831c32c03865c040cb81219601832ac486564d0ca32019331c3246306498a0c89a019033431e64863d8d0c71a018b32831ec50634d00c619418a31c31cc50634cd0c5b1418c334316c50628cd06d98e0db31c2bcc504d0d009399a135040312050620070c3b141863282ba6386140a0c3b1a15c32830cc68570ca0c2b1a15b0102b52685d4c706d98e1740102e4c50498cd0c20200f30283060385c4c706d98e1700101b60385a4c706d98e16801c2cac50494cd0c10201810281d0038590c706d98e16301c2ce638602500beb1a17c3342fe6385f80a0beb121673342f8c4859ccd0bdb140f23281ce6385e8100bc81a1786242f12685dd900b999a17601c2ea6505d0040b39949733192e404a490074b899a1700102de0305bcca07818e16e0402da0685b1890b649a16b6402cc6685a8070b49941680102ce652598c64b281292301d2c866858c040b100c1623281c8638584100b001a15a92c28cc40378c506d80415d6242a666a57ccc4ac19495231d24406a5780c49901492101d2bb268570c70ad80e15a92c28ac40374c506d8041536352b2c625618a4ab19215131e26206a55c0c4978149430112acc68554ca0aa0081539362a4c6c544cd8a798d14e31929a6305400948f80e94201129ec545398a4a6b1414c33629666a528cd0a480914801128e02051a4b0a2b100dc3141b60104c58d8a23131433362846544b80d88f01514100e28001a4fc030a098f14031d27e6384f80d89e81a93c0342760544e80a49c8140db01c2700184d65009bb141363282666384740d09ae1e13231c2680784700a09131a933631264c524c4cd49819892f32925a04846c0789700912d3342580504a40709698e12b0282540384a00409618e12b0342526384a80d09498e128034244638484c709381e11c0342486384980c07700e12331c24a060388040921941170241da02048cca08b0120e101024526c4858d89019291f31d23606c4640688c00c91501823c0244758f08e31a11b01022e6684401007d81410a01c22c66843c1008101410101c232654460ca48a99411403622406a4380d08d00f0ff01d1f2038464c708682010501c1f00204618a0860201040281ee03845cc788b18e91531c22606c4440d48581a10901e21003a40c070800090fe0111ec020450c708981411262822266841c0a07e80e11031e21e63a438c708681510c0292160503ecca08518e1090341fec50420cd0838200fc01c20c63c408c747c98e10502a20805240c0a0813141013282000683fd8a07f19a0fd0401f80503ecc787d18e8f931c1f00543dc0a47b0140f59401e6c503d0ca07898e0ef0341e6c603b80a07298e0f20241e264c394c78768150f001a1dec483b8ca0768080ec0341d60503b0c707598e0db31c1d4c803a58a0731940e831c1c6068394c70741980e20281ca63839c090731930e531e1c2054390068719920e20281c20383800d06f8140e031c1be63836cc706f3140dd6281bd2583758806e18a0db0081b663836a4d06cc9a0c601c18a03030c0706100c0dac381b32583618ac6bb138d66201a2656340c9c6a98f8d431b1966283280d8648190c802a18e04c34c0786900d0c001217e01c2f802068b140cf3301a126833d900671a60cd33419865032d8a06518e0c962819063831d8a06318e0c562818803830cca0613140c1028180c502fd8a05f3140886281718702be4b04fb1509362910ec501dd8801f98a038008179260218c70350208bd03d0e206a1a40a45e6200bb628174650214c705c8140846281718702ba4b04f315092629106c501d98801f18a0380081346382dd8d04c9940b631c16a038290cd45118e89831c1680621a00a42900e8b364012e6502c8c705880e0966281600302bf0e05749607562007a6282b40785600c83800811c6382358a05599a0aa3281520202918d45098f08c31c15006219c0a42400888b62814e680298ca0528080a49361472642898d85099b07a3180920522800942880e84701113f87027a4b04eb1589c627136c40268cd84c99909832a12e64c258c503301586202712a03e25006c2800884e00d07801024f0e04949609162b120c4e23d8804719b08d33211865422cc983c98a06502b0c204e22807c4480d84601108801a0ec0204449688792c10cc5621589c42310883620104656204c9c4018f87f31b0fc62a1f4c503801586f0270c803e18006c3e00987b00f0800120e80203d3140796280f00481df0e03b4960756200726281d00783980c8380080d52821ca4f438c9a87031c0dc06018c0a837b1406e3400da0681b00a03580e06ac420d32841a18a43399486631e0ca63a190c703182105f0260bc04a1740902780f0450120c4c541858a43031405f3360bc66a174cd02e02105b0410b40801640a82c0148570280ac03c1540742a00e0539320a4c6c124ca42898e85031c09e06c1398a02682004c0340960381298c824b1504833608e654118ca02281b0446280860801080d02081404062807f8700fa4b01eb1003c31e07663a0e8c701c98a03800806fe880db0e01ac9603462a066c520c98a018b1003033705e6660b8c501682102c03e05606c0a80c81481502802604e03c0980681280902400e04601008b0e410e1c02093703f26607a4b40ec9601c637036c660698ac0cb1381862102ec40058cdc0a99981432b02664e048c7c0898f01031d01e638038c6c0698a80c31401606e0280cc0481580802700e03e01806c0280980400f0060120080200081f80003e 17 6 12 10 1 8
def c3Data : Forest := fun i => decodeNode 10 22 0x7205010810041ff0107f8071f801c7c80a1f00107a0041e001c770071db0287440a1d00107380a1ca3287200a1c700c718041c2624704041b10286880419c01066c0a19701065cca19431c648c719131c638c718b01c5f80717d3285dc041740345cc0716f01c5b8ca16b62859c041670345980716201c5840416001c57cca15d3285700715a930565891593305640a1583285580a155030550cc153330548ca1520345458a14c31c52cca14a034528ca14901e5200754801c5218d145030510c614302450c0413f31c4f80493d0114f40413d0104f0c713b0344ec0493a0114e80413a01c4d40413531c4d24c1330304cd8c1323284c64c1300304c00c12f0284bc0412c0104a4071280104a00d12701049c0d12601c49809125024490cc123030488cd121624480c6120024480c911f31847c0911f01c47cc711e01c47a4c11d330470ca11c0124580411431c4480410e31c4340490c0114300410c0104280a108012410c710101c404c70ff31c3f80a0fe0283f4040f931c3e0048f70113dc040f70343cc0a0f33343c80d0f10283c58d0f001c3c0c90ef0183b80d0e80283a0cd0e731c39cc70e50343940a0e5334390c70e402438c060e2934361900d831c3618a0d5340354cd0d56283418a0cf33433ccd0ce628334cd0cd0282f8070be6342f18d0bb6342e8100b501c2d4100a90282a6500a431c2900a0a462428d890a2628284100a10342864d09d6402740709d3282680409a3192640949933426004098328254100950342564d091640244070913282380408e329234c648d025234cd08c010230ca08a0402280d08a33121c0c487934218c708601c21a4b08463120d8a48303120d8d082328208040829362058d8813362040948162a2018a480628200cd880335200cd080012200044800102024b07e6201f98987d3361f4ca87d31e1f0c747c31c1f00d87c0351f00d07c02a1f00a47c0281f0030766281ccca073c3c1c80f0726311c58a4713351c4cc4713291c40487131c1bcc706e0341b80d06d31c1b00d06c03c1a80c0690301a0ca06732819a4d865636194c946531d1940486563c1918d0640101900786131c1818a05f31e178c745e31c178c705d0281758a05c334170c785b31d16cc705b02a16c0a45b02816cc705a034168cd059040164c785802a1600a4580281618a05732815c0d057628158cd0560401580a05631e154c745531c1540a8550291540a055940150ca05463014c0905232614406851624140ca050010140c704e31c1359004b62812ccc049024120c984731e11c068473241180a04601c118c704431c10e4b03b6200ecc503b31c0e70e03392c0cd8ac336270cd8803331f0ccc6c3301e0cc068336280c64d0306400c0d30303340c0ca0306280bcc702e6280b4c702c6280acc702a6280a4070293280a18a02702809d8a0266280958a02403d08710020628080ca0200280830e01e634070c701c01c0700c41b640068c701a01c06806019c380624b01801e06006418334058ca0160100580c415340050ca0140100524d81393204d8d81333604c09413c3804a4b01262b04989c12620048cd812332048ca812326048c501201f04806c12c380464b01162b04589c11620044cd811332044ca81132604407c1101b0464b41092c0418ac1062704188410620040cac10327040c7c1031b040c541031404004c1000f0418a00f6280380900ec380364b00d6200340780d0190364f40c935030c700c62802cd000b03402c0a00b01c02f1080a9420298a40a329028c780a31d028c700a0420298a8096290258a009336024cd409334024108090410241000902a0240a4090280240780901d024070099320218d80831d020c70080360218a00704001c0d00701c01d8c80662a018cd80632a018ca0060360198a0050400140d0050280158a004c3800e4b00362000cc780331d00cc700331400c02003f4400b0e00292c0098a8026290098a002620008cdc02333008c50020420080f8020360080c80202a0080980201e008068020120080380200800b0e401c380064dc019330064b40192c0058dc016330058ac0162700588401620004cdc01333004cac01327004c7c0131e004c740131c004c6c01315004c50010370040cc0102b00409c0101f00406c0101300403c010090040200103f0000f800 i
def c3Tags := dagTraceTags c3Mask 45 (dagTagBases c3Stock 0x3f143ed0842117518973908467d3414a42104f0535a18c441c0610ffe000000f83e0 0x3c0028c000001200813180006ff1c04200007f84318084000000007bdfe0000f83e0 45) 7 c3Data
def c3States := dagTrace c3Mask c3Stock 7 c3Data
def c3MoveCert : List (DagMoveRecord 128) := []
def c3Moves := dagMoves c3MoveCert
theorem c3Autos : DagMovesOK c3Mask c3Goal 128 c3Moves := dagMovesOfCheck (by decide +kernel)
def c3Check := dagCheckNode c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) 567 c3States c3Moves c3Links c3Sample c3Tags
def c3RootAt (token : Nat) : Bool :=
  let s := rootState c3Stock 7 token
  !dagAllowedRoot c3Witnesses s.2.1 || dagLocal c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) s ||
  dagRef 567 c3States c3Moves c3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3RootAll : treeBlock 0 64 c3RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_0 : treeBlock 0 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_32 : treeBlock 32 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_64 : treeBlock 64 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_96 : treeBlock 96 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_128 : treeBlock 128 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_160 : treeBlock 160 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_192 : treeBlock 192 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_224 : treeBlock 224 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_256 : treeBlock 256 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_288 : treeBlock 288 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_320 : treeBlock 320 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_352 : treeBlock 352 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_384 : treeBlock 384 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_416 : treeBlock 416 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_448 : treeBlock 448 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_480 : treeBlock 480 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_512 : treeBlock 512 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_544 : treeBlock 544 23 c3Check = true := by decide +kernel
theorem c3Mrg_0_0 : treeBlock 0 64 c3Check = true := @treeBlock_merge 0 32 32 c3Check c3Blk_0 c3Blk_32
theorem c3Mrg_0_64 : treeBlock 64 64 c3Check = true := @treeBlock_merge 64 32 32 c3Check c3Blk_64 c3Blk_96
theorem c3Mrg_0_128 : treeBlock 128 64 c3Check = true := @treeBlock_merge 128 32 32 c3Check c3Blk_128 c3Blk_160
theorem c3Mrg_0_192 : treeBlock 192 64 c3Check = true := @treeBlock_merge 192 32 32 c3Check c3Blk_192 c3Blk_224
theorem c3Mrg_0_256 : treeBlock 256 64 c3Check = true := @treeBlock_merge 256 32 32 c3Check c3Blk_256 c3Blk_288
theorem c3Mrg_0_320 : treeBlock 320 64 c3Check = true := @treeBlock_merge 320 32 32 c3Check c3Blk_320 c3Blk_352
theorem c3Mrg_0_384 : treeBlock 384 64 c3Check = true := @treeBlock_merge 384 32 32 c3Check c3Blk_384 c3Blk_416
theorem c3Mrg_0_448 : treeBlock 448 64 c3Check = true := @treeBlock_merge 448 32 32 c3Check c3Blk_448 c3Blk_480
theorem c3Mrg_0_512 : treeBlock 512 55 c3Check = true := @treeBlock_merge 512 32 23 c3Check c3Blk_512 c3Blk_544
theorem c3Mrg_1_0 : treeBlock 0 128 c3Check = true := @treeBlock_merge 0 64 64 c3Check c3Mrg_0_0 c3Mrg_0_64
theorem c3Mrg_1_128 : treeBlock 128 128 c3Check = true := @treeBlock_merge 128 64 64 c3Check c3Mrg_0_128 c3Mrg_0_192
theorem c3Mrg_1_256 : treeBlock 256 128 c3Check = true := @treeBlock_merge 256 64 64 c3Check c3Mrg_0_256 c3Mrg_0_320
theorem c3Mrg_1_384 : treeBlock 384 128 c3Check = true := @treeBlock_merge 384 64 64 c3Check c3Mrg_0_384 c3Mrg_0_448
theorem c3Mrg_2_0 : treeBlock 0 256 c3Check = true := @treeBlock_merge 0 128 128 c3Check c3Mrg_1_0 c3Mrg_1_128
theorem c3Mrg_2_256 : treeBlock 256 256 c3Check = true := @treeBlock_merge 256 128 128 c3Check c3Mrg_1_256 c3Mrg_1_384
theorem c3Mrg_3_0 : treeBlock 0 512 c3Check = true := @treeBlock_merge 0 256 256 c3Check c3Mrg_2_0 c3Mrg_2_256
theorem c3Mrg_4_0 : treeBlock 0 567 c3Check = true := @treeBlock_merge 0 512 55 c3Check c3Mrg_3_0 c3Mrg_0_512
theorem c3Roots : dagCheckRoots c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) c3Witnesses (dagRef 567 c3States c3Moves c3Links 0) c3Stock 7 = true := c3RootAll
theorem c3Known : Known c3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Lower : Lower c3Mask c3Stock c3Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ c3Autos _ _ _ c3Known _ c3Roots c3Mrg_4_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c3Fact : Bound := (c3Mask, c3Stock, 8, c3Goal)

def d13Mask : Word := 0x30303030303030303030303030303030
def d13Goal : Word := 0x30303030303030203030300000000000
def d13Stock : List Word := [0x20202020202020202020202020202020, 0x30003000300030003000300030003000, 0x30300000303000003030000030300000, 0x30303030000000003030303000000000, 0x30303030303030300000000000000000]
def d13Witnesses := unpackWitnesses d13Stock [35396, 284708, 550948, 808972, 1083909]
def d13Cuts : List Bound := []
def d13Chart : Option RowChart := some ⟨[44, 45, 52, 53, 69, 76, 84, 100, 77, 60, 85, 92, 68, 37, 36, 21, 28, 29, 12, 13, 20, 5, 4, 68], rfl⟩
def d13Sample : DagSample := (0x88641291428540a8d41a4d0a0d0885422130184c068b44a35128b40a45060b04834120b08845, 17)
def d13Links : DagLinks := dagLookupLinks 0x119 0xe3801f 3 1 10 2 1 3
def d13Data : Forest := fun i => decodeNode 1 11 0x31c83e i
def d13Tags := dagTraceTags d13Mask 17 (dagTagBases d13Stock 0x1d71194771b1102754b0f1 0x1060140331a0002310b0f0 17) 5 d13Data
def d13States := dagTrace d13Mask d13Stock 5 d13Data
def d13MoveCert : List (DagMoveRecord 128) := []
def d13Moves := dagMoves d13MoveCert
theorem d13Autos : DagMovesOK d13Mask d13Goal 128 d13Moves := dagMovesOfCheck (by decide +kernel)
def d13Check := dagCheckNode d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) 2 d13States d13Moves d13Links d13Sample d13Tags
def d13RootAt (token : Nat) : Bool :=
  let s := rootState d13Stock 5 token
  !dagAllowedRoot d13Witnesses s.2.1 || dagLocal d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) s ||
  dagRef 2 d13States d13Moves d13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13RootAll : treeBlock 0 32 d13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13Blk_0 : treeBlock 0 2 d13Check = true := by decide +kernel
theorem d13Roots : dagCheckRoots d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) d13Witnesses (dagRef 2 d13States d13Moves d13Links 0) d13Stock 5 = true := d13RootAll
theorem d13Known : Known d13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13Lower : Lower d13Mask d13Stock d13Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d13Autos _ _ _ d13Known _ d13Roots d13Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d13Fact : Bound := (d13Mask, d13Stock, 6, d13Goal)

def d14Mask : Word := 0xf000f000f000f000f000f000f000f0
def d14Goal : Word := 0xf000f000f000e000f000c000c00000
def d14Stock : List Word := [0xa000a000a000a000a000a000a000a0, 0xc000c000c000c000c000c000c000c0, 0xf0000000f0000000f0000000f00000, 0xf000f00000000000f000f000000000, 0xf000f000f000f00000000000000000]
def d14Witnesses := unpackWitnesses d14Stock [35396, 273428, 535558, 805894, 1083909]
def d14Cuts : List Bound := []
def d14Chart : Option RowChart := some ⟨[22, 23, 38, 39, 52, 53, 69, 70, 84, 100, 85, 71, 68, 7, 20, 21, 36, 37, 6, 5, 4, 68, 7, 20], rfl⟩
def d14Sample : DagSample := (0xa9140e45039180e26129940e160a9542a162219048641291488542211828540a8d44a351289c0e470a0d04834120980c460389c0e170a85c0a45030980c160a0588845, 30)
def d14Links : DagLinks := dagLookupLinks 0x22e045c08b8117022e045c08b8117022e045c08b8117022e045c08b8117022e045c08b8117022e045c08b8117022e045c08b8117022e045c08b8116062a0c54089851206220c44087850e061a0c34085850b02160428185010a02140428085010a02120c2018401080210041c18303040a060c08181010202040408081010106000bfc17f80ff01fe03f817e82fc05f413e417c02f801ee0bd817a82f405e413c417802f001e003c007800f001e003c007800f001da1bac27484e709ce039427088e101be136c46d80d909aa235406a80d111a2033c26780cf019e033c06780cf0196232c06580c90992032406480c90192032406480c5118a031406280c30986030c06180c30186030c06180c30186030c06084b8256432bc35684a4253c326c34a0e90111c121493f8c7c0cea39c44350e6610c8116c92d80580c9471280201440008000d8a1b0036005850b00160023240310001 0x2d0ca166650b431c5980e2c8ca162050b231c588082c00a15e050b001c5780824c0a15cc508f01c5731a2b98d15ac68ac31c56b142b0ca156650a831c458082accd14e638ab6345519a2a4c7154650a93285419a29cca150668a73285319a294ca14c638a531c5219a27cca1326389e3284c18e288ca12e638a13284e18e28007136020a492c51b10288c5142010a00284d00827e4b13cc409d3144e00426c0a1340389992c4c31025cc512c0109263449b14254ca12805093630493122458a11c6688f31c4800e23ccc11c6488d3284618e2280d1160208b03045012150cf11202082c383a49616d8808c66c3e32a1a98f0acc5110022230084031a9ed8a4e266a6b3294381e10c0a10cc508532842014108cd10601882c3839c96169880a66643d32a1a18f0a8c510201a230084049a9e98a8e066a6431d3f81e0e4070fcc687d31c3e00e1ee508f4c84796243519498cc7476068330123cc9a1e1900ee6387601c1c1941d4030e98707392c2cb10148cc8826543231e1498a1c803446010719353831a9a4ca8c463c6f03c168081b8cd0da6506c01035ca11a98a4d2684683243098f0c00d06e03c68634339a0198ca0ca0206464231b1b188d08c266c603182001b0bc0a0c0c505f3402f19a174040586385c00c2de1c16a4b0b2c40513321f9950d8c78506285800d1180415c0d0ac0505501c2a61c14e4b0a4c40513142801513c0a49c0504d01e2600e92c07094024490112400811c0208d870459322249610d8d884c403b3292098a0c00a4800263f0081f61c0f64b078c643b62a1d3100e4cd8706283702b1780e8d80206b8703492c19b158c9880626643032a1798f0b8c505a06c2c00815e1c0aa4b052c4028314138190980a84a03c240121180408b0e443870209370fc9987a4b43b2581c6370db198698ac32c4e186210bb10058cdc2a6661432b09993848c7c22636103150798a0380dc1a0660c032058158280a81204e0801f0380f01806c0a0260401201807808024020100001f 15 6 12 8 1 8
def d14Data : Forest := fun i => decodeNode 8 20 0x31c9301c9331c8f0108f01c8b0108b6347b62879328786346a3286832867334633286231c6031c5f92c4f6204f3144f0084f0284d92c4c6204c3144c0084c0284a01c4a92c49620493144900849328460284663044624446283d01c3d3303a3243a3283231c320302e0242e010230112203c2162820328200282000c1fc381e00d1e9351d03c1d6341c31c1c01c1c9421b6421b9341a6401a31c1a01c1a00c19c381892c1800d18935176351703c1733416328160101694215629153421563414340143281401014642136361334213336136281234012334120101200c11c381092c106201000d100340e0280e01c0ec380d92c0d6200d3140d02a0d0290d0280d01e0d01d0d01c0d0120d0110d0100d0080dc380b9320b92c0b6360b6200b3140b0130b0080bc380892c086320862a0862008336083140802b0800808c380592c0562b05620053320532a0531e05314050360500805c380292c0262002314020320202a0201e020120200802c3901c3801937019330192d0192c01637016330162b01627016210162001337013330132b013270131f0131b01315013140103701033010320102b0102a010270101f0101e0101b01013010120100f01009010080101f00 i
def d14Tags := dagTraceTags d14Mask 30 (dagTagBases d14Stock 0x3abf111118c3ba201c5cc663508cfbb288f0f1 0x260001086198020c1882274004733fc8f0f0 30) 7 d14Data
def d14States := dagTrace d14Mask d14Stock 7 d14Data
def d14MoveCert : List (DagMoveRecord 128) := []
def d14Moves := dagMoves d14MoveCert
theorem d14Autos : DagMovesOK d14Mask d14Goal 128 d14Moves := dagMovesOfCheck (by decide +kernel)
def d14Check := dagCheckNode d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) 181 d14States d14Moves d14Links d14Sample d14Tags
def d14RootAt (token : Nat) : Bool :=
  let s := rootState d14Stock 7 token
  !dagAllowedRoot d14Witnesses s.2.1 || dagLocal d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) s ||
  dagRef 181 d14States d14Moves d14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14RootAll : treeBlock 0 32 d14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14Blk_0 : treeBlock 0 32 d14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14Blk_32 : treeBlock 32 32 d14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14Blk_64 : treeBlock 64 32 d14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14Blk_96 : treeBlock 96 32 d14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14Blk_128 : treeBlock 128 32 d14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14Blk_160 : treeBlock 160 21 d14Check = true := by decide +kernel
theorem d14Mrg_0_0 : treeBlock 0 64 d14Check = true := @treeBlock_merge 0 32 32 d14Check d14Blk_0 d14Blk_32
theorem d14Mrg_0_64 : treeBlock 64 64 d14Check = true := @treeBlock_merge 64 32 32 d14Check d14Blk_64 d14Blk_96
theorem d14Mrg_0_128 : treeBlock 128 53 d14Check = true := @treeBlock_merge 128 32 21 d14Check d14Blk_128 d14Blk_160
theorem d14Mrg_1_0 : treeBlock 0 128 d14Check = true := @treeBlock_merge 0 64 64 d14Check d14Mrg_0_0 d14Mrg_0_64
theorem d14Mrg_2_0 : treeBlock 0 181 d14Check = true := @treeBlock_merge 0 128 53 d14Check d14Mrg_1_0 d14Mrg_0_128
theorem d14Roots : dagCheckRoots d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) d14Witnesses (dagRef 181 d14States d14Moves d14Links 0) d14Stock 7 = true := d14RootAll
theorem d14Known : Known d14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14Lower : Lower d14Mask d14Stock d14Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ d14Autos _ _ _ d14Known _ d14Roots d14Mrg_2_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d14Fact : Bound := (d14Mask, d14Stock, 8, d14Goal)

def d15Mask : Word := 0xf0f00000f0f00000f0f00000f0f0
def d15Goal : Word := 0xf0f00000f0e00000f0c00000c000
def d15Stock : List Word := [0xa0a00000a0a00000a0a00000a0a0, 0xc0c00000c0c00000c0c00000c0c0, 0xf0000000f0000000f0000000f000, 0xf0f0000000000000f0f000000000, 0xf0f00000f0f00000000000000000]
def d15Witnesses := unpackWitnesses d15Stock [35396, 269324, 531462, 805894, 1083909]
def d15Cuts : List Bound := []
def d15Chart : Option RowChart := some ⟨[14, 15, 38, 39, 44, 45, 69, 70, 76, 100, 77, 71, 68, 7, 12, 13, 36, 37, 6, 5, 4, 68, 7, 12], rfl⟩
def d15Sample : DagSample := (0x69140e45039180e26129940e0e069341a0e22190486412914884c22118184c068b44a2d1289c0e47060b0482c120980c460389c0e0f0683c0a45030980c0e060388845, 30)
def d15Links : DagLinks := dagLookupLinks 0x22e045c08b8117022e045c08b8117022e045c08b8117022e045c08b8117022e045c08b8117022e045c08b8117022e045c08b8117022e045c08b8116062a0c54089851206220c44087850e061a0c34085850b02160428185010a02140428085010a02120c2018401080210041c18303040a060c08181010202040408081010106000bfc17f80ff01fe03f817e82fc05f413e417c02f801ee0bd817a82f405e413c417802f001e003c007800f001e003c007800f001da1bac27484e709ce039427088e101be136c46d80d909aa235406a80d111a2033c26780cf019e033c06780cf0196232c06580c90992032406480c90192032406480c5118a031406280c30986030c06180c30186030c06180c30186030c06084b8256432bc35684a4253c326c34a0e90111c121493f8c7c0cea39c44350e6610c8116c92d80580c9471280201440008000d8a1b0036005850b00160023240310001 0x2d0ca166650b431c5980e2c8ca162050b231c588082c00a15e050b001c5780824c0a15cc508f01c5731a2b98d15ac68ac31c56b142b0ca156650a831c458082accd14e638ab6345519a2a4c7154650a93285419a29cca150668a73285319a294ca14c638a531c5219a27cca1326389e3284c18e288ca12e638a13284e18e28007136020a492c51b10288c5142010a00284d00827e4b13cc409d3144e00426c0a1340389992c4c31025cc512c0109263449b14254ca12805093630493122458a11c6688f31c4800e23ccc11c6488d3284618e2280d1160208b03045012150cf11202082c383a49616d8808c66c3e32a1a98f0acc5110022230084031a9ed8a4e266a6b3294381e10c0a10cc508532842014108cd10601882c3839c96169880a66643d32a1a18f0a8c510201a230084049a9e98a8e066a6431d3f81e0e4070fcc687d31c3e00e1ee508f4c84796243519498cc7476068330123cc9a1e1900ee6387601c1c1941d4030e98707392c2cb10148cc8826543231e1498a1c803446010719353831a9a4ca8c463c6f03c168081b8cd0da6506c01035ca11a98a4d2684683243098f0c00d06e03c68634339a0198ca0ca0206464231b1b188d08c266c603182001b0bc0a0c0c505f3402f19a174040586385c00c2de1c16a4b0b2c40513321f9950d8c78506285800d1180415c0d0ac0505501c2a61c14e4b0a4c40513142801513c0a49c0504d01e2600e92c07094024490112400811c0208d870459322249610d8d884c403b3292098a0c00a4800263f0081f61c0f64b078c643b62a1d3100e4cd8706283702b1780e8d80206b8703492c19b158c9880626643032a1798f0b8c505a06c2c00815e1c0aa4b052c4028314138190980a84a03c240121180408b0e443870209370fc9987a4b43b2581c6370db198698ac32c4e186210bb10058cdc2a6661432b09993848c7c22636103150798a0380dc1a0660c032058158280a81204e0801f0380f01806c0a0260401201807808024020100001f 15 6 12 8 1 8
def d15Data : Forest := fun i => decodeNode 8 20 0x31c9301c9331c8f0108f01c8b0108b6347b62879328786346a3286832867334633286231c6031c5f92c4f6204f3144f0084f0284d92c4c6204c3144c0084c0284a01c4a92c49620493144900849328460284663044624446283d01c3d3303a3243a3283231c320302e0242e010230112203c2162820328200282000c1fc381e00d1e9351d03c1d6341c31c1c01c1c9421b6421b9341a6401a31c1a01c1a00c19c381892c1800d18935176351703c1733416328160101694215629153421563414340143281401014642136361334213336136281234012334120101200c11c381092c106201000d100340e0280e01c0ec380d92c0d6200d3140d02a0d0290d0280d01e0d01d0d01c0d0120d0110d0100d0080dc380b9320b92c0b6360b6200b3140b0130b0080bc380892c086320862a0862008336083140802b0800808c380592c0562b05620053320532a0531e05314050360500805c380292c0262002314020320202a0201e020120200802c3901c3801937019330192d0192c01637016330162b01627016210162001337013330132b013270131f0131b01315013140103701033010320102b0102a010270101f0101e0101b01013010120100f01009010080101f00 i
def d15Tags := dagTraceTags d15Mask 30 (dagTagBases d15Stock 0x3abf111118c3ba201c5cc663508cfbb288f0f1 0x260001086198020c1882274004733fc8f0f0 30) 7 d15Data
def d15States := dagTrace d15Mask d15Stock 7 d15Data
def d15MoveCert : List (DagMoveRecord 128) := []
def d15Moves := dagMoves d15MoveCert
theorem d15Autos : DagMovesOK d15Mask d15Goal 128 d15Moves := dagMovesOfCheck (by decide +kernel)
def d15Check := dagCheckNode d15Mask d15Goal d15Chart (dagKnownCloses d15Goal d15Cuts) 181 d15States d15Moves d15Links d15Sample d15Tags
def d15RootAt (token : Nat) : Bool :=
  let s := rootState d15Stock 7 token
  !dagAllowedRoot d15Witnesses s.2.1 || dagLocal d15Mask d15Goal d15Chart (dagKnownCloses d15Goal d15Cuts) s ||
  dagRef 181 d15States d15Moves d15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15RootAll : treeBlock 0 32 d15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15Blk_0 : treeBlock 0 32 d15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15Blk_32 : treeBlock 32 32 d15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15Blk_64 : treeBlock 64 32 d15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15Blk_96 : treeBlock 96 32 d15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15Blk_128 : treeBlock 128 32 d15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15Blk_160 : treeBlock 160 21 d15Check = true := by decide +kernel
theorem d15Mrg_0_0 : treeBlock 0 64 d15Check = true := @treeBlock_merge 0 32 32 d15Check d15Blk_0 d15Blk_32
theorem d15Mrg_0_64 : treeBlock 64 64 d15Check = true := @treeBlock_merge 64 32 32 d15Check d15Blk_64 d15Blk_96
theorem d15Mrg_0_128 : treeBlock 128 53 d15Check = true := @treeBlock_merge 128 32 21 d15Check d15Blk_128 d15Blk_160
theorem d15Mrg_1_0 : treeBlock 0 128 d15Check = true := @treeBlock_merge 0 64 64 d15Check d15Mrg_0_0 d15Mrg_0_64
theorem d15Mrg_2_0 : treeBlock 0 181 d15Check = true := @treeBlock_merge 0 128 53 d15Check d15Mrg_1_0 d15Mrg_0_128
theorem d15Roots : dagCheckRoots d15Mask d15Goal d15Chart (dagKnownCloses d15Goal d15Cuts) d15Witnesses (dagRef 181 d15States d15Moves d15Links 0) d15Stock 7 = true := d15RootAll
theorem d15Known : Known d15Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15Lower : Lower d15Mask d15Stock d15Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ d15Autos _ _ _ d15Known _ d15Roots d15Mrg_2_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d15Fact : Bound := (d15Mask, d15Stock, 8, d15Goal)

def d16Mask : Word := 0xf0f0f0f000000000f0f0f0f0
def d16Goal : Word := 0xf0f0f0e000000000c0c0c000
def d16Stock : List Word := [0xa0a0a0a000000000a0a0a0a0, 0xc0c0c0c000000000c0c0c0c0, 0xf000f00000000000f000f000, 0xf0f0000000000000f0f00000, 0xf0f0f0f00000000000000000]
def d16Witnesses := unpackWitnesses d16Stock [35396, 269324, 531462, 797702, 1083909]
def d16Cuts : List Bound := []
def d16Chart : Option RowChart := some ⟨[14, 15, 22, 23, 69, 70, 76, 84, 71, 30, 77, 31, 68, 7, 6, 13, 20, 21, 28, 29, 12, 5, 4, 68], rfl⟩
def d16Sample : DagSample := (0x22118184c0a85c0e4722150884c0a0580c460385c0e0f0683c0a45030580c0e060388845, 16)
def d16Links : DagLinks := dagLookupLinks 0x119 0x38a001f 3 1 11 2 1 3
def d16Data : Forest := fun i => decodeNode 1 12 0xc5103e i
def d16Tags := dagTraceTags d16Mask 16 (dagTagBases d16Stock 0xdd112a884466b3ee30f1 0x8c012200402211cc30f0 16) 5 d16Data
def d16States := dagTrace d16Mask d16Stock 5 d16Data
def d16MoveCert : List (DagMoveRecord 128) := []
def d16Moves := dagMoves d16MoveCert
theorem d16Autos : DagMovesOK d16Mask d16Goal 128 d16Moves := dagMovesOfCheck (by decide +kernel)
def d16Check := dagCheckNode d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) 2 d16States d16Moves d16Links d16Sample d16Tags
def d16RootAt (token : Nat) : Bool :=
  let s := rootState d16Stock 5 token
  !dagAllowedRoot d16Witnesses s.2.1 || dagLocal d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) s ||
  dagRef 2 d16States d16Moves d16Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16RootAll : treeBlock 0 32 d16RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16Blk_0 : treeBlock 0 2 d16Check = true := by decide +kernel
theorem d16Roots : dagCheckRoots d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) d16Witnesses (dagRef 2 d16States d16Moves d16Links 0) d16Stock 5 = true := d16RootAll
theorem d16Known : Known d16Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16Lower : Lower d16Mask d16Stock d16Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d16Autos _ _ _ d16Known _ d16Roots d16Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d16Fact : Bound := (d16Mask, d16Stock, 6, d16Goal)

def c4Mask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c4Goal : Word := 0xf0f0f0f0f0f0f0e0f0f0f0c0c0c0c000
def c4Stock : List Word := [0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xf000f000f000f000f000f000f000f000, 0xf0f00000f0f00000f0f00000f0f00000, 0xf0f0f0f000000000f0f0f0f000000000, 0xf0f0f0f0f0f0f0f00000000000000000]
def c4Witnesses := unpackWitnesses c4Stock [35396, 269324, 531462, 797702, 1068038, 1346053]
def c4Cuts : List Bound := [d1Fact, d8Fact, d13Fact, d14Fact, d15Fact, d16Fact]
def c4Chart : Option RowChart := some ⟨[14, 15, 22, 23, 38, 39, 44, 45, 52, 53, 69, 70, 68, 7, 36, 37, 6, 21, 28, 29, 12, 13, 20, 5], rfl⟩
def c4Sample : DagSample := (0x184c068b44a35128b42a170391c182c120d0482c0a0580c460389c0e170383c1a0f029140c26030580c0e060388845, 21)
def c4Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c4Data : Forest := fun i => decodeNode 1 2 0x0 i
def c4Tags := dagTraceTags c4Mask 21 (dagTagBases c4Stock 0x210842e72102948469431831fbcf83e1 0x2630000840061010810f38f83e0 21) 8 c4Data
def c4States := dagTrace c4Mask c4Stock 8 c4Data
def c4MoveCert : List (DagMoveRecord 128) := []
def c4Moves := dagMoves c4MoveCert
theorem c4Autos : DagMovesOK c4Mask c4Goal 128 c4Moves := dagMovesOfCheck (by decide +kernel)
def c4Check := dagCheckNode c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) 0 c4States c4Moves c4Links c4Sample c4Tags
def c4RootAt (token : Nat) : Bool :=
  let s := rootState c4Stock 8 token
  !dagAllowedRoot c4Witnesses s.2.1 || dagLocal c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) s ||
  dagRef 0 c4States c4Moves c4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4RootAll : treeBlock 0 64 c4RootAt = true := by decide +kernel
theorem c4Blk_0 : treeBlock 0 0 c4Check = true := rfl
theorem c4Roots : dagCheckRoots c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) c4Witnesses (dagRef 0 c4States c4Moves c4Links 0) c4Stock 8 = true := c4RootAll
theorem c4Known : Known c4Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d16Lower) d15Lower) d14Lower) d13Lower) d8Lower) d1Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Lower : Lower c4Mask c4Stock c4Goal 9 := by
  apply lowerDag (width := 128) _ _ _ _ c4Autos _ _ _ c4Known _ c4Roots c4Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c4Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c4Fact : Bound := (c4Mask, c4Stock, 9, c4Goal)

def d17Mask : Word := 0x330033003300330033003300330033
def d17Goal : Word := 0x330033003300200033000000000000
def d17Stock : List Word := [0x220022002200220022002200220022, 0x300030003000300030003000300030, 0x330000003300000033000000330000, 0x330033000000000033003300000000, 0x330033003300330000000000000000]
def d17Witnesses := unpackWitnesses d17Stock [35396, 297537, 548896, 811024, 1083909]
def d17Cuts : List Bound := []
def d17Chart : Option RowChart := some ⟨[69, 49, 52, 53, 48, 80, 81, 84, 96, 97, 100, 85, 65, 68, 20, 21, 32, 33, 36, 37, 64, 16, 17, 5], rfl⟩
def d17Sample : DagSample := (0x82601291480500a1502a35128d422510a0d04834081402231108c40a45080c04030209148845, 17)
def d17Links : DagLinks := dagLookupLinks 0x119 0x2c1f 3 1 5 2 1 3
def d17Data : Forest := fun i => decodeNode 1 6 0x67e i
def d17Tags := dagTraceTags d17Mask 17 (dagTagBases d17Stock 0x1e4938db61ffb176269c73 0x1400344920db2176239c72 17) 5 d17Data
def d17States := dagTrace d17Mask d17Stock 5 d17Data
def d17MoveCert : List (DagMoveRecord 128) := []
def d17Moves := dagMoves d17MoveCert
theorem d17Autos : DagMovesOK d17Mask d17Goal 128 d17Moves := dagMovesOfCheck (by decide +kernel)
def d17Check := dagCheckNode d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) 2 d17States d17Moves d17Links d17Sample d17Tags
def d17RootAt (token : Nat) : Bool :=
  let s := rootState d17Stock 5 token
  !dagAllowedRoot d17Witnesses s.2.1 || dagLocal d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) s ||
  dagRef 2 d17States d17Moves d17Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17RootAll : treeBlock 0 32 d17RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17Blk_0 : treeBlock 0 2 d17Check = true := by decide +kernel
theorem d17Roots : dagCheckRoots d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) d17Witnesses (dagRef 2 d17States d17Moves d17Links 0) d17Stock 5 = true := d17RootAll
theorem d17Known : Known d17Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17Lower : Lower d17Mask d17Stock d17Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d17Autos _ _ _ d17Known _ d17Roots d17Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d17Fact : Bound := (d17Mask, d17Stock, 6, d17Goal)

def d18Mask : Word := 0xcc00cc00cc00cc00cc00cc00cc00cc
def d18Goal : Word := 0xcc00cc00cc00c000cc00c000c00000
def d18Stock : List Word := [0x880088008800880088008800880088, 0xc000c000c000c000c000c000c000c0, 0xcc000000cc000000cc000000cc0000, 0xcc00cc0000000000cc00cc00000000, 0xcc00cc00cc00cc0000000000000000]
def d18Witnesses := unpackWitnesses d18Stock [273426, 535558, 805894, 1084422]
def d18Cuts : List Bound := []
def d18Chart : Option RowChart := some ⟨[22, 23, 38, 39, 50, 51, 70, 71, 82, 83, 98, 99, 6, 7, 18, 19, 34, 35, 66, 67, 2, 3, 6, 7], rfl⟩
def d18Sample : DagSample := (0x2198886522191846622118844622114884460994c2633118cc4627091482432110c844260391c0e270385c2617031180c26030582416, 24)
def d18Links : DagLinks := dagLookupLinks 0x10e087043821c10e087043821c10e087043821c10e087043821c10a2840c1860c10418013f85f82fa17c0bd09e42f017803c01dc2ec17413985c82e21700b785b44d816b0b505a42d01670b289902c6163031818c0c6063031818c0c6063031818c0c6063031818c0c6063031817c8b45571ab814c89c54b1a3150c68603f21d14dc66452f195149c64e02320b340a8002 0x5731c5601c57328563285331c5531c540105532854028533285332852328510105231c5101c4e01c4b0105001c4f010500284f0284e0284a0104e3284d0284c0104d01c4c01c4b0284a01c4b0284a01c490284801c49010480104492c3a620263142300847624433293f31d380293301d479344631c4501c4492c39620253142300843629423243e31e370292d0114263441328400103f6363e3363d3183201d2c0113d6283c3343b0103a92c3962024314230083862937329360243101e2b01236334350283401c336363231d31036300182a012303282f0342e01c2d3362c32a2b0362a02a2900c2931c28034270282692c25620243142300822c382192c206201f3141e0361d0321c02a1b0261a01e1901a180121700e160081592d1492c1362b1262711621106200f32b0e3270d31f0c31b0b3150a3140902b080270701f0601b050130400f03009020080101f0001e 13 5 12 7 1 7
def d18Data : Forest := fun i => decodeNode 7 19 0x3288e65118ca21014413287e638f4071e014360286a650c8071800e2f02858038ac041480828934266384c0709c961162920c683cca078080f6361c66c398a0699a0d0101b2582d8805b148a32914668240a0480e096361063a200d84194070340e0381ccd83195060360c05418c70281a050280b2580d880198a03008078700a4b01310023140406c080c81015020260403c0806810090200e040100a4b40c960162b02c4e058840b100132b0264e04c7c098d8131502628040ac08138101f020360404c080781009020100407c000f00 i
def d18Tags := dagTraceTags d18Mask 24 (dagTagBases d18Stock 0xff88889c774442ee332111ff00f0f0 0xeb000014330000cc110000eef0f0f0 24) 6 d18Data
def d18States := dagTrace d18Mask d18Stock 6 d18Data
def d18MoveCert : List (DagMoveRecord 128) := []
def d18Moves := dagMoves d18MoveCert
theorem d18Autos : DagMovesOK d18Mask d18Goal 128 d18Moves := dagMovesOfCheck (by decide +kernel)
def d18Check := dagCheckNode d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) 88 d18States d18Moves d18Links d18Sample d18Tags
def d18RootAt (token : Nat) : Bool :=
  let s := rootState d18Stock 6 token
  !dagAllowedRoot d18Witnesses s.2.1 || dagLocal d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) s ||
  dagRef 88 d18States d18Moves d18Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18RootAll : treeBlock 0 32 d18RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18Blk_0 : treeBlock 0 32 d18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18Blk_32 : treeBlock 32 32 d18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18Blk_64 : treeBlock 64 24 d18Check = true := by decide +kernel
theorem d18Mrg_0_0 : treeBlock 0 64 d18Check = true := @treeBlock_merge 0 32 32 d18Check d18Blk_0 d18Blk_32
theorem d18Mrg_1_0 : treeBlock 0 88 d18Check = true := @treeBlock_merge 0 64 24 d18Check d18Mrg_0_0 d18Blk_64
theorem d18Roots : dagCheckRoots d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) d18Witnesses (dagRef 88 d18States d18Moves d18Links 0) d18Stock 6 = true := d18RootAll
theorem d18Known : Known d18Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18Lower : Lower d18Mask d18Stock d18Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d18Autos _ _ _ d18Known _ d18Roots d18Mrg_1_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d18Fact : Bound := (d18Mask, d18Stock, 7, d18Goal)

def d19Mask : Word := 0xff000000ff000000ff000000ff
def d19Goal : Word := 0xff000000e0000000c000000000
def d19Stock : List Word := [0xaa000000aa000000aa000000aa, 0xcc000000cc000000cc000000cc, 0xf0000000f0000000f0000000f0, 0xff00000000000000ff00000000, 0xff000000ff0000000000000000]
def d19Witnesses := unpackWitnesses d19Stock [35396, 281636, 543778, 805894, 1083909]
def d19Cuts : List Bound := []
def d19Chart : Option RowChart := some ⟨[38, 39, 69, 70, 71, 96, 97, 98, 99, 100, 101, 102, 68, 7, 34, 35, 36, 37, 65, 66, 67, 6, 32, 33], rfl⟩
def d19Sample : DagSample := (0x101808261211180e47201808245221180c460389c46271289c0a45030984426120988845, 16)
def d19Links : DagLinks := dagLookupLinks 0x803c5e0f0783c1e0e170345a0c158ac03401 0x700630061a020c318598c2b0e132588620398d18c50a064402a180d080482010001f 9 4 12 4 1 6
def d19Data : Forest := fun i => decodeNode 4 16 0xce010631843183c38192c1620131a13141032102a101a10121008101f0 i
def d19Tags := dagTraceTags d19Mask 16 (dagTagBases d19Stock 0xff11c8ee37ff33ee54f1 0x6e01806613bb31cc54f0 16) 6 d19Data
def d19States := dagTrace d19Mask d19Stock 6 d19Data
def d19MoveCert : List (DagMoveRecord 128) := []
def d19Moves := dagMoves d19MoveCert
theorem d19Autos : DagMovesOK d19Mask d19Goal 128 d19Moves := dagMovesOfCheck (by decide +kernel)
def d19Check := dagCheckNode d19Mask d19Goal d19Chart (dagKnownCloses d19Goal d19Cuts) 15 d19States d19Moves d19Links d19Sample d19Tags
def d19RootAt (token : Nat) : Bool :=
  let s := rootState d19Stock 6 token
  !dagAllowedRoot d19Witnesses s.2.1 || dagLocal d19Mask d19Goal d19Chart (dagKnownCloses d19Goal d19Cuts) s ||
  dagRef 15 d19States d19Moves d19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19RootAll : treeBlock 0 32 d19RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19Blk_0 : treeBlock 0 15 d19Check = true := by decide +kernel
theorem d19Roots : dagCheckRoots d19Mask d19Goal d19Chart (dagKnownCloses d19Goal d19Cuts) d19Witnesses (dagRef 15 d19States d19Moves d19Links 0) d19Stock 6 = true := d19RootAll
theorem d19Known : Known d19Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19Lower : Lower d19Mask d19Stock d19Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d19Autos _ _ _ d19Known _ d19Roots d19Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d19Fact : Bound := (d19Mask, d19Stock, 7, d19Goal)

def d20Mask : Word := 0xff00ff0000000000ff00ff
def d20Goal : Word := 0xff00e00000000000c00000
def d20Stock : List Word := [0xaa00aa0000000000aa00aa, 0xcc00cc0000000000cc00cc, 0xf000f00000000000f000f0, 0xff00000000000000ff0000, 0xff00ff0000000000000000]
def d20Witnesses := unpackWitnesses d20Stock [35396, 273428, 535570, 797702, 1083909]
def d20Cuts : List Bound := []
def d20Chart : Option RowChart := some ⟨[22, 23, 69, 70, 71, 80, 81, 82, 83, 84, 85, 86, 68, 7, 18, 19, 20, 21, 65, 66, 67, 6, 16, 17], rfl⟩
def d20Sample : DagSample := (0x81408251211180e47201408245221180c460385c26170a85c0a450305824160a0588845, 16)
def d20Links : DagLinks := dagLookupLinks 0x803c5e0f0783c1e0e170345a0c158ac03401 0x700630061a020c318598c2b0e132588620398d18c50a064402a180d080482010001f 9 4 12 4 1 6
def d20Data : Forest := fun i => decodeNode 4 16 0xce010631843183c38192c1620131a13141032102a101a10121008101f0 i
def d20Tags := dagTraceTags d20Mask 16 (dagTagBases d20Stock 0xff11c8ee37ff33ee54f1 0x6e01806613bb31cc54f0 16) 6 d20Data
def d20States := dagTrace d20Mask d20Stock 6 d20Data
def d20MoveCert : List (DagMoveRecord 128) := []
def d20Moves := dagMoves d20MoveCert
theorem d20Autos : DagMovesOK d20Mask d20Goal 128 d20Moves := dagMovesOfCheck (by decide +kernel)
def d20Check := dagCheckNode d20Mask d20Goal d20Chart (dagKnownCloses d20Goal d20Cuts) 15 d20States d20Moves d20Links d20Sample d20Tags
def d20RootAt (token : Nat) : Bool :=
  let s := rootState d20Stock 6 token
  !dagAllowedRoot d20Witnesses s.2.1 || dagLocal d20Mask d20Goal d20Chart (dagKnownCloses d20Goal d20Cuts) s ||
  dagRef 15 d20States d20Moves d20Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20RootAll : treeBlock 0 32 d20RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20Blk_0 : treeBlock 0 15 d20Check = true := by decide +kernel
theorem d20Roots : dagCheckRoots d20Mask d20Goal d20Chart (dagKnownCloses d20Goal d20Cuts) d20Witnesses (dagRef 15 d20States d20Moves d20Links 0) d20Stock 6 = true := d20RootAll
theorem d20Known : Known d20Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20Lower : Lower d20Mask d20Stock d20Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d20Autos _ _ _ d20Known _ d20Roots d20Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d20Fact : Bound := (d20Mask, d20Stock, 7, d20Goal)

def c5Mask : Word := 0xff00ff00ff00ff00ff00ff00ff00ff
def c5Goal : Word := 0xff00ff00ff00e000ff00c000c00000
def c5Stock : List Word := [0xaa00aa00aa00aa00aa00aa00aa00aa, 0xcc00cc00cc00cc00cc00cc00cc00cc, 0xf000f000f000f000f000f000f000f0, 0xff000000ff000000ff000000ff0000, 0xff00ff0000000000ff00ff00000000, 0xff00ff00ff00ff0000000000000000]
def c5Witnesses := unpackWitnesses c5Stock [35396, 273428, 535570, 797702, 1068038, 1346053]
def c5Cuts : List Bound := [d2Fact, d9Fact, d17Fact, d18Fact, d14Fact, d19Fact, d20Fact]
def c5Chart : Option RowChart := some ⟨[22, 23, 38, 39, 69, 70, 50, 51, 52, 53, 48, 49, 68, 7, 18, 19, 20, 21, 34, 35, 36, 37, 65, 66], rfl⟩
def c5Sample : DagSample := (0x2a45091408462211488060101804a45201408846209142050088c442311189c4a270391c2030100c04426120980c460389c0e170985c2a17029140c260305824160a0588845, 31)
def c5Links : DagLinks := dagLookupLinks 0x740e81d03a0740e81d03a0731e43c4788710e21c4388710e21c4388710e21c4388710e21c43796f0da5b43686b2d43a4748690ce590f20640c8188b01600c0178af05c2b81702c9d90ae554aa8532a6144a885109e51e203b7962ca24ed97622c29c0c801 0x461a4238c6918c908a654441aa1d3d10d925886654421aa1e24d0ed26882654401aa1f9928f8c907a34a3c4a11da500f1284769403a7a21aa4b0e9e886892c381a61c8d00dc668709413949a9c3108dd2846cf443561c1b3d10d18706af443461c16bd34ade8850c4d1a61c0b192440c40660423201b153d108d88632c380f31018810cc006e5e01b2e92816bd10b129e4294d264a192a5047526a3092c0e18a15bd14a9e8848c431761c0a98fc34c4053250287a213b13c8589a4cc43256209230e07126c1831423928113d3c85e9c40f4a1f7a28f3d107589c3894e141a58d8cfc2c62834f45197a20c310c5d8702663f0a3100b494055e8828c431361c090d084466c20f450f7a207310c35870189430b49b8524b025e8a10f44076218330e0152860893703496010cfc046280003f 11 4 13 7 1 6
def c5Data : Forest := fun i => decodeNode 6 19 0x18d7e648f8ca968d52d32a50354a0ca918d523325446488869512509d4a03af446126a9b10924a124f4439e885b0e0b0211403628086480dc900d9325021e884253c87a28ef441e4a033d1066278cc4319882330e069280af4f15e9c2bd2857a28af441589c2a538519f8af4511e882310c461c092500de881b10c361c063420c66c1bd1427a204c43098701250c249b8492c09e8a0bd10162182c38052860a4dc14960233f04628080fc0 i
def c5Tags := dagTraceTags c5Mask 31 (dagTagBases c5Stock 0x3ff84210960f7a105138c39d058e7ffcc21cfef412f83e1 0xe70000083073800c030818d05063dedc014bce412f83e0 31) 9 c5Data
def c5States := dagTrace c5Mask c5Stock 9 c5Data
def c5MoveCert : List (DagMoveRecord 128) := []
def c5Moves := dagMoves c5MoveCert
theorem c5Autos : DagMovesOK c5Mask c5Goal 128 c5Moves := dagMovesOfCheck (by decide +kernel)
def c5Check := dagCheckNode c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) 72 c5States c5Moves c5Links c5Sample c5Tags
def c5RootAt (token : Nat) : Bool :=
  let s := rootState c5Stock 9 token
  !dagAllowedRoot c5Witnesses s.2.1 || dagLocal c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) s ||
  dagRef 72 c5States c5Moves c5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5RootAll : treeBlock 0 64 c5RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Blk_0 : treeBlock 0 32 c5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Blk_32 : treeBlock 32 32 c5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Blk_64 : treeBlock 64 8 c5Check = true := by decide +kernel
theorem c5Mrg_0_0 : treeBlock 0 64 c5Check = true := @treeBlock_merge 0 32 32 c5Check c5Blk_0 c5Blk_32
theorem c5Mrg_1_0 : treeBlock 0 72 c5Check = true := @treeBlock_merge 0 64 8 c5Check c5Mrg_0_0 c5Blk_64
theorem c5Roots : dagCheckRoots c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) c5Witnesses (dagRef 72 c5States c5Moves c5Links 0) c5Stock 9 = true := c5RootAll
theorem c5Known : Known c5Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d20Lower) d19Lower) d14Lower) d18Lower) d17Lower) d9Lower) d2Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Lower : Lower c5Mask c5Stock c5Goal 10 := by
  apply lowerDag (width := 128) _ _ _ _ c5Autos _ _ _ c5Known _ c5Roots c5Mrg_1_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c5Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c5Fact : Bound := (c5Mask, c5Stock, 10, c5Goal)

def d21Mask : Word := 0x3333000033330000333300003333
def d21Goal : Word := 0x3333000033200000330000000000
def d21Stock : List Word := [0x2222000022220000222200002222, 0x3030000030300000303000003030, 0x3300000033000000330000003300, 0x3333000000000000333300000000, 0x3333000033330000000000000000]
def d21Witnesses := unpackWitnesses d21Stock [35396, 297537, 544800, 806920, 1083909]
def d21Cuts : List Bound := []
def d21Chart : Option RowChart := some ⟨[69, 41, 44, 45, 40, 72, 73, 76, 96, 97, 100, 77, 65, 68, 12, 13, 32, 33, 36, 37, 64, 8, 9, 5], rfl⟩
def d21Sample : DagSample := (0x8260129148048061301a2d128b41249060b0482c041201229108a40a45040a04028209148845, 17)
def d21Links : DagLinks := dagLookupLinks 0x119 0x2c1f 3 1 5 2 1 3
def d21Data : Forest := fun i => decodeNode 1 6 0x67e i
def d21Tags := dagTraceTags d21Mask 17 (dagTagBases d21Stock 0x1e4938db61ffb176269c73 0x1400344920db2176239c72 17) 5 d21Data
def d21States := dagTrace d21Mask d21Stock 5 d21Data
def d21MoveCert : List (DagMoveRecord 128) := []
def d21Moves := dagMoves d21MoveCert
theorem d21Autos : DagMovesOK d21Mask d21Goal 128 d21Moves := dagMovesOfCheck (by decide +kernel)
def d21Check := dagCheckNode d21Mask d21Goal d21Chart (dagKnownCloses d21Goal d21Cuts) 2 d21States d21Moves d21Links d21Sample d21Tags
def d21RootAt (token : Nat) : Bool :=
  let s := rootState d21Stock 5 token
  !dagAllowedRoot d21Witnesses s.2.1 || dagLocal d21Mask d21Goal d21Chart (dagKnownCloses d21Goal d21Cuts) s ||
  dagRef 2 d21States d21Moves d21Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d21RootAll : treeBlock 0 32 d21RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d21Blk_0 : treeBlock 0 2 d21Check = true := by decide +kernel
theorem d21Roots : dagCheckRoots d21Mask d21Goal d21Chart (dagKnownCloses d21Goal d21Cuts) d21Witnesses (dagRef 2 d21States d21Moves d21Links 0) d21Stock 5 = true := d21RootAll
theorem d21Known : Known d21Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d21Lower : Lower d21Mask d21Stock d21Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d21Autos _ _ _ d21Known _ d21Roots d21Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d21Fact : Bound := (d21Mask, d21Stock, 6, d21Goal)

def d22Mask : Word := 0xcccc0000cccc0000cccc0000cccc
def d22Goal : Word := 0xcccc0000ccc00000ccc00000c000
def d22Stock : List Word := [0x8888000088880000888800008888, 0xc0c00000c0c00000c0c00000c0c0, 0xcc000000cc000000cc000000cc00, 0xcccc000000000000cccc00000000, 0xcccc0000cccc0000000000000000]
def d22Witnesses := unpackWitnesses d22Stock [269322, 531462, 805894, 1084422]
def d22Cuts : List Bound := []
def d22Chart : Option RowChart := some ⟨[14, 15, 38, 39, 42, 43, 70, 71, 74, 75, 98, 99, 6, 7, 10, 11, 34, 35, 66, 67, 2, 3, 6, 7], rfl⟩
def d22Sample : DagSample := (0x21988864a2191846622118844622112884460592c162b118ac462705128142a110a844260391c0e270383c160f031180c2603038140e, 24)
def d22Links : DagLinks := dagLookupLinks 0x10e087043821c10e087043821c10e087043821c10e087043821c10a2840c1860c10418013f85f82fa17c0bd09e42f017803c01dc2ec17413985c82e21700b785b44d816b0b505a42d01670b289902c6163031818c0c6063031818c0c6063031818c0c6063031818c0c6063031817c8b45571ab814c89c54b1a3150c68603f21d14dc66452f195149c64e02320b340a8002 0x5731c5601c57328563285331c5531c540105532854028533285332852328510105231c5101c4e01c4b0105001c4f010500284f0284e0284a0104e3284d0284c0104d01c4c01c4b0284a01c4b0284a01c490284801c49010480104492c3a620263142300847624433293f31d380293301d479344631c4501c4492c39620253142300843629423243e31e370292d0114263441328400103f6363e3363d3183201d2c0113d6283c3343b0103a92c3962024314230083862937329360243101e2b01236334350283401c336363231d31036300182a012303282f0342e01c2d3362c32a2b0362a02a2900c2931c28034270282692c25620243142300822c382192c206201f3141e0361d0321c02a1b0261a01e1901a180121700e160081592d1492c1362b1262711621106200f32b0e3270d31f0c31b0b3150a3140902b080270701f0601b050130400f03009020080101f0001e 13 5 12 7 1 7
def d22Data : Forest := fun i => decodeNode 7 19 0x3288e65118ca21014413287e638f4071e014360286a650c8071800e2f02858038ac041480828934266384c0709c961162920c683cca078080f6361c66c398a0699a0d0101b2582d8805b148a32914668240a0480e096361063a200d84194070340e0381ccd83195060360c05418c70281a050280b2580d880198a03008078700a4b01310023140406c080c81015020260403c0806810090200e040100a4b40c960162b02c4e058840b100132b0264e04c7c098d8131502628040ac08138101f020360404c080781009020100407c000f00 i
def d22Tags := dagTraceTags d22Mask 24 (dagTagBases d22Stock 0xff88889c774442ee332111ff00f0f0 0xeb000014330000cc110000eef0f0f0 24) 6 d22Data
def d22States := dagTrace d22Mask d22Stock 6 d22Data
def d22MoveCert : List (DagMoveRecord 128) := []
def d22Moves := dagMoves d22MoveCert
theorem d22Autos : DagMovesOK d22Mask d22Goal 128 d22Moves := dagMovesOfCheck (by decide +kernel)
def d22Check := dagCheckNode d22Mask d22Goal d22Chart (dagKnownCloses d22Goal d22Cuts) 88 d22States d22Moves d22Links d22Sample d22Tags
def d22RootAt (token : Nat) : Bool :=
  let s := rootState d22Stock 6 token
  !dagAllowedRoot d22Witnesses s.2.1 || dagLocal d22Mask d22Goal d22Chart (dagKnownCloses d22Goal d22Cuts) s ||
  dagRef 88 d22States d22Moves d22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22RootAll : treeBlock 0 32 d22RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22Blk_0 : treeBlock 0 32 d22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22Blk_32 : treeBlock 32 32 d22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22Blk_64 : treeBlock 64 24 d22Check = true := by decide +kernel
theorem d22Mrg_0_0 : treeBlock 0 64 d22Check = true := @treeBlock_merge 0 32 32 d22Check d22Blk_0 d22Blk_32
theorem d22Mrg_1_0 : treeBlock 0 88 d22Check = true := @treeBlock_merge 0 64 24 d22Check d22Mrg_0_0 d22Blk_64
theorem d22Roots : dagCheckRoots d22Mask d22Goal d22Chart (dagKnownCloses d22Goal d22Cuts) d22Witnesses (dagRef 88 d22States d22Moves d22Links 0) d22Stock 6 = true := d22RootAll
theorem d22Known : Known d22Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22Lower : Lower d22Mask d22Stock d22Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d22Autos _ _ _ d22Known _ d22Roots d22Mrg_1_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d22Fact : Bound := (d22Mask, d22Stock, 7, d22Goal)

def d23Mask : Word := 0xffff000000000000ffff
def d23Goal : Word := 0xffe0000000000000c000
def d23Stock : List Word := [0xaaaa000000000000aaaa, 0xcccc000000000000cccc, 0xf0f0000000000000f0f0, 0xff00000000000000ff00, 0xffff0000000000000000]
def d23Witnesses := unpackWitnesses d23Stock [35396, 269324, 531466, 793606, 1083909]
def d23Cuts : List Bound := []
def d23Chart : Option RowChart := some ⟨[14, 15, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 68, 7, 10, 11, 12, 13, 65, 66, 67, 6, 8, 9], rfl⟩
def d23Sample : DagSample := (0x41208249211180e47201208245221180c460383c160f0683c0a4503038140e060388845, 16)
def d23Links : DagLinks := dagLookupLinks 0x803c5e0f0783c1e0e170345a0c158ac03401 0x700630061a020c318598c2b0e132588620398d18c50a064402a180d080482010001f 9 4 12 4 1 6
def d23Data : Forest := fun i => decodeNode 4 16 0xce010631843183c38192c1620131a13141032102a101a10121008101f0 i
def d23Tags := dagTraceTags d23Mask 16 (dagTagBases d23Stock 0xff11c8ee37ff33ee54f1 0x6e01806613bb31cc54f0 16) 6 d23Data
def d23States := dagTrace d23Mask d23Stock 6 d23Data
def d23MoveCert : List (DagMoveRecord 128) := []
def d23Moves := dagMoves d23MoveCert
theorem d23Autos : DagMovesOK d23Mask d23Goal 128 d23Moves := dagMovesOfCheck (by decide +kernel)
def d23Check := dagCheckNode d23Mask d23Goal d23Chart (dagKnownCloses d23Goal d23Cuts) 15 d23States d23Moves d23Links d23Sample d23Tags
def d23RootAt (token : Nat) : Bool :=
  let s := rootState d23Stock 6 token
  !dagAllowedRoot d23Witnesses s.2.1 || dagLocal d23Mask d23Goal d23Chart (dagKnownCloses d23Goal d23Cuts) s ||
  dagRef 15 d23States d23Moves d23Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d23RootAll : treeBlock 0 32 d23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d23Blk_0 : treeBlock 0 15 d23Check = true := by decide +kernel
theorem d23Roots : dagCheckRoots d23Mask d23Goal d23Chart (dagKnownCloses d23Goal d23Cuts) d23Witnesses (dagRef 15 d23States d23Moves d23Links 0) d23Stock 6 = true := d23RootAll
theorem d23Known : Known d23Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d23Lower : Lower d23Mask d23Stock d23Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d23Autos _ _ _ d23Known _ d23Roots d23Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d23Fact : Bound := (d23Mask, d23Stock, 7, d23Goal)

def c6Mask : Word := 0xffff0000ffff0000ffff0000ffff
def c6Goal : Word := 0xffff0000ffe00000ffc00000c000
def c6Stock : List Word := [0xaaaa0000aaaa0000aaaa0000aaaa, 0xcccc0000cccc0000cccc0000cccc, 0xf0f00000f0f00000f0f00000f0f0, 0xff000000ff000000ff000000ff00, 0xffff000000000000ffff00000000, 0xffff0000ffff0000000000000000]
def c6Witnesses := unpackWitnesses c6Stock [35396, 269324, 531466, 793606, 1068038, 1346053]
def c6Cuts : List Bound := [d3Fact, d10Fact, d21Fact, d22Fact, d15Fact, d19Fact, d23Fact]
def c6Chart : Option RowChart := some ⟨[14, 15, 38, 39, 69, 70, 42, 43, 44, 45, 40, 41, 68, 7, 10, 11, 12, 13, 34, 35, 36, 37, 65, 66], rfl⟩
def c6Sample : DagSample := (0x1a45051208462211288060101804a45201208846209141048048a442291189c4a270391c1028100a04426120980c460389c0e0f0583c1a0f029140c2603038140e060388845, 31)
def c6Links : DagLinks := dagLookupLinks 0x740e81d03a0740e81d03a0731e43c4788710e21c4388710e21c4388710e21c4388710e21c43796f0da5b43686b2d43a4748690ce590f20640c8188b01600c0178af05c2b81702c9d90ae554aa8532a6144a885109e51e203b7962ca24ed97622c29c0c801 0x461a4238c6918c908a654441aa1d3d10d925886654421aa1e24d0ed26882654401aa1f9928f8c907a34a3c4a11da500f1284769403a7a21aa4b0e9e886892c381a61c8d00dc668709413949a9c3108dd2846cf443561c1b3d10d18706af443461c16bd34ade8850c4d1a61c0b192440c40660423201b153d108d88632c380f31018810cc006e5e01b2e92816bd10b129e4294d264a192a5047526a3092c0e18a15bd14a9e8848c431761c0a98fc34c4053250287a213b13c8589a4cc43256209230e07126c1831423928113d3c85e9c40f4a1f7a28f3d107589c3894e141a58d8cfc2c62834f45197a20c310c5d8702663f0a3100b494055e8828c431361c090d084466c20f450f7a207310c35870189430b49b8524b025e8a10f44076218330e0152860893703496010cfc046280003f 11 4 13 7 1 6
def c6Data : Forest := fun i => decodeNode 6 19 0x18d7e648f8ca968d52d32a50354a0ca918d523325446488869512509d4a03af446126a9b10924a124f4439e885b0e0b0211403628086480dc900d9325021e884253c87a28ef441e4a033d1066278cc4319882330e069280af4f15e9c2bd2857a28af441589c2a538519f8af4511e882310c461c092500de881b10c361c063420c66c1bd1427a204c43098701250c249b8492c09e8a0bd10162182c38052860a4dc14960233f04628080fc0 i
def c6Tags := dagTraceTags c6Mask 31 (dagTagBases c6Stock 0x3ff84210960f7a105138c39d058e7ffcc21cfef412f83e1 0xe70000083073800c030818d05063dedc014bce412f83e0 31) 9 c6Data
def c6States := dagTrace c6Mask c6Stock 9 c6Data
def c6MoveCert : List (DagMoveRecord 128) := []
def c6Moves := dagMoves c6MoveCert
theorem c6Autos : DagMovesOK c6Mask c6Goal 128 c6Moves := dagMovesOfCheck (by decide +kernel)
def c6Check := dagCheckNode c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) 72 c6States c6Moves c6Links c6Sample c6Tags
def c6RootAt (token : Nat) : Bool :=
  let s := rootState c6Stock 9 token
  !dagAllowedRoot c6Witnesses s.2.1 || dagLocal c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) s ||
  dagRef 72 c6States c6Moves c6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6RootAll : treeBlock 0 64 c6RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6Blk_0 : treeBlock 0 32 c6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6Blk_32 : treeBlock 32 32 c6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6Blk_64 : treeBlock 64 8 c6Check = true := by decide +kernel
theorem c6Mrg_0_0 : treeBlock 0 64 c6Check = true := @treeBlock_merge 0 32 32 c6Check c6Blk_0 c6Blk_32
theorem c6Mrg_1_0 : treeBlock 0 72 c6Check = true := @treeBlock_merge 0 64 8 c6Check c6Mrg_0_0 c6Blk_64
theorem c6Roots : dagCheckRoots c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) c6Witnesses (dagRef 72 c6States c6Moves c6Links 0) c6Stock 9 = true := c6RootAll
theorem c6Known : Known c6Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d23Lower) d19Lower) d15Lower) d22Lower) d21Lower) d10Lower) d3Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6Lower : Lower c6Mask c6Stock c6Goal 10 := by
  apply lowerDag (width := 128) _ _ _ _ c6Autos _ _ _ c6Known _ c6Roots c6Mrg_1_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c6Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c6Fact : Bound := (c6Mask, c6Stock, 10, c6Goal)

def c7Mask : Word := 0xffffffff00000000ffffffff
def c7Goal : Word := 0xffffffe000000000c0c0c000
def c7Stock : List Word := [0xaaaaaaaa00000000aaaaaaaa, 0xcccccccc00000000cccccccc, 0xf0f0f0f000000000f0f0f0f0, 0xff00ff0000000000ff00ff00, 0xffff000000000000ffff0000, 0xffffffff0000000000000000]
def c7Witnesses := unpackWitnesses c7Stock [35396, 269324, 531466, 793606, 1059846, 1346053]
def c7Cuts : List Bound := []
def c7Chart : Option RowChart := some ⟨[14, 15, 22, 23, 69, 70, 30, 31, 71, 72, 73, 74, 68, 7, 65, 66, 67, 6, 18, 19, 20, 21, 26, 27], rfl⟩
def c7Sample : DagSample := (0x84462214088480814088462091410482094482490985c2a170391c80502012024160a0580c460385c0e0f0583c1a0f029140c1603038140e060388845, 27)
def c7Links : DagLinks := dagLookupLinks 0xdc1b0750ea0d41a83506a0d41a0740661c4588310601bc3706d0da0b03602c0580ac350605400800f85d1381684c8580ac250498419001 0x98031318e230184a020958a120062331846c5088c61131421c4032050600a10e1c2092c3cc4074c68e18a1b0323e0545c068a809130083d268764d0b00c1c9343726868040cb14186342f26858c60ac9a14318272684bd108e1c90c381f2863a4d86c9a8c93417258298fc4b100831a0e628180f8281b0402a060340804808040003f 11 5 12 6 1 7
def c7Data : Forest := fun i => decodeNode 6 18 0xc7256286c031b6285d8a15c38364b0d02a364d0a934264d089341c0407628198d0593410c6049340cc6039340bd101c39070e01943064d81935064d0192c058fc162004c681314040f81036040a8101a040481008040fc0 i
def c7Tags := dagTraceTags c7Mask 27 (dagTagBases c7Stock 0x3fe7210a8b5a10228439d18e7ffe21cfef02f83e1 0x3b630008831800020018cd063dee014bce02f83e0 27) 7 c7Data
def c7States := dagTrace c7Mask c7Stock 7 c7Data
def c7MoveCert : List (DagMoveRecord 128) := []
def c7Moves := dagMoves c7MoveCert
theorem c7Autos : DagMovesOK c7Mask c7Goal 128 c7Moves := dagMovesOfCheck (by decide +kernel)
def c7Check := dagCheckNode c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) 39 c7States c7Moves c7Links c7Sample c7Tags
def c7RootAt (token : Nat) : Bool :=
  let s := rootState c7Stock 7 token
  !dagAllowedRoot c7Witnesses s.2.1 || dagLocal c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) s ||
  dagRef 39 c7States c7Moves c7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7RootAll : treeBlock 0 64 c7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7Blk_0 : treeBlock 0 32 c7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7Blk_32 : treeBlock 32 7 c7Check = true := by decide +kernel
theorem c7Mrg_0_0 : treeBlock 0 39 c7Check = true := @treeBlock_merge 0 32 7 c7Check c7Blk_0 c7Blk_32
theorem c7Roots : dagCheckRoots c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) c7Witnesses (dagRef 39 c7States c7Moves c7Links 0) c7Stock 7 = true := c7RootAll
theorem c7Known : Known c7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7Lower : Lower c7Mask c7Stock c7Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ c7Autos _ _ _ c7Known _ c7Roots c7Mrg_0_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c7Fact : Bound := (c7Mask, c7Stock, 8, c7Goal)

def c8Mask : Word := 0xffffffffffffffff
def c8Goal : Word := 0xffffffc0c0c0c000
def c8Stock : List Word := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def c8Witnesses := unpackWitnesses c8Stock [269324, 531466, 793606, 1059846, 1330182]
def c8Cuts : List Bound := []
def c8Chart : Option RowChart := some ⟨[14, 15, 22, 23, 38, 39, 30, 31, 40, 41, 42, 43, 6, 7, 34, 35, 36, 37, 18, 19, 20, 21, 26, 27], rfl⟩
def c8Sample : DagSample := (0x4426048a44231108a426170a85c1028100c040280905828160389c0e170383c160f0683c0c26030580c0e05038180e, 21)
def c8Links : DagLinks := dagLookupLinks 0x148b4c1 0x180c363858a0406003e 5 2 11 3 1 4
def c8Data : Forest := fun i => decodeNode 2 13 0x63962840620f8 i
def c8Tags := dagTraceTags c8Mask 21 (dagTagBases c8Stock 0x3ce4205ad0852873c63ffe31ffef83e0 0x2c600018c0042031821ef6217bcf83e0 21) 5 c8Data
def c8States := dagTrace c8Mask c8Stock 5 c8Data
def c8MoveCert : List (DagMoveRecord 128) := []
def c8Moves := dagMoves c8MoveCert
theorem c8Autos : DagMovesOK c8Mask c8Goal 128 c8Moves := dagMovesOfCheck (by decide +kernel)
def c8Check := dagCheckNode c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) 4 c8States c8Moves c8Links c8Sample c8Tags
def c8RootAt (token : Nat) : Bool :=
  let s := rootState c8Stock 5 token
  !dagAllowedRoot c8Witnesses s.2.1 || dagLocal c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) s ||
  dagRef 4 c8States c8Moves c8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8RootAll : treeBlock 0 64 c8RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Blk_0 : treeBlock 0 4 c8Check = true := by decide +kernel
theorem c8Roots : dagCheckRoots c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) c8Witnesses (dagRef 4 c8States c8Moves c8Links 0) c8Stock 5 = true := c8RootAll
theorem c8Known : Known c8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Lower : Lower c8Mask c8Stock c8Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ c8Autos _ _ _ c8Known _ c8Roots c8Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c8Fact : Bound := (c8Mask, c8Stock, 6, c8Goal)

def f7Mask : Word := 0xffffffffffffffffffffffffffffffff
def f7Goal : Word := 0xffffffffffffffe0ffffffc0c0c0c000
def f7Stock : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def f7Witnesses := unpackWitnesses f7Stock [35396, 269324, 531466, 793606, 1059846, 1330182, 1608197]
def f7Cuts : List Bound := [c0Fact, c1Fact, c2Fact, c3Fact, c4Fact, c5Fact, c6Fact, c7Fact, c8Fact]
def f7Chart : Option RowChart := some ⟨[14, 15, 22, 23, 38, 39, 69, 70, 40, 41, 42, 43, 68, 7, 34, 35, 36, 37, 65, 66, 67, 6, 26, 27], rfl⟩
def f7Sample : DagSample := (0x1048048a44231108a426170a85c0e47040a04030100a024160a0580c460389c0e170383c160f0683c0a45030980c1603038140e060388845, 25)
def f7Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def f7Data : Forest := fun i => decodeNode 1 2 0x0 i
def f7Tags := dagTraceTags f7Mask 25 (dagTagBases f7Stock 0x4104105c71040596410d141c7071fffc38ff7cfc0fc1 0x4c30000186000c100c3030fbec28be78fc0fc0 25) 10 f7Data
def f7States := dagTrace f7Mask f7Stock 10 f7Data
def f7MoveCert : List (DagMoveRecord 128) := []
def f7Moves := dagMoves f7MoveCert
theorem f7Autos : DagMovesOK f7Mask f7Goal 128 f7Moves := dagMovesOfCheck (by decide +kernel)
def f7Check := dagCheckNode f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) 0 f7States f7Moves f7Links f7Sample f7Tags
def f7RootAt (token : Nat) : Bool :=
  let s := rootState f7Stock 10 token
  !dagAllowedRoot f7Witnesses s.2.1 || dagLocal f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) s ||
  dagRef 0 f7States f7Moves f7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7RootAll : treeBlock 0 128 f7RootAt = true := by decide +kernel
theorem f7Blk_0 : treeBlock 0 0 f7Check = true := rfl
theorem f7Roots : dagCheckRoots f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) f7Witnesses (dagRef 0 f7States f7Moves f7Links 0) f7Stock 10 = true := f7RootAll
theorem f7Known : Known f7Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c8Lower) c7Lower) c6Lower) c5Lower) c4Lower) c3Lower) c2Lower) c1Lower) c0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Lower : Lower f7Mask f7Stock f7Goal 11 := by
  apply lowerDag (width := 128) _ _ _ _ f7Autos _ _ _ f7Known _ f7Roots f7Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [f7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462891525540875128061952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  intro t h
  let raw : List (BitVec 128) := [
    0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
    0xcccccccccccccccccccccccccccccccc,
    0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
    0xff00ff00ff00ff00ff00ff00ff00ff00,
    0xffff0000ffff0000ffff0000ffff0000,
    0xffffffff00000000ffffffff00000000,
    0xffffffffffffffff0000000000000000
  ]
  let goal : BitVec 128 := 0xffffffffffffffe0ffffffc0c0c0c000
  have root : Lower (fullMask 128) (raw.map BitVec.toNat) goal.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) f7Lower
  exact hcsLower (n := 7) raw goal 11 _ (by decide +kernel) (by decide +kernel) root t h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.and, [1, 2]⟩,
  ⟨.or, [8, 6]⟩,
  ⟨.and, [7, 2]⟩,
  ⟨.and, [10, 6]⟩,
  ⟨.or, [11, 3]⟩,
  ⟨.or, [12, 4]⟩,
  ⟨.and, [13, 5]⟩,
  ⟨.or, [14, 9]⟩,
  ⟨.or, [13, 5]⟩,
  ⟨.and, [16, 15]⟩
], 17⟩

end PEqualNP.Outside.V_meta_112240__k11_aux

theorem PEqualNP.Outside.V_meta_112240__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462891525540875128061952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462891525540875128061952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨⟨PEqualNP.Outside.V_meta_112240__k11_aux.witness, by simp [PEqualNP.Outside.V_meta_112240__k11_aux.witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, PEqualNP.Outside.V_meta_112240__k11_aux.lower⟩
