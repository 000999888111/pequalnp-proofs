import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125666__k10_aux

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

def full : ℕ := 0xffffffffffffffffffffffffffffffffffff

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

def rowM : ℕ := 0x1001001001001001001001001001001001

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

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff00ff00ff, 8)], [(0xff00ff00ff00ff00, 8)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffff, 32)], [(0xffffffff00000000, 32)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff0000ff00ff, 0), (0xff00ff00, 24)], [(0xff00ff00000000, 24)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2]
def sBase : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def sGoal : Nat := 0x3808a8a80808a8a8
def s0Mask : Nat := 0xff00ff
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 2, 4]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 5, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], rfl⟩
def s0Sample : (Nat × Nat) := (0x2e130904c22130301402050100c0203, 7)
def s0Witnesses := unpackWitnesses s0StockWords [9746, 271889, 534039, 790039]
def s0Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x1 0xf 2 1 4 1 1 1
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s0Tags := dagTraceTags s0Mask 7 (dagTagBases s0StockWords 0xe0339ff 0xe123555 7) 4 s0Data
def s0States := dagTrace s0Mask s0StockWords 4 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 64 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 1 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 4 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 1 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 16 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 1 s0States s0Moves s0Links 0) s0StockWords 4 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 1 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 1 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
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
def s1Mask : Nat := 0xff00ff00
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 1, 2, 4]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 5, s1Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 5 := dagShiftLower (width := 64) (moveSchedule moveStages [0]) s0Stock (by decide +kernel)
def s2Mask : Nat := 0xff00ff00000000
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 1, 2, 4]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 5, s2Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 5 := dagShiftLower (width := 64) (moveSchedule moveStages [1]) s0Stock (by decide +kernel)
def s3Mask : Nat := 0x3333333333333333
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 2, 3, 4, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 6, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := []
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 60, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 29, 53, 57, 44, 29, 29, 29, 29, 29, 29, 29, 29], rfl⟩
def s3Sample : (Nat × Nat) := (0x1c8f46a3d0e8f4723c160f02a05020140205, 8)
def s3Witnesses := unpackWitnesses s3StockWords [23084, 293433, 817196, 555573, 1079837]
def s3Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x19 0x1c6001f 3 1 11 1 1 1
def s3Data : (Nat → Nat × Nat) := fun i => decodeNode 2 13 0x318207c i
def s3Tags := dagTraceTags s3Mask 8 (dagTagBases s3StockWords 0xf8f8f8ffe7 0xd8f4b86ef5 8) 5 s3Data
def s3States := dagTrace s3Mask s3StockWords 5 s3Data
def s3MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s3Moves := dagMoves s3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Autos : DagMovesOK s3Mask s3Goal 64 s3Moves := dagMovesOfCheck (by decide +kernel)
def s3Check := dagCheckNode s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) 2 s3States s3Moves s3Links s3Sample s3Tags
def s3RootAt (token : Nat) : Bool :=
  let s := rootState s3StockWords 5 token
  !dagAllowedRoot s3Witnesses s.2.1 || dagLocal s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s ||
  dagRef 2 s3States s3Moves s3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootBlock0 : treeBlock 0 32 s3RootAt = true := by decide +kernel
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 2 s3States s3Moves s3Links 0) s3StockWords 5 = true := s3RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 2 s3Check = true := by decide +kernel
theorem s3Blocks : treeBlock 0 2 s3Check = true := s3Block0
theorem s3Known : Known s3Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 6 := by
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
    exact False.elim h
def s4Mask : Nat := 0xff00ff00ff00ff00
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 2, 4, 5]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 6, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [30266, 293439, 555577, 817196, 1079837]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 6 := by
  apply essentialLift (witnesses := s4Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s5Mask : Nat := 0xffffffff00000000
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 2, 3, 4]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 6, s5Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 6 := dagShiftLower (width := 64) (moveSchedule moveStages [2]) s4Stock (by decide +kernel)
def s6Mask : Nat := 0xffffffffffffffff
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 2, 3, 4, 5]
def s6Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s4Fact, s5Fact, s0Fact, s1Fact, s2Fact]
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[3, 5, 60, 3, 3, 3, 3, 3, 3, 3, 3, 3, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63], rfl⟩
def s6Sample : (Nat × Nat) := (0x1f8f47c3d1c8f4703d1b8f46a3d1a0f4623d160f4523d0f8f43a3d0b8f47e3c1f0f0743c1c0f06c3c1a8f0683c170f0583c120f03a3c0e0f07e3b1f0ec743b1c8ec6e3b188ec523b0f8ec3c3b0e8ec323b0b8ec72331b8cc6a33190cc62331f8bc7c2f1b8bc5c2f148bc3e2f0f0bc2e2f1c8b46a2d160b4522d0e8b4322d1d0ac722b148ac6e271c89452251488c3e1b0d06c321b0b84c24130f83c720d008342e070a81422050201402050900c22030480c0c030100c0203, 82)
def s6Witnesses := unpackWitnesses s6StockWords [30266, 293439, 555577, 1079340, 817717, 1341981]
def s6Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x33ee167d81cf908000033d8367ac1cf1919e10b3be167685cec839d70b3ac0e74c3cd8479af0735a1000000000000000000066948cd2039a30732a766501cc9059910731c180000cc682000033180e62c1cc28c000033080e60c1cb9a1972072dc200000cb68396c072d02659c100001966072c61e5881caf8792bd32540e4906c91820000323a300000c8e0391b072340e4602000000000322c164541c89859120721e1e414ac820390010000063fc1c7f02000031da8800000000000000000063b01c728e000031c8080000c718200000000000000c682600000000000000c66878a79b14c0e2941c520389b27134080000c4c83895100000624c20000000003122161e5800000000030e240000000001870040000000000000186d0c000000000c3212000030c41000000000186008000000000c2f8385d0b077160e810000183904000060a8fc1482000030500e09c1000018250b030680000c0b82000000000605810000180a33012080000c009000000000000000bfc9000002ff00dfdc1000000000000005fc85bf4140000000005f9c1bef120000000005f05d000017c006f7e080000000017b62400005ed02bd98200002f62100000bd02200000000000000bcf8200002f3c080000bce0578f3400005e3810000000002f1a0800000000178c04000000000bc50400002f120ddd930000177506ee6100000bb90377106ed4380000000000000000005d80a000000000000005d7c10000175624000000000baa040000000005d4c1000017482c000000000ba30400002e56d800000000000002e52100000b909000002e3c1dc741b8d8400002e225000000000000002e1c1dc2c3000017080c00005c182b8186000000000000000000000002df2500000b7b060000000005bd020000000000000000000b768e00000000000000b75076d4580000000000000000002da4100000000016d10400005b401b63156a48800005a747b4e0369a08000000000b4c8369122d200da3820000168d06d02659fc2b3e8400002ce45800000000167104000059c01b378200002cdc0d9b02b2e9f6561ec9a4d9301b250400002c92080000b240364706c8c0d8d900000000002c5e380000b170200002c48500000b1182000000000000000000161928000058601b0b0560e22c18100000000000000000005808a0000000002bfc25789caf0835df0abb0380000aea8600002ba8080000ae982000000000573070000000002b78856e82000015b904000056e01ad98b5908eb1c100000000015881ab0e0d6046abd0e00002ae63d5b46000015661c000055902000015630400000000000001555380000554050000154b14000000000aa20f54306a840800000000153c1aa684000000000000002a564d431fa850550610000000000a820550208000000000a808200000000053fc2a7722000029da0d3b0100000000029cc300000a6f8e000029bc080000000014dd06988c80000a61054bb1e96e252d81a590800002962080000000014b00695a180000a560200000000052a43a46b948c04000052282a44834880690a180000a420348208000000000a408200000000000000a399d47204000000000a388345c54000000000a2c86000028b00d15c100001456068a61d1481a288344e0c0000512c3a25034480a88e080000a23034430e87e250f81a1e0543a08000050e4100001438068662d0c42a170742d040000000000000000002840680000a0f82000000000507810000141d04000050701a0d834190a808acf7679ee02000027b60800009ed033c6500000000009e282000027880cf0c19dc1600000000000000000013b704000000000000000000275a5000009d584000000000000009d4060000270d1000009c2833830800004e081000000000000004e04100001380066fe0cdb919b682000026d614da4200001368066ca1800009b202000026c60800009b103361040000000009ab16000026aa0cd501000013530400004d4819a0240000267e0cce8599c833370800000000099a853340400004ccc1998853300400004cbc1996073242000000000000000000026460cc58d000000000000004c50298982000026240cc4020000130f065f6a4be42000012f8065e820000097886000025e0080000977832ea165cc200000972832e4065c414b706000000000000004b40c000000000259e080000967032cd0659610000096502000025920cb201000012c70658a14ac54958020000255e0cab0393c69277064e81c9cc10000126c1e4d4149a4193012000024be080000000012591800000000092b8524e2400004934192602000024941000009248323c36474148e410000122e2c000048b41915840000245408000091482000024500c89c1000012260644814854f9070e000024085480c1000011ff100000000008ff031fd04000047f018f69f1ec040000479478ee131db063b40c76418ea88000000000475018e9831d2063a20c70110000000000000046e470000000000000046bca000011ad080000000008d290000000000468c2000000000233250000000000000000000464480000000000000000000000011862c0000461418c089165700000459018b183162040000000000000115a20000045449000000000000004528700001149040000000008a4020000000004504700000000000000000008a00312f4625c080000896040000225414494588147101061f43c3e418798c000021de243b03000010eb061d40c3a41872890e4061c2180000000010e00400004358a85d390b90616a242d018570d0aa12152080000854030a50e14224280184f040000213a0c2587000010930e11a300000000000000000004200d00000000020fe08000083e84000020f80c1a148338306604000041941831070600a0bc14174182e02000020b21c154400001054060a6080000000010520400000000000001048280000411c1000010460606c840d02000010330605e20000081606000020560c09468120200000000000000000010230603058000080b82000000000405810000101504000040501000010130600290000080002fff05ff623fe8100000ff905ff00800007fb82ff119fe008000000000fea180000000007f482fe805fc04000007ef0400001fba0bf6c200000fda0400003f58400000fd50400003f50100000fd305f9c2be9e700000fa605f422800007d002f9f05f1e83e38100000f8d040000000007c602f8b05ef48800007bc040000000003dbc90000000000000000000000000000000003d9c800000000000000000007b00e0000000000000000000f5d0c0000000007ae02000000000000007ad8200001ea44800007a882f2f89e5c08000079604f2b05e5210000079402f2704000000000000000000000000000078f900000000003c78100000f1d05e1c78000078682f0b0800003c2810000000000000000000000000000000003bf0e77c8600001df008000077b8200001dec0bbc0677782000000000000000000000001dcc480000772820000000003b90176a2000001da608000076902ecf0dd9c0bb34100000ecc05d9218000076402ec70400003b181000000000000003af8800000ebd0400003af0100000ebb0400003ae8100000eb905d547baa0200000ea70400003a9817518600001d440ba7c300000e9d0800003a70100000e9b05d2e20000074b0200001d281000007498200001d240ba38400000e8a1000003a24100000e880400003a1c17410ae4ed1c9a0b92830000000001c920b92010000000001c8e08000072284e324c000038c417180200001c523b884800000e20040000387c170e84e1c040000386c170c0600001c2e0b858100000e1505c2418000070882df66dbe61800006f902df1040000000000000000000000037a876ee9a00001bb61000006ec06000000000375046e70c000000000373020000000001b921800006e402dc50c0000371016e18200001b7e20000000000dbe040000000006de82db61db681000006d98200001b640b6bc300000dae05b369b66426cc02d911db2008000000000d872400003618100000d84080000360c100000d820400003600200000d7f05ae270000000000d7005ace4800006b284d6405ab453564100000d5805aa820000000000d53040000000006a884d4f09a8270000000000d3728000034b8900000d2c08000000000692100000000000000069182d1c1c0000346c1000000000000003464268032000019fe08000000000cfe0400000000000000cf71c0000339d000000ce1199c008000000000cdf059b81b36c100000cda059a050000000000ccd0d9980b328200000cc9040000332016618a0000000000000000000cb82c000032dc165b020000196a08000065a02000019660b289100000ca10400000000000000c9f0800000000064f020000000000000064b8e0000000003219100000c821190208000064002000018fc10000063e8200000000031ec263a8c000018e80b1cc1000000000000000000000000c6b20000031a8100000000018d208000063402000018ce0b164e00000000018ae131581000000000189e380000627020000000003134162602000018960b0f8d0000000000000030ec300000c3a0583113058260a82c0c258121b014460202c02098020800005fe88000017f80800005fd82bf61400002fd415f984000017e40800005f882bee0c00002fb415f194be2057ba2af64400000bd60d7aa0800005e906bcd140000000005e584bca0578a2af0c25d436ba50d74222e7c25cd88b9a0400002e6415cb84b960400002e5415c906b8f0d71c0ae3025c38a000000000000005be940000000002df0100000b7b056d48ada4100000b660d6c422d84100000000016b43ad48800000b4e1000002d34100000b4c0569022d1435a202b420967a2ace4400000b38056623acbc259702b2c096560aca8158e1cb1b0563212c60158b040000162a0ac50158904b110561e12c38158604b0b0561212bcd657902af00800002bbc157606ae8115ca18000057202000015c60ab78556e04adb055b212b58356986000015a408000056882acf0959c0ab20656304ac50558612b00355e86abc0557412ae4155b84ab60400002ad4155906aad1555808000055582aa9095500aa98200000aa50554610000055084aa00552472a44154784a8e0551812a28200000a890550a22a0c253f88a7e04000029f4100000000014e848000053982000014e408000053882000014e008000053782a5f414bc08000052e82a5b0800002968152c82000014b00a958252a82000014a808000052886a50040000293c152684a4c040000292c152484a335941f22830300000a0b0541408000000000000000000000005018e9f730000027d81000009f4080000000004f9049ee100000000004f604000013d21800004f4029e50d3c61278814f0049df040000277814ee049d90c0000276014eb82000013a6200000000009d2040000000004e8829ca1c0000272414dba49b214000026c024d7040000135810000000000000000000269474caa0000013280800004c9829900d31c1000004c5089831c00002608100000981052fc1800004be04977152ec0800004ba829720c0000000004b804000012de0a5b8100000000000000000004b38e000012cc0a594100000964040000258c100000962052aa6a54050000094f040000253814a6049481128c1251414a10693e1126c424d410000093405264124c414978492e05258124ac1494849260c00002494100000924040000248c14908491c1522c3245410000091405224100000488828f864000023dc14790a000011e20a3c014709e8e0040000237c1000000000119e800000466840000000002314800000000000000000000000000000000022f48000008bc0400000000000000000011721800000000089c7513608000044c848980512c10000044a8289404000000000000000000111840000043e9e000010f80a1e82000008790400000000000000000000000000000000086c350d6080000435028670d0c818000043182000010c40a170600000000010a258000000000850040000213c10000084e05078920ec141d02000010720a0d8341a8283308000020c8141882000010600a0bc100000000000000000000000082720000020981000008173c0000205814090800001022080000408020000101e0800000000080d0900c3a01410000000000000000000402027fc2000001fec10000000000ff4080000000007f808fd279f9c2000007e604fc42000003f00400000fbe09f7813ee827dc04fb60800000000000000000000000000007d32000001f481000007c438f841000003e08200000f8009ef043dd8200000f7409edc33c4dc78804f0e09e1033bf8a77d080000000000000077a0ceee1800003bb0200000ee61800003b88475960eae11d5033a9820000000001d3070000074420e8411cfc339e8473b0800001ce8139b0873210e5831cac1000000000000000000038f9800000e3c0800000000071d0400001c70138d8200000e3409c602382a67020c00001c04137e0a6fb0400001be4237b066f30c00001bc81000006f104dd829ba82000006e90400001ba01372086e304000000000000006dc1c00001b6c10000000000db408000036c8200000db009b2cd365020000000001b241363066c30c00001b081000006c10400001b00135d8a69b80d3409a602000006970400000000034b0200000d2a09a0933408200000cfe10000033f0267c0800000000000000000000000000003391400000000019c41000006614000001980132f0465a10cb20996010000065704ca81994c10000065204c9e1993810000064d04c941992413240200000c8e0991033218200000c84098fc30000063e04c7810000031d8200000c74098d8431a8200000c68098c820000063104c600800003178262c0cc22d984013058a60a040000180c73008460004bec5000002f98600000000017b460000000000bd41977cb000005dc0cbb60976032e98a5d108000017401000005cf04b962172810000000000b88300000000005c3040000170812dc1400000b6a196d012d98200000b601800002d7825aa14000016a41000005a7080000169812d1085a1040000167440000000000b380800000000059b04b283800002c982592040000163c30000058e040000163412c40a57840aee0800000000056e24000015b410000056c040000000002b58200000000015a420000056804ace0800002b302564080000158c12ac1655704aa42954020000054d0c00001528300000549040000151c22982e52e08a56194a420000052804a4c1000002928252110a3e1146c4000000000000001440b0000000000a1e0800002870200000a1a093ed227d02000009f0113d4327a0200000000013b47000004e520000013883000004e10400001380126e864db0800001368126b084d5040000134c2268064cd0c000013301000004cb0498c293141000004c40400001304325f840000097c08000025e824b910970080000000000000095e4800002570200000000012b41000004ac04000012ac124e1e4990c00001260100000497040000125812488a48f080000123810000048d04914191adf234064650c8c80918c123102000008c01000000000045e08890b111432200a43e0887618000021d0243418866090c03000000000000001094b0000000000848080000211824220400001084120f840000083c0903512060240a08000010241204020000080e09010300000403048040800000000000000000000000000004010400000fdca000003f6040000000001fa82000007e80800001f220000007c608f8421f002000007be0800001ef023da107b01000001eb82000007ac08f4841e8040000079e0800001e7023ca107920800001e4023c6087881000001e1820000078408ef841de820000077808ee821dc820000077008ed431d9843b20476010eb431d584000007540800001d4823a51070ef0e1810000000000000000000000003840800000dd101b9823710800000dc011b70436d046d61000001b5023690400000da011b3043650400000d9011b0863600400000d7c11ae8435b0800000d68100000359046aa2000001aa02000006a60800001a90233c5867218000019c023370400000cd8100000000000000000000000032f1c642700000190020000063c10000018e820000063418c545000003130800000c4030000030f0461818c2c10000030a0461010c143182023020800000c04117e0a000005f608000017d022f90400000bd4400000000005e8080000000002f3045d838ba43000002e8045ce08b94217202000005c608b84216e882c95059008b18200000000000000000000000000000586180000000002ad5855610aa03000002a60854618a84214f060000053a08000014e020000053608a603000002970400000a581000002950452028a3c10000028e0451618a281144820000050c1800001428200000508089fc50000027e044f618000013d02000004f208000013c02273144e210000013802000004de089ac40000026a04000009a4100000268044ca18990100000263044c018000012f8225c0c0000096c10000025a0400000964112a0a000004a60800001290223478000008cc11170a0000045a088b0110e2021b04000008681000000000043208821100000206080000000000fe92000000000000000000000000000007f01000001f420000007cc1000000000000000000000000000003d83800000000000000395107241000001c70838c087102000001c30438408000000000000000000000000dd1000000000006e410d51e000003520869c2000001a60400000000000000000000000000000d2820000032e70658100000195043241863c30c70218c083160800000c5021870c30230000000000000002ec5800000ba8217308000005c810b882000002e0085b430ada415a042b20800000ac021550c2a808548200000151042a00800000a78214e0400000000000000000000000000000a3100000028a080000000001440426a7800000988800000260080000097820000025c080000096821261c24a080000000000000000000000008e12000002360800000000011a04000004641084a0108040000041c10820600000206080000081020ff0c1fc08000007e04000001f6083e81000000000000000000007910000001e208000007802000001de08000007702000001da080000076020de381ba08000006e020da081ac20000006a82000001a808000006982000001a4083306000000cb04000003281063860000018a1000000620200000186082f8505e820000000000000005a9000000168080000000000b304000002c81000000b104000002c010509e09f080000027810000009d0413028000004b8209604000002502000000930411e200000047020000011a080000046020000011608210700000083040000020810000007f0c000001f810000007d04000001f0103b8a000000ec081d410000007110000001c010000006f04000001b810348a035d0003a00001 0x1412c3c4fd80d13f693cd043d216a0c4858fb0f169e04c503b0e131e6313c5188169a3292380c50228008475a4c140cc385a624f131c6315a59894f12620b368d048de31408980215d8c48003a4f15d493c47398c340af48574b12140ac3c47324f169001c57424f15cec485a300615ccc48d023d215c8c4850230f3387250d12bd3b436f4ad053d27406f48d84b129612c49571b12144ac4150530f9436c3d501b0f1386c38c3aa5253529414c6a4f50ea9313c424b2cd864d36f9904d7863d33618d48dc6201e10d046c033d0890c5369c04dda5013169c0355a500d169202a5a3809968a01e5a2004968600e00530f1682f48584312167ac38c39a4c4f0e92c59e18d48da6200888c513f0035599809b0e693c4fc30f3380f4459fb0f967cc3d59db0f1370c38c3924f56749313c324b2cd264133318d48d86200880c51672041599009b40ec3c583bd2166e04c56f24f15baf48d9ab12166ac3c599b0f1662c3c56d30f15b2f48d990d31664340d98013166004059780a165ac3c56bb0f337ef44d82b0f960ac3d56b30f137ec38c38a4f50e293139724b2cca64133298d48d66200878c5365804159600d565601d37180215aac3c56a3d22ccc94c3332501652324593b0f15a4c3c568bd2364c04c593010164a0345683d21644c3c5673d2364204c5908101412c3cd8fbd2159ac4858fb0f33a0f45cdebd11638c4358d30ff608c3e58230f5598c3c4e830e537ac38c52250f11893fc3724f514893744624cd0dc93140c24b4f0892cb45990ecc8641aeb98fcd1663733218d4bae6332de18ac9fe62726698848d462098b0d0e59833f18b0cdc59833315a0cac4943270eb8c7c35831b0b60c5421c314da0010f670041d9b00fd68003759c00d566c03359a00ad65c027595009965001f592006d646013590003d63c0090010021632c3c58e30e163093c49b18c4f066202348c5021a00858cbd31632c3849a98c4f046205890ca48d0314086002162e9484c1a4f1306c3c58ab0f162894858925316229481aca4f06b2c3c12118c048493c587b0f161c94858698c1634f4458c313162c94249a18f56266293c098816203292338c5161802908580213fe93c5123d31434f48d013121614034d03810340ec3c4e7bd11604c3844e250511693dc2f24c4f0092c3439904bac63d57d18d48cc6201870d0459633d0850c5161004158380f560c035582809960001c5813d1126693d3bfa4b08ca6200848c5160203e57f80995faf482e7b0f15f4f4457cb0f95f0c38511250943293e2f524daca49322e724c139c92c49918f55ee63144b18a51146253bf1880bd43292660c50610029165009421000857abd215e863c5798cf1612f455823d11442c4250c30f939ac38581a50f40093e57f24b13506434c618fd26263d44a98d511263157e18af0b662540b1884ef862036f0d0cd7433f3428cd4baa33157d8cad5ec3292dd8c7c9fa31b2658c548c83141e0810c6be03f18380d459203157900ac56601f124806c3ac0130d5003c2d600908380213f293c504b0f11e29304fc30e13f29314e4a4b13166315771894ef662053e8ca48c6314083002001093c47418c13eec3c474a4f15d603457500714fa63457400613ecc3c57280d1594c414fd30f958cc3d4fab0f1570c384d2a50531493d42aa4c4ef492c36d9904d7263d53e18d48c46201de0d046bc33d0828c515e003657780d55da03457600a95d202657380795cc0125720039568c38570a4c4ef292c53d18d48c26200820c515b80264fd80215bcc3c56e0d015b604056d00a156ec3842a24c4e5892c53c98d48c06200818c515b003556b8074dc800853d25015aa32456981015a40345678101412c3c4fd80d157ec3955b30e154293754aa4cd0a493140a24b4eee92c54618dd4f063552f98ccb7262b27e189c99462122f98814b033751a0ccc56232b1240c9c3aa31f0d48c6c2d43150810c515c403757000d55be03356e80ad5b202756b00995a801f568806d5a0013567003d59a00900480213f603400418f1596f4456530e158a93255f24b134864156498f531263154a1894eec62036d0d0551032922f0c5077404156400f42020084fc8101306c3c51624d06b2c3c56118c158cf44562b10931063d54d18d55886293ba988150e3355618ca48ba3141ae80f549e03556080a42000084e480f157801c55fbd1157cc4249824f55309353ba24b150c63522e188149a33507f8c5157a03e55d809957400e55a0cf0ee6c3822da4b01fc6205578cc955232a0050c5156e0324fa0045568c384c3a4c4ee492c22d18801fa3144c2809956601e4fd80215620285560ca155892c4979894ebe6202020c501f8008557b0e125c9313af24b08b262007d8c5130a032557007955a01d5558070dd40082db8c71552c38495a4c4ee292c55418c954e6262db0ca87ac3140d400341f400855c30e556cc384d124dd30893349524c502692d3b7a4b0db063735c18ccb6a62b27d989c99062122b98807703371ae0ccc55e32b1238c9c3a831f0d38c6c2d231507c8c5156a03355900c9560027555009954c01e552806d54800f004802154403c4b824f153cc384b824c953292c00418c5526625409188150832922b0c501f000854e0100dd40344b830f1532c3c40480c1542f444d23109540c3e54fb0f553ac3c54db0e153493e54c24b125263d54918950226202d90cd550432922a8c5055a03554b80c41ee008549b0f1458934547a4f048462454abd11528c4249424f552493540824b15226425408cd552031d22a0c51484035123009551c01d07b0021512934544a4f150663454230f150693051c00d1518f4436d3109516c3e54530e1510942543a4f950c92c49218f4b6463554298c55046295409894edc6202638c503a203554000c546c02951980941ea00853f18914eac3c53e80d14f693053424c14e2c38533a4c4eda92c26318801e831453d00d54f202653ab0e14e892c4c098c53006253b61880dae3353230ca498a3141ad80c41e60082db80714e2c38491a4c4ed692c22c18801e431453800c94de026537007545800853630f14d603053400c14cec384d024d9244931407a4b13006325331880b623292c68c7498831412280941e200853230f14c663053e30e54f0c3853ba4dd4ec933539a4c94e492d536a4b133e6374bf98cd24063153518ad4d2627532989501c6213b51880dac3372d80c7c9863141db00dc6b403353100ad4c2027155807c48801b0e8004c2d000907800214ba93c48f98f14bef4448f24f4ed292c2d798a94bc34252e0ca94b6011077802149293c51f18f14b203c1a5a4f149863c5208cf14aac381a5a4c949c92c48e18c54866253b418814723292298c514640250b380214a604052900a14a201c1a5b0f149063051e8cc149cc3c523a4c147863052630f148033048ea4f042893048e18f1492c3852424c948e92c52318c4428625522988146e3292290c514620250b30021486c3c10a24c1476330520b0f148063051f30e147a93251e24b123663151d9894ece6200b2802147293c51c24c146e62452c3d10774c4252bb0f94acc3d52a30f14a0c38527a4f949a92c48d18f455a63552598c949463152218c14846253b298803a233551f8cc947433051b0ca48a031451800942c800851930f146293051724f145863451a3d1123293d3b224b146663522798814603350b18c5145e04251680a945601e571b0e5598c38563a4dd5809334f3a4c957292d551a4b133c6374bf18cd23063154b18ad51a62741e989500c6213ac9880daa3373590ccd4fe32b5300ca54b43272d70c7c9ea31b2610c5489a3141da80dc6ae03351a80ad454027155007c48001b0e7804c34000f0b080241d800851330e001293c4be98c4eb06205140d048983140758020014c3c5133d21448c48511a4f1448c3851018f52f86313ab98814443292258c5143c03d075002001063c510312000e63c50f312144ef48512b0e144294850ba4c943e63d4bd98c51106253ab1882ce434d2250c5143a03d0748021434f48d013121412c3c4ff8101434f44506a4c12ec63d50b18a4eaa62050c8cd54283292248c506a403d50900a41d000850b252142894850898c142293c509252142063050dbd11430c4850bb10b4009484ba98f512663550a98a4ea86203420cd54263292240c506a203d18280d541e0290738021412c384bb98c4ea66203230ca488e3141a980c41cc008505bd1141a9304bd18f4ea4620cef8cd53be3292230c506ac03d0728021412c3c505bd213f4c48504b0f140ec3c4fbb0f13ecc3cce23d11404c3e4ff30f53eac3c4df30e30ee93d41d24c4ea292cb3799053bc63522298801c8314504010540c035502809940800e50130e12e86313a818814023292220c506a003107180213fe0344ff3d112e663d4f198d4e9e6204f08cd53fa3292218c5069e03d4eb80d41c40084fd80d13e8c3841c24c4e9c92c4f718d48846200708c513f20364fc00d53ee0264fb00391fe62447f24c13e601c4fa30e12e49313a6a4b08826201a70cc41c03144e480c93e40264b830f12e263c4f730e0bce9324f6a4b12de6314f61894e986203588cc89823141a680c41be0081a5b0f13d46304f48cc069803c4fd30e53eac384f8a4b132a6374bc98cd2dc6314f818ad06a6254021884e946203670cdcd603334f78cad3d63292d68c7c9e631b2600c548803141d600dc6aa0331a500c53d002b154807c47e01b0e7004c33c00f0b000241bc00847c98911f09304f3007137cc384b6a4c4e9292c21f988069233106e8c513ca02644a30f13c69484b618f13c29484ee30f13b8c384b598c4e906203230ca497e3141a400c41b8008ce33d113bec3d4ef30e13ba93d4eda4f0d369324ed24b30f263d4b518c53b26253a39882ce23413578cc897c3141a380c41b60084eb18c13a83304eb24f13a893c18330f13ae9484ea98c13a63301a300f338af4450630f5414c39501b0e140093e4fe24f53ce93c4f224b30f063d4ca18dd2f06334b498c53c462b41998950046213a21882ce03413668cdcd5c3334f00cad3b03292d60c7c9e231b25e8c5487c3141d580dc6a80331a280c53a402b154007c47c01b0e6804c33800f0af80241b40084e7bd2139834c4e7bd1122e93d3a1a4b139c63521e98801b231400530f1398c38004a4f122c6313a1188087831406c00213a0f444e6b12122a93d3a0a4b087662006b8c5139604c4e130e12289313a024b087462006b0c513920324048099382f44489b0f4e7ec3821ca4b01aa6204e40041388f444b424f4e7c92c4e318d48706201a20cf41a83144e23d2137033c4e10071382f44c3a30f4e7ac38b35a50486e92c06998813783414dd0cf936a3324d78ca80163144e0010537e0324df0045378c3848924c4e7892c21b18801a43144dd30e122293139da4b086a6200688c51370c384b3a4c4e7492cb3b99048686200680c5136e01e4d98ca2cec3404d9a4b122062538618813643351fd0c5019e0084dab0e121e931385a4b2cea641219988019c3144da007936201c4d7b0e121893139ca4b135c6324d69898b5632a1e90c5033600d066802138ef444e2b0f5386c394deb0e30f493d4c9a4dd2cc933485a4c500292d39ba4b2ce864136618dcd5a6332d518ac9e062725e18848626201d50cdc6863331538cac47a3270e60c7c33431b0af0c541983144dd810537203e4db00c93600264d600780040084d33120dc6040ccdbd2134ac484cdb0f0f8403c372010134e0344cd30f0f8003c4d180f134293c4d0189134cf444d2b0e13489414cea4f933093c4caa4c934492c4b298c92c663142898950006202d48d0533e3292180c5054c0414c900f41960084cea521334c3c4cd30e12c46313ff98813323292178c501940084cdb0e133093c4b098c4ffc6204cb8ca485c314064802132a9484c93123327250cce3d2732cf484d53d13328c494d4b0e335094a4d4252533c9484ce24f932c93c4ca24c932692cc3499252c86324b018c50d26253fe9882c6a34d2d30d04c6a3292168c5054a0414c880f41900084c7b0f11d69304c53d2307494841d24f1292328cc7013131c04047300c12f8f4c4bb3d232e8c484a400711e293041c24f128e3284c581011d20304c198d130c01c4a30ca130e03c4c28091306c3c4c0b0f13006304a28071314f444c4b1052f2c3e4c430f52dcc3c4c230e12ca9424b1a50509e9313fe24b13046364af18c506a6304ad9880d923413558cf52fe3352c18ca52a631d2160c507220411a100f44780254a8807929601d4a200703cc0190638020010c3c4bebd212f8c484bbb0f128601c4bd3d212f2c484a100712eec3c4bb3d232e8c4847f00c12e4c384b8a4d906e9313fda4b12e063641b98c52b46204b78cd4b043292158c504760254a800783ca01906300211f00304b5b0f32d0f444ba30f92e6c3d4b730f12dac38c3424f52d893641ca4c4ff492ccaf98f512863641c98c52b2620b1a0d052d43352c08ca485431411d009529e01e0f2006418a0084b43d212823284b380f12ca9484b130f12c4c3ccb0bd212c6c484b0b0f106e63c4a700a12bef484af192129a0284ad30f12b80344ac00312ae00c4ad30f12ac00c4aba4c12ae930cab30f12b093c4ab24c32b2f484adb1212b2c3c4aa8030d2693c4a9b120d2493c4a830f129c3304a830f129c33cca7bd212a2c484a7b0f329a3484a68cc064293c0f49891296c4819024f03d06244a3b0f128ec384a1a4c928c92c14a98c528062549f18812783314280c9472c31a3fc8c5128a02949d00688520084a1a4f128063c49f24f1278c3c1ca8c6127493c1ca0c63282f44ca130f5292c38ca424f929093d4a224f12849324a0a4b327e63d14a18c527e62549e98830ce33d49d8cc50ce3251c98c68ff0314b178104c5e02949c8068850008cb349432f6f4ecbabd2b2f0f49cb4bd2131af44cc63129318c494bf31212f6c414bc30f92eac3d4b4b0f12ccc38c3325252c89424b025050cc9313fba4b32ba649c1999212ba63141998c12a8620b170d34d8c3413550cf4c5c3352c00ca52a431d2138c5071c0411a080f44720254a6007929401d49c00703c6019060002126ac3c49abd30b9ac3c48bbd11266c38448a50510e93dc2ea4c4fe692c484990520e63dc8098c51c06203410d04ba833d4990cd4af63292130c5060604116400f446c02545f007817e008497807125a01c2bd0cd0fe4c3846fa4b0af2635212988046a33145e8ca817c31449700c925802649580780100084930071246c3849124c4fe292c49098c51bc6202bc0ca497631411a009517801e05e8020aee63448f8cd123a93c48e18f123633c49830e5254c38494a4dd25093342624c4fea92d3f7a4b124e63749298cd1f463147798851b66204920cdd24033548f0cccafe32b2bb0ca49dc3274678c7d19431b25d0c5484831448d00dd23203314080ac470027119809518801f45d807915401b0e5804c33000f0ae802417800800430f122ef4848b0131228010488007121c01c2ba8cd1226f44c32b0f4fdcc38c81a4f51b492cb169904ae8635211988046433145d0ca8176314489010522203e48780c921a026486007800e00800430f1214f48484b12106e63c483007120cc3c483bd23202648482807106e62447a00a11fe01c47f00c0fd8c3847724b11fa6202b78cd51f831d2110c5046203145980a915202547d807817400847c80711f003047b30f11e833c481bd130c4c3d3f530e120493d476a4b120263e48018f51f463c47b9882c4c3412b70cd51ea31d2108c5046003145900a91500254798078172008478a4c11dc93c4588ca11e004047480c11ca00c47200311dc93c47180311d8c3c475a4c11d001c47424c11d2c3c47380711c863047218c11cac3cc7198f11c6630477bd231da948476a4f1160328c7501311d404047300c11c400c46ea4c11bec3842724c4ef092c46f18d4ada629210188045e32505c0c511b80353e000991ac025469003401000846cb0f11b093046a80a11aa93046b30f11a802846930f31b4f44c7030f91c0c3d46db0f11b4c38c30a4f50c29313c2a4b2c4464131118d4ad862920f988045c32505b8c531ae04146b80d4f8402646980951a200d003802119cc3c2d024d119cc3c467bd2319ac48466b0f0b3e9342b598d11963404638041192c3c463b0f1194f482b518d319034c4640d0118c010461b0f04529304608cc045a024461b0f0458024460b0f04560244623d23184c4846130f04509304600cc045402445eb0e117293145ba4b109a63145a9898fd26204598cc516231445e00d515e0262b4807483c00845ca4f116ec3c457009116ac3c456809116633c458b0f115c62445724c115ec3c4569893174f44c5f30f917cc3d45db0f1174c38c5c24f517093145b24b30c063d43018c51686263f4188316433d4590cc5160314b100104c400354560098ad001d20e802115293c454a4f1154f48c54252115093cc8abd17216f4449b310d268c3fc98b0f9262c3d48c30f122ac39485b0e3120943c4324ff0be93d44824dd10c93342fa4c4fe892d3f3a4b3210643c8218ff1e463d48418dd20863347918c51c26214681882d02343b0f8d06ba633f3408cdcc3e3352e98cccaf832b2b38ca49da3274660c7d18a31b25c8c54838314981010e58e03f18100dc58e03313f00ac46e027113809517e01f455807914e01b0e5004c32e00f0ae002416400844eb0f1146f4844e312114a03c00530f1146f44004a4c112463d3f3188114433520d8c5016200844da52112893c44d30f113ec3844ca4f112893200398c510a6253f29882c8034120d0c5016000844e80f1134c3800418c4fc862044c0ca48323140578021130c3c44ba4c1138f4444db0f9132c3c44898f4fc662044b0ca483031444780c415c00844a30f0010c3c4493d21122c48447b121148f44450b121140c3e44f30f112a948449a4f912063d4421894fc4620b1e0d3482e31444700c415a008445bd230bc94843624f1116f44443a4f4fc292c44199090d66304450cd510231d20b0c5044c02543f807415800843218f110ef48c2e992110ac3c441a521102c4843f24f10fcc3c43fb1210fa93c4463d11112c48444310910c93d44224d4fc092cc2d992110464233f0cd510031d20a8c505e003511280950f801d05580210e8f44432b0f4fb4c3841618a482862010f0cc415431443bbd110d093d3eca4b106a63043c8cd505631d2098c5068003d10e809415200841c24f10eef4842aa52107493c43b00a10e693c42a24f10e093c43a3d110dac3d3ec30e10bc93e42d24f50a493c41924b2c7664141518a482462010e0cc415031443901050e203243780a50d893043630e10c893137324b0b1a31d2088c5044802505380210daf44431b0f4fbec3843598930483294120c7482031411180c414c008428992106e63c4280cf10d0f48427992107263c43380a10c863041b989109c93c4268cf10caf44431b0f4fbcc3843124f50c292c42e98f90b263d42618f10726264189882c4e3412b28cd504431d2078c5044403143000a814a00842f30e10ba9313eba4b10b831d2070c5043602505200210b4f4442cb0f4faac3841e250905c32942c0c7481a31410d00c503c029051802107093c42b00a0fa8c3842524b108a62920618804323310510c510a803242980a506e63c42800a0fbac3842724b106e6264249880ac63354210c7481631411080c509a02a0508021094c38424a4c4ee092c20518804303250500c51090032404809908ac3842224c908692c42118c49d66253e99880d523322760c6897031410b806413e00810b0091080c3c10a24c107e33010a80910aac3942930e10a2937427a4cd0989313ee24b4fa292c42598dd06a6324239880d8a3373538cccac432b2750c9d08c31f4208c7496e3152048c5071603719f80cc4f602b110009c42602541f007c3920130ca803c2b600904f002107864841c24f106e63c41c30e106e9313e824b106c31d2040c5067c031109009413a00841d30e10729313e7a4b106a63c41a0c7480e31419e80c442202504e0021064c38418a4c4e7092c203188042032504d8c510600324171921050c3c41430e10466313e71880b1a32925b0c5041e01904d0021046c3c4163d11056c3d41530e105293d413a4f104c932412a4b104863d41118c49a86253e69882c723413530cc89d231a25a8c5041c01904c802103e63c40fb0f103a33040e98f041a02441030f041693040f192103833010600910f4f4443c30f50eac3943730e10d493d434a4dd0cc93342fa4c4fb692d3e624b10b663e42b98f507a63c41d98dd0666324179882c703413620cdcd483332b08cac9d03274168c7d04231d25a0c5480a3141c500dc67803313d00ac43e027105009503601f0e4004c32600f0ad002413000840ab0f1028f48bec3120fb0c3cbd20d30f4834039700c10320103eb1890fe69483f1a500fc293cbeba4c0f8204c40b80d0fa8c3c4058d00e5803040a8040fe4c3c3df8d00ebc03040930f0fa40343df00d0fe293c407a4c0f7a0403cd80d0fa46243f824f0dcc9303e38100b6e01c405b0e1014932404a4b0fec6313e91898e106203cd8ca50103262018c5012e00840a3d11008c3e409b0e10009423fe24f8fea93d3f7a4f102293640824c8fb89313e8a4c101c6352b018a49cc62520118804f23291048c9412c3143e58108f8c0413de0100f5c03e40680d901803540380d0f3401e3cb0048f2600e3f698c0ff693c3e824c0f9404040280d0fd66304023122fb29483fd24f0f9e9303e48101006034bed3120fdcc3c3dc8d00e160303ffa4f0ffe93cbff3d210009483ff24f0ff6c3c3e824c0ff23283dc0100fda0343fdb0f0fd60343fca4f2ff4f483fe3120ff4c3cbe7a520f9e9303fc0ca0f6e0403eeb0f0fec04037200a0feaf48bef3120fbcc3cbcf0130f3c04037180a0fe4c383f624c4ef092c3f898d48026203f48ca812a3143f800d4f7002a3da00a4f3201e3c900380100083f680a0fd893c3f580a0fd2c3cbf73d12fe6c3e3f9b0f4fdec3c3f730e2fd493d3f524c4f0a92cb051904c146352001880fd032a04a0c52f520413d480d4f6e02a3d980a4f3001e3c8803800e00800324c0fc893c3f230f0fccc483f2b0f0fc694837324c0fac0343f0b122fae94837324c0fba93c3eeb0f0f6c04037500a0fbec483ef30f0fb89483da8100fa09303ea30f0fac0283ea30e0fa09323b824b0fa66291ff98801263143e280d4fa402a38400a4f2000e3e824f0f9c93c3ed3d10fb2c3d3ec30e0fae93e3eaa4f4fa293c3e7a4c8e7092cb061904f9a6291ff1880124314bd58104f880353ce80a4f1e00e3e524c0f706303e524f2f92c483e5a520f929303db98c0dd093c3e2a4c0f8e0343e2a4f0f8cc48be22520dce93c3e224c2f4c04c3d300d0f80c3c3df1890f80c383dda4c8f7e92c3dc18c80106313db1894f686203d90cc8f7a3291fe8c501220083dda4f0f7093c3db18f0f6893c3d924f2f72f44bdd30f4f84c38be0a4f8f8293d3de24f0f749323dca4b2f6a63d3db98c800e6313da9894f66620b018d04f623323018ca47f83140480020f5e0343d73120f5493c37324c0f4e04037500d0dcc9303d530f0dd493c3d3a4f0f58c483d5a520f5293c372a4c0f5004c3d30100f46c3c3d1b0e0f3e631b811880f443291fd8c5011e0083cfb0f2e0493c3d230e0f4293c3d024c8f3c6313ce9882c0c3411fc8c5011c0083cca4f0f366343ccb0f0f34c483cc24f0f2cc483c924f0f209303c70100f280343c930f0f2093c3c724f0f26c48bc7a520f2293c3c7a4c0f1a040c00c943004f4940c3d1302cc4a40b312500cc4840130f9002c38bf1253afc094abeda526f989483fea508fee93e3fa24f4fce93c3f124d8fc09323eda4c4f98930b011934c046352ad98a49ca6251fc18804e83291040c9411a314bd28136f3804c3e40108f860413d80100f5a03e3d280d4f380343cb8078f2a0123c60038f1493cba8bd20ef4c483a8b0f2f1204c3c480d0f0ec3c3bc30f2e7af44bc030f8f00c3d3bbb0f0e7ac38affa504bfe9351fba4b0118620b8a8d04e2a3350058c52f0c0413c300d4f0a0120028020f0493c3c13130b9693038124c0f00f443abb108eaac3e3a1b0e2ea093e3bfa4b0cf86352e918c4efc6291fb18805d83351630cc41163143968104e3603538180c4efa0293a730f0ef60343b9b0e0eda9351faa4b01146203b08cd40143143bc80d4ef00120030020ee6c381fa24b01126203958cd4ee40323b880a8ee00120030020edac383b624c8ed692c259988011031439500d4dfa0293b430f0ece6303b300c0ec66303af80a0ec2c383b024c8ebc92c37e98a4eba6261f9188010e31439480d4dd40083ad8100ef4c393bbb0e0eec9373baa4cce949323ba24b4ede92c36198dcd446333b718aced46293b4989c9646211f8988071233719d8ccceca32b3b20c9c38e31f0c88c6c2b23150430c50e6c03739400d4e400333b100aceb80293ad009cdf801f37c806cde6013378003cdd2009004802000c93c3ac3d20eae9483a9a4c0eaac48ba82520ea69303a730f0e9cc383a6a4b0e986291f818806743310428c50e660353a580a4e9093c3a324f2e7cf443a930f4ea2c383a824f8e9e93d3a524f0e9292cb001904e8e6291f798806723310420c52e2c04139900d4e8a02900324f0e86c483a10130e8001039fbd10e7cc3d39eb0e2c029411f724b0106620b8b8d04e4a33539e0104e7603e39d00c8e7202a39c004800a00839aa4f0e6693039898f0e6a93c399a4f0e6293cb9a3d22e64c4839b2520e6893c39924c0e6063c39630f0e58c38393a4c8e5692c39218c8e546291f6988010431439480a4dc8008393a4f0e4893cb92bd12e4cc3d39730e2e5a93e396a4f4e5093c39324c8e4a92caf91904e466322f918a47d86200408c52e0a04138280a4dc600839080d0e3e93c3903122e3c04c38f00d000c93038d18c0e3493c38e3120e3694838c98c0e1c93038930f0e1463038930e0e1c932388a4b0e206291f5988010031438300d4e1002938724f0e1802838524f0e1093c38324f0e2ef4438b30f4e2ac3838a24f8e2693d387a4f0e1a932385a4b2be86412f818a4e126261f498800fe3143838104e0a0353800100e0403438124f0e0093c381b120e0204c37f8100dfa93437e3122be094c2f824d0df004037d00d0df093c37b24f0df2c48b7a8130dee04037a80d0de6c483778100de2034377a4f0dda93c3783122dd804c3770100dd803437424f0dcc9303720100dd403437430f0dcc93c37224f0dd2c48b72a520dce93c372a4c0dc6040ba0bd16e6ef44bab310eea8c3fba230f4f10c393c230e0f069433c0a4feef893e3be24f4eb293c3ab24dcea89333a224c8e8292d39ba4b2cf6643af79906ba263f36018dcd4263333d98acbde6292e8989c9626211f418825d23439628cfc70833719c0ccc5d232b1628c9c38c31f0c80c6c2b031503f0c52e30043b820106dfc03f39780dce4403538e80cce3002b38200a4dfc02737d807cde801b379004cdd600f371002400400836e3122da4f4836db120da4c3c36e80d0da2c3c36c80f0c8c93c36ba4c0db8f4436db0e0db494136a24f8da093c36724c8db092c2d49904d9663d36498c4d8a6253619880d4033236b0ca49603140e28104d7e03d19b80c40fa00836a2520da2c3c368b0e0d906313611880c8c3292578c5066c03103e0020da4c3836824f0d8e6313609880bba3292570c5066a03103d8020d9c94800418f0d96c4800398f0d90c3c36430f2d8ef48364b120d8ec3c3629920d8493c36124f2d82f48361a520d8293c35fb122d99250b69bd26d9ef483703d12d9ac4936fb0e2dbc94a36f2524daa948369a4f8d9e93c366a4c8d9892cb621924b4c64136518f4d8c6313621894d80620aed8d34d3e3322ed8ca495a3140e10104d7c03d19a00c40f400835cbd22d3c64c34f1900d7633435b1900d6cc382f3a4c8d6a92c35618c4d6862535198800f200835cbd10d60c3e35c30e0d5693d353a4c4d4492c3501908ab462a35b8cd8d6633434a0ca8d1c01103c0020d626342f38cd0d60c4835798d0d363342ac98d0d583403488cd0d26328355bd20ab0634b4c8d30d323403480cd0d2432835498a0d50328353a520d4c6283528ca0d466343513122d2c64c34b18d0d4094834eb0f0d3ac3834d18c4d2e62003b8020d34c3c34ba4f0d3cc3834e24f0d3693234c98c4d3062534b18800ec008349a4f0d2263c349b0f0d22c3c34a3120d2493c34818f0d1cc48b56c942d5cf4935e3d12d74c4a35d3124d64c4835730f8d5ac38b522524d5493d35224c4d4292c34f9908aae62ab4a8d30d2a3343478ca8d1a01103a8020d14f48343b120014c3c3453d1001293034198f4cfa620af70cd495831403a0020d0c948343bd10d0cc3e34118f4d0063133e1880bd43292558c50cf40310398020010c3c341bd20d04c48340312000c93033eb120cf894833d3120d16f44344b120d10c3e342a520d0893e34098f4cfe63133f1894cf6620af60d3495431433c80c45880250390020cec01c335bd10c96c3e316a4f4c38931300a4b09526200388c50cee03e33a8098ce6948331a4f0c8c93c337bd10c9493e322a4c0c6863d30d9894c006203388cd495031419980f40e0008323b0f0cdc93c337bd20cbac48324b0f0cda04c33530f0cd0c3c333a4c0cb6c3c30d24c0cd6f4433130f8cc0c3d32d30f0c84c3831da4f4c329312ffa4b0bd664125398800de3143348104ccc0353328098cc6c4133130e0c7a64131618c4bfc6202f68d04bdc3292530c525ca0410370020cc0f44326b0f8c5663d30f18c4bfa6202f50ca494a3142ed00c40da008323b0f0cbc03432c30e0c289312fe24b0bd263525218800d831432e00d4cb60262db8070cb0c3831524c4bf692c25198800d631432b80c8cac02632a30f0ca2c3c32818c0cbac3932d30e0cb2937322a4c8caa92c31b98dcc6663331498c4ca662b3091894c1a6212fc9880bbc3373290cacbd03292ab0c7c9443141b700dc66403332780ac4e601f103806c3620130ab80240d4008326b120c8ec3c323b0e0c646312fc1880c8c3292508c506620310348020c96f4432530f4c92c3832424f4c8a93c32224b0c7463d31898c4c226252fb9880bcc3412ee0cd4bba3292500c506600310340020c84c3831424c4bec92c2f299048646200338c50c7c93c31f30f0c80c4831fa520c7a93c30a24f0b1a93031dbd10c74c3e313a4f4c3093130624b0c2463031c8c7493e31410300940cc00831ba520c6c93c30b9890c64c3c31930f0c6001c31930f0c6093c31a3d20c66c48318b0f0c226303178070c54c38309a4c4c1692c31298c4c466202f20cd4aa432924f0c5040a02531080780ca008309a4f0c4a63c31298f0c46c3c310b0f0c5af4431630f8c56c3d314b0f0c50c38313a4f4c2c93130524b0c4c63d31218c4c446202f18d04aa232924e8c5040802531000780c800830f3120c2893c30d00c0c2663c30a30e0c26931304a4b0b1a31d24e0c504060250318020c38f4430db0f4c32c3830c24f4c2e93630b24c4c1092c30a98f4c2463c30898c8c206202f10d04aa03292a98c7493631410100940c4008305a4f0c129303028100c1c034304a4c0c16c3c304a4f0c08034303a4f0c0a93c3021890c1ac483062520c1493c30424c0c0c04c3018100bf09302fe30f0bf8c382fc24c8bf692c2f098a49346200308c50be60352fd00a4bf093c2faa4f0be693c2f8a4f0c02f4430030f4bfec382ff24f8bfa93d2fca4f0bee9322fb24b0bc064124c98800c03142fa0104be40352f800a4bdc9482f6a4f0bd2c3c2f4b0e0bce932264a4b0bc86312759894bc262002f8020bce93c2f230f09d663c2f0a4f2bcaf44af330f4bd6c38af524f8bd493d2f424f0bcc9322f2a4b2bc463d2f198c4bc46252f018800bc0082ef2520bba93c2ee24c0bb4c4833a3d10ce4c4333830f4cd8c3933230e0cc293e32fa4f4c9c93c32624ccc86932320a4b0c7864331c18f4c6a63731718ccc3e63130e989cc1e6253011884bde6202f60d0cbbe3412ed8cdca9e31f24c0c525c40431b500dc65e0332ec809c4de01f100806c3600130ab00240ba0082eb3d20ba064c2e79900bacf442ea24f4ba492c2a718a8b903422e70cd0b8c32a2e000440b80082a698d0b9a3402e18cd0ba8f482a618d0b9834c2e10cd0b966342e93120b9464c2e7b0f0b9ec382e698c4b9662002d8020b9ac3c2e5a4f0ba0c382e724f0b986312e518800b40082e42520b8a93c2e198f0b8ac3c2e1b0f0b8cc482e224f0b8463c2e03120baef442eab120ba693d2e8a4b0a9662a2e48d30b8e3422e08ca8b7e01102c8020b74c3c2dcbd22b1ec482c7b0f0a783302de80c0b3a9482bd9920a9c33c29d8090b1cc3c29d0cc0b740302db8070af46302db8c90a720242ce30f0af293c29c0cc0b700302db0070b68c3c2d980c0a6e0242cda4f0b1a9302bc18f0b6263029b0090aee63c29a8090b72f442d6b0f8b6ac382d4a508b4a93e2d0a4f4b3493c2d924d8b229312c624c0b1292c2c198f8afe63d2bb18f0ac46312b01880ab433e2d80cd4b5e3322720c6892e3140de80a4a940262a00094a6802410000640b00082d224f0b0463c2998090b5ac482d1a4f0b0263c2990090aea6302988090b32c3c2ba24f0a603302d58070b5003c2d424f0b529482d380f0b48c3c2d230f2b46f482d2b120b46c3c2c930f0b406242a480c02e20242d030f02e00242d0bd22b26c482c9b0f0b3e6242a400c0b38c382cc24c4b2c92c2b218c40106252af9880b3633524b0c503fe01902b8020b3093c2cb30f2b32f44aceb0f8b3ac3d2cd30f0b32c38acba4f4b2e9312caa4b2acc63d2b318c400e6252af1882aa83412aa0cd492a3140ff00640ac0082c924f0b24c3c2b998f0a8e0302c9b0f0b229482b918f0a8c0302c730f0b1cc382bf18c4aba6202c68ca49283140fe80640aa0082c7b0e0b1893c2be98c4ab86202a98ca49263140fe00640a80082b8a4f0b100402c500d0b0c0102c424f0b0c93c2c4b120ae093c2c38100b0a0102c130f0ab233c2978090a5c0242c130f0a5a024ac0bd20b06c482c0b0f0ab033c2960090afcc3c2b1a4f09c632429580c0afcc3c2bfbd22afac482beb0f2aca9482b2a4f09c432429500c0a9a33c2948090a500242938cc0af401c2930090a4a0242bcb0e0ae69312b8a4b0ade6312b69880af03352bb8cc8ad631a2490c50a8a02629f8094a480242b480780a60082918090a443302ba8070a880302b9a4f0a860302b8b0f0a420302b798f0a4003028f8c90adac3c28f0c90a3a0242b5b0f0a3802428d9890ad2c3c28d1892ae8f44abdb0f8af6c3d2bb30f0ae8c38ab924f4ae49312b824b2adc63d2b718c4ad8620aa88d06a9833e2a88cd4a983322b50c689223142a10098a7c02528c8090ad001e0290020ac863c2b198f0a3003028b80c0ac8c3c2b1a4f0a2c0302b330f0aca93c2b11920a2a0302afa4f0aba93028a0c90abec3c2aea4f0ac0c48aae2520abc93c2ae24c0a263242ac98f0a240242888090ab2c3c2880090ab4c482ac18f0a1e0242aaa4f0aa463c2870090aaac3c2868090aa4c3c2860090a160242ab3120aa893c2a9a4c0aa263c2a818c0a140242a698f0a120242840090a9ac3c2838090a9cc482a618f0a0c0242a4a4f0a8e9302a298f02e26242a4b0f02e06242a218c0a8e93c2a198c0a889302a224c0a8ac3caa1a4f0a869302a53122a8c9482a424f0a8c9302a118f0a7e93c29fb0f0a80c4829f24f0a74c3c29498f0a123302941890a4e93029c8070a4c63029b9890a4a63029d30e0a6693229c24b0a5e63229598c4a4863028b1894a286202890cc8a6c32929a8c989c231a2480c50a0a00829718c0a6693c29698c0a4662429124c0a6201c29724c0a2233029724c2a5ac3c297a4f0a5a9302880cc0a2e9302700c90a56c3ca8c24f0a3093026f8c90a103302940070a4e92c2909894a3e6202930ca4a4a32628e8c6891e31428d8078a080082918070a4263028fa4c0a3a93028da4c2a44c38a94a4c8a5293129224c0a4492ca9018c4a4062528f1882a18335a838cc8a183292838c98a3831a2470c50a3401e2818020a2e63028ba4c0a3093028b18f0a2893c28898c0a2293028924f0a2063028698c0a1a93028724f0a186302859890a1063028424c0a1293c28398c0a0863028224c0a0a93c28198c2a60f44a9930f4a78c38a9da4f8a7693d29a24f0a6493229824b2a2a63d29618c8a5463128c98c0a2a6252899882a14341a830cf8a1e3322850ca4a0c32626f0c6891a3142810022b55250ad63d24b78f44addb128b76c492d73120b58c3e2d530e2b20949ac5a520b4c9422d124f8b3c93d2ca24f0b209312c5a4c0b0892cab09924b0063e2be18f4ace63c2b098c4ab6620aa78d36a9634a2ab8cf8a9e3352a58cc89ba31a2460c503740292a08098a7a02528080903f601902780209f8f48a6d19309b464027f0cd09f264027cb0e09f093227ba4b09de63127598949ce62002700209f8f44279b0f89f6c3827724f49d493127324b09c862a26e0d089f433627b0cd09a001102680209e8334279b1209e433427198d09de3402773d209c4634a6a8d309aa34027618a09d632827525209d262826a0ca09ce63427331229a464c26918d09c663c27080909c0024271b0f09be02427018c09c0930270a4f09be63027231209c463c26f00909b894826cb0f09b2c3826b18c49a662002600209acc3c269a4f09b4c3826c24f09ae93226a98c49a8625269188009600826831229e1250a78bd249fef44a7eb1289fac4927ab1209e2c3e27830e29d0949276a4f49d0931272a4b09ba62aa688d309b63422688cd099e0110250020994f48a53a53094e940a438d2090e33c2559900998634263250090033c1eb00a099200c26330e098a93222c24b097663126218949666200248c50994f4426030f8990c3825d24f496e93125924b096064226398d898663424b98a835e31d0240c5091603e23c80c08ee026239803898263425fa4f0980c48a54193097c634a54a5307a402825d990092463423f80f08ec03025d3d2293a64c24e9900922634a43012090c03c23a80c097062825b24f096e948a4f993096a628259a4d08fc330259312293294c24ca4d290a3482428cc095e93c257a4f295cf48258252095c93c2563120956948250a4c0948c3c25230e0942932251a4b093c63124e18949346200238c5094293c24e18c093cc3c24e18f093493c254bd10950c3d253b0e094c93e252a4f494493c25024c886492c24f98f493a63124d98949326200230c5092c93c24a24c092463c2480c908f403024b30f092893c2478c908fa03024930f091c324a4200f090803024798c08f602423e009091e930a4180c090602424824f091c630a4100f090402424bb12292694824aa4f092693024898f091a324a408120902030245004091493c245b1209120102400cf090863423f80f08fc33c2418c908fa03023e009090662423d80c09086302410c908f403c23e98d08f832423e18908fa63023d8c90900c3823fa4c48fc92c23d18a808a314243b0e090c931242a4b090262a0220c508f203c23b24f08ecc3c23bb1208ea93c239b122979250a5ebd2499af44a65b128996c49261312097ac3e25e30e296894925ca4f4968931258a4b295464ea4c193095a64225518d893063424618a835c31d0218c528f004824400f88f003023a00988e400e23824f288af48231312088ac3ca3781308de034236b0f08c0c3ca1bbd128ccc3e23330f48bec3c21bb0e282493d20924c47ee92c02118827be33d1ef8cc4016314a3601048d803523580988d093c23431308ccf44225b108892c3e21eb0e288893e232a4b084c63d20c18d482c631a0718947ec6201698cd45863310208c507c60319ed8094884c3c23180d08b6c3820624c47ea92c02018807b23310050c508c203523000988b6c38212a4c47e892c01f98808b403222c80988b000e16b80208acc3c229b0f08a463022880c08c4c3922fb0e08bc93722ea4cc88093222e24b48ae92c21818dc85863321218c48aa62b22a189c81262520118847e26201b48cdc65c3332280cac89e32712c8c7c3f431b0aa8c5407c3141f380cc89c0271ea80947a001b1e5003c01200816ba4f0898f48225a52088e930224b122888948223a4c0884c3c22130e088292c21598c48106251f8188065a33101e8c507a8025a1c3d1088cc3d222b0e088893e221a4f488093c21fa4b282663d21518c480e6251f7988065833101e0c527c003d1e980945ae93c21eb12087804c21d0040872f4421c30f486ec38a0a24f48469311f724b00766209f08cf486c04121a80f8868032219809886400e217a4f085e93ca173d2086094821724f0856c3c20418c085231c215b0f085293ca153d20858c4821530f280e64820398c085031c212b0e0816931200a4b084463121018803f232520f0c780743141ec00c479e025004002084463c21030f083cc3ca11bd1284cc3e21330f4848c3c211b0e281e93d207a4c480092ca1098f484263120f98803f032520e8c780723149ee80f47ba0311e7009400e00816ba4c083293c20cb0f0836c4820d30f083094820898c082cc48a07192081063020624f082262420598f0818c38205a4c47fe92c20418c88146200fb8c940703141e6806481063c20a3d10826c3d20930e082093d207a4c47fc92c20718f881a63d20498f080e63220318803ec32501b8c527bc03d1e60064808024200a4f07fe9301fe8100806034200b0f07fe93c1fea4f07f693c1fd0090804c489ff252080093c1ff24c27f204c1fe01007f20341fab0f07e63241fab0e07e09321fa24b006c6201eb8c9400c3141f680d47e40291f824f07da93c1f5a4f07d43249f73d127dec3d1fbb0e27ec93e1fb24f47e293c1f7a4c87dc92c01a98827b833d1ee0c9400a3149f481047d80351f480a47a80301f300707cc93c1f3b1227a60481e980c07ca01c1f1b1227b60481ea00c07b233c1e680907b003c1eb8cf07b2c381ec24c47ae92c01a188079231a1ea00c879a0261eb00207a803c1f0bd107c0c3d1efb0e07bc93d1eea4c47b892c019988079031a1ed80f87b403d1ea80f07a60321e600987a40081e7a4f079a0301e7b0f079a03c1e8312079c93c9e601207980301e48cc079233c1e531227903481e40cc2876f45a18bd12894c43a2430fe87cc3d23730e48d4c38234a50c8ce93fa3224f88c893d226a4f089493722424cc87c93221da4b486292ca0b990e82a63fa0298f485a63721398cc83863120b98ac82a62720298947f06211f4188259c3439610cfc6c43371958ccc59c32b1610c9c4a431f0fa8c6c2a83150190c527c403f9e880f47c80331f1009c7a20251e5806c78e00f001002077e93c1df24f077ac481e280a078801c9d93d20778c481d930f074693c1be98f07446481be0d207800341df80a077c01c1d8b0f074293c1bd98f077663c1d024f06f463c1dc80f076e93c1cf98f077af441de30e07749411da24f875e93c1d624c877092c153190475263e1d298f473c63c1c898c47166251c4988038a3411c18cf86f233c1db0ca46d231419500c8650031128807831e00e0a9802075063c1c10cf07689481d398f070233c1d8b0f0762c381c818c47106201d80ca46d031419380c42a40081d930e075e93c1c798c470e6201d70ca46ce31419300c42a20081ce98f06f033c1d6252073863c1bb8cf073693c1bb18f075093c1c00cf075093c9d3bd207529481d3a4f06fe33c114a4f071893000418f04a001c1d2b12271a94811424f071a93000398f049e01c1d0b0f0742c381cea4c874092c11498c47346251cc188073e3291b30c5064a0311cb007831c00e0a8002073a93c1cd18f073093c1ca806072a6301cb24f07280189cdbd12738c3d1d1b0e274493e1d124f473c93c1ce24c873692c9cc98f44506311cc989472e6209b58d046d63291b28c506480311c9807831a00e0a78020720c3c114a4f06ea33c1c830f271ef481c8b12071ec3c11424f06e833c1c618f071893c1b98cf071a93c1c599206e433c1c424f06e263c1c300f071093c1c324f270ef481c4a52070e93c1b818f070a03c1c124f070063c1c124f070093c9c0bd207069481c0a4f06fe63c1bdb0f06f6c381bc24c86f492c1ba98c46e66251b8988029c0081bc24f06eac3c1b998f06e293c9bb3d126eec3d1beb0e26f893e1be24f46f293c1bba4c86ec92c9b918f46e86311b918946e06200a680206d863c1b624f06dc9481b6a4f06d663c1b424f06cc63c1b200f06d093c1b324f06c893c9b3bd206d29481b3a4f06ca63c1b180f27552509d9bd2675af481e1bd12756c491e130e278294a1e0a52476a9481d9a4f875a93c1d5a4c875492c9c5192454a6411d318f874863d1c918f071c6311c518947086209b50d343843411bf0cf86de33c1b50ca46c431419480c8646031126007831800e0a600206bcf481a93d226a0c481ac80d06b6c3c1acb0f06bcf441aab0f86bac3d1a530f06b8c381a124f467e93119da4b066e6411ad18d465c6201950d086503410a58c506b003619100a83cc02618f00786380081a9b0f06acf481aab1206a6c3c1a93d226a0c481a730e067c93119d24b069a63519698806983360a50c506960360f280986360081a430f2688f441a830f869ec3d1a530f0692c389a024f467a93119ca4b26666411a398d46586201a30cd829231418300d83c802618d0020688f4819f24f06420281a13d2267a94819ea4f064002819f24f067c93c19f24f0680f4819fa52067a93c19d30f0674c3c99cbd20676c4819cb0f066cc3c19b30f266af4819bb12066ac3c198b0f0662c3c198b0f0666f481993120660c3c196b0f065ac3c9963d2065cc4819630f0654948193b0f064a93c193b0f064ac3c9933d20650c4819330f064893c190a4f0642c3c191312064093c18f3120636c3c18db0f2634f4818e3120634c3c9a1c9426a2f4a9aa3d2668af481b03d126bec4a1afb1246aec481aa30f86a2c3d1a2b0f0686c3899e252468293d19e24c467092c997993466864119798d46566201948d086463410a40c5063e02a0f1809863a01e18c802061ec3c18abd2061cc4817da4f05c263c18b80f0014c3c18abd1001293018218f45de62018a0cd45ac3140a3802061a94818324f0618c3c188b0e061693c18324c85fa63117898945dc6201738d045aa314160809428c00817d24f05c063c18780f0618c3817f18c45da6201850ca45a83140a2802061493c184a4c05f26241873d1061ac3e185b0f060663d18098c45f063017618805be3301840ca45a63140a2002060cc3c17b98c05bc33000430f060093c17f18f05ba33c1823d20606c4817fa4f05fa63c16e0cf060093c17f18f0600c3c17f30f0602c4817fa4f041693017e98f05f4c3c17d30e05ec63117a18805f23291690c5028600817b30f05e893c17db0e05f093c17ba4c85ea63110598945e66201718d045a23141600094284008178b0f041693016d8cc000c930176a4f05dac3c16d18c05d6030175a4f05dec4817730f05d894816c98c05d403017324f05ccc3c17218c05c893c17431205cec3c172a5205c663017030f05c0c3816e98c45b46200a080205bac3c16d24f05c2c3816fa4f05bc93216e18c45b662516c988028000816ba4c05a893c16a30f05a463016800c05a493c16824f05acc4816ab0f05a694816898c059e03018b3d10626c4818930f8620c3c183a52060a93e18118f45f863117918c05e062517498805c434d16c0cc059c31415f809427e008165bd20596f4416424f458c92c16518d458662009f0c5057c04215e00a857001e1643d2058cc48161b120582c3c16024c057c94815da4f0576c3c15e312057493c15c3120598f44164b12058e93d162a4b0588635161188057e33509e8c5057a04215c80a856e01e15930f0562f48947312051cc3c13418c056a03014f25204ce324146b0f04cc63015900c053ac3c13298c056003015730f053893c15624c0562f44154b0f855ec38153250854893e15024f453693c156a4d8520931145a4c050e92c14098f44f663113c98805563350de8ca44dc3261320c904b231412881083e801a0f80064278008151a4f04c6324154b12054493c1310c90534c3c13098c054c948151b0f04a0028151b0f2544f481523120544c3c12780a0522c3c1368cc0540f489493120524c3c1360cc053ac3814ca4c452e92c13e18c401062513c188053833512c0c5052a02a0f7806427600814ca4f052ec3c14ab0f2534f4494f30f853cc3d14db0f0534c3894c24f453093114b24b24fa63d13e98c400e62513b98824e23411388cd44ae31414a00a83dc01909d002052293c148b0f04d633014930f05209481350cc051ac3c146b0e050063113b188051832912b0c503da01909c802051cc38145a4f04fe63113a988051432912a8c503d801909c002050c04014400d050801c14324f050893c143b12050a0401418070500c3c1300cc0500c3c140bd224fec4813fb0f04be33013e18f04f8c3c12f0cc04fac3c13d99204ba33013c24f04ec93012e18904f0c3c13b24f04f2c4893aa5204ee93c13aa4c04b662413924f04e4c3c139b1204e293c13824c04da93c135a4c04dac3c135a4f04dcc4893525204d893c13524c04ccc3c13330e04c6932132a4b04c063112f18944b862012700d83e601a09b80204c693c13030f04bc63c12e24f24c2f4493130f44d0c38933a4f84ce93d13224f04c4932130a4b24ba63d12f98c44ba62512d988049a0360f9006826c00812c24f04ac93012a00904b0c3c12b24f04a893c12cb1224aa94812ba4f04aa93012980904a063c12700604a093c12718f04a294812798f049a018953c942550f4915a3d12566c4a159b124554c4815430f854ec38947a526512948152a50854293e14fa4f452693c147a4c451293014124b24f464913f18f44f463113a18824de34d1378cd43743291348c984b43241290c504980420f880683d601909a8020490f4890e3120438c3c11b252044c93c90da4c0432c3c11ab0f048402811a24f048a930121b0f04846301243d1047ec3e123b0e047893e11c24f446693c12324c8440931109a4c041292c12218d44006290fd18803e832a0f80ca431631a09a0c503d40420f300f84820360f100783bc00811da4f04249300f280f047ec4890ea52047493c108a4c03c803c90f3120464c3c11db0f04249300f480a0476c3c91d3d20478c4811d30f2422948108a4c03d0028110b0f0470f489113120444c3c11ab0e0462931117a4b04686350fc988045a32a0c50c6826631411480a83c201e0ee802046293c117b0f045832411624c045ac3c1158c90452c3c9193d1246cc3e11b30f4466c3c11930e246093d11824c445c92c90219044086350fc188045432a0c48c6826431411400a83c001e0ee0020448930113312243694811224c044293c110b0f0446c4811130f044094810924c0432c3c10b0c90432c3810924c843092c10b98a43ee62010a8ca831031a0988c5042802a0ed802042493c107a4f041a32410f3d1043ac3d10e30e043693e10d24f442693c108a4c842092c903190441c6290fb188041832a0c38c6826031410580a83b4008104b12040a93c101a4c0406930102b0f040693c103b12040c94810224f04049300ffa4f03fa9300ffb0f03fa93c10031223f89480ff24f03f89300fca4f03ee9300fcb0f03ee93c0fd31223ec9480fc24f03ec9300f98c903e693c0fa31203e43240f7a4f03da9300f7b0f03da93c0f831223d89480f724f03d89300f498f03d293c0f525203d063c0f2b0f03cac3c8f23d203ccc480f230f03c293c0b900602e20180f0b0f02e00180f131203c093c0b780603ba93c0eda4c03bac3c0eda4f03bcc488ed25203b893c0ed24c247b25091f3d24494f44924b128492c49120312047cc3e11eb0e244a94a90fa52641494811ca4f846e93d113a4f044a93210fa4c441493010424b240264d10098d43f66290fa98803e232a0f58ca430c31a0978c503ce0420f180f83be01e0ec80203aaf480e9b0f03a46300eabd1039cc3e0ea30e039693d0e4a4c438e92c0e2990838263e0e898d837a62a0dc98983666200e80cd435e3140c2803425c0080e018f039cc480df98f03706300e5bd2036e6300db18c03929480da98c038ec480e218f038893c0e2a52038663c0e030f0380c3c8dfbd20382c480dfb0f037893c0de30f037ac480dda4f037093c0db24c0370c3c0db24f0372c488daa52036e93c0daa4c0366c480d8b12035ec488e6494239af490ebbd123acc4a0eb312439ec480e6b0f8398c388e4252439493d0e424c438c92c0e1190837c63e0dd18a83686260d9188236034d0d80cd435c3140c2003425a0080d4bd2230234c0c08d003560340d28d003500280d2b0e03489320d1a4b03326310d118943246200960020352f440cf30f834ec380cc24f432a9310c8a4b031e3420c58c9830a31d0958c503060420d300d83420340bb80a833e0340cf312033a0340cd80a03143300cc81002e80340cc3d203123308be01302f80400b980d03103300cb00a032a9480c38cc03280280c90cd0322c488bc8d302f23340c718f031c93c0c7a52031a63c0c524f03109300b900402e20100c530f02e00100c424f0316c488c3a52031293c0c3a4c02de0100c2b1203069480c030f0300c380be98c42f462009500202fac3c0bd24f0302c380bfa4f02fc9320be18c42f66250bc98802520080bb24f02e863c0b900902ecc3c0b880902e8c3c0b800902e26300b8a4c02e493c0b818c02eec480baa4f02e663c0b780923352508ce3d24358f448d53128354c490d03120338c3e0cd30e23269490cba4f43269310c824b03183420c30c9830831d0940c522f004c0c101082f00340b700a82d4f480a20d0027c33c0b3b0f02cc6300b28cc02d4f440b030f82d2c380aea4f42b69310aca4b02d06350aa98802a63420a58cf82c83360b18cc827832a09a0c9825c31e0958c6824e04209180f82c403609080a823202608b807829433c09301002c0c480a48cf024a0400998cc023c0340aebd2026433008e80d026233008e00d02b69480980cc02360340acb1202aec480aab1202a493c0a818f029c33c0a924f02a093c0a724f22a2f480a9a5202a293c0a798f029a33c0a530f0294c3c8a4bd20296c480a4b0f00089300a2a4f028ac3c0a198c02823300a1a4f028293c0a3b12028cc3c0a225202846300a00cc027cc4809da4f027293009b8c90276c3c09ca4f026e93c09e312227094809d24f027093009b0c9026693c098a4c0266c3c098a4f0268c48898252026493c09824c025cc480960cd025493c095b12225234c0948cd024c93009324f224ac48093a52024a930091b12024093c08f18f023863009030f023cc3c08e18f0242c4808fa4f223664808e98f023663008cb12022ec488af49422bef490b63d122d6c4a0b5b1242c2c480afb0f82bcc388ad25242b893d0ad24c42b092c8ab19342ac6350aa188227e34e89e8d282983420a40cf827e33609e8cc826a32a0978c9825a31e0940c6824804209100f823402a08c009822c01e08a24f21c8f48082b1201c8c3c8898130226034088b0f0206c3c869bd12214c3e08530f4204c3c069b0e215093d05424c411892c83799040de63502118800163148880104220035087809800600808624f0218c4c02da4c0214f4407531081d0c3e06cb0e21c693e084a4b017e63d05718d415863185218941166200398cd40b83310840ca408231401400d404c031070b0f020c03407f30e014493104524b01e8635020188001431408200d420602600200201f801c07f30e017c931044a4b007e62007e80c81f602607d007800800807c30f01e8c38079a4c81e492c05e98c41e26250441880092314082b0e4204c38080a4dc20093306f24c81fe92d07ca4b019663706398cc17863107b98ac1ec62704f189412c62104318800fa33703c0ccc1ea32b0780ca41de32702c0c7c09a31b0240c5407c31401880dc05603307700ac1da027012007c03401b00c004c02a00f006802401200800224f01d6f4807525201cc93007431221c694807324c01c2c3c070b0e01c092c06318c413a62504298801be32901e8c5005c03506e24f21a8f44072b0f41c8c38071a4f81c493d06f24f01ba92c85498f418a63104e18941086208380d041b632901e0c5005a03500224f01b2c4806c01301ac01006780701aaf4406a30f41a6c3885524f4176931041a4b20e264101d98801a404106880f81a0032067009819a01e001802019493c06524f2192f48065a52019293c06330f013a630062007018601c06330f018401c061a4c018693086130f018893c06124c218af48063b12018ac3c84e1920138630060807017cc38050a4c412a92c05d18c417062005e8cd40a632901d0c5003e02905b007801000805a80a017463c05a00a0170c3c05a8cc016a33005b30f216833c05a0cc2176f4485fb0f817ec3d05e30f0176c38852a4f414a93104a24b217263d05c98c416e6208320d040c83350290ca407231400f00a416601e0038020008930057a4f015ec3c058b120160c3c057252014e630056312214864804e98c014493c053989014263c05130e0142931049a4b013a632050188013e31d01c0c5003a02904e98f013493c0553d10152c3d05430e014c93d052a4c412492c05218f814663d04f18f013863204d98820cc34104c8c7406e31400e00a412a93c049a4c012204004b80d012ac3c049a4f012293c047a4f012cc48849252012893c04924c211c04c048010011c03404530f0114c38042a4c811292c04418a406c6200030c5010403504380a4008008042a4f010493c04024f2106f4484230f4118c38845a4f811693d04324f0108932041a4b20c064103018a406a6200028c520fe04104080d40fe02900180200f893c03e24f20f6f4803ea5200f693c03c8cd00ee93c03c31220ec34c03b0cd000893003a31200e6948034a4c00d8c3c03630e00d2932035a4b00ca63103198940c262002f8ca408e314034a4f00c6630032b0f00c663c030a4f00be93c038bd100e0c3d037b0e00dc93e036a4f40d493c03424c80ce92c03318f40c863103118940c062002f0d0408c31402d8cd00b693c02e31200b434c02ba4f00aa93002998f00a202402bb0f00aa93c029b0f00a293c02c31220a894802b24f00a893002918f00a00240270cd009893c026b12209634c0258cd009263402280c008e93c02280f0090c48823193008c634822012008803002030f0080c3801ea4c807e92c01d18c407062501b1880068025002002007a93c01d30f007063c01b24f006803c81dbd12078c3d02130e208293e020a4f407c93c01e24c807692c81b98f407263101b989406a62081980f4066025001802006093c01724c006093c01724f205ef48816b120062948017a4f005a930015b120008930014b120050948013312004693c010a4c003e63c00e98c0046c3c010a4f003ec3c00e98f0048c48810252004493c01024c203864800f18f003863000d3120030c4800a010002c03400800a002893c00924f002093c00ab12202204c009810002203400780a001ac4800530f0014c3800418c400c6200020020010c3c00324f000893c005b0e001293c00398c400a62000180221aef458663d121d2c43873b0fe1b4c3d08930e421cc38086a50c21693f883a4f820e93d07624f01d2937073a4cc1b493206ba4b419892c856990e15663f84c18f419063706018cc16463105698ac15662704c189411a62103f18820e434382e8d060b233f03d0cdc0ea3330390cac0ba32902c8c9c09e31f0250c6c0863150190c5204e04381280fc05803701500cc04e02b012809c03601f00c806c02e013007003c0180090010023394f45cd5bd13438c43d0730ff3a2c3d5a130e563ac3858da50d61693fd78a4f95e293d514a4f143893750724cd3a29324e524b535692cc46990f0f663fc0d18f532063749b98cd14c63144698ad0f662740d1894f166213709882cf0343aec0d06b7c33f35e8cdcd1833333c0cacbb03292df0c9ca0031f2670c6c8e23151e30c5259a04395b00fc6c203718c00cc59a02b15b009c49601f0ec006c35a0130b6803c22a009000802000003f 19 6 13 12 1 6
def s6Data : (Nat → Nat × Nat) := fun i => decodeNode 12 24 0xc48b4f04cb4f035b43329b4d93cb4b625b4b034b4302ab4301cb48026b43018b4601eb43012b4300eb43c39001f48b41037b1ec3eb39c3db39c38b3c635b3cc3cb39931b39041b39035b1e04cb37033b1ec3cb3502bb1ec3cb33340b2fc3cb31040b2f028b2f027b1ec3cb2d035b2b01db2b026b1e324b2901fb1ec3cb27040b25034b2501bb1e013b1ec3cb22040b2100fb1ec3cb1f009b1ec38001c38b1c943001f44b0cc38b19c4cb0c948b17942b0cc3cb14948b14629b0c94cb11948b11329b0cc3cb0d948b0d630b0d029b0c93f001034b0af45af2041b0503db05035b05026b05f44af2943af2f44aff03eaff01cb00026aff92caf2f48afd62baf232baf2f44af7c3eaf7c38af7631af7329af2f48af363caf333caf302baf293d001036ae4035ae4625aee034ae402aae4034aea01caea026ae4018ae801eae4012ae4034ae500eae4c39a2a037acd931ae1035acd033acdc3cade02bacd340ada040ada028ada027acd035ad701dad7026acd324ad501facd040ad2034ad201bacd013acd040acf00facd009acdc38a2af44ac8c38ac863dac803dac8937a2af44ac1c42ac1629ac1329ac1630ac2029ac1933a2af44abac42aba03eaba01cabc026aba00eaba92da2ac39aa4032ab7c38aa4033aa4c38ab301eab3032aa4028ab1027aa4c38aab01eaab01daab92caac01caab026aa4c38aa7632aa7626aa701eaa401baa400faa492ca2a03caa2f44a97c3ea97c3da97c38a9ec3ca97040a9cc38a9793ea97c3ca9992ca97031a9762ba2af44a8ec42a8ec3ca93935a8e642a8e31da8e93ca8f01da8e627a2af44a80c3ea80c38a8093ca89942a8093ea8092ca80631a80c3ca83930a83629a80625a80031a8032ba2a624a7e034a7dc39a61930a7b035a79026a79c38a61937a61933a61c38a7492ca74932a6192da61c38a6e032a6e026a6e01da6e92ca61c3ca6b030a6b62ba61627a61030a68c38a66620a66625a61c3ca63630a6302ba61027a61329a2af44a5b342a5b93ca5d32aa5b011a5b327a2a03ca59f44a36c3ea36c3da36c38a55c3ca36040a51028a5101ca51c38a3693ea36c3ca4e92ca36c3ca4c632a36631a36c38a45932a4592ca45631a45620a45630a36c3ca43625a36c3ca40630a40332a36c38a3b932a3b92ca3b625a3b330a3693ca37930a37624a37329a3602ba2af44a2b635a2bc3ca31930a31335a2b042a2b93ca2e02aa2b634a2c01ea2b027a2a93c001341a28f48a1df48a26c38a1dc38a2293ca23329a22948a1dc48a2063da1dc48a1e03da1d937001f44a0ff44a19335a19c48a0fc42a0f948a16629a0f948a14329a0f948a1093ca11630a10029a0f933001930a0dc3d9d2f48a0bc399d2c3ca09041a04c3ca07035a04026a0400ea04c389d2c38a01329a0193e9d20349fff449fd3299fd93d9d20349fbc399e80369f60359f60269f600e9f6c389e8c389f201c9f30269f292c9e862b9e832b9e8c389ec92c9ec6259ec3299e86309e93309e902b9e893c9d201c9e60269e592c9d29489e362b9d29489e132b9d2c3d9d9c389d993d9d9c389dc93c9d992c9d96259d93299d29489d393c9d66309d393c9d43309d302b9d2932001f449cbf449ce6359cec489cbc389cc04c9cb92d0010329c90109c8f449ac6359c6c3d9acf489c4c399ac01c9c2f449be0419be0329be0119bec389acc389bc0419acc389ba03e9acc389b701e9b70329acc389b101e9b192c9b23359b201c9b10269acc389ad6329ad6269ad01e9ac92c001f44991c389919499910349a7f4499fc3899f94199f03c9a392c99f93c9a06249a032999f94899194899d93e991c38997c3899932999993c99732999793c99194899593299192c991c4899203d991637001c3c98f04098ef44938c4993804098bf4497fc4197fc3d97f03c98501c986024985c3897fc3c98363697fc3c98063098033597fc48938f4897cc4897cc41938f48979c48979c3e938c3c977f48976c3d938c3e96ac3d96ac3896f93696f63696f33596fc3c96ac3896a93696ac3c96b33596ac3c938f4896703c967c38938948965942938c48961c3c962c3c961941938f4895e64895e63193803495cc48955c3c95ac3c95593c95693095793095600c955620938c4895331d938c4894dc3c950c3c94d33c94e33094d01e938c4894b01d938c3893993d939c3894592c94502994593c93993c94393293992c93963c94062593993c93e620939c3c93c33193993c93a01a93901c938633001c438a7f4c935c3f8a7c38932335932c3d8a7c3991901c92f03292b01c92d02692b01e92bc3891993791993391963791901c926633919337919c3892193192163192133591933491f33391993c91b63c91b33c91b037919033919c3c8a7f4891604c916c398a7010914f4490c04190c03e90c01c91003290c01c90e02690c01e90cc388a7f48909c489096378a7f48905c3c90601c9056338a7f448f393d8f363e8f363d8f301c8ff0308fe6208fb31d8fb01e8fb63c8f301c8f90308f86208f3c3c8f631d8f333c8f401e8f36318a79308f10408f0f488e293c8ee93c8e2c3c8eb9308eb0408e2c3c8e79308e801c8e70308e2c3c8e36308e46308e300c8e26218a7c3d8d1c388dc6358dc9308dd0358dcc3c8d1c388d1c3c8d89308d80358d1c3c8d49308d50288d40258d1c3c8d200d8d16208a7f488cdc3c8cec3c8cd31f8a73408cbf488c6c3c8c93408c6c3c8c70108c631b8a7f488c0c3c8c3c3c8c0c3c8c13308c001f8a7c3d8acc388bc0358bcc3c8acc388ac93c8b99318acc3c8b792c8acc3c8b56268ac33c8b33318acc3c8b13148acc3c8ad9308ae6248ad0268ac01e8a7f488a893c8a993c8a801b8a763100103c8a5f4488ef448a23358a2c4888ec3e88ec3889fc3c88e03c89df44896c3e896c3889ac3c896c3c89793089732989694888ec3c89493e88ef48891c4889163d88ec4888f03188e62b001f4487cf4488a33588ac4887cc4287cf4888793d87cc3c88593587c94888364287cc4888131d87cc4887dc3c87e93c87d01d87c627001f4481b335879c3d81bf48876028876c3981bf4486f93c87304186f03286f93c87002986fc3881bf4486bc3886c62486b93d81b93781bf4886702886793381bf44860630864c3d86093d86092c86002a86093181bc3885c93185c31d85c63e81bf44858c3d85831d85863d81b028856c3983e032853029853c3883e93783e02885093383e92c84d02a84d93183e63783ec3884893184803284862083e31f83ec3884293284292c84263184231d83ec3c83f33083f01f83e63c81b64883c63781bc38834931834c3883693183631d83663c83431d83463281bc3883093183003283062081b64882e31f81bf44822c3d822c3882293d822c3882893c82293282292c82263d822c3c82363182231d81bc3c81cc3c81f64881c63c81d33081c01f81b625001010819f4478c034817c4978c010815f44807c38807c3c81293680793280793080f635807036807035807c3880893280892c808326808034807c4878c034805c48803034803c3e78cc3878c9487fe93c7ff93c7fe94278cc487f8c3c7fbc3c7f893c7f93287f893e78c0407f6f487f593d78cc3d7e8c387f06357f00357f0c3c7e8c387e80287ed93c7eb0287eb9317e8c3c7e932a7e893c78cc487e3c3c7e3c3c7e49487e393678cc487e193278cc487dcc3c7dcc3c7dd9487dc93178cf447cdc3d7cdc387cd93e7cd0287d693d7cdc387d26297d202a7d293c7cd93c7d09327cd93c7ce6297cd93078c9487c993c7ca9307c904278c0347c7c487c493c7c59307c404178cc387b193d7b1c387bd92c7bd6247be3297bd93c7b193c7bb9327b192c7b193c7b86327b163c7b66257b193c7b46207b193c7b23327b104078c0347afc487ae03e78cc487a69487a6c3c7aa93c7a604c7a693c7a70407a603578cc3879dc387a23297a293c79d93279dc3c79f63179d62079d03478c63479bc48798c3c79993c79801e78cc4879601278c034794c4878dc3c79293c78d93c79093078d93c78e04078d00e78c62100193c78a034789c396e2c3c787035785012785c386e29436e2c4c78293f6e2f4477d92c77d62977d02977d93d6e203477bc3975a035778012778c3875a93775a93375a92d75ac3877003277002a77001277092c75a62b75ac3876b93276b92c76b62975a62775ac3c76663076603076632b75a32775a63076302b75ac3875d93275d02875f92c75d62675d02975a04075b02775a93c6e2f487579487579376e2c487559336e2930753c3d745c3874593e74593d745c3874b92c74b62974b02974b93c74592c74593c74862974593c7460297459326e2c4874204c74292d6e2010740f44738c3d738c3873804173803e73803273802a73801273892c6e294873093c73593c73093c73393073093c73163c7300376e2c3872393d723c3872992c72962972902972993c72393c72793272392c72393c7246327230356e2034721c4871e93c71f03471e0336e2c4871994871993c71a63071902b6e2f44705c3d705c3870593e70593d705c3871092c71062971093c70593c70e93270502870c92c70593c70a62670593c70804170593c7060357050296e2c486ff93c70204c6ff93c7000406ff0276e29346fdc486fc01f6e20346fac486f593c6f80406f593c6f60346f501b6e2c486f30136e20346f1c486ec93c6ef0406ec93c6ed0346ec00f6e20346eac486e3c3c6e893c6e393c6e69306e393c6e40406e30096e2620001f446bec386be9496be0346ddf446d6c386d69416d603c6d992c6d69306d73296d69486be9486d493e6bec386d0c386d193c6d093c6be9486ce9326be92c6bec486cb63d6bec486c7c3c6c8c3c6c76316be6486c56256be9486c193c6c293c6c16206bec486bf03d6be337001f4468d3346bbc4968df446b3c386b33366b3c386b492c6b46256b43346b3c4868d6346b1c486af6346afc3e68dc3868d3406acf486ab93d68d6286a83286a89486a56286a53286a593168d6346a3c486a292c68d9486a064268dc38696c3869d93c696932696c3c69a63169662569693c69762069633468dc48690c3c69393c690c3c69163c69032a68dc4868e01168d333001f44679f4468ac48679c3e679f44686c3e68694867993e679f48682c4868263d679c48680631679625679c4867c94867c620679c4867a03167932b00103e67501c676026675f445d9948673c435d9335671c3d5d9f4866d93c66e04c66dc395d9f44665c3c66a041665c3c667930667035665026665c385d9c41662c3866293e5d9f4466093d5d903465ec3964f03565b02665bc3864f93764fc3865603265602665692c64fc3c65462b64f32b64fc3c65063065002b64f93c5d9c4864d9335d9f44644c3d644c3864493d644c3864632964693c64492c6449325d9c3864292c5d9c4863d94863dc3c63e93c63d6435d9f44639c3e63931d63963d5d994863693c6366375d9f4862fc4862fc3c632c3c62f93c63001c62f6335d9f44620c3e620c3d620c3862ac3c620c3862093d62063d62063c625631620c3c623620620c3c62101e6206315d9c4861e6275d9f44610c3d61003061ac3861093d61093661093161063d610c3861393161363c6106326106206106255d903460ec48603948603c3c60b93c60393c60993060393c60704c60393c6046246040406036215d9f445f0c3d5f0c385f093e5f093d5f0c385fa92c5fa0295fa93c5f093c5f89325f092c5f093c5f50415f093c5f30355f093c5f10295f06205d99485ed93c5ed3435d9c385e093d5e0c385e993c5e093c5e79325e092c5e0c3c5e46315e06255e093c5e16205e03415d99485dc93c5dc9305dc3375d9c485da0275d9329001f445bff445d6c485bff485d493d5bfc485d292c5bfc385cac385cf93c5cac3c5cd6315ca93c5cb6205ca34c5bf9485c83425bfc485c2c3c5c593c5c2c3c5c363c5c232a5bfc485c00115bf3270010305bdf44501c495010305baf445af0305b63245b701c5b6c385afc3c5b30305b39365af6305b13355af3325afc48501c485adc3e50101c5abc385019485a793c5a803c5a7942501c485a3c3c5a4c3c5a393e501f4859fc3c5a062459f93d501c3d595c3859b33559bc3c595c3859593c598931595c3c59692c59593c501c3c591c3c592948591931501c3858cc3858d32958d93c58c93050103458ac4858593c58804058593c58601058592c501c48581c3c582c3c58163e501f4857dc3c57ec3c57d63d501c3d56801c57ac38577335577332577c3c56801c575c3856893c573931568c3c57192c56863c56f631568c3c56d620568c3c56b31a568c3c56901e56863c501c3c56293c562c3c56393c563648562631501c4855cc3c55f93c55c93c55d93055c620501c48558c3c55963c55833e501c48550c3c55593c550930550c3c55263c550630550335501c4854cc3c54d63c54c332501c48542c3c54993c54293c547930542c3c54393054493054363c542026501c4853ec3c53f93c53e025501c3850293d502c3853501c53992c53562453732953532653593c50293c53393250201c53192c50293c52d93052e93052d632502c3c52b63150293151a01c52892c52532952532652593051a01c52392c51a63052162551a93051f62051a93051d31a51a93051b01e51a63050293051693051763c51662550293c51462050293c51093051163051033250293c50b93050d63050b62450b32950293c50793050863050732650293c50393050463050300850202450131f001f444cf3344fec494cff444f6c384f63364f6c384f79324f792c4f73344f6c484cf3344f4c484f23344f2c3e4cfc384cf3404eff484ee93d4cf6284eb3284eb9484e96284e99314cf6344e7c484e692c4cfc484dec3c4e363c4de93c4df9304e06304df0244de62a4cf9484dc3424cfc384d2c384d993c4d29324d2c3c4d66314d26254d293c4d36204d23344cfc484d00114cf31b001f444726344ccc49472f444c300c4c9c384c36364c3c384c49324c46254c46344c3c484726344c1c484be93c4bf6344bec3e472c384726404bbf484ba93d4726284b89484b593c4b66284b59314729344b3c484b292c4729484ae93c4af93c4ae642472c484ab9484ab636472f44499c3d499c3849993e49993d499c384a392c4a393c49993c4a193249963d499c3c49e63149963c49c62549993c49a620499634472c4848dc3c49693c48d93c49493048dc3c49263c48d93c48e93048f63048e32448d62a472c4848993c48a01048903e472c3847993147992c47963048262448332448262a479c3847a93147a92c47a63047b62447c32447b62a47a03c479030472c48475c3c47693c475026472c4847300e47231500193c47003446fc393c7c3c46d03546b02646bc383c79433c7c4c46893f3c7f4446592c46593d3c7034463c3944e035460026460c3844e93744e93344e92d44ec3845803245802645800e45892c44ec3c45662b44e62744ec3c45163045103045132b44e32744e02744e93c3c7f4844b94844b9373c7c484499333c7930447c3d43fc3843f93e43f93d43fc3844192c44193c43f92c43f9323c7c4843c04c43c92d3c701043af44432c3d432c3843204143203e43203243202643200e43292c3c794842e93c42f93c42e6373c7c48428c3c42bc3c42893c42931c4286333c7c3d41dc38425c3c41dc3841d63c42263141dc3c42062041dc3c41e31e41d6313c7c48418c3c418c3c41994841862b3c7c484166273c7f44406c3d406c3840662441193d40693140663e40663d406c3840a93140a62040a63c40663c4086324066204066253c7024404034403c483f9c3c40193c3f993c3ff9303f993c3fd0403f993c3fa0243fa0343f96213c7c383e993d3e9c383f292c3f23243f30293f293c3e993c3f09323e992c3e993c3ed0353e993c3ea3243ea0293e96203c7c483e593c3e601c3e50333c7c483e30273c7f443d2c3d3d2c383d293d3d29313d292c3d203e3d203d3d2c383d69313d692c3d60083d603c3d203c3d40323d20083d20253c7c483ccc3c3cf93c3cc03c3cd0303cc01b3c7c483c833c3c93303c800f3c73140010283c401c3c4f44362c383629493620343be0283be01c3bef443b6c383b663c3bb9413b603c3b992c3b693c3b73293b69483629483b493e362c383aec383b03293b093c3ae3293ae93c3629483ac93236292c3629483a793c3a893c3a763e362c483a563d362c3839393d393c3839f92c39f32939f93c39393c39d93239392c39363c39a62539393c39862039393c39463039501839401e39363c362c4838fc3c390c3c38f63136293c38b93c38c64838b62536294838593c38893c38593c38603c38562036294837f93c38293c37f93c38063c37f33e362c3837093d370c3837a92c37a93c37093c37893237092c370c3c37563137063c37362537093c37162037033c36294836b93c36b93c36c63c36b32936294836393c36893c36393c36663c36393c36403c363314362037001f44319c49319f44358c3d358c38358c3c35b635358c3c359036358c48319f48355c48355c3e319c3c353f48352c3d319c3e346c3d346c3834b63534b33634b03634bc3c346c38346c3c348635346336346c3c319f48344c38319f4834293d319f4833d94833d93c33e93c33d931319c48339c3c33ac3c33992c319c48335c3c336c3c335641319f48330c48330c3c331c3c330635319c4832cc3c32dc3c32c62031994832a342319c48324c3c327c3c324c3c32593c324341319c48320c3c32193c32002a319c4831e01e319c4831ac3c31bc3c31a00831903300103c317f442cef44314335314c482cec3e2cec38311c3c2ce03c30ff44308c3e308c3830cc3c30893c3099303093293089482cec3c30693e2cef48303c4830363d2cec482fdc3c30093c2fdc3c2fe63c2fd6312cec382f3c382f93292f993c2f39322f3c3c2f66312f393c2f46202f36302cec3c2f16252cec482eac3c2eac3c2ed9482ea93c2eb0302ea6202cec482e3c3c2e3c3c2e69482e393c2e46302e334d2cec382d9c382e093c2d99322d9c3c2dd6312d96252d993c2da6202d93302ce9302d7c482cfc3c2cfc3c2d49482cf93c2d26302cf93c2d00302cf3142ce02b001f442b7f442ca6352cac482b7f482c893d2b7c482c692c2b76352b7c482c36202b7c3c2c09302c03352b79482be0422b7c482bac3c2bb93c2ba02a2b7c482b801e2b70270010302b5f4424cc4924c0302b2f442ab0302b0c382abc3c2ae9362ab9302ac3352abc4824cc482a9c3e24cc3824c9482a694224cc482a2c3c2a3c3c2a293e24cf482a093d24cc3d294c3829c33529cc3c294c3829493c299931294c3c29792c294c3c29502a29493c24cc3c290c3c29194829093124cc3828ac3828c32928c93c28a32928a93024c034288c4828393c28604028393c28401c28392c24cf4827fc3c280c3c27f63d24cc3c27bc3c27c64827b63124cc48275c3c27893c27593c27693027562024cc48270c3c27293c27093027033524cc4826ac3c26d93c26a93c26b93026a32624cc3825b93d25bc3826592c26593c25b93c26393225b92c25bc3c26063125b63c25e62525b93c25c62025b32424cc48253c3c25893c25393c25693025393c25402425331424c94824d93c25063c24d63c24e01824d04224c01f001f441d9c491d9f44241c38241932241930245635241c3c242630242036241c481d9c4823fc3e1d9c381d9c4823ac3c23bc3c23a93e1d9f4823893d1d9c3d228c38234635234c3c228c3822893c231931228c3c22f92c228c3c22b93022c32422b32a228c3c22902a22893c1d9c482269321d9930224c48220c3c220c3c2219482209311d9f4420bc3d20bc3820b93e20b93d20bc3821492c21462921432421632a21402a21493c20b93c21293220b92c20b93c20f62920b32420d32a20b02a20b9301d9c4820992c1d9c48202948202c3c20593c20293c2039302026351d9c481fcc3c1ff93c1fc93c1fd9301fc6291d9c481f6c3c1f993c1f693c1f79301f66201d9c481f293c1f33241f232a1d9c481ecc3c1ef93c1ec93c1ed9301ec3291d99481e893c1e963c1e80421d9c481e4c3c1e5c3c1e403e1d9c481e0c3c1e193c1e001e1d9c481dac3c1dd93c1da93c1db9301da0081d901b001f441aec491aef441d0c381d0c3c1d26301d26361d03351d0c481aec481cec3e1aec381aef481cb93d1ae9481c99311aec481c792c1ae9481c393c1c463c1c36421aec481bfc3c1c0c3c1bf63e1aec481bbc3c1bc93c1bb62a1aec481b5c3c1b893c1b593c1b69301b56261aec481b36201aec481b13351aec481af3141ae013001f4416e0341abc4916ef441a10281a8c381a10361a1c381a29321a292c1a26251a20341a1c4816e03419fc4819d03419dc3e16e02819bc3816e040199f4819893d16e02819694819402819493116e334192c4819192c16e94818d93c18e63c18d34216ec48187c3c18a93c18793c18893018732616ec4818531d16e94818304216ec38179c3818093c179932179c3c17d63117962517993c17a62017903416ec4816fc3c17693c16fc3c17463c16f93c17093017163017002416f02a16e00f001f44116c49116f44162c38162635162c3c165630165330165336162332162036162c48116c48160c3e116c38116f4815d93d11694815b931116c4815992c116c48157635116c4815562011694814d93c15293c14d93c15063c14d93c14e33c14d342116c48149c3c14ac3c14933e116c48140c3c140c3c14594814093c14363014093c141330140336116c4813e332116c48136c3c13b93c13693c13993013693c13732413632a116c48130c3c13393c13093c131930130326116c4812e31e11633412cc4812993c12a33412931a11694812593c126930125042116c4812303e116c4811bc3c12093c11bc3c11e63c11b63c11c63011b02a116c48119026116c4811701e11600900193c114034113c39002c3c11103510f02610fc38002943002c4c10c93f002f4410892c10832910893d002034106c390ed035103026103c380ed9370ed9330ed92d0edc380fa0320fa01c0fc0260fa01e0fa92c0edc3c0f862b0ed6270ed32b0edc380f19320f192c0f16250f13290ed3270ed02b0ed0270ed93c002f480ea9480ea937002c480e89330029300e6c3d0dbc380db93e0db93d0dbc380df92c0df3290df93c0db92c0db93c0dc3290db932002c480d804c0d892d0020100d6f440cdc3d0cdc380cd0410cd03e0cd0320cd01c0cf0260cd01e0cd92c0029480c993c0ca93c0c9637002c480c1c3c0c6c3c0c193c0c29300c39300c201c0c1633002c3d0b3c380bd3350bdc3c0b3c380b363c0ba6310b3c3c0b86200b3c3c0b43300b53300b401e0b3631002c480aec3c0aec3c0af9480ae62b002c480ac627002f44099c3d099c380996240a793d09993109963e09963d099c3809f93109f62009f31d09f63c09963c09d63209962009993c09a31d099625002034097c4808ec3c09593c08e93c09393008e93c09104008e93c08f03408e621002c3807f93d07fc3808792c08762908702908793c07f93c08593207f92c07f93c08203507f93c08002907f62000294807b93c07c93c07b337002334079c4807693c077334076333002c4807394807332b002f4405ec3d05ec3805e93e05e93d05ec3806b92c06b93c05e93c06993205e92c05e63d05ec3c06563105e63c06362505e93c06162005e93c05f34105e329002c4805a93c05b34c05a327002c48050c3c05793c05093c055930050c3c05363c05093c05102405031f00233404ec4804b93c04c33404b31b002634049c4804493c04763404403c045030044315002c3803393d033c3803f92c03f93c03393c03d93203392c033c3c03a63103363c03862503393c03662003303c03402503331400294802d93c03093c02d93c02e93002d037002c4802b033002c4802894802802b002c48026027002c4801cc3c02393c01c93c02193001cc3c01f63c01c63c01d63001c01f002c4801a01b002c48018013002034016c4800f93c01404000f93c01203400f93c01002800f00f002c4800d009002c38003c3800a93c003c3c00863100393c00662000393c00400800300800200800103f000 i
def s6Tags := dagTraceTags s6Mask 82 (dagTagBases s6StockWords 0xfffffffffffffffe00003ffffffffff000007c000fffffffff83fffe1ce003fffffe0000fffc703fc00000007fffffc0f3f90ffffe001ffffffffffffff 0xffc7fe7f07fe3cfe04003fcffc7fbffe7cf67f730f0f78df9f437afefcc0233af9ff93acf76844a684c82f4874cabdc091b909ab5f0853efdadddfdbf59 82) 9 s6Data
def s6States := dagTrace s6Mask s6StockWords 9 s6Data
def s6Move0Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 5, 4, 3] 0 i.val)
def s6Move0Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 5, 4, 3] 0 i.val)
def s6MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [((moveSchedule moveStages [2]), s6Move0Map, s6Move0Inverse)]
def s6Moves := dagMoves s6MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Autos : DagMovesOK s6Mask s6Goal 64 s6Moves := dagMovesOfCheck (by decide +kernel)
def s6Check := dagCheckNode s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) 2897 s6States s6Moves s6Links s6Sample s6Tags
def s6RootAt (token : Nat) : Bool :=
  let s := rootState s6StockWords 9 token
  !dagAllowedRoot s6Witnesses s.2.1 || dagLocal s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s ||
  dagRef 2897 s6States s6Moves s6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootBlock0 : treeBlock 0 64 s6RootAt = true := by decide +kernel
theorem s6Roots : dagCheckRoots s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s6Witnesses (dagRef 2897 s6States s6Moves s6Links 0) s6StockWords 9 = true := s6RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block0 : treeBlock 0 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block16 : treeBlock 16 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block32 : treeBlock 32 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block48 : treeBlock 48 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block64 : treeBlock 64 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block80 : treeBlock 80 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block96 : treeBlock 96 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block112 : treeBlock 112 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block128 : treeBlock 128 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block144 : treeBlock 144 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block160 : treeBlock 160 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block176 : treeBlock 176 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block192 : treeBlock 192 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block208 : treeBlock 208 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block224 : treeBlock 224 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block240 : treeBlock 240 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block256 : treeBlock 256 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block272 : treeBlock 272 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block288 : treeBlock 288 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block304 : treeBlock 304 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block320 : treeBlock 320 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block336 : treeBlock 336 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block352 : treeBlock 352 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block368 : treeBlock 368 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block384 : treeBlock 384 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block400 : treeBlock 400 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block416 : treeBlock 416 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block432 : treeBlock 432 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block448 : treeBlock 448 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block464 : treeBlock 464 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block480 : treeBlock 480 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block496 : treeBlock 496 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block512 : treeBlock 512 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block528 : treeBlock 528 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block544 : treeBlock 544 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block560 : treeBlock 560 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block576 : treeBlock 576 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block592 : treeBlock 592 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block608 : treeBlock 608 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block624 : treeBlock 624 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block640 : treeBlock 640 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block656 : treeBlock 656 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block672 : treeBlock 672 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block688 : treeBlock 688 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block704 : treeBlock 704 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block720 : treeBlock 720 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block736 : treeBlock 736 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block752 : treeBlock 752 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block768 : treeBlock 768 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block784 : treeBlock 784 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block800 : treeBlock 800 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block816 : treeBlock 816 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block832 : treeBlock 832 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block848 : treeBlock 848 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block864 : treeBlock 864 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block880 : treeBlock 880 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block896 : treeBlock 896 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block912 : treeBlock 912 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block928 : treeBlock 928 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block944 : treeBlock 944 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block960 : treeBlock 960 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block976 : treeBlock 976 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block992 : treeBlock 992 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1008 : treeBlock 1008 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1024 : treeBlock 1024 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1040 : treeBlock 1040 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1056 : treeBlock 1056 7 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1063 : treeBlock 1063 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1079 : treeBlock 1079 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1095 : treeBlock 1095 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1111 : treeBlock 1111 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1127 : treeBlock 1127 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1143 : treeBlock 1143 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1159 : treeBlock 1159 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1175 : treeBlock 1175 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1191 : treeBlock 1191 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1207 : treeBlock 1207 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1223 : treeBlock 1223 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1239 : treeBlock 1239 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1255 : treeBlock 1255 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1271 : treeBlock 1271 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1287 : treeBlock 1287 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1303 : treeBlock 1303 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1319 : treeBlock 1319 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1335 : treeBlock 1335 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1351 : treeBlock 1351 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1367 : treeBlock 1367 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1383 : treeBlock 1383 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1399 : treeBlock 1399 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1415 : treeBlock 1415 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1431 : treeBlock 1431 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1447 : treeBlock 1447 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1463 : treeBlock 1463 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1479 : treeBlock 1479 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1495 : treeBlock 1495 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1511 : treeBlock 1511 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1527 : treeBlock 1527 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1543 : treeBlock 1543 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1559 : treeBlock 1559 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1575 : treeBlock 1575 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1591 : treeBlock 1591 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1607 : treeBlock 1607 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1623 : treeBlock 1623 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1639 : treeBlock 1639 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1655 : treeBlock 1655 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1671 : treeBlock 1671 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1687 : treeBlock 1687 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1703 : treeBlock 1703 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1719 : treeBlock 1719 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1735 : treeBlock 1735 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1751 : treeBlock 1751 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1767 : treeBlock 1767 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1783 : treeBlock 1783 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1799 : treeBlock 1799 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1815 : treeBlock 1815 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1831 : treeBlock 1831 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1847 : treeBlock 1847 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1863 : treeBlock 1863 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1879 : treeBlock 1879 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1895 : treeBlock 1895 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1911 : treeBlock 1911 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1927 : treeBlock 1927 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1943 : treeBlock 1943 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1959 : treeBlock 1959 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1975 : treeBlock 1975 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block1991 : treeBlock 1991 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2007 : treeBlock 2007 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2023 : treeBlock 2023 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2039 : treeBlock 2039 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2055 : treeBlock 2055 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2071 : treeBlock 2071 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2087 : treeBlock 2087 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2103 : treeBlock 2103 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2119 : treeBlock 2119 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2135 : treeBlock 2135 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2151 : treeBlock 2151 4 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2155 : treeBlock 2155 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2171 : treeBlock 2171 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2187 : treeBlock 2187 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2203 : treeBlock 2203 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2219 : treeBlock 2219 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2235 : treeBlock 2235 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2251 : treeBlock 2251 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2267 : treeBlock 2267 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2283 : treeBlock 2283 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2299 : treeBlock 2299 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2315 : treeBlock 2315 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2331 : treeBlock 2331 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2347 : treeBlock 2347 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2363 : treeBlock 2363 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2379 : treeBlock 2379 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2395 : treeBlock 2395 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2411 : treeBlock 2411 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2427 : treeBlock 2427 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2443 : treeBlock 2443 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2459 : treeBlock 2459 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2475 : treeBlock 2475 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2491 : treeBlock 2491 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2507 : treeBlock 2507 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2523 : treeBlock 2523 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2539 : treeBlock 2539 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2555 : treeBlock 2555 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2571 : treeBlock 2571 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2587 : treeBlock 2587 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2603 : treeBlock 2603 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2619 : treeBlock 2619 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2635 : treeBlock 2635 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2651 : treeBlock 2651 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2667 : treeBlock 2667 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2683 : treeBlock 2683 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2699 : treeBlock 2699 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2715 : treeBlock 2715 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2731 : treeBlock 2731 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2747 : treeBlock 2747 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2763 : treeBlock 2763 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2779 : treeBlock 2779 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2795 : treeBlock 2795 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2811 : treeBlock 2811 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2827 : treeBlock 2827 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2843 : treeBlock 2843 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2859 : treeBlock 2859 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2875 : treeBlock 2875 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block2891 : treeBlock 2891 6 s6Check = true := by decide +kernel
theorem s6Verified : treeBlock 0 2897 s6Check = true := (@treeBlock_merge 0 1447 1450 s6Check (@treeBlock_merge 0 720 727 s6Check (@treeBlock_merge 0 352 368 s6Check (@treeBlock_merge 0 176 176 s6Check (@treeBlock_merge 0 80 96 s6Check (@treeBlock_merge 0 32 48 s6Check (@treeBlock_merge 0 16 16 s6Check s6Block0 s6Block16) (@treeBlock_merge 32 16 32 s6Check s6Block32 (@treeBlock_merge 48 16 16 s6Check s6Block48 s6Block64))) (@treeBlock_merge 80 48 48 s6Check (@treeBlock_merge 80 16 32 s6Check s6Block80 (@treeBlock_merge 96 16 16 s6Check s6Block96 s6Block112)) (@treeBlock_merge 128 16 32 s6Check s6Block128 (@treeBlock_merge 144 16 16 s6Check s6Block144 s6Block160)))) (@treeBlock_merge 176 80 96 s6Check (@treeBlock_merge 176 32 48 s6Check (@treeBlock_merge 176 16 16 s6Check s6Block176 s6Block192) (@treeBlock_merge 208 16 32 s6Check s6Block208 (@treeBlock_merge 224 16 16 s6Check s6Block224 s6Block240))) (@treeBlock_merge 256 48 48 s6Check (@treeBlock_merge 256 16 32 s6Check s6Block256 (@treeBlock_merge 272 16 16 s6Check s6Block272 s6Block288)) (@treeBlock_merge 304 16 32 s6Check s6Block304 (@treeBlock_merge 320 16 16 s6Check s6Block320 s6Block336))))) (@treeBlock_merge 352 176 192 s6Check (@treeBlock_merge 352 80 96 s6Check (@treeBlock_merge 352 32 48 s6Check (@treeBlock_merge 352 16 16 s6Check s6Block352 s6Block368) (@treeBlock_merge 384 16 32 s6Check s6Block384 (@treeBlock_merge 400 16 16 s6Check s6Block400 s6Block416))) (@treeBlock_merge 432 48 48 s6Check (@treeBlock_merge 432 16 32 s6Check s6Block432 (@treeBlock_merge 448 16 16 s6Check s6Block448 s6Block464)) (@treeBlock_merge 480 16 32 s6Check s6Block480 (@treeBlock_merge 496 16 16 s6Check s6Block496 s6Block512)))) (@treeBlock_merge 528 96 96 s6Check (@treeBlock_merge 528 48 48 s6Check (@treeBlock_merge 528 16 32 s6Check s6Block528 (@treeBlock_merge 544 16 16 s6Check s6Block544 s6Block560)) (@treeBlock_merge 576 16 32 s6Check s6Block576 (@treeBlock_merge 592 16 16 s6Check s6Block592 s6Block608))) (@treeBlock_merge 624 48 48 s6Check (@treeBlock_merge 624 16 32 s6Check s6Block624 (@treeBlock_merge 640 16 16 s6Check s6Block640 s6Block656)) (@treeBlock_merge 672 16 32 s6Check s6Block672 (@treeBlock_merge 688 16 16 s6Check s6Block688 s6Block704)))))) (@treeBlock_merge 720 359 368 s6Check (@treeBlock_merge 720 176 183 s6Check (@treeBlock_merge 720 80 96 s6Check (@treeBlock_merge 720 32 48 s6Check (@treeBlock_merge 720 16 16 s6Check s6Block720 s6Block736) (@treeBlock_merge 752 16 32 s6Check s6Block752 (@treeBlock_merge 768 16 16 s6Check s6Block768 s6Block784))) (@treeBlock_merge 800 48 48 s6Check (@treeBlock_merge 800 16 32 s6Check s6Block800 (@treeBlock_merge 816 16 16 s6Check s6Block816 s6Block832)) (@treeBlock_merge 848 16 32 s6Check s6Block848 (@treeBlock_merge 864 16 16 s6Check s6Block864 s6Block880)))) (@treeBlock_merge 896 96 87 s6Check (@treeBlock_merge 896 48 48 s6Check (@treeBlock_merge 896 16 32 s6Check s6Block896 (@treeBlock_merge 912 16 16 s6Check s6Block912 s6Block928)) (@treeBlock_merge 944 16 32 s6Check s6Block944 (@treeBlock_merge 960 16 16 s6Check s6Block960 s6Block976))) (@treeBlock_merge 992 48 39 s6Check (@treeBlock_merge 992 16 32 s6Check s6Block992 (@treeBlock_merge 1008 16 16 s6Check s6Block1008 s6Block1024)) (@treeBlock_merge 1040 16 23 s6Check s6Block1040 (@treeBlock_merge 1056 7 16 s6Check s6Block1056 s6Block1063))))) (@treeBlock_merge 1079 176 192 s6Check (@treeBlock_merge 1079 80 96 s6Check (@treeBlock_merge 1079 32 48 s6Check (@treeBlock_merge 1079 16 16 s6Check s6Block1079 s6Block1095) (@treeBlock_merge 1111 16 32 s6Check s6Block1111 (@treeBlock_merge 1127 16 16 s6Check s6Block1127 s6Block1143))) (@treeBlock_merge 1159 48 48 s6Check (@treeBlock_merge 1159 16 32 s6Check s6Block1159 (@treeBlock_merge 1175 16 16 s6Check s6Block1175 s6Block1191)) (@treeBlock_merge 1207 16 32 s6Check s6Block1207 (@treeBlock_merge 1223 16 16 s6Check s6Block1223 s6Block1239)))) (@treeBlock_merge 1255 96 96 s6Check (@treeBlock_merge 1255 48 48 s6Check (@treeBlock_merge 1255 16 32 s6Check s6Block1255 (@treeBlock_merge 1271 16 16 s6Check s6Block1271 s6Block1287)) (@treeBlock_merge 1303 16 32 s6Check s6Block1303 (@treeBlock_merge 1319 16 16 s6Check s6Block1319 s6Block1335))) (@treeBlock_merge 1351 48 48 s6Check (@treeBlock_merge 1351 16 32 s6Check s6Block1351 (@treeBlock_merge 1367 16 16 s6Check s6Block1367 s6Block1383)) (@treeBlock_merge 1399 16 32 s6Check s6Block1399 (@treeBlock_merge 1415 16 16 s6Check s6Block1415 s6Block1431))))))) (@treeBlock_merge 1447 724 726 s6Check (@treeBlock_merge 1447 368 356 s6Check (@treeBlock_merge 1447 176 192 s6Check (@treeBlock_merge 1447 80 96 s6Check (@treeBlock_merge 1447 32 48 s6Check (@treeBlock_merge 1447 16 16 s6Check s6Block1447 s6Block1463) (@treeBlock_merge 1479 16 32 s6Check s6Block1479 (@treeBlock_merge 1495 16 16 s6Check s6Block1495 s6Block1511))) (@treeBlock_merge 1527 48 48 s6Check (@treeBlock_merge 1527 16 32 s6Check s6Block1527 (@treeBlock_merge 1543 16 16 s6Check s6Block1543 s6Block1559)) (@treeBlock_merge 1575 16 32 s6Check s6Block1575 (@treeBlock_merge 1591 16 16 s6Check s6Block1591 s6Block1607)))) (@treeBlock_merge 1623 96 96 s6Check (@treeBlock_merge 1623 48 48 s6Check (@treeBlock_merge 1623 16 32 s6Check s6Block1623 (@treeBlock_merge 1639 16 16 s6Check s6Block1639 s6Block1655)) (@treeBlock_merge 1671 16 32 s6Check s6Block1671 (@treeBlock_merge 1687 16 16 s6Check s6Block1687 s6Block1703))) (@treeBlock_merge 1719 48 48 s6Check (@treeBlock_merge 1719 16 32 s6Check s6Block1719 (@treeBlock_merge 1735 16 16 s6Check s6Block1735 s6Block1751)) (@treeBlock_merge 1767 16 32 s6Check s6Block1767 (@treeBlock_merge 1783 16 16 s6Check s6Block1783 s6Block1799))))) (@treeBlock_merge 1815 176 180 s6Check (@treeBlock_merge 1815 80 96 s6Check (@treeBlock_merge 1815 32 48 s6Check (@treeBlock_merge 1815 16 16 s6Check s6Block1815 s6Block1831) (@treeBlock_merge 1847 16 32 s6Check s6Block1847 (@treeBlock_merge 1863 16 16 s6Check s6Block1863 s6Block1879))) (@treeBlock_merge 1895 48 48 s6Check (@treeBlock_merge 1895 16 32 s6Check s6Block1895 (@treeBlock_merge 1911 16 16 s6Check s6Block1911 s6Block1927)) (@treeBlock_merge 1943 16 32 s6Check s6Block1943 (@treeBlock_merge 1959 16 16 s6Check s6Block1959 s6Block1975)))) (@treeBlock_merge 1991 96 84 s6Check (@treeBlock_merge 1991 48 48 s6Check (@treeBlock_merge 1991 16 32 s6Check s6Block1991 (@treeBlock_merge 2007 16 16 s6Check s6Block2007 s6Block2023)) (@treeBlock_merge 2039 16 32 s6Check s6Block2039 (@treeBlock_merge 2055 16 16 s6Check s6Block2055 s6Block2071))) (@treeBlock_merge 2087 48 36 s6Check (@treeBlock_merge 2087 16 32 s6Check s6Block2087 (@treeBlock_merge 2103 16 16 s6Check s6Block2103 s6Block2119)) (@treeBlock_merge 2135 16 20 s6Check s6Block2135 (@treeBlock_merge 2151 4 16 s6Check s6Block2151 s6Block2155)))))) (@treeBlock_merge 2171 368 358 s6Check (@treeBlock_merge 2171 176 192 s6Check (@treeBlock_merge 2171 80 96 s6Check (@treeBlock_merge 2171 32 48 s6Check (@treeBlock_merge 2171 16 16 s6Check s6Block2171 s6Block2187) (@treeBlock_merge 2203 16 32 s6Check s6Block2203 (@treeBlock_merge 2219 16 16 s6Check s6Block2219 s6Block2235))) (@treeBlock_merge 2251 48 48 s6Check (@treeBlock_merge 2251 16 32 s6Check s6Block2251 (@treeBlock_merge 2267 16 16 s6Check s6Block2267 s6Block2283)) (@treeBlock_merge 2299 16 32 s6Check s6Block2299 (@treeBlock_merge 2315 16 16 s6Check s6Block2315 s6Block2331)))) (@treeBlock_merge 2347 96 96 s6Check (@treeBlock_merge 2347 48 48 s6Check (@treeBlock_merge 2347 16 32 s6Check s6Block2347 (@treeBlock_merge 2363 16 16 s6Check s6Block2363 s6Block2379)) (@treeBlock_merge 2395 16 32 s6Check s6Block2395 (@treeBlock_merge 2411 16 16 s6Check s6Block2411 s6Block2427))) (@treeBlock_merge 2443 48 48 s6Check (@treeBlock_merge 2443 16 32 s6Check s6Block2443 (@treeBlock_merge 2459 16 16 s6Check s6Block2459 s6Block2475)) (@treeBlock_merge 2491 16 32 s6Check s6Block2491 (@treeBlock_merge 2507 16 16 s6Check s6Block2507 s6Block2523))))) (@treeBlock_merge 2539 176 182 s6Check (@treeBlock_merge 2539 80 96 s6Check (@treeBlock_merge 2539 32 48 s6Check (@treeBlock_merge 2539 16 16 s6Check s6Block2539 s6Block2555) (@treeBlock_merge 2571 16 32 s6Check s6Block2571 (@treeBlock_merge 2587 16 16 s6Check s6Block2587 s6Block2603))) (@treeBlock_merge 2619 48 48 s6Check (@treeBlock_merge 2619 16 32 s6Check s6Block2619 (@treeBlock_merge 2635 16 16 s6Check s6Block2635 s6Block2651)) (@treeBlock_merge 2667 16 32 s6Check s6Block2667 (@treeBlock_merge 2683 16 16 s6Check s6Block2683 s6Block2699)))) (@treeBlock_merge 2715 96 86 s6Check (@treeBlock_merge 2715 48 48 s6Check (@treeBlock_merge 2715 16 32 s6Check s6Block2715 (@treeBlock_merge 2731 16 16 s6Check s6Block2731 s6Block2747)) (@treeBlock_merge 2763 16 32 s6Check s6Block2763 (@treeBlock_merge 2779 16 16 s6Check s6Block2779 s6Block2795))) (@treeBlock_merge 2811 48 38 s6Check (@treeBlock_merge 2811 16 32 s6Check s6Block2811 (@treeBlock_merge 2827 16 16 s6Check s6Block2827 s6Block2843)) (@treeBlock_merge 2859 16 22 s6Check s6Block2859 (@treeBlock_merge 2875 16 6 s6Check s6Block2875 s6Block2891))))))))
theorem s6Blocks : treeBlock 0 2897 s6Check = true := s6Verified
theorem s6Known : Known s6Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s1Stock) s0Stock) s5Stock) s4Stock) s3Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 10 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4037662505580406952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0x3808a8a80808a8a8
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 10 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s6Stock
  exact hcsLower (n := 6) raw goal 10 _ (by decide +kernel) (by decide +kernel) root t h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [8, 13]⟩, ⟨.and, [6, 14]⟩], 15⟩
end PEqualNP.Outside.V_meta_125666__k10_aux

open PEqualNP.Outside.V_meta_125666__k10_aux in
theorem PEqualNP.Outside.V_meta_125666__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4037662505580406952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4037662505580406952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
