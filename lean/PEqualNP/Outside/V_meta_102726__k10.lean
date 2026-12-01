import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102726__k10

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

def full : ℕ := ([0xffffffffffffffff, 0xffffffffffffffff, 0xffff].foldr (fun a b : Nat => a + 2^64 * b) 0)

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

def rowM : ℕ := ([0x1001001001001001, 0x100100100100100, 0x10].foldr (fun a b : Nat => a + 2^64 * b) 0)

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

theorem sampleEval {n s : Nat} (row : Nat → Nat) (raw : List (BitVec (2 ^ s))) (goal : BitVec (2 ^ s))
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => (row r).testBit j.val) s 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => (row r).testBit j.val)) s 0 = true)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hev : ∀ x, C.eval (List.ofFn x) = f x) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let y : Fin n → Bool := fun k => (row j).testBit k.val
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

theorem sampleLower {n s : Nat} (row : Nat → Nat) (raw : List (BitVec (2 ^ s))) (goal : BitVec (2 ^ s)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => (row r).testBit j.val) s 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => (row r).testBit j.val)) s 0 = true)
    (claim : Lower (fullMask (2 ^ s)) (raw.map BitVec.toNat) goal.toNat min)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := sampleEval row raw goal f hRaw hGoal C hfan hev
  have av : AvailableWord (fullMask (2 ^ s)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ t := hsz
  omega


theorem treeBlock_of_each {start count : Nat} {check : Nat → Bool}
    (h : ∀ i, start ≤ i → i < start + count → check i = true) :
    treeBlock start count check = true := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true
    rw [h start (Nat.le_refl _) (by omega)]
    simp only [Bool.true_and]
    apply ih
    intro i lo hi
    exact h i (by omega) (by omega)

def noMoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def noMoves := dagMoves noMoveCert
def triangleRows : Nat := ([0x5444443333222110, 0x7777666666655555, 0x9998888888887777, 0xaaaaaaaaa9999999, 0xccbbbbbbbbbbbbaa, 0xdddddccccccccccc, 0xeeeeeeeddddddddd, 0xffffffffeeeeeeee, 0xffffffff].foldr (fun a b : Nat => a + 2^64 * b) 0)
inductive Packed where
  | leaf : Nat → Packed
  | branch : Packed → Packed → Packed

def packedWord : Packed → Nat → Nat
  | .leaf value, _ => value
  | .branch left right, index =>
    if index % 2 == 0 then packedWord left (index / 2) else packedWord right (index / 2)

def packedAt (data : Packed) (width index : Nat) : Nat :=
  unpack (packedWord data (index / 16)) width (index % 16)

def expandToken (token : Nat) : Nat :=
  let pair := token / 12
  let b := unpack triangleRows 4 pair
  let a := pair - b * (b+1) / 2
  ((a*64+b)*3 + token / 4 % 3)*4 + token % 4

def extraDelta (data : Nat → Nat) (keyWidth count steps key : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ next lo hi =>
      if lo < hi then
        let mid := (lo+hi)/2
        let entry := data mid
        let found := entry &&& ((1 <<< keyWidth)-1)
        if key == found then entry >>> keyWidth
        else if key < found then next lo mid else next (mid+1) hi
      else 0) steps) 0 count

def compactNode (data extra : Nat → Nat) (keyWidth extraCount steps index : Nat) : Nat × Nat :=
  let entry := data index
  let delta := entry &&& 255
  let delta := if delta == 255 then extraDelta extra keyWidth extraCount steps index else delta
  (index+1-delta, expandToken (entry >>> 8))


def directLinks (offsets entries : Nat → Nat) (width parent token : Nat) : Option (Nat × Nat) :=
  let a := token / 768
  let b := token / 12 % 64
  let key := if parent == 0 then token else ((b * (b + 1) / 2 + a) * 3 + token / 4 % 3) * 4 + token % 4
  let first := offsets parent
  let count := offsets (parent+1) - first
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if lo < hi then
        let mid := (lo+hi)/2
        let entry := entries mid
        let k := entry &&& ((1 <<< width)-1)
        if k == key then some (entry >>> width, 0)
        else if key < k then next lo mid else next (mid+1) hi
      else none) (count.log2+1)) first (first+count)
def b0v0Mask : Nat := 0xd4955a55b5ad2aaa
def b0v0Goal : Nat := 0xd4945a55b1800000
def b0v0Stock : List Nat := [0x90104a04318420a0, 0xc0040a4125252888, 0xc080521181a82a00, 0xd400581401ad0000, 0xd4950015b4000000, 0xd4955a4000000000]
def b0v0Witnesses : List (Nat × Nat × Nat) := [(0x90104a04318420a0, 23, 19), (0xc0040a4125252888, 50, 48), (0xc080521181a82a00, 24, 18), (0xd400581401ad0000, 24, 13), (0xd4950015b4000000, 28, 5), (0xd4955a4000000000, 38, 3)]
def b0v0Fact : (Nat × List Nat × Nat × Nat) := (b0v0Mask, b0v0Stock, 8, b0v0Goal)
def b0v0Cuts : List (Nat × List Nat × Nat × Nat) := []
def b0v0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[38, 23, 24, 28, 29, 31, 32, 34, 36, 41, 43, 44, 13, 18, 21, 26, 48, 1, 3, 5, 7, 9, 11, 16], rfl⟩
def b0v0Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.leaf ([0x270311020801b701, 0x7b07d8012b055801, 0xcc01360a20094c01, 0x5801860ed8015a0c].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x3403a0011001c210, 0xe807a0015805a001, 0x741b280193194418, 0xf81eea1db01c].foldr (fun a b : Nat => a + 2^64 * b) 0))) 16) (packedAt (.leaf 0x0) 1) 5 0 1
def b0v0States := dagTrace b0v0Mask b0v0Stock 7 b0v0Data
def b0v0Offsets : Nat → Nat := (packedAt (.branch (.branch (.leaf ([0x5554512491451040, 0x5d759655].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf 0x24)) (.leaf ([0x289f7de79d75c618, 0x9238e38e].foldr (fun a b : Nat => a + 2^64 * b) 0))) 6)
def b0v0Edges : Nat → Nat := (packedAt (.branch (.branch (.leaf ([0x327490084421003f, 0x6e8c5ac2228d8a56, 0x30b9619937431def, 0xef54].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf 0xbc268a2cb1434)) (.leaf ([0x84c36c10908b1ef8, 0x6691107ac3761798, 0xa829412a0bf45562, 0x9085].foldr (fun a b : Nat => a + 2^64 * b) 0))) 13)
def b0v0Links := directLinks b0v0Offsets b0v0Edges 8
def b0v0Sample : Nat × Nat := (([0x602a170985c0e17, 0x2a1d06874341808, 0x432058ac12291808, 0x70d0e86034180c82, 0x486024170285c061, 0x701a1c1806024180, 0xa1d0d0702a1c080, 0x1f0587c0e1f04874, 0xd07c2a1f0987c1a, 0x880622080800220, 0x8602402890602209, 0xa29058a402290389, 0x2068b0122b018ac1, 0x80d03432098c8203, 0xdc2637038dc2a340, 0x603c180e8243a0a8, 0x170585c02170d0f8, 0x86034170805c1a, 0x8602618068601618, 0x241c048700a1c0a, 0x61d03874021d1807, 0xf0d074261d080741, 0x907c121f0287c061, 0x8012200288006200, 0x1622038880222090, 0x240d088262208088, 0x80901a240389002].foldr (fun a b : Nat => a + 2^64 * b) 0), 96)
def b0v0Tags := dagTraceTags b0v0Mask 96 (dagTagBases b0v0Stock ([0xfd061f1c03ffd37f, 0x30e0ff80fc03fff, 0x3c3f0f8201df83, 0xfe382763fc0fc19f, 0xfe21ff03fc00f, 0xffc0000fffc0387c, 0x3ffc07ffff03ce0, 0x3f00fffffff0, 0x3ffff80].foldr (fun a b : Nat => a + 2^64 * b) 0) ([0x104824a815158421, 0xdcf5667d60aa8252, 0xeba66e4b7a6f6e8e, 0x1834b6007a520366, 0x6065044e4511142f, 0x8622184c2076c00a, 0x4381005080883890, 0x8188008002080, 0x8001800050].foldr (fun a b : Nat => a + 2^64 * b) 0) 96) 7 b0v0Data
def b0v0Check := dagCheckNode b0v0Mask b0v0Goal b0v0Chart (dagKnownCloses b0v0Goal b0v0Cuts) 31 b0v0States noMoves b0v0Links b0v0Sample b0v0Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Autos : DagMovesOK b0v0Mask b0v0Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Roots : dagCheckRoots b0v0Mask b0v0Goal b0v0Chart (dagKnownCloses b0v0Goal b0v0Cuts) b0v0Witnesses (dagRef 31 b0v0States noMoves b0v0Links 0) b0v0Stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Block0 : treeBlock 0 2 b0v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Block2 : treeBlock 2 2 b0v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Block4 : treeBlock 4 2 b0v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Block6 : treeBlock 6 2 b0v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Block8 : treeBlock 8 2 b0v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Block10 : treeBlock 10 2 b0v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Block12 : treeBlock 12 2 b0v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Block14 : treeBlock 14 2 b0v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Block16 : treeBlock 16 2 b0v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Block18 : treeBlock 18 2 b0v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Block20 : treeBlock 20 2 b0v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Block22 : treeBlock 22 2 b0v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Block24 : treeBlock 24 2 b0v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Block26 : treeBlock 26 2 b0v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Block28 : treeBlock 28 2 b0v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Block30 : treeBlock 30 1 b0v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b0v0Blocks : treeBlock 0 31 b0v0Check = true := (@treeBlock_merge 0 14 17 b0v0Check (@treeBlock_merge 0 6 8 b0v0Check (@treeBlock_merge 0 2 4 b0v0Check b0v0Block0 (@treeBlock_merge 2 2 2 b0v0Check b0v0Block2 b0v0Block4)) (@treeBlock_merge 6 4 4 b0v0Check (@treeBlock_merge 6 2 2 b0v0Check b0v0Block6 b0v0Block8) (@treeBlock_merge 10 2 2 b0v0Check b0v0Block10 b0v0Block12))) (@treeBlock_merge 14 8 9 b0v0Check (@treeBlock_merge 14 4 4 b0v0Check (@treeBlock_merge 14 2 2 b0v0Check b0v0Block14 b0v0Block16) (@treeBlock_merge 18 2 2 b0v0Check b0v0Block18 b0v0Block20)) (@treeBlock_merge 22 4 5 b0v0Check (@treeBlock_merge 22 2 2 b0v0Check b0v0Block22 b0v0Block24) (@treeBlock_merge 26 2 3 b0v0Check b0v0Block26 (@treeBlock_merge 28 2 1 b0v0Check b0v0Block28 b0v0Block30)))))
def b0v0Known : Known b0v0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0v0Bound : Lower b0v0Mask b0v0Stock b0v0Goal 8 := by
  apply lowerDag _ _ _ _ b0v0Autos _ _ _ b0v0Known _ b0v0Roots b0v0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b0v0Stock; decide +kernel
  · decide +kernel
  · simp only [b0v0Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b1v0Mask : Nat := 0xe126aa412537bccc
def b1v0Goal : Nat := 0xe124aa4121000000
def b1v0Stock : List Nat := [0xa1208a00210630c0, 0xc0040a4125252888, 0xc100a20101303c00, 0xe000a80001378000, 0xe126000124000000, 0xe126aa4000000000]
def b1v0Witnesses : List (Nat × Nat × Nat) := [(0xa1208a00210630c0, 24, 21), (0xc0040a4125252888, 50, 49), (0xc100a20101303c00, 24, 18), (0xe000a80001378000, 24, 13), (0xe126000124000000, 29, 7), (0xe126aa4000000000, 38, 3)]
def b1v0Fact : (Nat × List Nat × Nat × Nat) := (b1v0Mask, b1v0Stock, 8, b1v0Goal)
def b1v0Cuts : List (Nat × List Nat × Nat × Nat) := []
def b1v0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[38, 24, 29, 32, 41, 43, 45, 47, 50, 53, 56, 61, 13, 18, 21, 26, 49, 2, 3, 6, 7, 10, 11, 12], rfl⟩
def b1v0Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.leaf ([0x381844081002b701, 0x112004560a58011, 0x9ec289212e40330, 0x8c438401b0002260, 0x1b07].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x400a4c88c2424420, 0xb0005a44b18021, 0x5a84a8e852a00350, 0xa400d08047801511, 0x6f17].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xc0096848aa22cc01, 0x1160050c2a85146, 0x1a80042002c21850, 0xa8004b00aa0011a0, 0x7403].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x819a800d4002c001, 0x3e0d98002ea345].foldr (fun a b : Nat => a + 2^64 * b) 0)))) 17) (packedAt (.leaf 0x0) 1) 6 0 1
def b1v0States := dagTrace b1v0Mask b1v0Stock 7 b1v0Data
def b1v0Offsets : Nat → Nat := (packedAt (.branch (.branch (.leaf ([0x9f3e6cd9a3468080, 0x4489122407cf].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x366acd9b362c182d, 0x76eddb76eddb].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x264c91224468d1a2, 0x5ab162b56a93].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf 0x43870dfbf7cf9ebb))) 7)
def b1v0Edges : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf ([0x734401044104003f, 0x443c6c70c4515862, 0x26148b48954924c0, 0x510a51ee93a4].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf 0x1ab032505094)) (.leaf ([0x84db08330c80164c, 0x586c68c8417502c5, 0xca07140d281f743a, 0x78b0e0d1a083].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xad455286249aa86, 0xeabdbd2b4986166b, 0xc481048216367c68, 0x18b443907300].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xa14124623140e4d, 0x785ca939527504cc, 0xc0c9417242d4258, 0x7d0989531506].foldr (fun a b : Nat => a + 2^64 * b) 0)))) 15)
def b1v0Links := directLinks b1v0Offsets b1v0Edges 9
def b1v0Sample : Nat × Nat := (([0x8741a1d0d0602018, 0xc1a2d058ac0c260a, 0x2350a8d42432078b, 0x8088601818050606, 0x7874181d0a060241, 0x8004200a074221d0, 0xe26010986220080, 0x2b188a41a29058a4, 0x60b41e2b050ac06, 0x8bc162f038bc1e2d, 0x83432080c8043206, 0x380a0d42235188c, 0xd068f462380d0e02, 0x78fc343e188f42a3, 0x601a180586004180, 0x161d0387462180a8, 0x2018874341d08074, 0x608014200308006, 0x8982820090802220, 0x81e2606098142601, 0x429018a428260909, 0xb088a41e29060a41, 0xd0ac1a2b038ac042, 0xb4162d038b4622b0, 0xc2f018bc622d0a8, 0x32018c8182f050bc, 0xa0c82232050c80c].foldr (fun a b : Nat => a + 2^64 * b) 0), 96)
def b1v0Tags := dagTraceTags b1v0Mask 96 (dagTagBases b1v0Stock ([0xffeff0e7e0ffeaf, 0x7ffff93f0787fe00, 0xf807ffffffff00f0, 0xf07f1c0f8e70f8c3, 0xf000f8e307f83e07, 0x7ffc000007fe00f, 0xff83fff0007f070c, 0xff8007f0f8000007, 0xfffffff80003ffff].foldr (fun a b : Nat => a + 2^64 * b) 0) ([0xa090210a85057154, 0x1720436f5509a8a3, 0x8bb828a17b96c6e, 0xc138620ca6099a6c, 0x402ee389a6310d34, 0xc02031c702224721, 0xc4198c008400402, 0x840040000460000, 0x44000008409080].foldr (fun a b : Nat => a + 2^64 * b) 0) 96) 7 b1v0Data
def b1v0Check := dagCheckNode b1v0Mask b1v0Goal b1v0Chart (dagKnownCloses b1v0Goal b1v0Cuts) 55 b1v0States noMoves b1v0Links b1v0Sample b1v0Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Autos : DagMovesOK b1v0Mask b1v0Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Roots : dagCheckRoots b1v0Mask b1v0Goal b1v0Chart (dagKnownCloses b1v0Goal b1v0Cuts) b1v0Witnesses (dagRef 55 b1v0States noMoves b1v0Links 0) b1v0Stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block0 : treeBlock 0 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block2 : treeBlock 2 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block4 : treeBlock 4 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block6 : treeBlock 6 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block8 : treeBlock 8 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block10 : treeBlock 10 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block12 : treeBlock 12 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block14 : treeBlock 14 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block16 : treeBlock 16 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block18 : treeBlock 18 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block20 : treeBlock 20 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block22 : treeBlock 22 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block24 : treeBlock 24 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block26 : treeBlock 26 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block28 : treeBlock 28 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block30 : treeBlock 30 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block32 : treeBlock 32 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block34 : treeBlock 34 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block36 : treeBlock 36 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block38 : treeBlock 38 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block40 : treeBlock 40 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block42 : treeBlock 42 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block44 : treeBlock 44 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block46 : treeBlock 46 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block48 : treeBlock 48 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block50 : treeBlock 50 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block52 : treeBlock 52 2 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Block54 : treeBlock 54 1 b1v0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b1v0Blocks : treeBlock 0 55 b1v0Check = true := (@treeBlock_merge 0 26 29 b1v0Check (@treeBlock_merge 0 12 14 b1v0Check (@treeBlock_merge 0 6 6 b1v0Check (@treeBlock_merge 0 2 4 b1v0Check b1v0Block0 (@treeBlock_merge 2 2 2 b1v0Check b1v0Block2 b1v0Block4)) (@treeBlock_merge 6 2 4 b1v0Check b1v0Block6 (@treeBlock_merge 8 2 2 b1v0Check b1v0Block8 b1v0Block10))) (@treeBlock_merge 12 6 8 b1v0Check (@treeBlock_merge 12 2 4 b1v0Check b1v0Block12 (@treeBlock_merge 14 2 2 b1v0Check b1v0Block14 b1v0Block16)) (@treeBlock_merge 18 4 4 b1v0Check (@treeBlock_merge 18 2 2 b1v0Check b1v0Block18 b1v0Block20) (@treeBlock_merge 22 2 2 b1v0Check b1v0Block22 b1v0Block24)))) (@treeBlock_merge 26 14 15 b1v0Check (@treeBlock_merge 26 6 8 b1v0Check (@treeBlock_merge 26 2 4 b1v0Check b1v0Block26 (@treeBlock_merge 28 2 2 b1v0Check b1v0Block28 b1v0Block30)) (@treeBlock_merge 32 4 4 b1v0Check (@treeBlock_merge 32 2 2 b1v0Check b1v0Block32 b1v0Block34) (@treeBlock_merge 36 2 2 b1v0Check b1v0Block36 b1v0Block38))) (@treeBlock_merge 40 6 9 b1v0Check (@treeBlock_merge 40 2 4 b1v0Check b1v0Block40 (@treeBlock_merge 42 2 2 b1v0Check b1v0Block42 b1v0Block44)) (@treeBlock_merge 46 4 5 b1v0Check (@treeBlock_merge 46 2 2 b1v0Check b1v0Block46 b1v0Block48) (@treeBlock_merge 50 2 3 b1v0Check b1v0Block50 (@treeBlock_merge 52 2 1 b1v0Check b1v0Block52 b1v0Block54))))))
def b1v0Known : Known b1v0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1v0Bound : Lower b1v0Mask b1v0Stock b1v0Goal 8 := by
  apply lowerDag _ _ _ _ b1v0Autos _ _ _ b1v0Known _ b1v0Roots b1v0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b1v0Stock; decide +kernel
  · decide +kernel
  · simp only [b1v0Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def rootMask : Nat := 0xffffffffffffffff
def rootGoal : Nat := 0xfffcffdff9c00000
def rootStock : List Nat := [0xb938ca8439c630f0, 0xc1c0f319c1f83f00, 0xd4955a55b5ad2aaa, 0xe126aa412537bccc, 0xfe00fc1e01ffc000, 0xffff001ffe000000, 0xffffffe000000000]
def rootWitnesses : List (Nat × Nat × Nat) := [(0xb938ca8439c630f0, 27, 25), (0xc1c0f319c1f83f00, 30, 25), (0xd4955a55b5ad2aaa, 50, 49), (0xe126aa412537bccc, 50, 48), (0xfe00fc1e01ffc000, 33, 25), (0xffff001ffe000000, 27, 4), (0xffffffe000000000, 38, 3)]
def rootFact : (Nat × List Nat × Nat × Nat) := (rootMask, rootStock, 10, rootGoal)
def rootCuts : List (Nat × List Nat × Nat × Nat) := [b0v0Fact, b1v0Fact]
def rootChart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[22, 27, 30, 33, 38, 39, 40, 42, 23, 24, 28, 29, 13, 18, 21, 26, 48, 49, 0, 1, 2, 3, 4, 5], rfl⟩
def rootData : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.branch (.branch (.leaf ([0x42501020069b01, 0x8600108010490312, 0xa030d80820011801, 0x3280043401308105, 0x28004580].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xca001080043417, 0x4a0061d014a00111, 0xa28824a1081d00, 0x32800458010d488b, 0x3a010880].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xc6001340048780, 0x4600122e14340127, 0x104004c3882200, 0x15801460013100c3, 0x2701c600].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x5221e36874d11c, 0x4f8224f004b0204f, 0x802368053c241300, 0xf530a53e284f49cf, 0x13404daf].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0xd0c28012701c6001, 0xd20034500860012e, 0x8030c00428013fd1, 0x718005000518004b, 0xa0049c0].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc580213004db94, 0x5080137e64dc0419, 0xa012c274e8033a00, 0x239e84b1a03e008b, 0x30804eaa].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x20ea072c0187405, 0x4361a0cc6421183e, 0x10a004ce021100, 0x83a014a0011900ca, 0x2c024740].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xad3e2a4f4a4f802, 0xc790212404b0ff53, 0x1ff530153e043e00, 0x139ffc780212004b, 0x220087c0].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.leaf ([0x107803120044801, 0x5000103c94340127, 0xc050c00434031800, 0x118004132c0a0049, 0x28808580].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x474393a0048937, 0x8b0013a0f0b03b3a, 0x37e3e100ea3f3a4f, 0x11600ce80104004c, 0x22014e80].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xca001300043401, 0x4e8073a005080528, 0xc015d02d3c015a02, 0x203c0460ac4f0353, 0x11004110].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x89401168253c03, 0x8880104004620c4f, 0x8022500434043a00, 0xa3a00894012201ce, 0x4f02cdc0].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x40460041240c4801, 0x4ce041980c44020d, 0x11900ca0010d00, 0xc2c02c740a3a014a, 0x3e034ea0].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x24f8082c01d2206, 0x460010a40516ff53, 0x10d4153c033a00, 0x1110253c033a0046, 0x4f008b40].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x838b00d3a014a001, 0x4873a16ce4f80f3a, 0x1308f48b3c2200, 0x11100ca001080041, 0x1d014a00].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x8053eff4effcf9ff, 0xd4c043e00d220245, 0xcff5d00968014fff, 0x3f0054dff3f4054].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) (.branch (.branch (.branch (.branch (.leaf ([0x830b00b1d028e805, 0x5161533850f80d3a, 0xc0148860da174f00, 0xd4f870f81b2c0693, 0x247d4c1].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x458293a0043627, 0x4a0041d00ca00111, 0x82881ca1061d00, 0x53a0088801164c8b, 0x3a0045a3].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x8600131e443401, 0x4100142e55200345, 0xc0518004c4030c00, 0xe0d0049c07180050, 0x180050f9].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x814a1041d00c5902, 0x4f8082c01d220628, 0x11340522ff5302, 0x1164153c033a0046, 0x3a004600].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x41001180050350, 0x508052800ca00130, 0xc015a024e8073a00, 0xe4f0353c015d02d3, 0x9404205].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x4eba63e00cb002, 0xcb5020a404f8a842, 0xeff2d00828013e6a, 0x41100c35020a404c, 0x45814960].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xc9c37263e02cea0a, 0x84401168a4c40115, 0x328004cc013480, 0x113004da071d018a, 0x1600ca00].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xffd200245004ebff, 0xd3003220087c014b, 0x4034f00568014cff, 0x13e3fd3c054f0057, 0x53009020].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.leaf ([0x900011ecc4ea04, 0xc280127010600131, 0x73a2200460011fcd, 0x12e00c30010a004b, 0x55014600].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xe1d3c083101ce801, 0xcb00209404748831, 0x4011d634f8043a80, 0x3160084c0127e3c2, 0x28e4c640].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xca0010d004ce02, 0x474083a014a00119, 0x30e3e02cea0a2c02, 0x30a80812010803c1, 0x2d8104e0].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x46d3c022d0047418, 0x49001288753c0128, 0x22374853c033a00, 0x61f004f8244f004b, 0x338053c2].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x8553c014584cce12, 0x4b0184f005221636, 0x17a5306d3e1a3e06, 0x41e00c4801120042, 0x190049c0].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x8880104004610c, 0xce8022500434043a, 0xc0a3a00894012201, 0x12400496184f02cd, 0x4f00ce80].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x824a1081d004a006, 0x8e80104430b00a28, 0xc032800410010483, 0x53a0187c05280044, 0x3a004201].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) 18) (packedAt (.branch (.leaf ([0x6631d8eb2592b55a, 0x39bcde572b89c4cc, 0xbddebf5fa7d3e874, 0x7f178bc3e1f0783b, 0xf57abcfe].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf 0x3d9ec)) 18) 9 17 5
def rootStates := dagTrace rootMask rootStock 9 rootData
def rootOffsets : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.branch (.leaf ([0x30c8320c42500400, 0x3e0f83e0f8340d03, 0x10842104].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xd735cc731cb70dc3, 0xd1745d1745d1735c, 0x759d6755].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xe378dc370db364d9, 0xe93a4e8390e4384d, 0x3acea3a8].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x6ad2b3acab2ac6b0, 0xc6b16c4ae6b9adeb, 0xb2ac9b1e].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x22087f1fc7b1ec7a, 0x8821c87218822088, 0x22489220].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x78de378de378ce33, 0x499263f8f63c8ea3, 0x92649926].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x5595655956559565, 0x755d5745c1705956, 0x5e5765d9].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xccc32fcb72ccaf2a, 0x46d0f42cff3ecf73, 0xd2f48d1f].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.leaf ([0x9164571585615452, 0x611785e1745d1705, 0x19c64184].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xe7edf97d9f37bdef, 0x1d8621584a0f831f, 0x87e1e87a].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xa4210741d0641101, 0x134491043d0d42d0, 0x51545459].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xdbe2f8be2f6bd6f4, 0x3c0f02c0300bfef, 0xc1b06c17].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0xe2f8be2d0b32ccb2, 0xc330cc2308c12f8b, 0x314c5314].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x89da769da769da76, 0x92a428ea368ca2a8, 0xa5a94a4e].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x6659946519164590, 0xb26a99765d976599, 0x6d1b36cd].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x7e1783dd371dbb6d, 0x9ae4b91e438be238, 0xe87a0e6f].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) (.branch (.branch (.branch (.branch (.leaf ([0x6118451144510c43, 0x4c12c49124481184, 0x1444e134].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x378de2769da765d7, 0xe779de779de778de, 0x7b9ec7ad].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x23c8f23c8ef3bceb, 0xf93e0f83dcf73d8f, 0x3f4fd3e4].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x6b5ad6b5ad6b5ad6, 0xeebb2eab5ad6b5ad, 0xbcaf0bbe].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x725c96250912348d, 0xa027c9d26c9a2609, 0x298a3288].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x79765d96e5a96a59, 0x769ae6b9ae6799e6, 0x9da769da].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xc5f17b5ed7b5e579, 0x8b6298a6258761d7, 0x6418f62d].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x5d5350d4350d374c, 0x60d7b5dd6f57d5b5, 0xdb364d87].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.leaf ([0xc1b06b1ac6819c67, 0x781d0741c46e1b86, 0x1e8791e4].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xd88e23882208821f, 0x308c22e8ba2d8b62, 0x8ce338ce].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x6559555555454150, 0x5b56d5b565595655, 0x59565595].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x1c470fc3f0fc370a, 0x1ac6317c5b15c4f1, 0xc771dc6f].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0xb324c9320c6318c6, 0xd5348d1338cd330c, 0x35cd6358].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xa7a9ea769ba5a96, 0xa8a92a4a8ea1a86a, 0xabeadaae].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x86e1b86e1b86d1b4, 0xbf6f9be6f5b96e5b, 0x709c06fd].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) 10)
def rootEdges : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.branch (.branch (.leaf ([0x83c3e0900820007f, 0xf4212f080581312, 0x871b9fc627b5618, 0x7e52c788b042a2d0, 0x21aec74b].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xd1fe207e849ec11, 0xd644888da1e3583, 0x6748f96a3a598b16, 0x483991e234932c24, 0x790422e9].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x4214ce8500d15374, 0x144a050b0146a052, 0x43452ba142345115, 0xc521814a84518d14, 0x52981513].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x25144a0d53a35294, 0x34c106ca835ae8d6, 0xe1090ba35858d48d, 0xcd8ad35a88d50d34, 0xd1163653].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x2709028234808b14, 0x92302640094b827, 0x24c278a09a602598, 0xc289809ab8259f09, 0x2cda0bb3].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x48b0cf8c0b6b00d1, 0x3193ec5cf7113cc1, 0x628b44f2cc60c6d3, 0xb3980a828b3ba0a, 0xb64f2d46].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xb49c4b06d9d10e59, 0x1c8f871ba9b8da6b, 0x2606ca81b0cc6d28, 0x86c191be586e931b, 0x6f281c2e].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x983cd4cf248bc716, 0x312cca79837ed8a7, 0x12cc5482a29ca827, 0x8e0c831714a91838, 0xf4dd3d16].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.leaf ([0x8d01ea006a8020e8, 0x1660082101e5806, 0x53c0598020600bcf, 0x9270229c081803, 0xbb30266].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x9d19e66609116e35, 0xa94ba9b2c1c49636, 0x110982296f89233, 0xa37111a036610817, 0x9b9d1c65].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x3e2a4eba73aa9ae7, 0x4c62012022aef9aa, 0xc741c9995e44170d, 0xa58338a4ba5bac16, 0x5cbe170e].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x92270e4ddb930ad8, 0x274489ca739878e5, 0xe88e71f276609d12, 0x49f9827c309e0c39, 0xe9483a31].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0xd0d4a034280d6e8, 0xcc6035a40d46434, 0xb3c33180d660394f, 0x36a70d89c35980e, 0x39330dc6].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x3e312dac2ac2fe96, 0x24e60932724260c5, 0x894a7306d89418, 0x4c81671e4d398803, 0xc9287227].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x21fee87d931f210, 0x20a7481912022006, 0x4b084a8a10a18328, 0x682208a0812821, 0x82112042].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.branch (.leaf ([0x533cf3ff14fbc33b, 0x4042502883d94df5, 0xace0dac00e600212, 0x20b45838f80c3682, 0xecf8332].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x8826088971625810, 0x980445b0d66a2508, 0x4ce9b2c0d8746719, 0x491a4270f89bbaa4, 0x6b252742].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x114c444690dd8c36, 0x9a6571c13c6a4b3f, 0xc674198dca5b6a96, 0xf209ee72759a1d10, 0x7321c887].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x98a4a60d196b4059, 0x370a2da2876474d7, 0x260e03e37eceddac, 0xc941824e60932724, 0x94a7306c].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x180ae602e4f0ac60, 0x40a202e360b4cc2c, 0xcb031180c2492f89, 0x63bbe0e6da38338e, 0x3a488e31].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xa82f2e8bc25144a0, 0x2f058ba8d2e4106c, 0x288bb0d2e61090ba, 0x86c192ff3cbea42f, 0x6c992fce].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x1d23c5a8d9662458, 0x64ae8922c2408991, 0xe0894be250ea93ba, 0x779d1da4475880c, 0x79285e0a].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf 0x2b29c)))) (.branch (.branch (.branch (.leaf ([0x3a85a60140304eb8, 0x5ea217160522418, 0x50019b106a9c1798, 0x1a2206c281a1806, 0x199e0706].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x258de74689998644, 0x296f8ab2d670b072, 0x13c94c52b2b4ac0a, 0x5ad8a4e0200a822a, 0xae912b83].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x3a97eb660ac18074, 0x4fe200482186f861, 0xc74439998e44170a, 0xa6433940c667ac19, 0x68be1a0e].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xb63b2cca41828e60, 0x2929c3b9103820ed, 0x92ec348bbd02e3be, 0xca5b929460efd337, 0xb1482989].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0xa205e7d4118060b9, 0x116c447a71121043, 0xc6046181143046d8, 0x8462512034450a11, 0x491811d1].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xb7728dab033b74b0, 0x77d3cc145b78f8dc, 0x460e1d33853ee0cf, 0x8cdba0a628ce4f33, 0xcd980a82].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x82228a08d2c232a2, 0x22e748a110d42007, 0xae88e22218347d04, 0x8868d1f6106ca823, 0x7e0423ee].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf ([0x36ab4ce48b1d10c3, 0x7baf8e83af9ae7c7, 0xb0b2840c8efff03e, 0xfcc48ac9164f43d2, 0xebccfa72].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x8d1e6108c1621034, 0x214647a0d2325884, 0xe889696256108d25, 0x8963a2653c98b125, 0x983a25ce].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x1814a60554f14860, 0x40e085536150cc53, 0x413570455a0f1182, 0xb1509d88215d8817, 0x628cc5a2].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x193713cdb243693c, 0x36e906c9936ee86c, 0x69cddcf2449cd718, 0xd022489cde9f24, 0xce134ea2].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x420b0e829040b774, 0xa8a029b00aaa02b, 0x8102bba0a6102a15, 0xc2b180ae842a840a, 0x2b980b53].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x9814434b5ba14234, 0x2e210b7cf2dcb4b5, 0x73cbd372ee88ba0d, 0x42a282e6e8b9222f, 0xbb3a2ea9].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x991c0586f131c0a0, 0x1ce8870a71b4946c, 0xe127a845d4100582, 0x6858d600347f081e, 0x33112203].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x9103c20a9982a660, 0xbd6fde4be2a89c3c, 0xce4efd332f2eb1c8, 0xc6dd3dafcaba72a, 0xf2e73878].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.leaf ([0x1e040480a27034d8, 0x424810920469c11, 0x49c140d048341089, 0x8148c04e60134005, 0x14960562].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x21a648592a10b07d, 0xaa0b0a42854c9594, 0xccc90a12a2f8a7b0, 0x90a082a70893b024, 0x5c8d6aa2].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xba16664588d0a628, 0xa8285a28164a05a, 0xa902a9f16864590d, 0x45e8a810205e0496, 0x5f138c84].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x4c3aa88ea1f28060, 0x28860a18c28230eb, 0x574ec5a3b93ca298, 0xa3983b33ca3183b, 0xedcf28c6].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x9e0f64837a70ead8, 0xf8483e120fc9c3e, 0x2d041a70fe643e09, 0x412810834411810, 0x40a110c6].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc5b2cf8caac326a2, 0x3208cbd332922c0, 0x25ace967324d3a08, 0x1d81d34862749834, 0xdaa8b66a].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x22218587c0420e74, 0x144a086a821ee887, 0xc0888ba21a587c84, 0x8a9d22644348801, 0x8c2862ca].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.branch (.leaf ([0x1800648019203d4c, 0x123604080060d03, 0x4b0089d0145a0311, 0x40a3e026ea05b082, 0x7160183].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x9327c649e962784c, 0x288dca19928458a0, 0x58a342290e86b96, 0x46d161b258a3ba1b, 0x90828e8].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xa7d249747a4dd08b, 0xe98b1a4ac27ea39d, 0x4c374b08a2bb272d, 0xb4fb4d38cf99b1e5, 0xa2b7e80d].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x1e78a493b1103620, 0x32ae6b0b6a689ce3, 0x13edd4bb0922e3be, 0x49a9e26a78e4d339, 0x9ba726ce].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x120c0483cd30f13e, 0xc635300940c2030, 0xab0361d0ca663211, 0x437be0dcea33338d, 0x34990ce3].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x983073cbd182fc90, 0x2469cc2cf2449c90, 0x4200b822489cc393, 0xb7912d835b40a4e, 0xbd9864a6].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x281d8a07a2c1e6a2, 0x1dc4476080d00877, 0x44c7c041ece8789d, 0x7ca81fae87e1f1f, 0x2a281f6a].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0xa5472881a12060c5, 0x7ab820a70762817, 0x601f18078301fd5, 0x1f1f0784c210a08, 0x22180810].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc5ac4f8b0ac2bc96, 0x2c08b1d32c122af, 0xa44b48d6ca293888, 0xbe25ae06174982d, 0xafb3b08b].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xba19664508d19228, 0x194286628194a066, 0xa9051a219864510d, 0x43288014086a3119, 0x1c935ac4].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x362becca69832d2c, 0x29c603c0803a08ca, 0xcc55b14bab9e42c, 0x9e136b7cd8c633b1, 0xf2be3b8e].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x2712c104a4812714, 0x12e304d43130c44e, 0xa344b8a136604c98, 0xc4f98136d04ca513, 0x53da1573].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xba14234d04f33c60, 0x34494cf9814434cf, 0x688d40d34a10d1cf, 0x8d32235f3cd73735, 0x2a2834ee].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x4242e88e1621c34, 0x1da346c96144342a, 0x864770d246e88199, 0x88aa520a64778d20, 0x78040200].foldr (fun a b : Nat => a + 2^64 * b) 0))))))) 18)
def rootLinks := directLinks rootOffsets rootEdges 9
def rootSample : Nat × Nat := (([0x8741a20088881c21, 0xe26180a01c2a03, 0x260d0984a2a040a, 0xe0a85c321b1888c2, 0x90ac24160689c141, 0x84601f188d8241d0, 0x6227128a02a2c188, 0x350989062390a0a0, 0x1289834210687462, 0x742816068a41816, 0x8242a188a024210d, 0x226180e82418180c, 0x7188a8621b058806, 0x209c2a240d0c8603, 0x6060341809822160, 0x3221188c8282d068, 0xa860081b0d080].foldr (fun a b : Nat => a + 2^64 * b) 0), 60)
def rootTags := dagTraceTags rootMask 60 (dagTagBases rootStock ([0x4c36110f3107b00a, 0x4ea6549270ad968a, 0x64cab9cf8aa85626, 0x2913ae88d8ab0060, 0xc580f96523554c63, 0xca87f0791da987c3, 0xdae6e297].foldr (fun a b : Nat => a + 2^64 * b) 0) ([0x442601532007804e, 0x6c86108072a40e08, 0xe4ea39cbda6857a6, 0x2413ae5bd7f776fe, 0x81a2084501540a47, 0xb80920398f6a8553, 0x9876a095].foldr (fun a b : Nat => a + 2^64 * b) 0) 60) 9 rootData
def rootCheck := dagCheckNode rootMask rootGoal rootChart (dagKnownCloses rootGoal rootCuts) 494 rootStates noMoves rootLinks rootSample rootTags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootAutos : DagMovesOK rootMask rootGoal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootRoots : dagCheckRoots rootMask rootGoal rootChart (dagKnownCloses rootGoal rootCuts) rootWitnesses (dagRef 494 rootStates noMoves rootLinks 0) rootStock 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock0 : treeBlock 0 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2 : treeBlock 2 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock4 : treeBlock 4 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock6 : treeBlock 6 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock8 : treeBlock 8 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock10 : treeBlock 10 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock12 : treeBlock 12 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock14 : treeBlock 14 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock16 : treeBlock 16 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock18 : treeBlock 18 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock20 : treeBlock 20 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock22 : treeBlock 22 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock24 : treeBlock 24 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock26 : treeBlock 26 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock28 : treeBlock 28 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock30 : treeBlock 30 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock32 : treeBlock 32 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock34 : treeBlock 34 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock36 : treeBlock 36 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock38 : treeBlock 38 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock40 : treeBlock 40 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock42 : treeBlock 42 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock44 : treeBlock 44 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock46 : treeBlock 46 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock48 : treeBlock 48 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock50 : treeBlock 50 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock52 : treeBlock 52 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock54 : treeBlock 54 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock56 : treeBlock 56 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock58 : treeBlock 58 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock60 : treeBlock 60 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock62 : treeBlock 62 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock64 : treeBlock 64 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock66 : treeBlock 66 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock68 : treeBlock 68 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock70 : treeBlock 70 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock72 : treeBlock 72 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock74 : treeBlock 74 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock76 : treeBlock 76 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock78 : treeBlock 78 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock80 : treeBlock 80 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock82 : treeBlock 82 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock84 : treeBlock 84 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock86 : treeBlock 86 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock88 : treeBlock 88 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock90 : treeBlock 90 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock92 : treeBlock 92 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock94 : treeBlock 94 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock96 : treeBlock 96 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock98 : treeBlock 98 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock100 : treeBlock 100 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock102 : treeBlock 102 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock104 : treeBlock 104 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock106 : treeBlock 106 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock108 : treeBlock 108 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock110 : treeBlock 110 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock112 : treeBlock 112 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock114 : treeBlock 114 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock116 : treeBlock 116 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock118 : treeBlock 118 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock120 : treeBlock 120 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock122 : treeBlock 122 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock124 : treeBlock 124 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock126 : treeBlock 126 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock128 : treeBlock 128 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock130 : treeBlock 130 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock132 : treeBlock 132 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock134 : treeBlock 134 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock136 : treeBlock 136 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock138 : treeBlock 138 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock140 : treeBlock 140 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock142 : treeBlock 142 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock144 : treeBlock 144 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock146 : treeBlock 146 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock148 : treeBlock 148 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock150 : treeBlock 150 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock152 : treeBlock 152 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock154 : treeBlock 154 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock156 : treeBlock 156 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock158 : treeBlock 158 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock160 : treeBlock 160 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock162 : treeBlock 162 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock164 : treeBlock 164 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock166 : treeBlock 166 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock168 : treeBlock 168 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock170 : treeBlock 170 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock172 : treeBlock 172 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock174 : treeBlock 174 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock176 : treeBlock 176 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock178 : treeBlock 178 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock180 : treeBlock 180 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock182 : treeBlock 182 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock184 : treeBlock 184 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock186 : treeBlock 186 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock188 : treeBlock 188 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock190 : treeBlock 190 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock192 : treeBlock 192 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock194 : treeBlock 194 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock196 : treeBlock 196 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock198 : treeBlock 198 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock200 : treeBlock 200 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock202 : treeBlock 202 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock204 : treeBlock 204 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock206 : treeBlock 206 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock208 : treeBlock 208 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock210 : treeBlock 210 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock212 : treeBlock 212 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock214 : treeBlock 214 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock216 : treeBlock 216 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock218 : treeBlock 218 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock220 : treeBlock 220 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock222 : treeBlock 222 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock224 : treeBlock 224 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock226 : treeBlock 226 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock228 : treeBlock 228 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock230 : treeBlock 230 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock232 : treeBlock 232 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock234 : treeBlock 234 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock236 : treeBlock 236 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock238 : treeBlock 238 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock240 : treeBlock 240 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock242 : treeBlock 242 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock244 : treeBlock 244 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock246 : treeBlock 246 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock248 : treeBlock 248 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock250 : treeBlock 250 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock252 : treeBlock 252 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock254 : treeBlock 254 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock256 : treeBlock 256 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock258 : treeBlock 258 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock260 : treeBlock 260 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock262 : treeBlock 262 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock264 : treeBlock 264 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock266 : treeBlock 266 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock268 : treeBlock 268 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock270 : treeBlock 270 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock272 : treeBlock 272 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock274 : treeBlock 274 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock276 : treeBlock 276 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock278 : treeBlock 278 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock280 : treeBlock 280 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock282 : treeBlock 282 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock284 : treeBlock 284 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock286 : treeBlock 286 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock288 : treeBlock 288 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock290 : treeBlock 290 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock292 : treeBlock 292 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock294 : treeBlock 294 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock296 : treeBlock 296 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock298 : treeBlock 298 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock300 : treeBlock 300 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock302 : treeBlock 302 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock304 : treeBlock 304 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock306 : treeBlock 306 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock308 : treeBlock 308 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock310 : treeBlock 310 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock312 : treeBlock 312 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock314 : treeBlock 314 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock316 : treeBlock 316 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock318 : treeBlock 318 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock320 : treeBlock 320 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock322 : treeBlock 322 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock324 : treeBlock 324 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock326 : treeBlock 326 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock328 : treeBlock 328 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock330 : treeBlock 330 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock332 : treeBlock 332 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock334 : treeBlock 334 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock336 : treeBlock 336 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock338 : treeBlock 338 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock340 : treeBlock 340 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock342 : treeBlock 342 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock344 : treeBlock 344 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock346 : treeBlock 346 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock348 : treeBlock 348 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock350 : treeBlock 350 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock352 : treeBlock 352 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock354 : treeBlock 354 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock356 : treeBlock 356 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock358 : treeBlock 358 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock360 : treeBlock 360 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock362 : treeBlock 362 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock364 : treeBlock 364 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock366 : treeBlock 366 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock368 : treeBlock 368 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock370 : treeBlock 370 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock372 : treeBlock 372 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock374 : treeBlock 374 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock376 : treeBlock 376 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock378 : treeBlock 378 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock380 : treeBlock 380 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock382 : treeBlock 382 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock384 : treeBlock 384 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock386 : treeBlock 386 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock388 : treeBlock 388 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock390 : treeBlock 390 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock392 : treeBlock 392 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock394 : treeBlock 394 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock396 : treeBlock 396 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock398 : treeBlock 398 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock400 : treeBlock 400 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock402 : treeBlock 402 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock404 : treeBlock 404 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock406 : treeBlock 406 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock408 : treeBlock 408 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock410 : treeBlock 410 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock412 : treeBlock 412 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock414 : treeBlock 414 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock416 : treeBlock 416 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock418 : treeBlock 418 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock420 : treeBlock 420 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock422 : treeBlock 422 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock424 : treeBlock 424 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock426 : treeBlock 426 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock428 : treeBlock 428 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock430 : treeBlock 430 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock432 : treeBlock 432 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock434 : treeBlock 434 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock436 : treeBlock 436 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock438 : treeBlock 438 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock440 : treeBlock 440 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock442 : treeBlock 442 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock444 : treeBlock 444 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock446 : treeBlock 446 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock448 : treeBlock 448 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock450 : treeBlock 450 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock452 : treeBlock 452 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock454 : treeBlock 454 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock456 : treeBlock 456 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock458 : treeBlock 458 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock460 : treeBlock 460 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock462 : treeBlock 462 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock464 : treeBlock 464 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock466 : treeBlock 466 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock468 : treeBlock 468 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock470 : treeBlock 470 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock472 : treeBlock 472 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock474 : treeBlock 474 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock476 : treeBlock 476 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock478 : treeBlock 478 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock480 : treeBlock 480 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock482 : treeBlock 482 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock484 : treeBlock 484 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock486 : treeBlock 486 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock488 : treeBlock 488 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock490 : treeBlock 490 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock492 : treeBlock 492 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def rootBlocks : treeBlock 0 494 rootCheck = true := (@treeBlock_merge 0 246 248 rootCheck (@treeBlock_merge 0 122 124 rootCheck (@treeBlock_merge 0 60 62 rootCheck (@treeBlock_merge 0 30 30 rootCheck (@treeBlock_merge 0 14 16 rootCheck (@treeBlock_merge 0 6 8 rootCheck (@treeBlock_merge 0 2 4 rootCheck rootBlock0 (@treeBlock_merge 2 2 2 rootCheck rootBlock2 rootBlock4)) (@treeBlock_merge 6 4 4 rootCheck (@treeBlock_merge 6 2 2 rootCheck rootBlock6 rootBlock8) (@treeBlock_merge 10 2 2 rootCheck rootBlock10 rootBlock12))) (@treeBlock_merge 14 8 8 rootCheck (@treeBlock_merge 14 4 4 rootCheck (@treeBlock_merge 14 2 2 rootCheck rootBlock14 rootBlock16) (@treeBlock_merge 18 2 2 rootCheck rootBlock18 rootBlock20)) (@treeBlock_merge 22 4 4 rootCheck (@treeBlock_merge 22 2 2 rootCheck rootBlock22 rootBlock24) (@treeBlock_merge 26 2 2 rootCheck rootBlock26 rootBlock28)))) (@treeBlock_merge 30 14 16 rootCheck (@treeBlock_merge 30 6 8 rootCheck (@treeBlock_merge 30 2 4 rootCheck rootBlock30 (@treeBlock_merge 32 2 2 rootCheck rootBlock32 rootBlock34)) (@treeBlock_merge 36 4 4 rootCheck (@treeBlock_merge 36 2 2 rootCheck rootBlock36 rootBlock38) (@treeBlock_merge 40 2 2 rootCheck rootBlock40 rootBlock42))) (@treeBlock_merge 44 8 8 rootCheck (@treeBlock_merge 44 4 4 rootCheck (@treeBlock_merge 44 2 2 rootCheck rootBlock44 rootBlock46) (@treeBlock_merge 48 2 2 rootCheck rootBlock48 rootBlock50)) (@treeBlock_merge 52 4 4 rootCheck (@treeBlock_merge 52 2 2 rootCheck rootBlock52 rootBlock54) (@treeBlock_merge 56 2 2 rootCheck rootBlock56 rootBlock58))))) (@treeBlock_merge 60 30 32 rootCheck (@treeBlock_merge 60 14 16 rootCheck (@treeBlock_merge 60 6 8 rootCheck (@treeBlock_merge 60 2 4 rootCheck rootBlock60 (@treeBlock_merge 62 2 2 rootCheck rootBlock62 rootBlock64)) (@treeBlock_merge 66 4 4 rootCheck (@treeBlock_merge 66 2 2 rootCheck rootBlock66 rootBlock68) (@treeBlock_merge 70 2 2 rootCheck rootBlock70 rootBlock72))) (@treeBlock_merge 74 8 8 rootCheck (@treeBlock_merge 74 4 4 rootCheck (@treeBlock_merge 74 2 2 rootCheck rootBlock74 rootBlock76) (@treeBlock_merge 78 2 2 rootCheck rootBlock78 rootBlock80)) (@treeBlock_merge 82 4 4 rootCheck (@treeBlock_merge 82 2 2 rootCheck rootBlock82 rootBlock84) (@treeBlock_merge 86 2 2 rootCheck rootBlock86 rootBlock88)))) (@treeBlock_merge 90 16 16 rootCheck (@treeBlock_merge 90 8 8 rootCheck (@treeBlock_merge 90 4 4 rootCheck (@treeBlock_merge 90 2 2 rootCheck rootBlock90 rootBlock92) (@treeBlock_merge 94 2 2 rootCheck rootBlock94 rootBlock96)) (@treeBlock_merge 98 4 4 rootCheck (@treeBlock_merge 98 2 2 rootCheck rootBlock98 rootBlock100) (@treeBlock_merge 102 2 2 rootCheck rootBlock102 rootBlock104))) (@treeBlock_merge 106 8 8 rootCheck (@treeBlock_merge 106 4 4 rootCheck (@treeBlock_merge 106 2 2 rootCheck rootBlock106 rootBlock108) (@treeBlock_merge 110 2 2 rootCheck rootBlock110 rootBlock112)) (@treeBlock_merge 114 4 4 rootCheck (@treeBlock_merge 114 2 2 rootCheck rootBlock114 rootBlock116) (@treeBlock_merge 118 2 2 rootCheck rootBlock118 rootBlock120)))))) (@treeBlock_merge 122 62 62 rootCheck (@treeBlock_merge 122 30 32 rootCheck (@treeBlock_merge 122 14 16 rootCheck (@treeBlock_merge 122 6 8 rootCheck (@treeBlock_merge 122 2 4 rootCheck rootBlock122 (@treeBlock_merge 124 2 2 rootCheck rootBlock124 rootBlock126)) (@treeBlock_merge 128 4 4 rootCheck (@treeBlock_merge 128 2 2 rootCheck rootBlock128 rootBlock130) (@treeBlock_merge 132 2 2 rootCheck rootBlock132 rootBlock134))) (@treeBlock_merge 136 8 8 rootCheck (@treeBlock_merge 136 4 4 rootCheck (@treeBlock_merge 136 2 2 rootCheck rootBlock136 rootBlock138) (@treeBlock_merge 140 2 2 rootCheck rootBlock140 rootBlock142)) (@treeBlock_merge 144 4 4 rootCheck (@treeBlock_merge 144 2 2 rootCheck rootBlock144 rootBlock146) (@treeBlock_merge 148 2 2 rootCheck rootBlock148 rootBlock150)))) (@treeBlock_merge 152 16 16 rootCheck (@treeBlock_merge 152 8 8 rootCheck (@treeBlock_merge 152 4 4 rootCheck (@treeBlock_merge 152 2 2 rootCheck rootBlock152 rootBlock154) (@treeBlock_merge 156 2 2 rootCheck rootBlock156 rootBlock158)) (@treeBlock_merge 160 4 4 rootCheck (@treeBlock_merge 160 2 2 rootCheck rootBlock160 rootBlock162) (@treeBlock_merge 164 2 2 rootCheck rootBlock164 rootBlock166))) (@treeBlock_merge 168 8 8 rootCheck (@treeBlock_merge 168 4 4 rootCheck (@treeBlock_merge 168 2 2 rootCheck rootBlock168 rootBlock170) (@treeBlock_merge 172 2 2 rootCheck rootBlock172 rootBlock174)) (@treeBlock_merge 176 4 4 rootCheck (@treeBlock_merge 176 2 2 rootCheck rootBlock176 rootBlock178) (@treeBlock_merge 180 2 2 rootCheck rootBlock180 rootBlock182))))) (@treeBlock_merge 184 30 32 rootCheck (@treeBlock_merge 184 14 16 rootCheck (@treeBlock_merge 184 6 8 rootCheck (@treeBlock_merge 184 2 4 rootCheck rootBlock184 (@treeBlock_merge 186 2 2 rootCheck rootBlock186 rootBlock188)) (@treeBlock_merge 190 4 4 rootCheck (@treeBlock_merge 190 2 2 rootCheck rootBlock190 rootBlock192) (@treeBlock_merge 194 2 2 rootCheck rootBlock194 rootBlock196))) (@treeBlock_merge 198 8 8 rootCheck (@treeBlock_merge 198 4 4 rootCheck (@treeBlock_merge 198 2 2 rootCheck rootBlock198 rootBlock200) (@treeBlock_merge 202 2 2 rootCheck rootBlock202 rootBlock204)) (@treeBlock_merge 206 4 4 rootCheck (@treeBlock_merge 206 2 2 rootCheck rootBlock206 rootBlock208) (@treeBlock_merge 210 2 2 rootCheck rootBlock210 rootBlock212)))) (@treeBlock_merge 214 16 16 rootCheck (@treeBlock_merge 214 8 8 rootCheck (@treeBlock_merge 214 4 4 rootCheck (@treeBlock_merge 214 2 2 rootCheck rootBlock214 rootBlock216) (@treeBlock_merge 218 2 2 rootCheck rootBlock218 rootBlock220)) (@treeBlock_merge 222 4 4 rootCheck (@treeBlock_merge 222 2 2 rootCheck rootBlock222 rootBlock224) (@treeBlock_merge 226 2 2 rootCheck rootBlock226 rootBlock228))) (@treeBlock_merge 230 8 8 rootCheck (@treeBlock_merge 230 4 4 rootCheck (@treeBlock_merge 230 2 2 rootCheck rootBlock230 rootBlock232) (@treeBlock_merge 234 2 2 rootCheck rootBlock234 rootBlock236)) (@treeBlock_merge 238 4 4 rootCheck (@treeBlock_merge 238 2 2 rootCheck rootBlock238 rootBlock240) (@treeBlock_merge 242 2 2 rootCheck rootBlock242 rootBlock244))))))) (@treeBlock_merge 246 124 124 rootCheck (@treeBlock_merge 246 62 62 rootCheck (@treeBlock_merge 246 30 32 rootCheck (@treeBlock_merge 246 14 16 rootCheck (@treeBlock_merge 246 6 8 rootCheck (@treeBlock_merge 246 2 4 rootCheck rootBlock246 (@treeBlock_merge 248 2 2 rootCheck rootBlock248 rootBlock250)) (@treeBlock_merge 252 4 4 rootCheck (@treeBlock_merge 252 2 2 rootCheck rootBlock252 rootBlock254) (@treeBlock_merge 256 2 2 rootCheck rootBlock256 rootBlock258))) (@treeBlock_merge 260 8 8 rootCheck (@treeBlock_merge 260 4 4 rootCheck (@treeBlock_merge 260 2 2 rootCheck rootBlock260 rootBlock262) (@treeBlock_merge 264 2 2 rootCheck rootBlock264 rootBlock266)) (@treeBlock_merge 268 4 4 rootCheck (@treeBlock_merge 268 2 2 rootCheck rootBlock268 rootBlock270) (@treeBlock_merge 272 2 2 rootCheck rootBlock272 rootBlock274)))) (@treeBlock_merge 276 16 16 rootCheck (@treeBlock_merge 276 8 8 rootCheck (@treeBlock_merge 276 4 4 rootCheck (@treeBlock_merge 276 2 2 rootCheck rootBlock276 rootBlock278) (@treeBlock_merge 280 2 2 rootCheck rootBlock280 rootBlock282)) (@treeBlock_merge 284 4 4 rootCheck (@treeBlock_merge 284 2 2 rootCheck rootBlock284 rootBlock286) (@treeBlock_merge 288 2 2 rootCheck rootBlock288 rootBlock290))) (@treeBlock_merge 292 8 8 rootCheck (@treeBlock_merge 292 4 4 rootCheck (@treeBlock_merge 292 2 2 rootCheck rootBlock292 rootBlock294) (@treeBlock_merge 296 2 2 rootCheck rootBlock296 rootBlock298)) (@treeBlock_merge 300 4 4 rootCheck (@treeBlock_merge 300 2 2 rootCheck rootBlock300 rootBlock302) (@treeBlock_merge 304 2 2 rootCheck rootBlock304 rootBlock306))))) (@treeBlock_merge 308 30 32 rootCheck (@treeBlock_merge 308 14 16 rootCheck (@treeBlock_merge 308 6 8 rootCheck (@treeBlock_merge 308 2 4 rootCheck rootBlock308 (@treeBlock_merge 310 2 2 rootCheck rootBlock310 rootBlock312)) (@treeBlock_merge 314 4 4 rootCheck (@treeBlock_merge 314 2 2 rootCheck rootBlock314 rootBlock316) (@treeBlock_merge 318 2 2 rootCheck rootBlock318 rootBlock320))) (@treeBlock_merge 322 8 8 rootCheck (@treeBlock_merge 322 4 4 rootCheck (@treeBlock_merge 322 2 2 rootCheck rootBlock322 rootBlock324) (@treeBlock_merge 326 2 2 rootCheck rootBlock326 rootBlock328)) (@treeBlock_merge 330 4 4 rootCheck (@treeBlock_merge 330 2 2 rootCheck rootBlock330 rootBlock332) (@treeBlock_merge 334 2 2 rootCheck rootBlock334 rootBlock336)))) (@treeBlock_merge 338 16 16 rootCheck (@treeBlock_merge 338 8 8 rootCheck (@treeBlock_merge 338 4 4 rootCheck (@treeBlock_merge 338 2 2 rootCheck rootBlock338 rootBlock340) (@treeBlock_merge 342 2 2 rootCheck rootBlock342 rootBlock344)) (@treeBlock_merge 346 4 4 rootCheck (@treeBlock_merge 346 2 2 rootCheck rootBlock346 rootBlock348) (@treeBlock_merge 350 2 2 rootCheck rootBlock350 rootBlock352))) (@treeBlock_merge 354 8 8 rootCheck (@treeBlock_merge 354 4 4 rootCheck (@treeBlock_merge 354 2 2 rootCheck rootBlock354 rootBlock356) (@treeBlock_merge 358 2 2 rootCheck rootBlock358 rootBlock360)) (@treeBlock_merge 362 4 4 rootCheck (@treeBlock_merge 362 2 2 rootCheck rootBlock362 rootBlock364) (@treeBlock_merge 366 2 2 rootCheck rootBlock366 rootBlock368)))))) (@treeBlock_merge 370 62 62 rootCheck (@treeBlock_merge 370 30 32 rootCheck (@treeBlock_merge 370 14 16 rootCheck (@treeBlock_merge 370 6 8 rootCheck (@treeBlock_merge 370 2 4 rootCheck rootBlock370 (@treeBlock_merge 372 2 2 rootCheck rootBlock372 rootBlock374)) (@treeBlock_merge 376 4 4 rootCheck (@treeBlock_merge 376 2 2 rootCheck rootBlock376 rootBlock378) (@treeBlock_merge 380 2 2 rootCheck rootBlock380 rootBlock382))) (@treeBlock_merge 384 8 8 rootCheck (@treeBlock_merge 384 4 4 rootCheck (@treeBlock_merge 384 2 2 rootCheck rootBlock384 rootBlock386) (@treeBlock_merge 388 2 2 rootCheck rootBlock388 rootBlock390)) (@treeBlock_merge 392 4 4 rootCheck (@treeBlock_merge 392 2 2 rootCheck rootBlock392 rootBlock394) (@treeBlock_merge 396 2 2 rootCheck rootBlock396 rootBlock398)))) (@treeBlock_merge 400 16 16 rootCheck (@treeBlock_merge 400 8 8 rootCheck (@treeBlock_merge 400 4 4 rootCheck (@treeBlock_merge 400 2 2 rootCheck rootBlock400 rootBlock402) (@treeBlock_merge 404 2 2 rootCheck rootBlock404 rootBlock406)) (@treeBlock_merge 408 4 4 rootCheck (@treeBlock_merge 408 2 2 rootCheck rootBlock408 rootBlock410) (@treeBlock_merge 412 2 2 rootCheck rootBlock412 rootBlock414))) (@treeBlock_merge 416 8 8 rootCheck (@treeBlock_merge 416 4 4 rootCheck (@treeBlock_merge 416 2 2 rootCheck rootBlock416 rootBlock418) (@treeBlock_merge 420 2 2 rootCheck rootBlock420 rootBlock422)) (@treeBlock_merge 424 4 4 rootCheck (@treeBlock_merge 424 2 2 rootCheck rootBlock424 rootBlock426) (@treeBlock_merge 428 2 2 rootCheck rootBlock428 rootBlock430))))) (@treeBlock_merge 432 30 32 rootCheck (@treeBlock_merge 432 14 16 rootCheck (@treeBlock_merge 432 6 8 rootCheck (@treeBlock_merge 432 2 4 rootCheck rootBlock432 (@treeBlock_merge 434 2 2 rootCheck rootBlock434 rootBlock436)) (@treeBlock_merge 438 4 4 rootCheck (@treeBlock_merge 438 2 2 rootCheck rootBlock438 rootBlock440) (@treeBlock_merge 442 2 2 rootCheck rootBlock442 rootBlock444))) (@treeBlock_merge 446 8 8 rootCheck (@treeBlock_merge 446 4 4 rootCheck (@treeBlock_merge 446 2 2 rootCheck rootBlock446 rootBlock448) (@treeBlock_merge 450 2 2 rootCheck rootBlock450 rootBlock452)) (@treeBlock_merge 454 4 4 rootCheck (@treeBlock_merge 454 2 2 rootCheck rootBlock454 rootBlock456) (@treeBlock_merge 458 2 2 rootCheck rootBlock458 rootBlock460)))) (@treeBlock_merge 462 16 16 rootCheck (@treeBlock_merge 462 8 8 rootCheck (@treeBlock_merge 462 4 4 rootCheck (@treeBlock_merge 462 2 2 rootCheck rootBlock462 rootBlock464) (@treeBlock_merge 466 2 2 rootCheck rootBlock466 rootBlock468)) (@treeBlock_merge 470 4 4 rootCheck (@treeBlock_merge 470 2 2 rootCheck rootBlock470 rootBlock472) (@treeBlock_merge 474 2 2 rootCheck rootBlock474 rootBlock476))) (@treeBlock_merge 478 8 8 rootCheck (@treeBlock_merge 478 4 4 rootCheck (@treeBlock_merge 478 2 2 rootCheck rootBlock478 rootBlock480) (@treeBlock_merge 482 2 2 rootCheck rootBlock482 rootBlock484)) (@treeBlock_merge 486 4 4 rootCheck (@treeBlock_merge 486 2 2 rootCheck rootBlock486 rootBlock488) (@treeBlock_merge 490 2 2 rootCheck rootBlock490 rootBlock492))))))))
def rootKnown : Known rootCuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b1v0Bound) b0v0Bound)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBound : Lower rootMask rootStock rootGoal 10 := by
  apply lowerDag _ _ _ _ rootAutos _ _ _ rootKnown _ rootRoots rootBlocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold rootStock; decide +kernel
  · decide +kernel
  · simp only [rootCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    rcases member with rfl | rfl <;> decide +kernel


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def targetFunction (x : Fin 7 → Bool) := (0xfffffff8fffffff8fffffff0f0000000 : Nat).testBit (tableIndex x)

def witnessCircuit : Circuit := ⟨[⟨.or,[5,6]⟩,⟨.and,[2,4]⟩,⟨.and,[3,8]⟩,⟨.or,[7,9]⟩,⟨.or,[2,3]⟩,⟨.and,[1,6]⟩,⟨.and,[0,12]⟩,⟨.or,[11,13]⟩,⟨.or,[4,14]⟩,⟨.and,[10,15]⟩],16⟩

def truthRow (a b c d e f g : Bool) : Fin 7 → Bool := ![a,b,c,d,e,f,g]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem truthTable : ∀ a b c d e f g, witnessCircuit.eval (List.ofFn (truthRow a b c d e f g)) = targetFunction (truthRow a b c d e f g) := by
  decide +kernel

theorem upperBound : HasCircuitSize 7 targetFunction 10 := by
  refine ⟨witnessCircuit,?_,by decide,?_⟩
  · simp [FanInTwo,witnessCircuit]
  · intro x
    have hx : x = truthRow (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
      funext i
      fin_cases i <;> rfl
    exact hx ▸ truthTable (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

def sampleRow (i : Nat) : Nat := ([0,1,2,3,4,5,6,7,8,9,10,11,14,15,16,18,19,22,23,25,26,27,28,29,31,32,35,36,37,39,40,41,43,48,53,56,57,64,67,68,72,79,80,87,89,90,93,94,97,98,99,100,101,102,104,105,110,112,113,116,117,118,123,127] : List Nat).getD i 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem lowerBound (t : Nat) (h : HasCircuitSize 7 targetFunction t) : 10 ≤ t := by
  let raw : List (BitVec 64) := [0xd4955a55b5ad2aaa,0xe126aa412537bccc,0xb938ca8439c630f0,0xc1c0f319c1f83f00,0xfe00fc1e01ffc000,0xffff001ffe000000,0xffffffe000000000]
  let goal : BitVec 64 := 0xfffcffdff9c00000
  have hs : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 10 := by
    apply lowerWeaken (old := rootStock)
    · exact rootBound
    · intro w hw
      apply Or.inr
      apply Or.inr
      have incl : (raw.map BitVec.toNat) ⊆ rootStock := by decide +kernel
      exact incl hw
  exact sampleLower (n := 7) (s := 6) sampleRow raw goal 10 targetFunction
    (by decide +kernel) (by decide +kernel) hs t h

end PEqualNP.Outside.V_meta_102726__k10

theorem PEqualNP.Outside.V_meta_102726__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341325734397035696300752896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341325734397035696300752896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_102726__k10.upperBound,PEqualNP.Outside.V_meta_102726__k10.lowerBound⟩
