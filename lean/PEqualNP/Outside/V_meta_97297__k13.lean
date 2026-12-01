import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97297__k13_aux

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

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18446744069414584320 * 18446744073709551616 + 4294967295), 0), (0xffffffff00000000, 32)], [((4294967295 * 18446744073709551616 + 0), 32)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18446462598732906495 * 18446744073709551616 + 18446462598732906495), 0), ((4294901760 * 18446744073709551616 + 4294901760), 16)], [((281470681743360 * 18446744073709551616 + 281470681743360), 16)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18446462603027742720 * 18446744073709551616 + 281470681808895), 0), (0xffff0000ffff0000, 48)], [((281470681808895 * 18446744073709551616 + 0), 48)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([((11936128518282651045 * 18446744073709551616 + 11936128518282651045), 0), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)], [((5787213827046133840 * 18446744073709551616 + 5787213827046133840), 3)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12297829381041378645 * 18446744073709551616 + 12297829381041378645), 0), ((2863311530 * 18446744073709551616 + 2863311530), 31)], [((6148914689804861440 * 18446744073709551616 + 6148914689804861440), 31)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14106333703424951235 * 18446744073709551616 + 14106333703424951235), 0), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)], [((3472328296227680304 * 18446744073709551616 + 3472328296227680304), 2)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([((3689348814741910323 * 18446744073709551616 + 3689348814741910323), 2)], [((14757395258967641292 * 18446744073709551616 + 14757395258967641292), 2)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([((281470681808895 * 18446744073709551616 + 281470681808895), 16)], [((18446462603027742720 * 18446744073709551616 + 18446462603027742720), 16)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffffffffffff, 64)], [((18446744073709551615 * 18446744073709551616 + 0), 64)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18374966855153418495 * 18446744073709551616 + 18374966855153418495), 0), ((4278255360 * 18446744073709551616 + 4278255360), 24)], [((71777214277877760 * 18446744073709551616 + 71777214277877760), 24)])
def moveStage10 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18374687579166474495 * 18446744073709551616 + 18374687579166474495), 0), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)], [((71776119077928960 * 18446744073709551616 + 71776119077928960), 8)])
def moveStage11 : (List (Nat × Nat) × List (Nat × Nat)) := ([((11068046444225730969 * 18446744073709551616 + 11068046444225730969), 0), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)], [((4919131752989213764 * 18446744073709551616 + 4919131752989213764), 1)])
def moveStage12 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18374966859414961920 * 18446744073709551616 + 71777214294589695), 0), (0xff00ff00ff00ff00, 56)], [((71777214294589695 * 18446744073709551616 + 0), 56)])
def moveStage13 : (List (Nat × Nat) × List (Nat × Nat)) := ([((6148914691236517205 * 18446744073709551616 + 6148914691236517205), 1)], [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 1)])
def moveStage14 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14757395258967641292 * 18446744073709551616 + 3689348814741910323), 0), (0xcccccccccccccccc, 62)], [((3689348814741910323 * 18446744073709551616 + 0), 62)])
def moveStage15 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14714328930390887475 * 18446744073709551616 + 14714328930390887475), 0), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6)], [((3674993371882992384 * 18446744073709551616 + 3674993371882992384), 6)])
def moveStage16 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14757395256390660915 * 18446744073709551616 + 14757395256390660915), 0), ((3435973836 * 18446744073709551616 + 3435973836), 30)], [((3689348813882916864 * 18446744073709551616 + 3689348813882916864), 30)])
def moveStage17 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17298308644996116495 * 18446744073709551616 + 17298308644996116495), 0), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)], [((1080880403494997760 * 18446744073709551616 + 1080880403494997760), 4)])
def moveStage18 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12273903644374837845 * 18446744073709551616 + 12273903644374837845), 0), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7)], [((6124988953138320640 * 18446744073709551616 + 6124988953138320640), 7)])
def moveStage19 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14757226376558555955 * 18446744073709551616 + 14757226376558555955), 0), ((225176545447116 * 18446744073709551616 + 225176545447116), 14)], [((3689292520605548544 * 18446744073709551616 + 3689292520605548544), 14)])
def moveStage20 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17361393124654452495 * 18446744073709551616 + 17361393124654452495), 0), ((264913582878960 * 18446744073709551616 + 264913582878960), 12)], [((1085086035472220160 * 18446744073709551616 + 1085086035472220160), 12)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6, moveStage7, moveStage8, moveStage9, moveStage10, moveStage11, moveStage12, moveStage13, moveStage14, moveStage15, moveStage16, moveStage17, moveStage18, moveStage19, moveStage20]
def sBase : List Nat := [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0)]
def sGoal : Nat := (1229782964021563735 * 18446744073709551616 + 1519143638193741663)
def s0Mask : Nat := (3377751260921868 * 18446744073709551616 + 3377751260921868)
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 4, 5, 6]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 7, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : (Nat × Nat) := ((((2 * 18446744073709551616 + 6931347743566936332) * 18446744073709551616 + 9394829404561351225) * 18446744073709551616 + 1767772949202880050), 11)
def s0Witnesses := unpackWitnesses s0StockWords [9235, 263699, 525859, 788035]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((154006826534408 * 18446744073709551616 + 13913908484258401937) * 18446744073709551616 + 12768309952703995905) ((((((((((3720711 * 18446744073709551616 + 3549356764795503244) * 18446744073709551616 + 5784878241324043336) * 18446744073709551616 + 7785885383537536084) * 18446744073709551616 + 14124005657820804754) * 18446744073709551616 + 15470525670570045754) * 18446744073709551616 + 7359245471875640505) * 18446744073709551616 + 10630801831132272837) * 18446744073709551616 + 4798764898964604137) * 18446744073709551616 + 35210818417143904) * 18446744073709551616 + 2163982097004363791) 11 5 12 4 3 6
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 4 15 (((6612521014 * 18446744073709551616 + 2616679947078484273) * 18446744073709551616 + 17393854785249740819) * 18446744073709551616 + 1161401093977047280) i
def s0Tags := dagTraceTags s0Mask 11 (dagTagBases s0StockWords 0x5826c71f00 0x358aee75757 11) 6 s0Data
def s0States := dagTrace s0Mask s0StockWords 6 s0Data
def s0Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 4, 6, 5] 0 i.val)
def s0Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 4, 6, 5] 0 i.val)
def s0Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 5, 4, 6] 0 i.val)
def s0Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 5, 4, 6] 0 i.val)
def s0Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 6, 4, 5] 0 i.val)
def s0Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 5, 6, 4] 0 i.val)
def s0Move3Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 5, 6, 4] 0 i.val)
def s0Move3Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 6, 4, 5] 0 i.val)
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0]), s0Move0Map, s0Move0Inverse), ((moveSchedule moveStages [1]), s0Move1Map, s0Move1Inverse), ((moveSchedule moveStages [1, 2]), s0Move2Map, s0Move2Inverse), ((moveSchedule moveStages [2, 1]), s0Move3Map, s0Move3Inverse)]
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 128 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 15 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 6 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 15 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 16 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 15 s0States s0Moves s0Links 0) s0StockWords 6 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 15 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 15 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 7 := by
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
def s1Mask : Nat := 0xcc000000cc
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 2, 5]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 5, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s1Sample : (Nat × Nat) := ((240724083475 * 18446744073709551616 + 108333098684927010), 6)
def s1Witnesses := unpackWitnesses s1StockWords [3079, 263687, 525859]
def s1Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x40e1 0xb881b142020007 5 2 11 1 2 3
def s1Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x22e i
def s1Tags := dagTraceTags s1Mask 6 (dagTagBases s1StockWords 0x3330 0x1bb76 6) 4 s1Data
def s1States := dagTrace s1Mask s1StockWords 4 s1Data
def s1Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 1, 0, 3, 4, 5, 6] 0 i.val)
def s1Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 1, 0, 3, 4, 5, 6] 0 i.val)
def s1Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [5, 1, 0, 3, 4, 2, 6] 0 i.val)
def s1Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 1, 5, 3, 4, 0, 6] 0 i.val)
def s1MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [3]), s1Move0Map, s1Move0Inverse), ((moveSchedule moveStages [3, 4]), s1Move1Map, s1Move1Inverse)]
def s1Moves := dagMoves s1MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Autos : DagMovesOK s1Mask s1Goal 128 s1Moves := dagMovesOfCheck (by decide +kernel)
def s1Check := dagCheckNode s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) 2 s1States s1Moves s1Links s1Sample s1Tags
def s1RootAt (token : Nat) : Bool :=
  let s := rootState s1StockWords 4 token
  !dagAllowedRoot s1Witnesses s.2.1 || dagLocal s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s ||
  dagRef 2 s1States s1Moves s1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RootBlock0 : treeBlock 0 8 s1RootAt = true := by decide +kernel
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 2 s1States s1Moves s1Links 0) s1StockWords 4 = true := s1RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 2 s1Check = true := by decide +kernel
theorem s1Blocks : treeBlock 0 2 s1Check = true := s1Block0
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 5 := by
  apply lowerDag _ _ _ _ s1Autos _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · simp only [s1Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s2Mask : Nat := (4222189075169280 * 18446744073709551616 + 0)
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 1, 4]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 5, s2Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 1, 6, 7, 8]) s1Stock (by decide +kernel)
def s3Mask : Nat := (4222189075169280 * 18446744073709551616 + 4222189075169280)
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 1, 4, 6]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 6, s3Goal)
def s3Witnesses := unpackWitnesses s3StockWords [17443, 279075, 541233, 812146]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 6 := by
  apply essentialLift (witnesses := s3Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s4Mask : Nat := (4222189076152335 * 18446744073709551616 + 0)
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 4, 5]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 6, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [33859, 295491, 557649, 828530]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 6 := by
  apply essentialLift (witnesses := s4Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s5Mask : Nat := (4222189076152335 * 18446744073709551616 + 4222189076152335)
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 4, 5, 6]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 9, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s3Fact, s4Fact, s2Fact]
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s5Sample : (Nat × Nat) := (((((((((2336748997766 * 18446744073709551616 + 221107674320965832) * 18446744073709551616 + 9674023923223765905) * 18446744073709551616 + 5198862856338416147) * 18446744073709551616 + 10486779350769994276) * 18446744073709551616 + 1231955097825678466) * 18446744073709551616 + 7143422870799137040) * 18446744073709551616 + 10251885008887505201) * 18446744073709551616 + 11242779294508287586), 31)
def s5Witnesses := unpackWitnesses s5StockWords [8209, 279075, 524817, 788003, 1050179]
def s5Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((((((((((((10595053006438306569 * 18446744073709551616 + 3500151439626940563) * 18446744073709551616 + 662189781841742112) * 18446744073709551616 + 10522977815918318089) * 18446744073709551616 + 2346948391259926671) * 18446744073709551616 + 644172015272335584) * 18446744073709551616 + 10234677049810783256) * 18446744073709551616 + 12792800817730561410) * 18446744073709551616 + 572939185295660848) * 18446744073709551616 + 8288630400745500422) * 18446744073709551616 + 14081637558396556137) * 18446744073709551616 + 472993437787362944) * 18446744073709551616 + 7495786820137936390) * 18446744073709551616 + 457525390972544559) * 18446744073709551616 + 17450630179469770753) (((((((((((((((((((((((((((((((((((((((((((((353022730544920880 * 18446744073709551616 + 5490525139064521348) * 18446744073709551616 + 13344247076075879492) * 18446744073709551616 + 7134999492334650508) * 18446744073709551616 + 4055371361695055361) * 18446744073709551616 + 10637511968824781104) * 18446744073709551616 + 4855527294405808908) * 18446744073709551616 + 5492215142726115522) * 18446744073709551616 + 3680605438383047664) * 18446744073709551616 + 1890669151853756417) * 18446744073709551616 + 284611602395949360) * 18446744073709551616 + 4423181073047618307) * 18446744073709551616 + 12689097093921976377) * 18446744073709551616 + 3621889350507398025) * 18446744073709551616 + 3185613746524137522) * 18446744073709551616 + 12827139148541395732) * 18446744073709551616 + 3788305148685320977) * 18446744073709551616 + 17304296524680796431) * 18446744073709551616 + 39229768327203657) * 18446744073709551616 + 4482369304236990002) * 18446744073709551616 + 5828525101844475954) * 18446744073709551616 + 3603199728746021763) * 18446744073709551616 + 661091481698903831) * 18446744073709551616 + 3553572191784350448) * 18446744073709551616 + 2823195334158527635) * 18446744073709551616 + 1349158037201526826) * 18446744073709551616 + 1874168765699650626) * 18446744073709551616 + 10104010017740504485) * 18446744073709551616 + 10647205725359772249) * 18446744073709551616 + 3469058975811510834) * 18446744073709551616 + 7067031947274469401) * 18446744073709551616 + 1513361272968627081) * 18446744073709551616 + 17959827080789699613) * 18446744073709551616 + 3648411754346662320) * 18446744073709551616 + 4727095026737551875) * 18446744073709551616 + 2418442452923943992) * 18446744073709551616 + 1698641437552685857) * 18446744073709551616 + 5992624460915555859) * 18446744073709551616 + 225496821391321356) * 18446744073709551616 + 4039890257572990818) * 18446744073709551616 + 8135226118254411827) * 18446744073709551616 + 865377980145861048) * 18446744073709551616 + 11256757794646668040) * 18446744073709551616 + 7093299297321617488) * 18446744073709551616 + 3676347351953244929) * 18446744073709551616 + 12691153649838063647) 12 4 12 7 1 5
def s5Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 (((((((((((((((((((((((207687247 * 18446744073709551616 + 1988659713869744010) * 18446744073709551616 + 12750040310689744082) * 18446744073709551616 + 6958708013517645344) * 18446744073709551616 + 4928249212859058209) * 18446744073709551616 + 3621969837066620545) * 18446744073709551616 + 9340492243716639888) * 18446744073709551616 + 13012603987422100007) * 18446744073709551616 + 1010013101412716546) * 18446744073709551616 + 4755863073729217136) * 18446744073709551616 + 16151627916106106985) * 18446744073709551616 + 3173917616269964828) * 18446744073709551616 + 401700742288002050) * 18446744073709551616 + 14510692695001055564) * 18446744073709551616 + 10389272196364145240) * 18446744073709551616 + 1209922495000360200) * 18446744073709551616 + 450641575792083858) * 18446744073709551616 + 13863878509006526768) * 18446744073709551616 + 3472844882287040540) * 18446744073709551616 + 10809310290097867144) * 18446744073709551616 + 72400779625104224) * 18446744073709551616 + 11866997196524228652) * 18446744073709551616 + 4612822640736342043) * 18446744073709551616 + 144432122839961472) i
def s5Tags := dagTraceTags s5Mask 31 (dagTagBases s5StockWords ((1226175 * 18446744073709551616 + 12774977848503839626) * 18446744073709551616 + 11059036197153427476) ((20100543 * 18446744073709551616 + 13064331464637658613) * 18446744073709551616 + 11384421459281968943) 31) 8 s5Data
def s5States := dagTrace s5Mask s5StockWords 8 s5Data
def s5Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 4, 6, 5] 0 i.val)
def s5Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 4, 6, 5] 0 i.val)
def s5MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0]), s5Move0Map, s5Move0Inverse)]
def s5Moves := dagMoves s5MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Autos : DagMovesOK s5Mask s5Goal 128 s5Moves := dagMovesOfCheck (by decide +kernel)
def s5Check := dagCheckNode s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) 79 s5States s5Moves s5Links s5Sample s5Tags
def s5RootAt (token : Nat) : Bool :=
  let s := rootState s5StockWords 8 token
  !dagAllowedRoot s5Witnesses s.2.1 || dagLocal s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s ||
  dagRef 79 s5States s5Moves s5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5RootBlock0 : treeBlock 0 32 s5RootAt = true := by decide +kernel
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 79 s5States s5Moves s5Links 0) s5StockWords 8 = true := s5RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 16 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block16 : treeBlock 16 16 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block32 : treeBlock 32 16 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block48 : treeBlock 48 16 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block64 : treeBlock 64 15 s5Check = true := by decide +kernel
theorem s5Blocks : treeBlock 0 79 s5Check = true := (@treeBlock_merge 0 32 47 s5Check (@treeBlock_merge 0 16 16 s5Check s5Block0 s5Block16) (@treeBlock_merge 32 16 31 s5Check s5Block32 (@treeBlock_merge 48 16 15 s5Check s5Block48 s5Block64)))
theorem s5Known : Known s5Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s4Stock) s3Stock) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s6Mask : Nat := (868082074056920076 * 18446744073709551616 + 868082074056920076)
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 3, 4, 5, 6]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 8, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [9235, 296010, 525843, 788003, 1050179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 8 := by
  apply essentialLift (witnesses := s6Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s7Mask : Nat := (16557098926080 * 18446744073709551616 + 0)
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 3]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 5, s7Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 9, 10, 6, 7, 8]) s1Stock (by decide +kernel)
def s8Mask : Nat := (16557098926080 * 18446744073709551616 + 16557098926080)
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 3, 6]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 6, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [17443, 279075, 541225, 808042]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 6 := by
  apply essentialLift (witnesses := s8Witnesses) (cut := s7Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s7StockWords) (by decide +kernel)
  · exact s7Stock
  · decide +kernel
def s9Mask : Nat := (75058848482372 * 18446744073709551616 + 75058848482372)
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [2, 3, 5, 6]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 5, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := []
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s9Sample : (Nat × Nat) := (((1793 * 18446744073709551616 + 9565751643368327699) * 18446744073709551616 + 616221992697779298), 8)
def s9Witnesses := unpackWitnesses s9StockWords [5134, 265230, 527398, 791626]
def s9Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x9 0xf 2 1 4 1 1 2
def s9Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s9Tags := dagTraceTags s9Mask 8 (dagTagBases s9StockWords 0x30f34c0 0x174fb5ea 8) 4 s9Data
def s9States := dagTrace s9Mask s9StockWords 4 s9Data
def s9MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s9Moves := dagMoves s9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Autos : DagMovesOK s9Mask s9Goal 128 s9Moves := dagMovesOfCheck (by decide +kernel)
def s9Check := dagCheckNode s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) 1 s9States s9Moves s9Links s9Sample s9Tags
def s9RootAt (token : Nat) : Bool :=
  let s := rootState s9StockWords 4 token
  !dagAllowedRoot s9Witnesses s.2.1 || dagLocal s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s ||
  dagRef 1 s9States s9Moves s9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootBlock0 : treeBlock 0 16 s9RootAt = true := by decide +kernel
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 1 s9States s9Moves s9Links 0) s9StockWords 4 = true := s9RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 1 s9Check = true := by decide +kernel
theorem s9Blocks : treeBlock 0 1 s9Check = true := s9Block0
theorem s9Known : Known s9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 5 := by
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
    exact False.elim h
def s10Mask : Nat := (13245679143948 * 18446744073709551616 + 13245679143948)
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 3, 5, 6]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 5, s10Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [3, 11, 12, 13, 6]) s9Stock (by decide +kernel)
def s11Mask : Nat := (16492674420480 * 18446744073709551616 + 16492674420480)
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 1, 5, 6]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 5, s11Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [3, 14, 15]) s9Stock (by decide +kernel)
def s12Mask : Nat := 0xf0f0000000000000000
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 1, 3]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 5, s12Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 9, 10, 6, 8]) s1Stock (by decide +kernel)
def s13Mask : Nat := 0xf0f0000000000000f0f
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 3, 6]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 6, s13Goal)
def s13Witnesses := unpackWitnesses s13StockWords [33859, 295491, 557641, 788035]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 6 := by
  apply essentialLift (witnesses := s13Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact s12Stock
  · decide +kernel
def s14Mask : Nat := (16557098929935 * 18446744073709551616 + 16557098929935)
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 3, 5, 6]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 8, s14Goal)
def s14Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact, s7Fact, s10Fact, s11Fact, s13Fact]
def s14Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s14Sample : (Nat × Nat) := ((((((286770 * 18446744073709551616 + 1732837064523138336) * 18446744073709551616 + 10540714811500861577) * 18446744073709551616 + 4657083345269301648) * 18446744073709551616 + 10179967051680071957) * 18446744073709551616 + 9422975871715152456), 19)
def s14Witnesses := unpackWitnesses s14StockWords [17443, 279075, 541225, 788003, 1050179]
def s14Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x60c182950a108781 ((2185883964608563 * 18446744073709551616 + 1498643885316416897) * 18446744073709551616 + 12898841506147991583) 7 3 11 3 1 4
def s14Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 (215596791117400 * 18446744073709551616 + 11601804823331094776) i
def s14Tags := dagTraceTags s14Mask 19 (dagTagBases s14StockWords (9376566 * 18446744073709551616 + 10095333071440568376) (585046966 * 18446744073709551616 + 11257829157710066367) 19) 7 s14Data
def s14States := dagTrace s14Mask s14StockWords 7 s14Data
def s14Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 2, 1, 4, 5, 6] 0 i.val)
def s14Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 2, 1, 4, 5, 6] 0 i.val)
def s14MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [15]), s14Move0Map, s14Move0Inverse)]
def s14Moves := dagMoves s14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Autos : DagMovesOK s14Mask s14Goal 128 s14Moves := dagMovesOfCheck (by decide +kernel)
def s14Check := dagCheckNode s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) 8 s14States s14Moves s14Links s14Sample s14Tags
def s14RootAt (token : Nat) : Bool :=
  let s := rootState s14StockWords 7 token
  !dagAllowedRoot s14Witnesses s.2.1 || dagLocal s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) s ||
  dagRef 8 s14States s14Moves s14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14RootBlock0 : treeBlock 0 32 s14RootAt = true := by decide +kernel
theorem s14Roots : dagCheckRoots s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) s14Witnesses (dagRef 8 s14States s14Moves s14Links 0) s14StockWords 7 = true := s14RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block0 : treeBlock 0 8 s14Check = true := by decide +kernel
theorem s14Blocks : treeBlock 0 8 s14Check = true := s14Block0
theorem s14Known : Known s14Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s13Stock) s11Stock) s10Stock) s7Stock) s8Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 8 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s15Mask : Nat := (71777214277877760 * 18446744073709551616 + 0)
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 1, 2, 4]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 6, s15Goal)
def s15Witnesses := unpackWitnesses s15StockWords [50275, 311907, 574053, 836209]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 6 := by
  apply essentialLift (witnesses := s15Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s16Mask : Nat := (1095216660480 * 18446744073709551616 + 0)
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 1, 2]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 5, s16Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 16, 15, 10, 6, 7, 8]) s1Stock (by decide +kernel)
def s17Mask : Nat := 0xff00000000
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 1, 2]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 5, s17Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 16, 15, 10, 6, 7]) s1Stock (by decide +kernel)
def s18Mask : Nat := 0xff00ff00000000
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 1, 2, 4]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 6, s18Goal)
def s18Witnesses := unpackWitnesses s18StockWords [17443, 279075, 541221, 803377]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 6 := by
  apply essentialLift (witnesses := s18Witnesses) (cut := s17Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s17StockWords) (by decide +kernel)
  · exact s17Stock
  · decide +kernel
def s19Mask : Nat := (71777214277877760 * 18446744073709551616 + 71777214277877760)
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 1, 2, 4, 6]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 8, s19Goal)
def s19Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s15Fact, s16Fact, s18Fact]
def s19Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s19Sample : (Nat × Nat) := ((((((19739611849171475 * 18446744073709551616 + 10432665648965911714) * 18446744073709551616 + 4733503979903977742) * 18446744073709551616 + 5053514665933418904) * 18446744073709551616 + 5091109959507271953) * 18446744073709551616 + 10992273084987796084), 21)
def s19Witnesses := unpackWitnesses s19StockWords [17443, 279075, 541221, 803377, 1074290]
def s19Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x162c58b14684280e4701 ((33371068960 * 18446744073709551616 + 2899799655816143105) * 18446744073709551616 + 3567380879179513887) 7 3 10 4 1 4
def s19Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 (3783380775239053634 * 18446744073709551616 + 689117268340646136) i
def s19Tags := dagTraceTags s19Mask 21 (dagTagBases s19StockWords (5600514481 * 18446744073709551616 + 9306975003446349968) (142964102073 * 18446744073709551616 + 11810978600857719295) 21) 7 s19Data
def s19States := dagTrace s19Mask s19StockWords 7 s19Data
def s19MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s19Moves := dagMoves s19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Autos : DagMovesOK s19Mask s19Goal 128 s19Moves := dagMovesOfCheck (by decide +kernel)
def s19Check := dagCheckNode s19Mask s19Goal s19Chart (dagKnownCloses s19Goal s19Cuts) 10 s19States s19Moves s19Links s19Sample s19Tags
def s19RootAt (token : Nat) : Bool :=
  let s := rootState s19StockWords 7 token
  !dagAllowedRoot s19Witnesses s.2.1 || dagLocal s19Mask s19Goal s19Chart (dagKnownCloses s19Goal s19Cuts) s ||
  dagRef 10 s19States s19Moves s19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootBlock0 : treeBlock 0 32 s19RootAt = true := by decide +kernel
theorem s19Roots : dagCheckRoots s19Mask s19Goal s19Chart (dagKnownCloses s19Goal s19Cuts) s19Witnesses (dagRef 10 s19States s19Moves s19Links 0) s19StockWords 7 = true := s19RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block0 : treeBlock 0 10 s19Check = true := by decide +kernel
theorem s19Blocks : treeBlock 0 10 s19Check = true := s19Block0
theorem s19Known : Known s19Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s18Stock) s16Stock) s15Stock) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 8 := by
  apply lowerDag _ _ _ _ s19Autos _ _ _ s19Known _ s19Roots s19Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s19StockWords; decide +kernel
  · decide +kernel
  · simp only [s19Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s20Mask : Nat := (1085102592571150095 * 18446744073709551616 + 0)
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 1, 3, 4, 5]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 8, s20Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [17, 0]) s19Stock (by decide +kernel)
def s21Mask : Nat := (252645135 * 18446744073709551616 + 0)
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 1, 3, 4]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 6, s21Goal)
def s21Witnesses := unpackWitnesses s21StockWords [33859, 295491, 557641, 819793]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 6 := by
  apply essentialLift (witnesses := s21Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact s12Stock
  · decide +kernel
def s22Mask : Nat := (202116108 * 18446744073709551616 + 202116108)
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 3, 4, 6]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 5, s22Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [3, 11, 12, 1, 13, 6]) s9Stock (by decide +kernel)
def s23Mask : Nat := (251662080 * 18446744073709551616 + 251662080)
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 1, 4, 6]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 5, s23Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [3, 14, 15, 1]) s9Stock (by decide +kernel)
def s24Mask : Nat := (252645135 * 18446744073709551616 + 252645135)
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 1, 3, 4, 6]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 8, s24Goal)
def s24Cuts : List (Nat × List Nat × Nat × Nat) := [s13Fact, s21Fact, s22Fact, s23Fact]
def s24Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s24Sample : (Nat × Nat) := (((((((35656216 * 18446744073709551616 + 874279026653946898) * 18446744073709551616 + 5261493036102484576) * 18446744073709551616 + 3515099306732913803) * 18446744073709551616 + 4729572771191990416) * 18446744073709551616 + 5270480748479402509) * 18446744073709551616 + 9422411820098433624), 23)
def s24Witnesses := unpackWitnesses s24StockWords [8209, 295491, 557641, 786961, 1050179]
def s24Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1c3870e1c3160b30c781 (((1310735124 * 18446744073709551616 + 4626531762855751721) * 18446744073709551616 + 11970615205103441947) * 18446744073709551616 + 1733622012536422431) 7 3 11 4 1 4
def s24Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 ((3137 * 18446744073709551616 + 4729732370270664280) * 18446744073709551616 + 11601804823331094776) i
def s24Tags := dagTraceTags s24Mask 23 (dagTagBases s24StockWords (114620095513314 * 18446744073709551616 + 5590041251432784008) (836174736249826 * 18446744073709551616 + 17121510300600662495) 23) 7 s24Data
def s24States := dagTrace s24Mask s24StockWords 7 s24Data
def s24Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 2, 1, 4, 5, 6] 0 i.val)
def s24Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 2, 1, 4, 5, 6] 0 i.val)
def s24MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [15]), s24Move0Map, s24Move0Inverse)]
def s24Moves := dagMoves s24MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Autos : DagMovesOK s24Mask s24Goal 128 s24Moves := dagMovesOfCheck (by decide +kernel)
def s24Check := dagCheckNode s24Mask s24Goal s24Chart (dagKnownCloses s24Goal s24Cuts) 10 s24States s24Moves s24Links s24Sample s24Tags
def s24RootAt (token : Nat) : Bool :=
  let s := rootState s24StockWords 7 token
  !dagAllowedRoot s24Witnesses s.2.1 || dagLocal s24Mask s24Goal s24Chart (dagKnownCloses s24Goal s24Cuts) s ||
  dagRef 10 s24States s24Moves s24Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootBlock0 : treeBlock 0 32 s24RootAt = true := by decide +kernel
theorem s24Roots : dagCheckRoots s24Mask s24Goal s24Chart (dagKnownCloses s24Goal s24Cuts) s24Witnesses (dagRef 10 s24States s24Moves s24Links 0) s24StockWords 7 = true := s24RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block0 : treeBlock 0 10 s24Check = true := by decide +kernel
theorem s24Blocks : treeBlock 0 10 s24Check = true := s24Block0
theorem s24Known : Known s24Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s23Stock) s22Stock) s21Stock) s13Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 8 := by
  apply lowerDag _ _ _ _ s24Autos _ _ _ s24Known _ s24Roots s24Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s24StockWords; decide +kernel
  · decide +kernel
  · simp only [s24Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s25Mask : Nat := (1085102592318504960 * 18446744073709551616 + 1085102592318504960)
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [0, 1, 3, 4, 6]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 7, s25Goal)
def s25Witnesses := unpackWitnesses s25StockWords [17443, 279075, 541225, 803377, 1070186]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 7 := by
  apply essentialLift (witnesses := s25Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s26Mask : Nat := (1085102592318504960 * 18446744073709551616 + 0)
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 1, 3, 4]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 6, s26Goal)
def s26Witnesses := unpackWitnesses s26StockWords [50275, 311907, 574057, 836209]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 6 := by
  apply essentialLift (witnesses := s26Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s27Mask : Nat := (1080880403494997760 * 18446744073709551616 + 1080880403494997760)
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 1, 4, 5, 6]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 6, s27Goal)
def s27Witnesses := unpackWitnesses s27StockWords [12313, 299082, 528921, 791081, 1053257]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 6 := by
  apply essentialLift (witnesses := s27Witnesses) (cut := s11Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s11StockWords) (by decide +kernel)
  · exact s11Stock
  · decide +kernel
def s28Mask : Nat := (1085102592571150095 * 18446744073709551616 + 1085102592571150095)
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [0, 1, 3, 4, 5, 6]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 11, s28Goal)
def s28Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s6Fact, s14Fact, s20Fact, s24Fact, s25Fact, s26Fact, s7Fact, s8Fact, s13Fact, s27Fact, s12Fact, s11Fact, s23Fact, s0Fact]
def s28Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s28Sample : (Nat × Nat) := ((((((((((((((((((612564729270373410 * 18446744073709551616 + 1163197837179244584) * 18446744073709551616 + 2739090827124220625) * 18446744073709551616 + 5202246996031464979) * 18446744073709551616 + 15123164656467856193) * 18446744073709551616 + 11786351396899819597) * 18446744073709551616 + 5053831428966529176) * 18446744073709551616 + 5640620894089144360) * 18446744073709551616 + 10972284517653996656) * 18446744073709551616 + 4399602748006981860) * 18446744073709551616 + 3617685769030881568) * 18446744073709551616 + 7088987982354719513) * 18446744073709551616 + 9833075460358883202) * 18446744073709551616 + 5812055895290841637) * 18446744073709551616 + 2434451313565731461) * 18446744073709551616 + 7179099135289730324) * 18446744073709551616 + 10036132717962471969) * 18446744073709551616 + 10704852913626822155), 64)
def s28Witnesses := unpackWitnesses s28StockWords [8209, 279075, 541225, 786961, 1050147, 1312323]
def s28Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((176952600 * 18446744073709551616 + 3040022522599920002) * 18446744073709551616 + 11746872214179616810) * 18446744073709551616 + 3482514688738132642) * 18446744073709551616 + 379439848191175200) * 18446744073709551616 + 6071037571058803205) * 18446744073709551616 + 4763260521022095444) * 18446744073709551616 + 47152895503500604) * 18446744073709551616 + 754375926023771008) * 18446744073709551616 + 12033985452425164810) * 18446744073709551616 + 8076326501707120807) * 18446744073709551616 + 94015511347071600) * 18446744073709551616 + 1504248181551113921) * 18446744073709551616 + 5585196934576630804) * 18446744073709551616 + 15576157615420768588) * 18446744073709551616 + 9698516297525769392) * 18446744073709551616 + 7588796826380225026) * 18446744073709551616 + 10596167323875577897) * 18446744073709551616 + 2328995032591700621) * 18446744073709551616 + 944078290684487888) * 18446744073709551616 + 5864428349463889933) * 18446744073709551616 + 1155771525721784401) * 18446744073709551616 + 45600337838998800) * 18446744073709551616 + 729605372136935648) * 18446744073709551616 + 11655671538501619210) * 18446744073709551616 + 2023303878670336161) * 18446744073709551616 + 9314291228965739028) * 18446744073709551616 + 1452455205242184001) * 18446744073709551616 + 4792538144947439668) * 18446744073709551616 + 605735042724889406) * 18446744073709551616 + 9690362053534954424) * 18446744073709551616 + 7453543976776317450) * 18446744073709551616 + 8360057676212955302) * 18446744073709551616 + 13892901828736451180) * 18446744073709551616 + 349039622965176000) * 18446744073709551616 + 5584633967442816004) * 18446744073709551616 + 15287935210988397132) * 18446744073709551616 + 4942842630210526386) * 18446744073709551616 + 2972712688425126336) * 18446744073709551616 + 10611367488094771721) * 18446744073709551616 + 3752175946875642003) * 18446744073709551616 + 4694582928881617204) * 18446744073709551616 + 1326350567267668739) * 18446744073709551616 + 2738835105976494130) * 18446744073709551616 + 5774865729770864931) * 18446744073709551616 + 9387476956361790008) * 18446744073709551616 + 2625678712108163718) * 18446744073709551616 + 4903441536369426596) * 18446744073709551616 + 20266811616200250) * 18446744073709551616 + 320891266273928080) * 18446744073709551616 + 5125252786249939204) * 18446744073709551616 + 8217068285160816839) * 18446744073709551616 + 39970666500787310) * 18446744073709551616 + 638404696457922177) * 18446744073709551616 + 10160430831089510408) * 18446744073709551616 + 14992923664268525707) * 18446744073709551616 + 9590136328173652152) * 18446744073709551616 + 1256542642674633601) * 18446744073709551616 + 1657938209084586001) * 18446744073709551616 + 8080267271643824405) * 18446744073709551616 + 1307772617489436849) * 18446744073709551616 + 11628366966770697378) * 18446744073709551616 + 440220918945392990) * 18446744073709551616 + 17527378055783388639) * 18446744073709551616 + 3145965777681734706) * 18446744073709551616 + 13285741542956185875) * 18446744073709551616 + 7099568903379657268) * 18446744073709551616 + 14152984937340150582) * 18446744073709551616 + 2760966577504432390) * 18446744073709551616 + 6957147736487158933) * 18446744073709551616 + 13856241340081980246) * 18446744073709551616 + 4804220761413035300) * 18446744073709551616 + 3044525791483939544) * 18446744073709551616 + 10703123622839732520) * 18446744073709551616 + 10380994643654299773) * 18446744073709551616 + 9868030977186482040) * 18446744073709551616 + 5657537914873212420) * 18446744073709551616 + 15434306528272087436) * 18446744073709551616 + 16183973542555950267) * 18446744073709551616 + 678463256775477810) * 18446744073709551616 + 10674136991992680505) * 18446744073709551616 + 1049915423568873356) * 18446744073709551616 + 7571923331964696665) * 18446744073709551616 + 3485399540907245569) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((47245301281 * 18446744073709551616 + 11397523499058495664) * 18446744073709551616 + 11011688125649925061) * 18446744073709551616 + 6631140299258585114) * 18446744073709551616 + 3143556895107750308) * 18446744073709551616 + 12768348580458186096) * 18446744073709551616 + 7605128497249487402) * 18446744073709551616 + 13842190312914518049) * 18446744073709551616 + 4474505123825280005) * 18446744073709551616 + 779140420333479616) * 18446744073709551616 + 5212354068284227927) * 18446744073709551616 + 1847210750573332490) * 18446744073709551616 + 7030141565195051828) * 18446744073709551616 + 5838442621510435329) * 18446744073709551616 + 4804272923278215857) * 18446744073709551616 + 10526038315675691091) * 18446744073709551616 + 13857763026252661154) * 18446744073709551616 + 11818154968132257802) * 18446744073709551616 + 1532943691644948288) * 18446744073709551616 + 1200491880836604536) * 18446744073709551616 + 37506575182073108) * 18446744073709551616 + 16690948988644512344) * 18446744073709551616 + 11352538158192564419) * 18446744073709551616 + 9592886875904087255) * 18446744073709551616 + 11685024881707875484) * 18446744073709551616 + 10110945316587201349) * 18446744073709551616 + 1758948450211484447) * 18446744073709551616 + 2957800979348103960) * 18446744073709551616 + 17673586199630005508) * 18446744073709551616 + 552280312250370215) * 18446744073709551616 + 2340089587826945) * 18446744073709551616 + 3747208659160333417) * 18446744073709551616 + 9939884267915880387) * 18446744073709551616 + 1463037086767538491) * 18446744073709551616 + 3576549023792023177) * 18446744073709551616 + 13891937791533089576) * 18446744073709551616 + 5683129988499454281) * 18446744073709551616 + 7093226471010970041) * 18446744073709551616 + 10597921714373797965) * 18446744073709551616 + 455032494990969186) * 18446744073709551616 + 7102955950965363470) * 18446744073709551616 + 1384753695274060958) * 18446744073709551616 + 9842811466590806488) * 18446744073709551616 + 7093970699991746578) * 18446744073709551616 + 330483947239459906) * 18446744073709551616 + 4618583389243561058) * 18446744073709551616 + 8273328174268945123) * 18446744073709551616 + 1162987848069434004) * 18446744073709551616 + 10120959560152527172) * 18446744073709551616 + 13025545818316112274) * 18446744073709551616 + 11890379565500087948) * 18446744073709551616 + 5850283401571161276) * 18446744073709551616 + 443534238705255461) * 18446744073709551616 + 14935145107484970276) * 18446744073709551616 + 16652280581916504070) * 18446744073709551616 + 14508351227370611552) * 18446744073709551616 + 6069022918954725673) * 18446744073709551616 + 8800685422509082535) * 18446744073709551616 + 14523425327652578848) * 18446744073709551616 + 5080221400148783872) * 18446744073709551616 + 4776122125059098896) * 18446744073709551616 + 941841257230776380) * 18446744073709551616 + 5507436806401503490) * 18446744073709551616 + 4824556406747744655) * 18446744073709551616 + 14916796721943092748) * 18446744073709551616 + 4628447322118431294) * 18446744073709551616 + 14088491945986459719) * 18446744073709551616 + 7138244756806980184) * 18446744073709551616 + 6239878979410597425) * 18446744073709551616 + 4932894221889374915) * 18446744073709551616 + 1160735898070296719) * 18446744073709551616 + 5278532648652268035) * 18446744073709551616 + 10404626688147300750) * 18446744073709551616 + 10764469824162269825) * 18446744073709551616 + 3535890934073951333) * 18446744073709551616 + 16755856878707347490) * 18446744073709551616 + 14069602605110660313) * 18446744073709551616 + 583394471884118212) * 18446744073709551616 + 380770845050347904) * 18446744073709551616 + 595960017812476131) * 18446744073709551616 + 34159629711704328) * 18446744073709551616 + 11172886561746461489) * 18446744073709551616 + 4901649583536410394) * 18446744073709551616 + 7069529931164059744) * 18446744073709551616 + 15206703389928801346) * 18446744073709551616 + 10984425284442796290) * 18446744073709551616 + 1010095047366420493) * 18446744073709551616 + 10394322372723485056) * 18446744073709551616 + 1176156732225364460) * 18446744073709551616 + 7193309376019481871) * 18446744073709551616 + 17843858372936076352) * 18446744073709551616 + 5876160684483540020) * 18446744073709551616 + 10649999538540317216) * 18446744073709551616 + 297289545547151991) * 18446744073709551616 + 887386149071549570) * 18446744073709551616 + 2595911788470990754) * 18446744073709551616 + 2136430530346122881) * 18446744073709551616 + 359163899771200489) * 18446744073709551616 + 16899653762544672798) * 18446744073709551616 + 7150658505601170720) * 18446744073709551616 + 17767406326050443465) * 18446744073709551616 + 5159104885337756672) * 18446744073709551616 + 593459891280875759) * 18446744073709551616 + 7084686422459123460) * 18446744073709551616 + 17925750148942360388) * 18446744073709551616 + 2831709094233559065) * 18446744073709551616 + 12218322151717111652) * 18446744073709551616 + 10668648882003069479) * 18446744073709551616 + 882828179030743569) * 18446744073709551616 + 11399546463249096901) * 18446744073709551616 + 945784615353203428) * 18446744073709551616 + 11562214761169572150) * 18446744073709551616 + 7062621034195766604) * 18446744073709551616 + 5880037977794174600) * 18446744073709551616 + 8372438990846019636) * 18446744073709551616 + 10635360227069217185) * 18446744073709551616 + 9951301743784514145) * 18446744073709551616 + 45240506540135747) * 18446744073709551616 + 10117765407001280532) * 18446744073709551616 + 1720419256197738753) * 18446744073709551616 + 3522098590120100733) * 18446744073709551616 + 16755346705294133787) * 18446744073709551616 + 11547571394513305812) * 18446744073709551616 + 15709014761164464133) * 18446744073709551616 + 484139213190863136) * 18446744073709551616 + 2897402944175280340) * 18446744073709551616 + 7084627047481944134) * 18446744073709551616 + 9859093717185073744) * 18446744073709551616 + 3737574717547138377) * 18446744073709551616 + 7032481466636469848) * 18446744073709551616 + 1336619253438101039) * 18446744073709551616 + 9227985849919431105) * 18446744073709551616 + 10129566521547432335) * 18446744073709551616 + 14714122103942950976) * 18446744073709551616 + 9106279394640484668) * 18446744073709551616 + 41192108017634568) * 18446744073709551616 + 4616778622625062536) * 18446744073709551616 + 6751142931741110788) * 18446744073709551616 + 11736388075193256809) * 18446744073709551616 + 2888688918340982866) * 18446744073709551616 + 1803864485364773922) * 18446744073709551616 + 2045977510101600162) * 18446744073709551616 + 1587848908104815001) * 18446744073709551616 + 620424935867982388) * 18446744073709551616 + 7513183720545265686) * 18446744073709551616 + 10323424428265183528) * 18446744073709551616 + 11182773389899207780) * 18446744073709551616 + 14220350060764468835) * 18446744073709551616 + 2028385855642562691) * 18446744073709551616 + 54433681116358789) * 18446744073709551616 + 8867036412157142594) * 18446744073709551616 + 2867786123737336345) * 18446744073709551616 + 12780147851540465003) * 18446744073709551616 + 15063069727614454058) * 18446744073709551616 + 10106170528464640513) * 18446744073709551616 + 5634955742072317970) * 18446744073709551616 + 5359739392775955008) * 18446744073709551616 + 7517151270004203844) * 18446744073709551616 + 14169034195296373833) * 18446744073709551616 + 17404743364387505768) * 18446744073709551616 + 4755960212945451252) * 18446744073709551616 + 4786630433730365841) * 18446744073709551616 + 11894854571912483403) * 18446744073709551616 + 909876661685216578) * 18446744073709551616 + 5902113113159312144) * 18446744073709551616 + 1306968735842320768) * 18446744073709551616 + 7534268881383522869) * 18446744073709551616 + 16754625444978989201) * 18446744073709551616 + 4833525959728830608) * 18446744073709551616 + 9769012434357589383) * 18446744073709551616 + 297455588754133056) * 18446744073709551616 + 3900221216588357753) * 18446744073709551616 + 3531066420390028132) * 18446744073709551616 + 851470558163879487) * 18446744073709551616 + 2165176141076000281) * 18446744073709551616 + 13317761688064394243) * 18446744073709551616 + 15062278079145983773) * 18446744073709551616 + 10106141391268092120) * 18446744073709551616 + 18227266114663211213) * 18446744073709551616 + 9777748064102062528) * 18446744073709551616 + 1890593822025564398) * 18446744073709551616 + 10624511751088558023) * 18446744073709551616 + 115841672492703368) * 18446744073709551616 + 4193098038429934595) * 18446744073709551616 + 7033500306638849793) * 18446744073709551616 + 9947873577805973558) * 18446744073709551616 + 12765572000707391809) * 18446744073709551616 + 12270623758888633884) * 18446744073709551616 + 927822996627534525) * 18446744073709551616 + 1181176482532294944) * 18446744073709551616 + 7413453605903108738) * 18446744073709551616 + 14056888230732738784) * 18446744073709551616 + 7075709926017946727) * 18446744073709551616 + 16301005091648668995) * 18446744073709551616 + 1514693988023291962) * 18446744073709551616 + 33867159579918595) * 18446744073709551616 + 2580850890928563775) * 18446744073709551616 + 1552686520886638872) * 18446744073709551616 + 15587012531277955859) * 18446744073709551616 + 15061750313503635223) * 18446744073709551616 + 14297854646995982496) * 18446744073709551616 + 11962845956684234758) * 18446744073709551616 + 5026027678362310272) * 18446744073709551616 + 2168905657036589092) * 18446744073709551616 + 36422321296313861) * 18446744073709551616 + 8402462126422394494) * 18446744073709551616 + 2633722041376197681) * 18446744073709551616 + 5783856134818432326) * 18446744073709551616 + 2020539846892470302) * 18446744073709551616 + 10150048240033739088) * 18446744073709551616 + 10404021610079387680) * 18446744073709551616 + 711629298023016064) * 18446744073709551616 + 7796576275811832108) * 18446744073709551616 + 72709395130190342) * 18446744073709551616 + 13839289800962670624) * 18446744073709551616 + 5229383468802185609) * 18446744073709551616 + 7073767999036885100) * 18446744073709551616 + 4111954067139144768) * 18446744073709551616 + 1844362805201363585) * 18446744073709551616 + 16722643114870972425) * 18446744073709551616 + 576478474567433082) * 18446744073709551616 + 2338709820800434625) * 18446744073709551616 + 10557406907231060749) * 18446744073709551616 + 5075010925474224288) * 18446744073709551616 + 7495310070226456592) * 18446744073709551616 + 14055764699366427584) * 18446744073709551616 + 5915197323524196440) * 18446744073709551616 + 36220429892047106) * 18446744073709551616 + 10818074067446910102) * 18446744073709551616 + 1375990583005825076) * 18446744073709551616 + 11568736308911178257) * 18446744073709551616 + 11206085303398184463) * 18446744073709551616 + 893996421940249760) * 18446744073709551616 + 7784578402610155547) * 18446744073709551616 + 216202493627206461) * 18446744073709551616 + 1158939957060137037) * 18446744073709551616 + 2702318998394079746) * 18446744073709551616 + 17737048547328172) * 18446744073709551616 + 936880771065458055) * 18446744073709551616 + 23166437612192003) * 18446744073709551616 + 4540127774517558277) * 18446744073709551616 + 123857797389222368) * 18446744073709551616 + 1153554892091031615) 15 5 13 9 1 6
def s28Data : (Nat → Nat × Nat) := fun i => decodeNode 9 22 (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((14417274863998105921 * 18446744073709551616 + 82371041332037704) * 18446744073709551616 + 14278968285165258768) * 18446744073709551616 + 17302903987154065827) * 18446744073709551616 + 15044571698789030000) * 18446744073709551616 + 15801270083248824346) * 18446744073709551616 + 3927280488756228584) * 18446744073709551616 + 10126240621060474418) * 18446744073709551616 + 222020587715965208) * 18446744073709551616 + 8125418842471509043) * 18446744073709551616 + 1166650181861544716) * 18446744073709551616 + 156556317576691906) * 18446744073709551616 + 1867485738637040166) * 18446744073709551616 + 9678405448572438281) * 18446744073709551616 + 8400943689330274914) * 18446744073709551616 + 6370773931646928464) * 18446744073709551616 + 9618037225535534620) * 18446744073709551616 + 2150592379714372072) * 18446744073709551616 + 9648430138952277504) * 18446744073709551616 + 10482130082211174168) * 18446744073709551616 + 8096401108794484163) * 18446744073709551616 + 1159402268185985388) * 18446744073709551616 + 469983642917963863) * 18446744073709551616 + 7044014964193337877) * 18446744073709551616 + 882797993069142949) * 18446744073709551616 + 5161711042750001737) * 18446744073709551616 + 5243321508118677032) * 18446744073709551616 + 5864180655019323800) * 18446744073709551616 + 10648242689174222856) * 18446744073709551616 + 351309442099727738) * 18446744073709551616 + 2391841331634017036) * 18446744073709551616 + 4633080630019073216) * 18446744073709551616 + 1950903288196538669) * 18446744073709551616 + 9729015049387024451) * 18446744073709551616 + 8800328380796903568) * 18446744073709551616 + 13864968073599904388) * 18446744073709551616 + 2422954768986176065) * 18446744073709551616 + 453179143334399124) * 18446744073709551616 + 4619093429916535080) * 18446744073709551616 + 1143501161212476807) * 18446744073709551616 + 11814661527038868626) * 18446744073709551616 + 9289211358579134040) * 18446744073709551616 + 8086548485821940625) * 18446744073709551616 + 10272238682527916256) * 18446744073709551616 + 685479666881947701) * 18446744073709551616 + 8800264049687273613) * 18446744073709551616 + 30456479216567939) * 18446744073709551616 + 4617470550446702656) * 18446744073709551616 + 15152927296279304340) * 18446744073709551616 + 3558337133615976869) * 18446744073709551616 + 893014756194042247) * 18446744073709551616 + 217463660515438594) * 18446744073709551616 + 5818659802420284446) * 18446744073709551616 + 9813169593498657524) * 18446744073709551616 + 10811960172762693820) * 18446744073709551616 + 7476802349667741231) * 18446744073709551616 + 97034540457469963) * 18446744073709551616 + 6811744334266026306) * 18446744073709551616 + 14998406505348006088) * 18446744073709551616 + 13135314257443446408) * 18446744073709551616 + 2961363732854376744) * 18446744073709551616 + 711155493896232041) * 18446744073709551616 + 9396657308553979186) * 18446744073709551616 + 5230020581522442566) * 18446744073709551616 + 9233814857187828273) * 18446744073709551616 + 9946451153455292549) * 18446744073709551616 + 9890492052050174497) * 18446744073709551616 + 1774563828987144199) * 18446744073709551616 + 16035100977954343233) * 18446744073709551616 + 17412332083096787272) * 18446744073709551616 + 8963572777244663432) * 18446744073709551616 + 2117184907578036644) * 18446744073709551616 + 9745908465869549130) * 18446744073709551616 + 119242064361953817) * 18446744073709551616 + 9829214495612110476) * 18446744073709551616 + 5195344725244674438) * 18446744073709551616 + 2019308295143182432) * 18446744073709551616 + 486819364681451540) * 18446744073709551616 + 7043719876249525252) * 18446744073709551616 + 14297823913483960865) * 18446744073709551616 + 4008771671074949560) * 18446744073709551616 + 5270760946128935024) * 18446744073709551616 + 1238771664674689438) * 18446744073709551616 + 9513335314509217256) * 18446744073709551616 + 9292655579269041944) * 18446744073709551616 + 11546747862371140504) * 18446744073709551616 + 8074393725482483943) * 18446744073709551616 + 11674208228713021481) * 18446744073709551616 + 16753555660859665929) * 18446744073709551616 + 1851019452868561410) * 18446744073709551616 + 4622391965431103968) * 18446744073709551616 + 10926297949936306616) * 18446744073709551616 + 2388456497416886384) * 18446744073709551616 + 518556195485675552) * 18446744073709551616 + 9349613594003119110) * 18446744073709551616 + 13866598103598106368) * 18446744073709551616 + 4619681256304148900) * 18446744073709551616 + 11530756699170889814) * 18446744073709551616 + 2666509735479592981) * 18446744073709551616 + 9727864966400599557) * 18446744073709551616 + 1839742861072934273) * 18446744073709551616 + 7250800322637039712) * 18446744073709551616 + 5051914035537386072) * 18446744073709551616 + 1182300737082818710) * 18446744073709551616 + 288881355895357467) * 18446744073709551616 + 9295548395349872645) * 18446744073709551616 + 18019350607824018) * 18446744073709551616 + 9227286848913637592) * 18446744073709551616 + 8071350310930743345) * 18446744073709551616 + 11925750152286574604) * 18446744073709551616 + 7512058722404166659) * 18446744073709551616 + 1790194472297964928) * 18446744073709551616 + 13876719659363600096) * 18446744073709551616 + 3466365163731615952) * 18446744073709551616 + 1002191818256847470) * 18446744073709551616 + 164768450594480522) * 18446744073709551616 + 36167344102836229) * 18446744073709551616 + 6926544475892744545) * 18446744073709551616 + 13836508174025621574) * 18446744073709551616 + 9079565399297089552) * 18446744073709551616 + 1981654574171191300) * 18446744073709551616 + 81082402662809088) i
def s28Tags := dagTraceTags s28Mask 64 (dagTagBases s28StockWords (((((64789801498595790 * 18446744073709551616 + 40293656479805046) * 18446744073709551616 + 1185100241135002828) * 18446744073709551616 + 1014086673519590993) * 18446744073709551616 + 7160853179166616987) * 18446744073709551616 + 17117488976006545441) (((((3091281321266729438 * 18446744073709551616 + 4958222216185785908) * 18446744073709551616 + 10480706378087850085) * 18446744073709551616 + 1061387388872799957) * 18446744073709551616 + 7162825088880250335) * 18446744073709551616 + 18274931699936263979) 64) 10 s28Data
def s28States := dagTrace s28Mask s28StockWords 10 s28Data
def s28MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s28Moves := dagMoves s28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Autos : DagMovesOK s28Mask s28Goal 128 s28Moves := dagMovesOfCheck (by decide +kernel)
def s28Check := dagCheckNode s28Mask s28Goal s28Chart (dagKnownCloses s28Goal s28Cuts) 355 s28States s28Moves s28Links s28Sample s28Tags
def s28RootAt (token : Nat) : Bool :=
  let s := rootState s28StockWords 10 token
  !dagAllowedRoot s28Witnesses s.2.1 || dagLocal s28Mask s28Goal s28Chart (dagKnownCloses s28Goal s28Cuts) s ||
  dagRef 355 s28States s28Moves s28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28RootBlock0 : treeBlock 0 64 s28RootAt = true := by decide +kernel
theorem s28Roots : dagCheckRoots s28Mask s28Goal s28Chart (dagKnownCloses s28Goal s28Cuts) s28Witnesses (dagRef 355 s28States s28Moves s28Links 0) s28StockWords 10 = true := s28RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block0 : treeBlock 0 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block16 : treeBlock 16 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block32 : treeBlock 32 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block48 : treeBlock 48 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block64 : treeBlock 64 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block80 : treeBlock 80 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block96 : treeBlock 96 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block112 : treeBlock 112 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block128 : treeBlock 128 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block144 : treeBlock 144 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block160 : treeBlock 160 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block176 : treeBlock 176 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block192 : treeBlock 192 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block208 : treeBlock 208 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block224 : treeBlock 224 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block240 : treeBlock 240 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block256 : treeBlock 256 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block272 : treeBlock 272 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block288 : treeBlock 288 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block304 : treeBlock 304 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block320 : treeBlock 320 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block336 : treeBlock 336 16 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block352 : treeBlock 352 3 s28Check = true := by decide +kernel
theorem s28Blocks : treeBlock 0 355 s28Check = true := (@treeBlock_merge 0 176 179 s28Check (@treeBlock_merge 0 80 96 s28Check (@treeBlock_merge 0 32 48 s28Check (@treeBlock_merge 0 16 16 s28Check s28Block0 s28Block16) (@treeBlock_merge 32 16 32 s28Check s28Block32 (@treeBlock_merge 48 16 16 s28Check s28Block48 s28Block64))) (@treeBlock_merge 80 48 48 s28Check (@treeBlock_merge 80 16 32 s28Check s28Block80 (@treeBlock_merge 96 16 16 s28Check s28Block96 s28Block112)) (@treeBlock_merge 128 16 32 s28Check s28Block128 (@treeBlock_merge 144 16 16 s28Check s28Block144 s28Block160)))) (@treeBlock_merge 176 96 83 s28Check (@treeBlock_merge 176 48 48 s28Check (@treeBlock_merge 176 16 32 s28Check s28Block176 (@treeBlock_merge 192 16 16 s28Check s28Block192 s28Block208)) (@treeBlock_merge 224 16 32 s28Check s28Block224 (@treeBlock_merge 240 16 16 s28Check s28Block240 s28Block256))) (@treeBlock_merge 272 48 35 s28Check (@treeBlock_merge 272 16 32 s28Check s28Block272 (@treeBlock_merge 288 16 16 s28Check s28Block288 s28Block304)) (@treeBlock_merge 320 16 19 s28Check s28Block320 (@treeBlock_merge 336 16 3 s28Check s28Block336 s28Block352)))))
theorem s28Known : Known s28Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock) s23Stock) s11Stock) s12Stock) s27Stock) s13Stock) s8Stock) s7Stock) s26Stock) s25Stock) s24Stock) s20Stock) s14Stock) s6Stock) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 11 := by
  apply lowerDag _ _ _ _ s28Autos _ _ _ s28Known _ s28Roots s28Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s28StockWords; decide +kernel
  · decide +kernel
  · simp only [s28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s29Mask : Nat := (876173328588 * 18446744073709551616 + 876173328588)
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [0, 2, 5, 6]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 6, s29Goal)
def s29Witnesses := unpackWitnesses s29StockWords [3079, 263687, 525859, 788035]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 6 := by
  apply essentialLift (witnesses := s29Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s30Mask : Nat := 0xcc00cc00cc00cc
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [0, 2, 4, 5]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 6, s30Goal)
def s30Witnesses := unpackWitnesses s30StockWords [3079, 263687, 525843, 788003]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 6 := by
  apply essentialLift (witnesses := s30Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s31Mask : Nat := (57421771435671756 * 18446744073709551616 + 57421771435671756)
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 2, 4, 5, 6]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 9, s31Goal)
def s31Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s29Fact, s30Fact, s1Fact]
def s31Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s31Sample : (Nat × Nat) := ((((((((((940320259 * 18446744073709551616 + 2414156187969263686) * 18446744073709551616 + 221522466158227592) * 18446744073709551616 + 7796356682401325488) * 18446744073709551616 + 6360809016834679843) * 18446744073709551616 + 3569144701872605286) * 18446744073709551616 + 2562909705406223746) * 18446744073709551616 + 16241028472263545240) * 18446744073709551616 + 9972695361790035513) * 18446744073709551616 + 1261823057796318818), 34)
def s31Witnesses := unpackWitnesses s31StockWords [3079, 263687, 525843, 788003, 1050179]
def s31Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((((((((((((10595053006438306569 * 18446744073709551616 + 3500151439626940563) * 18446744073709551616 + 662190812902332704) * 18446744073709551616 + 10522977815918318089) * 18446744073709551616 + 2346948391307124882) * 18446744073709551616 + 657686113494894835) * 18446744073709551616 + 10306735735305177864) * 18446744073709551616 + 12721006981895700865) * 18446744073709551616 + 4039868674007901945) * 18446744073709551616 + 8000346147717737750) * 18446744073709551616 + 13937522370320700265) * 18446744073709551616 + 472993437787424370) * 18446744073709551616 + 7423728126588380677) * 18446744073709551616 + 13497750596519951656) * 18446744073709551616 + 17448659854632796161) (((((((((((((((((((((((((((((((((((((((((((((352182701249507368 * 18446744073709551616 + 5476873602702443524) * 18446744073709551616 + 12693476921196949702) * 18446744073709551616 + 3748229865979153523) * 18446744073709551616 + 4630037433894880260) * 18446744073709551616 + 306289017148964928) * 18446744073709551616 + 4828356313317020356) * 18446744073709551616 + 6206035064373905603) * 18446744073709551616 + 289409227666195497) * 18446744073709551616 + 3188937814887972913) * 18446744073709551616 + 15272573017908301865) * 18446744073709551616 + 4107427678544200707) * 18446744073709551616 + 13128197646347085881) * 18446744073709551616 + 3588115701225931657) * 18446744073709551616 + 3219779386781872275) * 18446744073709551616 + 5974354944739930929) * 18446744073709551616 + 1166796723984990883) * 18446744073709551616 + 6922653855278446637) * 18446744073709551616 + 10577217433522844035) * 18446744073709551616 + 1517485798716814338) * 18446744073709551616 + 12911841237156437048) * 18446744073709551616 + 3500072891690451730) * 18446744073709551616 + 10387861511096764462) * 18446744073709551616 + 10579757258322915939) * 18446744073709551616 + 2816774315152025844) * 18446744073709551616 + 5317698561214958648) * 18446744073709551616 + 12219429867667350354) * 18446744073709551616 + 11975679862473367589) * 18446744073709551616 + 171770263820601967) * 18446744073709551616 + 4911108883548480819) * 18446744073709551616 + 7080561404294082626) * 18446744073709551616 + 11674484791149003426) * 18446744073709551616 + 2317419777913527583) * 18446744073709551616 + 126628590006796745) * 18446744073709551616 + 3898871675200739683) * 18446744073709551616 + 7007610468919512120) * 18446744073709551616 + 1698641300180841313) * 18446744073709551616 + 5994876261800886803) * 18446744073709551616 + 243511254260558044) * 18446744073709551616 + 4075356826511413138) * 18446744073709551616 + 13899844636404916279) * 18446744073709551616 + 865448349024256504) * 18446744073709551616 + 7798131822111042824) * 18446744073709551616 + 10574581852228683824) * 18446744073709551616 + 3964578002983387905) * 18446744073709551616 + 17302839668265451551) 12 4 12 7 1 5
def s31Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 (((((((((((((((((((((((107545616 * 18446744073709551616 + 1729631846726763403) * 18446744073709551616 + 4666089991808713810) * 18446744073709551616 + 6379779953764474920) * 18446744073709551616 + 4838423013504421536) * 18446744073709551616 + 3549962769200205826) * 18446744073709551616 + 123339041390562416) * 18446744073709551616 + 13012603577791685672) * 18446744073709551616 + 253610433902219777) * 18446744073709551616 + 16316788035142812433) * 18446744073709551616 + 1322402748123168873) * 18446744073709551616 + 3174129822425428752) * 18446744073709551616 + 487374688156437890) * 18446744073709551616 + 11072187825377321280) * 18446744073709551616 + 11540490009559736336) * 18446744073709551616 + 1661267828059746825) * 18446744073709551616 + 2702468568030380946) * 18446744073709551616 + 13863887305133103440) * 18446744073709551616 + 3473970786488854556) * 18446744073709551616 + 10845392207273658760) * 18446744073709551616 + 72435964131410912) * 18446744073709551616 + 11868124756435972140) * 18446744073709551616 + 4612823740252164127) * 18446744073709551616 + 144432122839961472) i
def s31Tags := dagTraceTags s31Mask 34 (dagTagBases s31StockWords ((3338395408 * 18446744073709551616 + 17784767998487945312) * 18446744073709551616 + 11565943663179595808) ((826898340630 * 18446744073709551616 + 18351300229646149608) * 18446744073709551616 + 12504944048653291255) 34) 8 s31Data
def s31States := dagTrace s31Mask s31StockWords 8 s31Data
def s31Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 6, 5, 4] 0 i.val)
def s31Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 6, 5, 4] 0 i.val)
def s31MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [2]), s31Move0Map, s31Move0Inverse)]
def s31Moves := dagMoves s31MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Autos : DagMovesOK s31Mask s31Goal 128 s31Moves := dagMovesOfCheck (by decide +kernel)
def s31Check := dagCheckNode s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) 79 s31States s31Moves s31Links s31Sample s31Tags
def s31RootAt (token : Nat) : Bool :=
  let s := rootState s31StockWords 8 token
  !dagAllowedRoot s31Witnesses s.2.1 || dagLocal s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) s ||
  dagRef 79 s31States s31Moves s31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RootBlock0 : treeBlock 0 32 s31RootAt = true := by decide +kernel
theorem s31Roots : dagCheckRoots s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) s31Witnesses (dagRef 79 s31States s31Moves s31Links 0) s31StockWords 8 = true := s31RootBlock0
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
theorem s31Block64 : treeBlock 64 15 s31Check = true := by decide +kernel
theorem s31Blocks : treeBlock 0 79 s31Check = true := (@treeBlock_merge 0 32 47 s31Check (@treeBlock_merge 0 16 16 s31Check s31Block0 s31Block16) (@treeBlock_merge 32 16 31 s31Check s31Block32 (@treeBlock_merge 48 16 15 s31Check s31Block48 s31Block64)))
theorem s31Known : Known s31Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s30Stock) s29Stock) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s32Mask : Nat := (1095216660735 * 18446744073709551616 + 0)
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [0, 1, 2, 5]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 6, s32Goal)
def s32Witnesses := unpackWitnesses s32StockWords [33859, 295491, 557637, 822374]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 6 := by
  apply essentialLift (witnesses := s32Witnesses) (cut := s16Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s16StockWords) (by decide +kernel)
  · exact s16Stock
  · decide +kernel
def s33Mask : Nat := 0xff000000ff
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [0, 1, 2, 5]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 6, s33Goal)
def s33Witnesses := unpackWitnesses s33StockWords [2053, 279075, 524805, 788003]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 6 := by
  apply essentialLift (witnesses := s33Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s34Mask : Nat := (1095216660735 * 18446744073709551616 + 1095216660735)
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [0, 1, 2, 5, 6]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 8, s34Goal)
def s34Cuts : List (Nat × List Nat × Nat × Nat) := [s29Fact, s32Fact, s16Fact, s33Fact]
def s34Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s34Sample : (Nat × Nat) := ((((((40977 * 18446744073709551616 + 1732907304115831906) * 18446744073709551616 + 1238516862422319296) * 18446744073709551616 + 16168231110908842769) * 18446744073709551616 + 9846013585485349394) * 18446744073709551616 + 9820209364669582434), 19)
def s34Witnesses := unpackWitnesses s34StockWords [2053, 279075, 524805, 788003, 1050179]
def s34Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x162c58b14614080e4701 ((129567766096323643 * 18446744073709551616 + 1160108233722167793) * 18446744073709551616 + 9284311524469375007) 7 3 12 4 1 4
def s34Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 ((2409113 * 18446744073709551616 + 2693720767610750991) * 18446744073709551616 + 10383928628590182648) i
def s34Tags := dagTraceTags s34Mask 19 (dagTagBases s34StockWords (17657990 * 18446744073709551616 + 5920370496888592456) (285566151 * 18446744073709551616 + 6281249190571925084) 19) 7 s34Data
def s34States := dagTrace s34Mask s34StockWords 7 s34Data
def s34MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s34Moves := dagMoves s34MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Autos : DagMovesOK s34Mask s34Goal 128 s34Moves := dagMovesOfCheck (by decide +kernel)
def s34Check := dagCheckNode s34Mask s34Goal s34Chart (dagKnownCloses s34Goal s34Cuts) 10 s34States s34Moves s34Links s34Sample s34Tags
def s34RootAt (token : Nat) : Bool :=
  let s := rootState s34StockWords 7 token
  !dagAllowedRoot s34Witnesses s.2.1 || dagLocal s34Mask s34Goal s34Chart (dagKnownCloses s34Goal s34Cuts) s ||
  dagRef 10 s34States s34Moves s34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34RootBlock0 : treeBlock 0 32 s34RootAt = true := by decide +kernel
theorem s34Roots : dagCheckRoots s34Mask s34Goal s34Chart (dagKnownCloses s34Goal s34Cuts) s34Witnesses (dagRef 10 s34States s34Moves s34Links 0) s34StockWords 7 = true := s34RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block0 : treeBlock 0 10 s34Check = true := by decide +kernel
theorem s34Blocks : treeBlock 0 10 s34Check = true := s34Block0
theorem s34Known : Known s34Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s33Stock) s16Stock) s32Stock) s29Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34StockWords s34Goal 8 := by
  apply lowerDag _ _ _ _ s34Autos _ _ _ s34Known _ s34Roots s34Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s34StockWords; decide +kernel
  · decide +kernel
  · simp only [s34Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s35Mask : Nat := (71777214294589695 * 18446744073709551616 + 0)
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 1, 2, 4, 5]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 7, s35Goal)
def s35Witnesses := unpackWitnesses s35StockWords [33859, 295491, 557637, 819793, 1084518]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35StockWords s35Goal 7 := by
  apply essentialLift (witnesses := s35Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s36Mask : Nat := 0xff00ff00ff00ff
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [0, 1, 2, 4, 5]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 7, s36Goal)
def s36Witnesses := unpackWitnesses s36StockWords [2053, 279075, 524805, 786961, 1050147]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36StockWords s36Goal 7 := by
  apply essentialLift (witnesses := s36Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s37Mask : Nat := (71777214294589695 * 18446744073709551616 + 71777214294589695)
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [0, 1, 2, 4, 5, 6]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 11, s37Goal)
def s37Cuts : List (Nat × List Nat × Nat × Nat) := [s31Fact, s5Fact, s34Fact, s19Fact, s35Fact, s36Fact, s33Fact, s15Fact, s32Fact, s16Fact, s18Fact, s17Fact]
def s37Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s37Sample : (Nat × Nat) := ((((((((((((((((((180216690604772422 * 18446744073709551616 + 221107667865776152) * 18446744073709551616 + 16443214552759746992) * 18446744073709551616 + 14449308167944855600) * 18446744073709551616 + 10956250835541573856) * 18446744073709551616 + 7172409894917835910) * 18446744073709551616 + 14069721705322265365) * 18446744073709551616 + 10143867335158161673) * 18446744073709551616 + 9551121133777497622) * 18446744073709551616 + 1767739983053554698) * 18446744073709551616 + 4686704617715865992) * 18446744073709551616 + 5486520745171640457) * 18446744073709551616 + 328294555064001635) * 18446744073709551616 + 3537802306467679813) * 18446744073709551616 + 2427951387033441672) * 18446744073709551616 + 16168689128267921672) * 18446744073709551616 + 9540350353690984762) * 18446744073709551616 + 11315401898327058002), 64)
def s37Witnesses := unpackWitnesses s37StockWords [2053, 279075, 524805, 786961, 1050147, 1312323]
def s37Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((((((((((((((((((((((13502064 * 18446744073709551616 + 3711419147048355636) * 18446744073709551616 + 1846701274623590810) * 18446744073709551616 + 918987225349849292) * 18446744073709551616 + 459423243930746982) * 18446744073709551616 + 228620768974886962) * 18446744073709551616 + 9481216931970360345) * 18446744073709551616 + 2362153673435483676) * 18446744073709551616 + 8098460694996894990) * 18446744073709551616 + 2896168096542810627) * 18446744073709551616 + 1159818483452621057) * 18446744073709551616 + 9803281278581086274) * 18446744073709551616 + 13841233665334848401) * 18446744073709551616 + 6596318072765879688) * 18446744073709551616 + 12325037346764556944) * 18446744073709551616 + 6089044907293854518) * 18446744073709551616 + 698139968938321041) * 18446744073709551616 + 317823744901427397) * 18446744073709551616 + 9377708725274663326) * 18446744073709551616 + 9435630010939591725) * 18446744073709551616 + 16460378844298268726) * 18446744073709551616 + 9237601436049694746) * 18446744073709551616 + 16777813697936566037) * 18446744073709551616 + 3479282792801029526) * 18446744073709551616 + 6246908327146913793) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((125635716611 * 18446744073709551616 + 5138640413594602502) * 18446744073709551616 + 10268252738033002707) * 18446744073709551616 + 2096584947354977040) * 18446744073709551616 + 11860372060266628640) * 18446744073709551616 + 7075447731788465704) * 18446744073709551616 + 13718535118118656129) * 18446744073709551616 + 13574565759386976323) * 18446744073709551616 + 658607748465541) * 18446744073709551616 + 12683324630455290126) * 18446744073709551616 + 1319677156500968027) * 18446744073709551616 + 4646263474703802924) * 18446744073709551616 + 10111040658560193642) * 18446744073709551616 + 8800798940942308012) * 18446744073709551616 + 37917878967607721) * 18446744073709551616 + 16900109670538183491) * 18446744073709551616 + 15067285799425009232) * 18446744073709551616 + 1923680536743152614) * 18446744073709551616 + 5357368287054435142) * 18446744073709551616 + 9568219591690300441) * 18446744073709551616 + 662143822768136826) * 18446744073709551616 + 2517951533677330996) * 18446744073709551616 + 9661114210534375433) * 18446744073709551616 + 860838845078497491) * 18446744073709551616 + 6270867439473733662) * 18446744073709551616 + 12483222974491210320) * 18446744073709551616 + 6375446409358186640) * 18446744073709551616 + 12304930257976820001) * 18446744073709551616 + 5794736779958588034) * 18446744073709551616 + 10019968239005467492) * 18446744073709551616 + 16256348450771298441) * 18446744073709551616 + 7799752974054183186) * 18446744073709551616 + 1761059410045672356) * 18446744073709551616 + 13623702813566777160) * 18446744073709551616 + 8800661553436583564) * 18446744073709551616 + 275952845500006673) * 18446744073709551616 + 9730132781095354891) * 18446744073709551616 + 15064567675821838689) * 18446744073709551616 + 9952881582115587939) * 18446744073709551616 + 4554011931782235462) * 18446744073709551616 + 2904822383498239933) * 18446744073709551616 + 1222031334868199192) * 18446744073709551616 + 12148676639425963008) * 18446744073709551616 + 9504743791288969318) * 18446744073709551616 + 7251662988168519695) * 18446744073709551616 + 5260224456634384806) * 18446744073709551616 + 10451821762785538640) * 18446744073709551616 + 4206856114094474794) * 18446744073709551616 + 4481437390612463920) * 18446744073709551616 + 15854613251421962313) * 18446744073709551616 + 11529792172104938563) * 18446744073709551616 + 1595567504766109669) * 18446744073709551616 + 14717250530307149322) * 18446744073709551616 + 13870589875491701781) * 18446744073709551616 + 5279527500027743015) * 18446744073709551616 + 8800371306934071368) * 18446744073709551616 + 3815166427951606916) * 18446744073709551616 + 7585191242038374640) * 18446744073709551616 + 14827897728750907824) * 18446744073709551616 + 2705820035129524992) * 18446744073709551616 + 3969643454993089886) * 18446744073709551616 + 9811307228988967205) * 18446744073709551616 + 884154142128541441) * 18446744073709551616 + 17901822551535261940) * 18446744073709551616 + 5816295586952652167) * 18446744073709551616 + 74664567403196432) * 18446744073709551616 + 13925268620707901461) * 18446744073709551616 + 9295469230507950143) 13 5 13 7 1 6
def s37Data : (Nat → Nat × Nat) := fun i => decodeNode 7 20 (((((((((((((((((((((((((((((((((((((806 * 18446744073709551616 + 6060267394353291844) * 18446744073709551616 + 13122424002337908789) * 18446744073709551616 + 7044562360723434320) * 18446744073709551616 + 1960580702796394130) * 18446744073709551616 + 9428182659121205279) * 18446744073709551616 + 3243061056341840514) * 18446744073709551616 + 7467573131581959201) * 18446744073709551616 + 10557007194377316865) * 18446744073709551616 + 11970596061974241170) * 18446744073709551616 + 9360628601894594084) * 18446744073709551616 + 2189296845436236353) * 18446744073709551616 + 13341942903247838874) * 18446744073709551616 + 122056348141781383) * 18446744073709551616 + 11680193323449227386) * 18446744073709551616 + 2398063526431236518) * 18446744073709551616 + 10417530682582434224) * 18446744073709551616 + 17953615832213233422) * 18446744073709551616 + 8800217986249113729) * 18446744073709551616 + 11999439337073411330) * 18446744073709551616 + 7516549581026906139) * 18446744073709551616 + 360367478691697280) * 18446744073709551616 + 5161692943085872132) * 18446744073709551616 + 7059469514934700102) * 18446744073709551616 + 2018740698859733906) * 18446744073709551616 + 9239035144682092071) * 18446744073709551616 + 9467059211205810800) * 18446744073709551616 + 3577409628053544835) * 18446744073709551616 + 1869048389347946544) * 18446744073709551616 + 2847121967216034561) * 18446744073709551616 + 17307363617467807650) * 18446744073709551616 + 9401862520198816192) * 18446744073709551616 + 2639534108272763266) * 18446744073709551616 + 141898682189568039) * 18446744073709551616 + 11709774784368705889) * 18446744073709551616 + 13840865131470262305) * 18446744073709551616 + 9295983853900464472) * 18446744073709551616 + 1154189242588471168) i
def s37Tags := dagTraceTags s37Mask 64 (dagTagBases s37StockWords (((((24826794087541353 * 18446744073709551616 + 677998962795426286) * 18446744073709551616 + 135406682465466377) * 18446744073709551616 + 450720332124732938) * 18446744073709551616 + 3688267409951968993) * 18446744073709551616 + 17876651782682738964) (((((2402725192135595967 * 18446744073709551616 + 1975319879229862346) * 18446744073709551616 + 4749933842161760905) * 18446744073709551616 + 9684392672090373642) * 18446744073709551616 + 4287250850513387511) * 18446744073709551616 + 18200982600380354429) 64) 10 s37Data
def s37States := dagTrace s37Mask s37StockWords 10 s37Data
def s37MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s37Moves := dagMoves s37MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Autos : DagMovesOK s37Mask s37Goal 128 s37Moves := dagMovesOfCheck (by decide +kernel)
def s37Check := dagCheckNode s37Mask s37Goal s37Chart (dagKnownCloses s37Goal s37Cuts) 119 s37States s37Moves s37Links s37Sample s37Tags
def s37RootAt (token : Nat) : Bool :=
  let s := rootState s37StockWords 10 token
  !dagAllowedRoot s37Witnesses s.2.1 || dagLocal s37Mask s37Goal s37Chart (dagKnownCloses s37Goal s37Cuts) s ||
  dagRef 119 s37States s37Moves s37Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37RootBlock0 : treeBlock 0 64 s37RootAt = true := by decide +kernel
theorem s37Roots : dagCheckRoots s37Mask s37Goal s37Chart (dagKnownCloses s37Goal s37Cuts) s37Witnesses (dagRef 119 s37States s37Moves s37Links 0) s37StockWords 10 = true := s37RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Block0 : treeBlock 0 16 s37Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Block16 : treeBlock 16 16 s37Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Block32 : treeBlock 32 16 s37Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Block48 : treeBlock 48 16 s37Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Block64 : treeBlock 64 16 s37Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Block80 : treeBlock 80 16 s37Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Block96 : treeBlock 96 16 s37Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Block112 : treeBlock 112 7 s37Check = true := by decide +kernel
theorem s37Blocks : treeBlock 0 119 s37Check = true := (@treeBlock_merge 0 64 55 s37Check (@treeBlock_merge 0 32 32 s37Check (@treeBlock_merge 0 16 16 s37Check s37Block0 s37Block16) (@treeBlock_merge 32 16 16 s37Check s37Block32 s37Block48)) (@treeBlock_merge 64 32 23 s37Check (@treeBlock_merge 64 16 16 s37Check s37Block64 s37Block80) (@treeBlock_merge 96 16 7 s37Check s37Block96 s37Block112)))
theorem s37Known : Known s37Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s17Stock) s18Stock) s16Stock) s32Stock) s15Stock) s33Stock) s36Stock) s35Stock) s19Stock) s34Stock) s5Stock) s31Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37StockWords s37Goal 11 := by
  apply lowerDag _ _ _ _ s37Autos _ _ _ s37Known _ s37Roots s37Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s37StockWords; decide +kernel
  · decide +kernel
  · simp only [s37Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s38Mask : Nat := (14757395258967641292 * 18446744073709551616 + 14757395258967641292)
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [0, 2, 3, 4, 5, 6]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 10, s38Goal)
def s38Witnesses := unpackWitnesses s38StockWords [3079, 263687, 527374, 787987, 1050147, 1312323]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38StockWords s38Goal 10 := by
  apply essentialLift (witnesses := s38Witnesses) (cut := s31Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s31StockWords) (by decide +kernel)
  · exact s31Stock
  · decide +kernel
def s39Mask : Nat := 0xcccc0000cccc
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [0, 2, 3, 5]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 6, s39Goal)
def s39Witnesses := unpackWitnesses s39StockWords [3079, 263687, 527374, 788003]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39StockWords s39Goal 6 := by
  apply essentialLift (witnesses := s39Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s40Mask : Nat := 0xffff00000000
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [0, 1, 2, 3]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 6, s40Goal)
def s40Witnesses := unpackWitnesses s40StockWords [17443, 279075, 541221, 803369]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40StockWords s40Goal 6 := by
  apply essentialLift (witnesses := s40Witnesses) (cut := s17Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s17StockWords) (by decide +kernel)
  · exact s17Stock
  · decide +kernel
def s41Mask : Nat := 0xff000000ff00
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [0, 1, 2, 5]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 5, s41Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41StockWords s41Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [3, 14, 18, 19, 13, 6]) s9Stock (by decide +kernel)
def s42Mask : Nat := 0xffff0000ffff
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [0, 1, 2, 3, 5]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 9, s42Goal)
def s42Cuts : List (Nat × List Nat × Nat × Nat) := [s39Fact, s33Fact, s40Fact, s41Fact, s1Fact, s17Fact]
def s42Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s42Sample : (Nat × Nat) := (((((((((((((42967597249 * 18446744073709551616 + 13862123703607300865) * 18446744073709551616 + 9539205034757202179) * 18446744073709551616 + 9277908502535212550) * 18446744073709551616 + 469012774066366492) * 18446744073709551616 + 797568711193079944) * 18446744073709551616 + 5919984465496678704) * 18446744073709551616 + 10401674695979418305) * 18446744073709551616 + 5200626275295363488) * 18446744073709551616 + 12713675277315965569) * 18446744073709551616 + 14024544214300886913) * 18446744073709551616 + 9538800448766091537) * 18446744073709551616 + 9944443587212107308), 45)
def s42Witnesses := unpackWitnesses s42StockWords [2053, 268302, 524805, 789518, 1050147]
def s42Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((((((((((((((((((761949 * 18446744073709551616 + 209442949439017006) * 18446744073709551616 + 9328093511574284311) * 18446744073709551616 + 4664046755787142155) * 18446744073709551616 + 11555395414748346885) * 18446744073709551616 + 15001069744228949250) * 18446744073709551616 + 16723906908967218561) * 18446744073709551616 + 7645759048746538466) * 18446744073709551616 + 12611618458763143856) * 18446744073709551616 + 6091861853500214544) * 18446744073709551616 + 2883781547839621732) * 18446744073709551616 + 10584185990096913698) * 18446744073709551616 + 1806021044263288972) * 18446744073709551616 + 315290461521100870) * 18446744073709551616 + 155463391602556962) * 18446744073709551616 + 76570540638868528) * 18446744073709551616 + 9332588863845498904) * 18446744073709551616 + 17743867908488451) * 18446744073709551616 + 16726158983688304173) * 18446744073709551616 + 10172270732642078176) * 18446744073709551616 + 6530789593980469249) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((202 * 18446744073709551616 + 7065623461611377824) * 18446744073709551616 + 603768002322385250) * 18446744073709551616 + 443112399534102844) * 18446744073709551616 + 6931688384777511693) * 18446744073709551616 + 17022584264790195294) * 18446744073709551616 + 10596332448546737414) * 18446744073709551616 + 2331792881911156480) * 18446744073709551616 + 9635799227250876432) * 18446744073709551616 + 6440795492884808141) * 18446744073709551616 + 10104052684400301134) * 18446744073709551616 + 37559593525792080) * 18446744073709551616 + 4347382686898213379) * 18446744073709551616 + 4976508735389514808) * 18446744073709551616 + 14727339379778191493) * 18446744073709551616 + 1379315981476897870) * 18446744073709551616 + 3694309818007471254) * 18446744073709551616 + 2327115006303586499) * 18446744073709551616 + 9563723973091697460) * 18446744073709551616 + 5315237696829326154) * 18446744073709551616 + 5273038494837713717) * 18446744073709551616 + 3635041607120668985) * 18446744073709551616 + 3224966991474672947) * 18446744073709551616 + 5490779285467972372) * 18446744073709551616 + 4684821340306997457) * 18446744073709551616 + 3461089721249575845) * 18446744073709551616 + 7068846155394921315) * 18446744073709551616 + 2248476755395678513) * 18446744073709551616 + 5388906128862352957) * 18446744073709551616 + 4639274084363022659) * 18446744073709551616 + 17305828146812033598) * 18446744073709551616 + 37108730413842960) * 18446744073709551616 + 627957770091018387) * 18446744073709551616 + 16976668129017182513) * 18446744073709551616 + 4220657928458809955) * 18446744073709551616 + 9450020082125313202) * 18446744073709551616 + 117973307524942671) * 18446744073709551616 + 4915049565703156578) * 18446744073709551616 + 6000518957804233514) * 18446744073709551616 + 3617113923942024218) * 18446744073709551616 + 8087955871151174703) * 18446744073709551616 + 131290596890411743) * 18446744073709551616 + 4942580481308106289) * 18446744073709551616 + 4805409152569610292) * 18446744073709551616 + 2883045314030600322) * 18446744073709551616 + 6864652154261023779) * 18446744073709551616 + 7062245915422319107) * 18446744073709551616 + 3035200069874359555) * 18446744073709551616 + 16267048149554667546) * 18446744073709551616 + 1856469897557009201) * 18446744073709551616 + 7362001526807994387) * 18446744073709551616 + 3688768168952676608) * 18446744073709551616 + 3679162379282615553) * 18446744073709551616 + 12736196286132816952) * 18446744073709551616 + 761891422097269432) * 18446744073709551616 + 2747619505589138311) * 18446744073709551616 + 3580505825799778400) * 18446744073709551616 + 3099886049893745408) * 18446744073709551616 + 17302839668265451551) 13 5 12 7 1 6
def s42Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 (((((((((((((((((((((((((((((13111436 * 18446744073709551616 + 8219511600982741600) * 18446744073709551616 + 16882618520276909166) * 18446744073709551616 + 147871745142567172) * 18446744073709551616 + 432460738172780866) * 18446744073709551616 + 14715604567862317388) * 18446744073709551616 + 11394443800507613389) * 18446744073709551616 + 1130862591970272901) * 18446744073709551616 + 3521976605834691110) * 18446744073709551616 + 7649589388860497937) * 18446744073709551616 + 1551211177730838536) * 18446744073709551616 + 189432728608588769) * 18446744073709551616 + 13864666860370365592) * 18446744073709551616 + 3572065004851439643) * 18446744073709551616 + 1009563881439103589) * 18446744073709551616 + 2396148270461419984) * 18446744073709551616 + 11533744832148222016) * 18446744073709551616 + 4469829918738358293) * 18446744073709551616 + 288899429246947585) * 18446744073709551616 + 16267061365236547788) * 18446744073709551616 + 15571641027572819508) * 18446744073709551616 + 869055645501892102) * 18446744073709551616 + 234452025831981667) * 18446744073709551616 + 3480251210991218944) * 18446744073709551616 + 2536375840007802896) * 18446744073709551616 + 1838034553935890438) * 18446744073709551616 + 13907247728305710464) * 18446744073709551616 + 5533808530458619936) * 18446744073709551616 + 6198087510545403919) * 18446744073709551616 + 144432122839961472) i
def s42Tags := dagTraceTags s42Mask 45 (dagTagBases s42StockWords (((84342728 * 18446744073709551616 + 8210224138403952538) * 18446744073709551616 + 10088892481041180632) * 18446744073709551616 + 8069352501578784816) (((2634479481 * 18446744073709551616 + 13020640277893141210) * 18446744073709551616 + 13784377024000665548) * 18446744073709551616 + 12105107745688771065) 45) 8 s42Data
def s42States := dagTrace s42Mask s42StockWords 8 s42Data
def s42Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 5, 0, 3, 4, 1, 6] 0 i.val)
def s42Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 5, 0, 3, 4, 1, 6] 0 i.val)
def s42MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [3, 16]), s42Move0Map, s42Move0Inverse)]
def s42Moves := dagMoves s42MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Autos : DagMovesOK s42Mask s42Goal 128 s42Moves := dagMovesOfCheck (by decide +kernel)
def s42Check := dagCheckNode s42Mask s42Goal s42Chart (dagKnownCloses s42Goal s42Cuts) 99 s42States s42Moves s42Links s42Sample s42Tags
def s42RootAt (token : Nat) : Bool :=
  let s := rootState s42StockWords 8 token
  !dagAllowedRoot s42Witnesses s.2.1 || dagLocal s42Mask s42Goal s42Chart (dagKnownCloses s42Goal s42Cuts) s ||
  dagRef 99 s42States s42Moves s42Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42RootBlock0 : treeBlock 0 32 s42RootAt = true := by decide +kernel
theorem s42Roots : dagCheckRoots s42Mask s42Goal s42Chart (dagKnownCloses s42Goal s42Cuts) s42Witnesses (dagRef 99 s42States s42Moves s42Links 0) s42StockWords 8 = true := s42RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block0 : treeBlock 0 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block16 : treeBlock 16 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block32 : treeBlock 32 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block48 : treeBlock 48 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block64 : treeBlock 64 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block80 : treeBlock 80 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block96 : treeBlock 96 3 s42Check = true := by decide +kernel
theorem s42Blocks : treeBlock 0 99 s42Check = true := (@treeBlock_merge 0 48 51 s42Check (@treeBlock_merge 0 16 32 s42Check s42Block0 (@treeBlock_merge 16 16 16 s42Check s42Block16 s42Block32)) (@treeBlock_merge 48 32 19 s42Check (@treeBlock_merge 48 16 16 s42Check s42Block48 s42Block64) (@treeBlock_merge 80 16 3 s42Check s42Block80 s42Block96)))
theorem s42Known : Known s42Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s17Stock) s1Stock) s41Stock) s40Stock) s33Stock) s39Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42StockWords s42Goal 9 := by
  apply lowerDag _ _ _ _ s42Autos _ _ _ s42Known _ s42Roots s42Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s42StockWords; decide +kernel
  · decide +kernel
  · simp only [s42Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s43Mask : Nat := (281470681808895 * 18446744073709551616 + 281470681808895)
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [0, 1, 2, 3, 5, 6]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 10, s43Goal)
def s43Witnesses := unpackWitnesses s43StockWords [2053, 268302, 524805, 789518, 1050147, 1312323]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43StockWords s43Goal 10 := by
  apply essentialLift (witnesses := s43Witnesses) (cut := s42Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s42StockWords) (by decide +kernel)
  · exact s42Stock
  · decide +kernel
def s44Mask : Nat := 0xffffffffffffffff
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [0, 1, 2, 3, 4, 5]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 10, s44Goal)
def s44Witnesses := unpackWitnesses s44StockWords [2053, 268302, 524805, 789518, 1049105, 1312291]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44StockWords s44Goal 10 := by
  apply essentialLift (witnesses := s44Witnesses) (cut := s42Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s42StockWords) (by decide +kernel)
  · exact s42Stock
  · decide +kernel
def s45Mask : Nat := (18446744069414584320 * 18446744073709551616 + 18446744069414584320)
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [0, 1, 2, 3, 4, 6]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45StockWords, 9, s45Goal)
def s45Witnesses := unpackWitnesses s45StockWords [17443, 279075, 541221, 803369, 1065521, 1332330]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45StockWords s45Goal 9 := by
  apply essentialLift (witnesses := s45Witnesses) (cut := s19Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s19StockWords) (by decide +kernel)
  · exact s19Stock
  · decide +kernel
def s46Mask : Nat := (4294967295 * 18446744073709551616 + 4294967295)
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [0, 1, 2, 3, 4, 6]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46StockWords, 9, s46Goal)
def s46Witnesses := unpackWitnesses s46StockWords [2053, 268302, 524805, 789518, 1049105, 1312323]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46StockWords s46Goal 9 := by
  apply essentialLift (witnesses := s46Witnesses) (cut := s24Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s24StockWords) (by decide +kernel)
  · exact s24Stock
  · decide +kernel
def s47Mask : Nat := (18446744073709551615 * 18446744073709551616 + 0)
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [0, 1, 2, 3, 4, 5]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 9, s47Goal)
def s47Witnesses := unpackWitnesses s47StockWords [33859, 295491, 557637, 819785, 1081937, 1346662]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47StockWords s47Goal 9 := by
  apply essentialLift (witnesses := s47Witnesses) (cut := s20Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s20StockWords) (by decide +kernel)
  · exact s20Stock
  · decide +kernel
def s48Mask : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [1, 2, 3, 4, 5, 6]
def s48Fact : (Nat × List Nat × Nat × Nat) := (s48Mask, s48StockWords, 7, s48Goal)
def s48Witnesses := unpackWitnesses s48StockWords [6158, 267278, 527374, 836722, 1051686, 1315914]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : Lower s48Mask s48StockWords s48Goal 7 := by
  apply essentialLift (witnesses := s48Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact s9Stock
  · decide +kernel
def s49Mask : Nat := (281470681743360 * 18446744073709551616 + 281470681743360)
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [0, 1, 2, 3, 6]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49StockWords, 8, s49Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : Lower s49Mask s49StockWords s49Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [10]) s19Stock (by decide +kernel)
def s50Mask : Nat := (93823560602965 * 18446744073709551616 + 93823560602965)
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50StockWords : List Nat := projectDAGStock s50Mask sBase [1, 2, 3, 5, 6]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50StockWords, 6, s50Goal)
def s50Witnesses := unpackWitnesses s50StockWords [6158, 267278, 527374, 789542, 1053770]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : Lower s50Mask s50StockWords s50Goal 6 := by
  apply essentialLift (witnesses := s50Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact s9Stock
  · decide +kernel
def s51Mask : Nat := (4919131752989213764 * 18446744073709551616 + 4919131752989213764)
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51StockWords : List Nat := projectDAGStock s51Mask sBase [2, 3, 4, 5, 6]
def s51Fact : (Nat × List Nat × Nat × Nat) := (s51Mask, s51StockWords, 6, s51Goal)
def s51Witnesses := unpackWitnesses s51StockWords [5134, 265230, 574578, 789542, 1053770]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : Lower s51Mask s51StockWords s51Goal 6 := by
  apply essentialLift (witnesses := s51Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact s9Stock
  · decide +kernel
def s52Mask : Nat := 0xffff000000000000ffff
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52StockWords : List Nat := projectDAGStock s52Mask sBase [0, 1, 2, 3, 6]
def s52Fact : (Nat × List Nat × Nat × Nat) := (s52Mask, s52StockWords, 7, s52Goal)
def s52Witnesses := unpackWitnesses s52StockWords [2053, 268302, 524805, 789518, 1050179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : Lower s52Mask s52StockWords s52Goal 7 := by
  apply essentialLift (witnesses := s52Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact s12Stock
  · decide +kernel
def s53Mask : Nat := (18446744069414584320 * 18446744073709551616 + 0)
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53StockWords : List Nat := projectDAGStock s53Mask sBase [0, 1, 2, 3, 4]
def s53Fact : (Nat × List Nat × Nat × Nat) := (s53Mask, s53StockWords, 7, s53Goal)
def s53Witnesses := unpackWitnesses s53StockWords [50275, 311907, 574053, 836201, 1098353]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : Lower s53Mask s53StockWords s53Goal 7 := by
  apply essentialLift (witnesses := s53Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s54Mask : Nat := (4294967295 * 18446744073709551616 + 0)
abbrev s54Goal : Nat := sGoal &&& s54Mask
abbrev s54StockWords : List Nat := projectDAGStock s54Mask sBase [0, 1, 2, 3, 4]
def s54Fact : (Nat × List Nat × Nat × Nat) := (s54Mask, s54StockWords, 7, s54Goal)
def s54Witnesses := unpackWitnesses s54StockWords [33859, 295491, 557637, 819785, 1081937]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : Lower s54Mask s54StockWords s54Goal 7 := by
  apply essentialLift (witnesses := s54Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact s12Stock
  · decide +kernel
def s55Mask : Nat := (4278255360 * 18446744073709551616 + 4278255360)
abbrev s55Goal : Nat := sGoal &&& s55Mask
abbrev s55StockWords : List Nat := projectDAGStock s55Mask sBase [0, 1, 2, 4, 6]
def s55Fact : (Nat × List Nat × Nat × Nat) := (s55Mask, s55StockWords, 6, s55Goal)
def s55Witnesses := unpackWitnesses s55StockWords [6157, 268302, 528909, 791065, 1053257]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : Lower s55Mask s55StockWords s55Goal 6 := by
  apply essentialLift (witnesses := s55Witnesses) (cut := s23Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s23StockWords) (by decide +kernel)
  · exact s23Stock
  · decide +kernel
def s56Mask : Nat := 0xff00ff00
abbrev s56Goal : Nat := sGoal &&& s56Mask
abbrev s56StockWords : List Nat := projectDAGStock s56Mask sBase [0, 1, 2, 4]
def s56Fact : (Nat × List Nat × Nat × Nat) := (s56Mask, s56StockWords, 5, s56Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Stock : Lower s56Mask s56StockWords s56Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [3, 14, 18, 1, 19, 13, 6]) s9Stock (by decide +kernel)
def s57Mask : Nat := (281470681808895 * 18446744073709551616 + 0)
abbrev s57Goal : Nat := sGoal &&& s57Mask
abbrev s57StockWords : List Nat := projectDAGStock s57Mask sBase [0, 1, 2, 3, 5]
def s57Fact : (Nat × List Nat × Nat × Nat) := (s57Mask, s57StockWords, 8, s57Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Stock : Lower s57Mask s57StockWords s57Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [20, 17, 0]) s19Stock (by decide +kernel)
def s58Mask : Nat := (18374966859414961920 * 18446744073709551616 + 18374966859414961920)
abbrev s58Goal : Nat := sGoal &&& s58Mask
abbrev s58StockWords : List Nat := projectDAGStock s58Mask sBase [0, 1, 2, 4, 5, 6]
def s58Fact : (Nat × List Nat × Nat × Nat) := (s58Mask, s58StockWords, 7, s58Goal)
def s58Witnesses := unpackWitnesses s58StockWords [6157, 268302, 528909, 791065, 1053225, 1315401]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Stock : Lower s58Mask s58StockWords s58Goal 7 := by
  apply essentialLift (witnesses := s58Witnesses) (cut := s11Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s11StockWords) (by decide +kernel)
  · exact s11Stock
  · decide +kernel
def s59Mask : Nat := 0xcccccccc
abbrev s59Goal : Nat := sGoal &&& s59Mask
abbrev s59StockWords : List Nat := projectDAGStock s59Mask sBase [0, 2, 3, 4]
def s59Fact : (Nat × List Nat × Nat × Nat) := (s59Mask, s59StockWords, 5, s59Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59Stock : Lower s59Mask s59StockWords s59Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [3, 11, 15, 14, 1, 19, 13, 6]) s9Stock (by decide +kernel)
def s60Mask : Nat := 0xffffffff
abbrev s60Goal : Nat := sGoal &&& s60Mask
abbrev s60StockWords : List Nat := projectDAGStock s60Mask sBase [0, 1, 2, 3, 4]
def s60Fact : (Nat × List Nat × Nat × Nat) := (s60Mask, s60StockWords, 6, s60Goal)
def s60Witnesses := unpackWitnesses s60StockWords [2053, 268302, 524805, 789518, 1049105]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Stock : Lower s60Mask s60StockWords s60Goal 6 := by
  apply essentialLift (witnesses := s60Witnesses) (cut := s59Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s59StockWords) (by decide +kernel)
  · exact s59Stock
  · decide +kernel
def s61Mask : Nat := (225176545447116 * 18446744073709551616 + 225176545447116)
abbrev s61Goal : Nat := sGoal &&& s61Mask
abbrev s61StockWords : List Nat := projectDAGStock s61Mask sBase [0, 2, 3, 5, 6]
def s61Fact : (Nat × List Nat × Nat × Nat) := (s61Mask, s61StockWords, 7, s61Goal)
def s61Witnesses := unpackWitnesses s61StockWords [3079, 263687, 527374, 788003, 1050179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Stock : Lower s61Mask s61StockWords s61Goal 7 := by
  apply essentialLift (witnesses := s61Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s62Mask : Nat := 0xff00ff00ff00ff00
abbrev s62Goal : Nat := sGoal &&& s62Mask
abbrev s62StockWords : List Nat := projectDAGStock s62Mask sBase [0, 1, 2, 4, 5]
def s62Fact : (Nat × List Nat × Nat × Nat) := (s62Mask, s62StockWords, 6, s62Goal)
def s62Witnesses := unpackWitnesses s62StockWords [6157, 268302, 528909, 791065, 1053225]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Stock : Lower s62Mask s62StockWords s62Goal 6 := by
  apply essentialLift (witnesses := s62Witnesses) (cut := s41Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s41StockWords) (by decide +kernel)
  · exact s41Stock
  · decide +kernel
def s63Mask : Nat := (280375465148160 * 18446744073709551616 + 280375465148160)
abbrev s63Goal : Nat := sGoal &&& s63Mask
abbrev s63StockWords : List Nat := projectDAGStock s63Mask sBase [0, 1, 2, 5, 6]
def s63Fact : (Nat × List Nat × Nat × Nat) := (s63Mask, s63StockWords, 6, s63Goal)
def s63Witnesses := unpackWitnesses s63StockWords [6157, 268302, 528909, 791081, 1053257]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Stock : Lower s63Mask s63StockWords s63Goal 6 := by
  apply essentialLift (witnesses := s63Witnesses) (cut := s11Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s11StockWords) (by decide +kernel)
  · exact s11Stock
  · decide +kernel
def s64Mask : Nat := 0xcccccccccccccccc
abbrev s64Goal : Nat := sGoal &&& s64Mask
abbrev s64StockWords : List Nat := projectDAGStock s64Mask sBase [0, 2, 3, 4, 5]
def s64Fact : (Nat × List Nat × Nat × Nat) := (s64Mask, s64StockWords, 7, s64Goal)
def s64Witnesses := unpackWitnesses s64StockWords [3079, 263687, 527374, 787987, 1050147]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Stock : Lower s64Mask s64StockWords s64Goal 7 := by
  apply essentialLift (witnesses := s64Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s65Mask : Nat := (3435973836 * 18446744073709551616 + 3435973836)
abbrev s65Goal : Nat := sGoal &&& s65Mask
abbrev s65StockWords : List Nat := projectDAGStock s65Mask sBase [0, 2, 3, 4, 6]
def s65Fact : (Nat × List Nat × Nat × Nat) := (s65Mask, s65StockWords, 6, s65Goal)
def s65Witnesses := unpackWitnesses s65StockWords [3079, 263687, 527374, 787987, 1050179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Stock : Lower s65Mask s65StockWords s65Goal 6 := by
  apply essentialLift (witnesses := s65Witnesses) (cut := s22Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s22StockWords) (by decide +kernel)
  · exact s22Stock
  · decide +kernel
def s66Mask : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
abbrev s66Goal : Nat := sGoal &&& s66Mask
abbrev s66StockWords : List Nat := projectDAGStock s66Mask sBase [0, 1, 2, 3, 4, 5, 6]
def s66Cuts : List (Nat × List Nat × Nat × Nat) := [s28Fact, s37Fact, s38Fact, s43Fact, s44Fact, s45Fact, s46Fact, s42Fact, s47Fact, s48Fact, s49Fact, s50Fact, s51Fact, s52Fact, s9Fact, s53Fact, s54Fact, s55Fact, s56Fact, s57Fact, s31Fact, s58Fact, s24Fact, s60Fact, s61Fact, s62Fact, s63Fact, s64Fact, s59Fact, s65Fact]
def s66Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s66Sample : (Nat × Nat) := ((((((((((((((((((180216690576988294 * 18446744073709551616 + 221099421528567832) * 18446744073709551616 + 10522964554200518712) * 18446744073709551616 + 875390747208171682) * 18446744073709551616 + 5776117632684952678) * 18446744073709551616 + 1419012923619836487) * 18446744073709551616 + 14097095146134911128) * 18446744073709551616 + 5396828758449224733) * 18446744073709551616 + 10270392710154476652) * 18446744073709551616 + 2634682488532791366) * 18446744073709551616 + 2378887471948654628) * 18446744073709551616 + 11262441764000457112) * 18446744073709551616 + 16738297792057189906) * 18446744073709551616 + 12202587175041010597) * 18446744073709551616 + 14065120918264907852) * 18446744073709551616 + 14276455916392549774) * 18446744073709551616 + 10251076006150806031) * 18446744073709551616 + 469890184750883922), 64)
def s66Witnesses := unpackWitnesses s66StockWords [2053, 268302, 524805, 789518, 1049105, 1312291, 1574467]
def s66Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((2575341952 * 18446744073709551616 + 11061009462432143744) * 18446744073709551616 + 11061009462432143744) * 18446744073709551616 + 11061009462432143744) * 18446744073709551616 + 11061009462432143744) * 18446744073709551616 + 11061009462432143744) * 18446744073709551616 + 11052283467566979392) * 18446744073709551616 + 11025542932456315073) * 18446744073709551616 + 11006965442257393856) * 18446744073709551616 + 11006965442255362208) * 18446744073709551616 + 10997958105559570560) * 18446744073709551616 + 10980224907146729568) * 18446744073709551616 + 10979943432167987264) * 18446744073709551616 + 10970936095474227264) * 18446744073709551616 + 10953484105741866881) * 18446744073709551616 + 10916892075297445697) * 18446744073709551616 + 10898877401907894080) * 18446744073709551616 + 10898877268761810720) * 18446744073709551616 + 10889870065212102432) * 18446744073709551616 + 10881144203493021440) * 18446744073709551616 + 10880862728516310784) * 18446744073709551616 + 10872136866793166434) * 18446744073709551616 + 10835826045031257600) * 18446744073709551616 + 10800078173228864960) * 18446744073709551616 + 10790789361556362656) * 18446744073709551616 + 10781782024862602625) * 18446744073709551616 + 10764048826447730016) * 18446744073709551616 + 10763767351471019360) * 18446744073709551616 + 10763767351471019329) * 18446744073709551616 + 10754760014775227712) * 18446744073709551616 + 10754760014775227712) * 18446744073709551616 + 10754760014775227712) * 18446744073709551616 + 10754760014775227712) * 18446744073709551616 + 10754760014773196033) * 18446744073709551616 + 10736745341381612737) * 18446744073709551616 + 10718730667992061120) * 18446744073709551616 + 10718730667987997824) * 18446744073709551616 + 10700715595162227713) * 18446744073709551616 + 10664686514669196224) * 18446744073709551616 + 10646671974425727936) * 18446744073709551616 + 10646671974425727936) * 18446744073709551616 + 10646671974423696257) * 18446744073709551616 + 10611205577595982656) * 18446744073709551616 + 10610642627640529665) * 18446744073709551616 + 10575176230812816064) * 18446744073709551616 + 10574613280859394752) * 18446744073709551616 + 10574613280859394752) * 18446744073709551616 + 10574613280859394752) * 18446744073709551616 + 10574613280859394752) * 18446744073709551616 + 10574613280859394752) * 18446744073709551616 + 10574613280859394752) * 18446744073709551616 + 10565887419136250464) * 18446744073709551616 + 10530139547329794435) * 18446744073709551616 + 10467087657878982786) * 18446744073709551616 + 10395028431728316193) * 18446744073709551616 + 10295948793239211618) * 18446744073709551616 + 10259356230212488611) * 18446744073709551616 + 10205312076889623746) * 18446744073709551616 + 10142260720017050562) * 18446744073709551616 + 10052750303018650369) * 18446744073709551616 + 9989980554266839553) * 18446744073709551616 + 9935373850430835042) * 18446744073709551616 + 9899063028670957825) * 18446744073709551616 + 9854589161997305920) * 18446744073709551616 + 9783093018950207233) * 18446744073709551616 + 9727923498306864801) * 18446744073709551616 + 9683449365339014497) * 18446744073709551616 + 9584650402954183745) * 18446744073709551616 + 9521036096132252514) * 18446744073709551616 + 9423081558681616871) * 18446744073709551616 + 9349896698916274529) * 18446744073709551616 + 9305141756706193510) * 18446744073709551616 + 9250534786578022403) * 18446744073709551616 + 9223512243900219075) * 18446744073709551616 + 9089809967789210887) * 18446744073709551616 + 8981158578048039874) * 18446744073709551616 + 8873633887092242983) * 18446744073709551616 + 8773989834044831970) * 18446744073709551616 + 8692642595100194912) * 18446744073709551616 + 8647887386597947328) * 18446744073709551616 + 8594125107690043168) * 18446744073709551616 + 8583991871087408834) * 18446744073709551616 + 8539518137563903616) * 18446744073709551616 + 8538954788170200576) * 18446744073709551616 + 8502925441385002305) * 18446744073709551616 + 8440155825783338176) * 18446744073709551616 + 8360497170402734976) * 18446744073709551616 + 8322778441181065921) * 18446744073709551616 + 8268734953590649442) * 18446744073709551616 + 8215535358343999905) * 18446744073709551616 + 8187668790176346337) * 18446744073709551616 + 8124898908286578753) * 18446744073709551616 + 8088588086526701536) * 18446744073709551616 + 8052840081572130561) * 18446744073709551616 + 7989788857847672385) * 18446744073709551616 + 7935744438230609121) * 18446744073709551616 + 7836663601434880898) * 18446744073709551616 + 7737583563511589508) * 18446744073709551616 + 7569540524183480513) * 18446744073709551616 + 7548148151073401024) * 18446744073709551616 + 7539422023060121633) * 18446744073709551616 + 7494385472729278339) * 18446744073709551616 + 7458074784113452865) * 18446744073709551616 + 7431334115856705217) * 18446744073709551616 + 7395304502783403522) * 18446744073709551616 + 7341260882038777184) * 18446744073709551616 + 7296224065419830435) * 18446744073709551616 + 7242180045241017282) * 18446744073709551616 + 7179128555230487361) * 18446744073709551616 + 7134373346728239808) * 18446744073709551616 + 7115795989673370148) * 18446744073709551616 + 7053307449604071682) * 18446744073709551616 + 6972241286201958465) * 18446744073709551616 + 6900745675735129953) * 18446744073709551616 + 6855146042302750401) * 18446744073709551616 + 6783931773666549154) * 18446744073709551616 + 6746495185145912673) * 18446744073709551616 + 6728480378606214400) * 18446744073709551616 + 6675280916509711488) * 18446744073709551616 + 6665429021727546117) * 18446744073709551616 + 6522437135069567330) * 18446744073709551616 + 6405341891168327587) * 18446744073709551616 + 6287964905983988870) * 18446744073709551616 + 6062781621747471011) * 18446744073709551616 + 5918945443301380227) * 18446744073709551616 + 5748368862890708453) * 18446744073709551616 + 5594118239153376165) * 18446744073709551616 + 5431985912347118114) * 18446744073709551616 + 5288994691411429411) * 18446744073709551616 + 5171055688290157989) * 18446744073709551616 + 4973455500049269253) * 18446744073709551616 + 4712243801046073378) * 18446744073709551616 + 4577133617454988675) * 18446744073709551616 + 4396703278202763078) * 18446744073709551616 + 3885256476566565508) * 18446744073709551616 + 3516800895849803178) * 18446744073709551616 + 3165515164158274054) * 18446744073709551616 + 2991561283461261378) * 18446744073709551616 + 2848006446827513089) * 18446744073709551616 + 2648718473903153734) * 18446744073709551616 + 2415653619711286918) * 18446744073709551616 + 2171611769727228933) * 18446744073709551616 + 1947835194637752517) * 18446744073709551616 + 1704919111400232105) * 18446744073709551616 + 1425128857025384775) * 18446744073709551616 + 1181930233646550278) * 18446744073709551616 + 875680652843550421) * 18446744073709551616 + 268247907666165761) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1233141833 * 18446744073709551616 + 2323936448346660872) * 18446744073709551616 + 5269255859687147890) * 18446744073709551616 + 5785229242799428681) * 18446744073709551616 + 2323937698735777312) * 18446744073709551616 + 5243118266048858307) * 18446744073709551616 + 6361565715918706760) * 18446744073709551616 + 12848849452760860992) * 18446744073709551616 + 5171856716484331430) * 18446744073709551616 + 2326218146286929992) * 18446744073709551616 + 5492218911510716424) * 18446744073709551616 + 5201451171457550345) * 18446744073709551616 + 4631674196116841543) * 18446744073709551616 + 16151112242476540708) * 18446744073709551616 + 5172749517678462930) * 18446744073709551616 + 5784666022238900295) * 18446744073709551616 + 12629297471127269188) * 18446744073709551616 + 5153041870187677513) * 18446744073709551616 + 4631716097825067079) * 18446744073709551616 + 3405925310372701760) * 18446744073709551616 + 5121243991865832291) * 18446744073709551616 + 1461072970876192838) * 18446744073709551616 + 11970633642948290860) * 18446744073709551616 + 4306307961830327750) * 18446744073709551616 + 2322625990228320315) * 18446744073709551616 + 9225700292123386644) * 18446744073709551616 + 5071095263584863785) * 18446744073709551616 + 3187211565575784518) * 18446744073709551616 + 21469018347393626) * 18446744073709551616 + 5021317070693090656) * 18446744073709551616 + 5567927167685247301) * 18446744073709551616 + 18070512999270701) * 18446744073709551616 + 3668512003001758377) * 18446744073709551616 + 3189927462184358980) * 18446744073709551616 + 17460520227408872992) * 18446744073709551616 + 4955683919137946211) * 18446744073709551616 + 1460526771438045498) * 18446744073709551616 + 4833563506181285408) * 18446744073709551616 + 4929569371856848041) * 18446744073709551616 + 6144151430313156676) * 18446744073709551616 + 13068395561579987032) * 18446744073709551616 + 4932950414574765091) * 18446744073709551616 + 4699966993577753924) * 18446744073709551616 + 2527708925234864972) * 18446744073709551616 + 4839447944674231203) * 18446744073709551616 + 2757262129206676547) * 18446744073709551616 + 17460530248474145360) * 18446744073709551616 + 4856653101215791488) * 18446744073709551616 + 595438564479600707) * 18446744073709551616 + 5053101742175244880) * 18446744073709551616 + 4842020755759711026) * 18446744073709551616 + 5783466622473745474) * 18446744073709551616 + 13846379216154756685) * 18446744073709551616 + 4559415496128084073) * 18446744073709551616 + 3188942493110914108) * 18446744073709551616 + 9664792846581736256) * 18446744073709551616 + 4413585072012148899) * 18446744073709551616 + 4630442949143117890) * 18446744073709551616 + 11989781239855989580) * 18446744073709551616 + 4756716286688117344) * 18446744073709551616 + 4630228355390649410) * 18446744073709551616 + 10762550190872191028) * 18446744073709551616 + 4779828018803130901) * 18446744073709551616 + 6647841143067259967) * 18446744073709551616 + 11763472046556828240) * 18446744073709551616 + 4054106362497483183) * 18446744073709551616 + 5638977565904341057) * 18446744073709551616 + 10762548743333479968) * 18446744073709551616 + 4639651258676035989) * 18446744073709551616 + 6647720213987935287) * 18446744073709551616 + 16582324898316133198) * 18446744073709551616 + 4378365525701443954) * 18446744073709551616 + 5782849813603570753) * 18446744073709551616 + 3191996881001583964) * 18446744073709551616 + 4679891202076852355) * 18446744073709551616 + 6503236680900887104) * 18446744073709551616 + 12629290212950261768) * 18446744073709551616 + 4644720021878947881) * 18446744073709551616 + 3186191218681862207) * 18446744073709551616 + 16158985557546873424) * 18446744073709551616 + 4579120955383365458) * 18446744073709551616 + 5782177960398376761) * 18446744073709551616 + 222144792744124424) * 18446744073709551616 + 3982048757722136335) * 18446744073709551616 + 4917451647575347005) * 18446744073709551616 + 2540937162731758356) * 18446744073709551616 + 4551249429762160384) * 18446744073709551616 + 594210461621960510) * 18446744073709551616 + 880514076075540488) * 18446744073709551616 + 4531545049515179727) * 18446744073709551616 + 4917553945117278269) * 18446744073709551616 + 9245105533582991368) * 18446744073709551616 + 4499747206244613676) * 18446744073709551616 + 4845323684791144253) * 18446744073709551616 + 7152627717215481668) * 18446744073709551616 + 4452138328884002229) * 18446744073709551616 + 6646619521185033272) * 18446744073709551616 + 11531534192449761872) * 18446744073709551616 + 4398095151177413635) * 18446744073709551616 + 3475871043013521468) * 18446744073709551616 + 17680073111136092184) * 18446744073709551616 + 4374504026954611893) * 18446744073709551616 + 6646348023400189500) * 18446744073709551616 + 2532496964574802512) * 18446744073709551616 + 4347482428907994115) * 18446744073709551616 + 2032425409320859704) * 18446744073709551616 + 9886021883004707612) * 18446744073709551616 + 4245830363637757030) * 18446744073709551616 + 3619704601615476795) * 18446744073709551616 + 11753334561830561320) * 18446744073709551616 + 4144239891472989141) * 18446744073709551616 + 6646101775731346747) * 18446744073709551616 + 8017596485425907261) * 18446744073709551616 + 4266417630834604585) * 18446744073709551616 + 6501448909281647674) * 18446744073709551616 + 17460520116914039118) * 18446744073709551616 + 3856856145969820736) * 18446744073709551616 + 2610617003371012154) * 18446744073709551616 + 15154677218194833433) * 18446744073709551616 + 4219666391874417696) * 18446744073709551616 + 2610511450248454202) * 18446744073709551616 + 8456698260071194649) * 18446744073709551616 + 4194360032300907029) * 18446744073709551616 + 6645592693229702201) * 18446744073709551616 + 14496024889136883288) * 18446744073709551616 + 4153185500897491270) * 18446744073709551616 + 5276290358224044345) * 18446744073709551616 + 9461000015640613456) * 18446744073709551616 + 4121444814846440451) * 18446744073709551616 + 3474780327478767672) * 18446744073709551616 + 14065929809791882588) * 18446744073709551616 + 4103430415213803683) * 18446744073709551616 + 5635058769031683128) * 18446744073709551616 + 450702487456121637) * 18446744073709551616 + 3991091106786850965) * 18446744073709551616 + 6645186939052248631) * 18446744073709551616 + 16591603139635110693) * 18446744073709551616 + 4045147495329970290) * 18446744073709551616 + 5780060335264445495) * 18446744073709551616 + 11760086453155540046) * 18446744073709551616 + 4041237635993188291) * 18446744073709551616 + 6500844143467712567) * 18446744073709551616 + 8020690274973331268) * 18446744073709551616 + 3966619274976966345) * 18446744073709551616 + 5707935683881549622) * 18446744073709551616 + 7581588147267747853) * 18446744073709551616 + 3892047093990438368) * 18446744073709551616 + 4626962908769688630) * 18446744073709551616 + 1539164422804981324) * 18446744073709551616 + 3878250420472722822) * 18446744073709551616 + 2320870314704261173) * 18446744073709551616 + 10542985492762528048) * 18446744073709551616 + 3812631564917945638) * 18446744073709551616 + 6067779558721081396) * 18446744073709551616 + 14282098134400370213) * 18446744073709551616 + 3793825515066635378) * 18446744073709551616 + 5779215794298900020) * 18446744073709551616 + 8237141195327022676) * 18446744073709551616 + 3753007242661606339) * 18446744073709551616 + 3761526156769251379) * 18446744073709551616 + 7139385048342511629) * 18446744073709551616 + 3685668738802791177) * 18446744073709551616 + 3184864262508390194) * 18446744073709551616 + 14276466520936711719) * 18446744073709551616 + 3612829402785461077) * 18446744073709551616 + 6643674015258005554) * 18446744073709551616 + 454636952561591125) * 18446744073709551616 + 3585777017928037106) * 18446744073709551616 + 5778873979307970353) * 18446744073709551616 + 451260201995182909) * 18446744073709551616 + 3652212802317136518) * 18446744073709551616 + 6139081530532843570) * 18446744073709551616 + 8017588514284774985) * 18446744073709551616 + 3604603948247888469) * 18446744073709551616 + 6643431070418426929) * 18446744073709551616 + 16801858625465337376) * 18446744073709551616 + 3577582351119299061) * 18446744073709551616 + 6643322210170654001) * 18446744073709551616 + 10323430410783126876) * 18446744073709551616 + 3549703132626366726) * 18446744073709551616 + 2319690603074572336) * 18446744073709551616 + 13068373984736755808) * 18446744073709551616 + 3509812848288084067) * 18446744073709551616 + 5634164006948327472) * 18446744073709551616 + 4833541214394384401) * 18446744073709551616 + 3026433383904908288) * 18446744073709551616 + 589872909452189728) * 18446744073709551616 + 11751063507644178440) * 18446744073709551616 + 3344252756765909062) * 18446744073709551616 + 2383466469326924841) * 18446744073709551616 + 14278416491737228832) * 18446744073709551616 + 3440768944448279424) * 18446744073709551616 + 589450520647898158) * 18446744073709551616 + 660949038914315809) * 18446744073709551616 + 1388832923525652355) * 18446744073709551616 + 1518596068959343919) * 18446744073709551616 + 6922348599574724616) * 18446744073709551616 + 3404740144208089824) * 18446744073709551616 + 589728684192240914) * 18446744073709551616 + 14056907617023483957) * 18446744073709551616 + 2233795390774718357) * 18446744073709551616 + 6642653707061120303) * 18446744073709551616 + 3405898922142139970) * 18446744073709551616 + 3379455841489989286) * 18446744073709551616 + 2317876352748882206) * 18446744073709551616 + 13837360923618988624) * 18446744073709551616 + 3244367635827859078) * 18446744073709551616 + 2383079441237759262) * 18446744073709551616 + 7139632863576487260) * 18446744073709551616 + 2181467431340355154) * 18446744073709551616 + 5777572157458894634) * 18446744073709551616 + 5062923555206989344) * 18446744073709551616 + 3324581343179117027) * 18446744073709551616 + 1454116515170631453) * 18446744073709551616 + 16582554845595952725) * 18446744073709551616 + 3280344741251325379) * 18446744073709551616 + 1521481187442446381) * 18446744073709551616 + 14057191990347276297) * 18446744073709551616 + 2107693617379548547) * 18446744073709551616 + 1521410818689094957) * 18446744073709551616 + 441401843301049115) * 18446744073709551616 + 2090537864769318261) * 18446744073709551616 + 6642038783671997484) * 18446744073709551616 + 9243951458705768456) * 18446744073709551616 + 3248604051930946755) * 18446744073709551616 + 1521199712448359468) * 18446744073709551616 + 11986657264503899681) * 18446744073709551616 + 2010329660393266118) * 18446744073709551616 + 2318497684426540076) * 18446744073709551616 + 7371578565393662808) * 18446744073709551616 + 3171451322387672198) * 18446744073709551616 + 5272701551841055788) * 18446744073709551616 + 2330661473777098817) * 18446744073709551616 + 2963385167743884160) * 18446744073709551616 + 588849036172199979) * 18446744073709551616 + 17460785412580222539) * 18446744073709551616 + 3064217042386168067) * 18446744073709551616 + 1953228621323899947) * 18446744073709551616 + 17680030702360056400) * 18446744073709551616 + 3118262436400999328) * 18446744073709551616 + 5416563994232101419) * 18446744073709551616 + 5931288139882234700) * 18446744073709551616 + 3090384321661442816) * 18446744073709551616 + 588482108781121578) * 18446744073709551616 + 7139360858801066576) * 18446744073709551616 + 3039723155231091189) * 18446744073709551616 + 6713131311380716329) * 18446744073709551616 + 5068549206451029536) * 18446744073709551616 + 2937291612072912707) * 18446744073709551616 + 4694091391855432994) * 18446744073709551616 + 2527673753948258400) * 18446744073709551616 + 2819311798156796416) * 18446744073709551616 + 588274352341262375) * 18446744073709551616 + 234508801735254804) * 18446744073709551616 + 3014416859749427590) * 18446744073709551616 + 6568788468313760025) * 18446744073709551616 + 11970612766502806351) * 18446744073709551616 + 2856212517611447395) * 18446744073709551616 + 4621435478791623705) * 18446744073709551616 + 9445218025183076416) * 18446744073709551616 + 2792290198781960608) * 18446744073709551616 + 588197283441811494) * 18446744073709551616 + 11763723435486839572) * 18446744073709551616 + 2995544776416437696) * 18446744073709551616 + 3828974700837472297) * 18446744073709551616 + 8676213557532401717) * 18446744073709551616 + 2531080307995060568) * 18446744073709551616 + 7505569166980562985) * 18446744073709551616 + 1539143518996984400) * 18446744073709551616 + 1820320825685124448) * 18446744073709551616 + 3756705811713779737) * 18446744073709551616 + 2527689822293016629) * 18446744073709551616 + 2675195500902754488) * 18446744073709551616 + 7505393193614262312) * 18446744073709551616 + 6945720781932863552) * 18446744073709551616 + 2882361107741943759) * 18446744073709551616 + 6495563077184016423) * 18446744073709551616 + 10323419591960231944) * 18446744073709551616 + 2834272863917909778) * 18446744073709551616 + 5847627592249593638) * 18446744073709551616 + 12629261639320235087) * 18446744073709551616 + 2759663298994710028) * 18446744073709551616 + 4117957160196070181) * 18446744073709551616 + 11767651714917040219) * 18446744073709551616 + 2693251693206775072) * 18446744073709551616 + 5630907227542929954) * 18446744073709551616 + 4613978303947386703) * 18446744073709551616 + 2634400329822905420) * 18446744073709551616 + 4838040519337135907) * 18446744073709551616 + 16808317581531523383) * 18446744073709551616 + 2560627493248443200) * 18446744073709551616 + 5702437025903296290) * 18446744073709551616 + 16156410913108836360) * 18446744073709551616 + 2510871290539942531) * 18446744073709551616 + 7359553979849850900) * 18446744073709551616 + 6927699739377013339) * 18446744073709551616 + 2446106753319838127) * 18446744073709551616 + 5701996126008466209) * 18446744073709551616 + 4850131746284437570) * 18446744073709551616 + 2368921030658695221) * 18446744073709551616 + 6638175383034866717) * 18446744073709551616 + 457991287910188631) * 18446744073709551616 + 2010388956124224006) * 18446744073709551616 + 2745088400156743446) * 18446744073709551616 + 2533016831004821089) * 18446744073709551616 + 2262576257711480995) * 18446744073709551616 + 6924815603412787488) * 18446744073709551616 + 6944577289788407834) * 18446744073709551616 + 2330727286450166214) * 18446744073709551616 + 2744138194608282655) * 18446744073709551616 + 12848802899070666331) * 18446744073709551616 + 2118479747914603302) * 18446744073709551616 + 5627958186845021720) * 18446744073709551616 + 11771027628920070990) * 18446744073709551616 + 1586154464965173254) * 18446744073709551616 + 6133698497352179743) * 18446744073709551616 + 16380745795523035221) * 18446744073709551616 + 1738469810172993458) * 18446744073709551616 + 5773378649913371675) * 18446744073709551616 + 14288260694302786379) * 18446744073709551616 + 1496081418359938933) * 18446744073709551616 + 7358690858875637791) * 18446744073709551616 + 454330313420497693) * 18446744073709551616 + 2216646325100748448) * 18446744073709551616 + 2026221105243642654) * 18446744073709551616 + 5931555385664999247) * 18446744073709551616 + 2157017640132615462) * 18446744073709551616 + 6493282805842595355) * 18446744073709551616 + 11982419197387334475) * 18446744073709551616 + 1613205787378720166) * 18446744073709551616 + 6997896868443396628) * 18446744073709551616 + 11536565759184290645) * 18446744073709551616 + 2099543935470738712) * 18446744073709551616 + 7502124332521758748) * 18446744073709551616 + 2542310865153327130) * 18446744073709551616 + 2068660881378057315) * 18446744073709551616 + 1447274026402080796) * 18446744073709551616 + 2762989172281832796) * 18446744073709551616 + 2003895244745087875) * 18446744073709551616 + 6348777235286416406) * 18446744073709551616 + 4629730319843132235) * 18446744073709551616 + 1937459449850763200) * 18446744073709551616 + 5410828889762588698) * 18446744073709551616 + 10762506236610627162) * 18446744073709551616 + 1883419525427501589) * 18446744073709551616 + 6636601998996295961) * 18446744073709551616 + 12848797840186109764) * 18446744073709551616 + 1820398837912508675) * 18446744073709551616 + 4762806423132517399) * 18446744073709551616 + 11550349446681768528) * 18446744073709551616 + 1772280903516035192) * 18446744073709551616 + 7500839076366539032) * 18446744073709551616 + 1319580981054129742) * 18446744073709551616 + 1704091391436003075) * 18446744073709551616 + 5626547509093486103) * 18446744073709551616 + 6150816631247798358) * 18446744073709551616 + 1653472072095700643) * 18446744073709551616 + 5410656300724065302) * 18446744073709551616 + 4626628623713310044) * 18446744073709551616 + 1578060963148076454) * 18446744073709551616 + 2600128765626768405) * 18446744073709551616 + 5934360239843643984) * 18446744073709551616 + 1508511350987691171) * 18446744073709551616 + 6563014932653349140) * 18446744073709551616 + 4632818770460791377) * 18446744073709551616 + 1419284875752182374) * 18446744073709551616 + 2310702090680486671) * 18446744073709551616 + 2529637620243432253) * 18446744073709551616 + 1315917591722922144) * 18446744073709551616 + 4399735425721523218) * 18446744073709551616 + 2747212141270643280) * 18446744073709551616 + 1391405654083637667) * 18446744073709551616 + 5697021930796948243) * 18446744073709551616 + 9460113259459896084) * 18446744073709551616 + 1396196219704643232) * 18446744073709551616 + 1086299088917774097) * 18446744073709551616 + 14276428837210194715) * 18446744073709551616 + 1384113697468322543) * 18446744073709551616 + 5553729181778657809) * 18446744073709551616 + 21690754201190417) * 18446744073709551616 + 1329212879597933103) * 18446744073709551616 + 4977057323230708497) * 18446744073709551616 + 14715530900659036995) * 18446744073709551616 + 1171849663368073647) * 18446744073709551616 + 4904845870570345489) * 18446744073709551616 + 6150810034328634173) * 18446744073709551616 + 1216838383813071061) * 18446744073709551616 + 6633998351011368208) * 18446744073709551616 + 8017551129998009165) * 18446744073709551616 + 1099796463079854080) * 18446744073709551616 + 4760289756830452495) * 18446744073709551616 + 11766515507775103764) * 18446744073709551616 + 1098960837770219282) * 18446744073709551616 + 6561448137080328206) * 18446744073709551616 + 12632331488282436427) * 18446744073709551616 + 1026903239083298258) * 18446744073709551616 + 5840520348657142540) * 18446744073709551616 + 7358894174840218443) * 18446744073709551616 + 649392486591300483) * 18446744073709551616 + 1445096194257927436) * 18446744073709551616 + 4833503557225865231) * 18446744073709551616 + 468384271347224021) * 18446744073709551616 + 6632718270237711110) * 18446744073709551616 + 7139616370899923536) * 18446744073709551616 + 959060064086264739) * 18446744073709551616 + 5695403449578101510) * 18446744073709551616 + 4833773224247264073) * 18446744073709551616 + 928653069432130912) * 18446744073709551616 + 5262596966598052099) * 18446744073709551616 + 2266433908950591) * 18446744073709551616 + 848400810403367011) * 18446744073709551616 + 1947247277661950989) * 18446744073709551616 + 3844962554338930509) * 18446744073709551616 + 923031269703551392) * 18446744073709551616 + 4831377310863067394) * 18446744073709551616 + 13837323540204638031) * 18446744073709551616 + 877996370458577900) * 18446744073709551616 + 4831179566366281483) * 18446744073709551616 + 235043301806916407) * 18446744073709551616 + 415198691718335407) * 18446744073709551616 + 4903157020609418248) * 18446744073709551616 + 4615914327982309384) * 18446744073709551616 + 816660110343998211) * 18446744073709551616 + 1444107630143344389) * 18446744073709551616 + 6920068075002459484) * 18446744073709551616 + 778916073085864579) * 18446744073709551616 + 5551006786515049221) * 18446744073709551616 + 2527932276617666648) * 18446744073709551616 + 738662950449973775) * 18446744073709551616 + 5407115907431351305) * 18446744073709551616 + 11766508910738498365) * 18446744073709551616 + 667399199210014688) * 18446744073709551616 + 1082236139814782985) * 18446744073709551616 + 1539115009656279633) * 18446744073709551616 + 626651295852202095) * 18446744073709551616 + 4902242252650401544) * 18446744073709551616 + 237292078030430997) * 18446744073709551616 + 325125621625325472) * 18446744073709551616 + 5694661313567933191) * 18446744073709551616 + 4630271201800290356) * 18446744073709551616 + 495405883606959797) * 18446744073709551616 + 6631148420997468422) * 18446744073709551616 + 5931247509505969988) * 18446744073709551616 + 425109703003997603) * 18446744073709551616 + 6558792854995685125) * 18446744073709551616 + 4849819497865216842) * 18446744073709551616 + 352198883599844515) * 18446744073709551616 + 1946825086696708868) * 18446744073709551616 + 4633927078331547715) * 18446744073709551616 + 279295760772301728) * 18446744073709551616 + 1874502742268923651) * 18446744073709551616 + 5711975203928738883) * 18446744073709551616 + 210604867096347299) * 18446744073709551616 + 1441855907542614786) * 18446744073709551616 + 4629421279345246223) * 18446744073709551616 + 140262507105157551) * 18446744073709551616 + 4972412985838158593) * 18446744073709551616 + 5492140996470833940) * 18446744073709551616 + 63137259427397792) * 18446744073709551616 + 4539769398107311872) * 18446744073709551616 + 4614219430790955135) 16 5 13 10 1 6
def s66Data : (Nat → Nat × Nat) := fun i => decodeNode 10 23 (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((69314619461 * 18446744073709551616 + 2527795651242006742) * 18446744073709551616 + 1671121537262441034) * 18446744073709551616 + 1189601350779551500) * 18446744073709551616 + 4070513580592923117) * 18446744073709551616 + 82112786903722125) * 18446744073709551616 + 13894197919390020176) * 18446744073709551616 + 7628685262008196986) * 18446744073709551616 + 2539575017872821241) * 18446744073709551616 + 10761281023254733918) * 18446744073709551616 + 10561147289738914530) * 18446744073709551616 + 17088246716474045393) * 18446744073709551616 + 1684388792628305280) * 18446744073709551616 + 9420124151371432669) * 18446744073709551616 + 6180533717386758166) * 18446744073709551616 + 6534209051542717992) * 18446744073709551616 + 12754529901944683012) * 18446744073709551616 + 11922798474142225814) * 18446744073709551616 + 2029736193295687849) * 18446744073709551616 + 72428136479982213) * 18446744073709551616 + 5092315731011579942) * 18446744073709551616 + 2915337835016921429) * 18446744073709551616 + 8160806621902341365) * 18446744073709551616 + 9730560632063338534) * 18446744073709551616 + 14291132285588198769) * 18446744073709551616 + 3500003213346914792) * 18446744073709551616 + 9899557474995676489) * 18446744073709551616 + 4416503293744865577) * 18446744073709551616 + 144768308798179849) * 18446744073709551616 + 4833367923251024464) * 18446744073709551616 + 5265432068989461018) * 18446744073709551616 + 4774084180007471354) * 18446744073709551616 + 5769666548428915783) * 18446744073709551616 + 1767256244375812642) * 18446744073709551616 + 3932421404251181647) * 18446744073709551616 + 5882992091400259172) * 18446744073709551616 + 11568661885849625127) * 18446744073709551616 + 2667343377946416144) * 18446744073709551616 + 15647793418363610272) * 18446744073709551616 + 9515104388023190357) * 18446744073709551616 + 14113801053691662199) * 18446744073709551616 + 11682027634151831675) * 18446744073709551616 + 6156687401673630979) * 18446744073709551616 + 12421639550660422318) * 18446744073709551616 + 2063515291101983317) * 18446744073709551616 + 8134092884175864696) * 18446744073709551616 + 7099617855759556635) * 18446744073709551616 + 3625457230971393392) * 18446744073709551616 + 15173332636839135337) * 18446744073709551616 + 14309439104002562450) * 18446744073709551616 + 5778778700599619784) * 18446744073709551616 + 10556877561577630150) * 18446744073709551616 + 4941588399184736069) * 18446744073709551616 + 3593459514441779041) * 18446744073709551616 + 13947248867900155450) * 18446744073709551616 + 5750099035879260207) * 18446744073709551616 + 9239239456118872577) * 18446744073709551616 + 8729386658015063188) * 18446744073709551616 + 813225284389055500) * 18446744073709551616 + 12130398801287610716) * 18446744073709551616 + 7152482344620611338) * 18446744073709551616 + 11036093866559769768) * 18446744073709551616 + 5968800733284354099) * 18446744073709551616 + 4796337473394575905) * 18446744073709551616 + 9949636146646919753) * 18446744073709551616 + 15379953885399626898) * 18446744073709551616 + 4749191477656606626) * 18446744073709551616 + 1267020174137509077) * 18446744073709551616 + 8108919012544848397) * 18446744073709551616 + 16835611891617934864) * 18446744073709551616 + 4833523916632672576) * 18446744073709551616 + 8949497923998181035) * 18446744073709551616 + 9492624873871642179) * 18446744073709551616 + 1449103713007322225) * 18446744073709551616 + 18260693706082979) * 18446744073709551616 + 5572930043971940173) * 18446744073709551616 + 1828048249656468785) * 18446744073709551616 + 16774327589744673576) * 18446744073709551616 + 15368035297653837848) * 18446744073709551616 + 5085179968080548480) * 18446744073709551616 + 13416594325224221649) * 18446744073709551616 + 417337278878520966) * 18446744073709551616 + 2895064076498165932) * 18446744073709551616 + 17600448511418667589) * 18446744073709551616 + 5985295600308256898) * 18446744073709551616 + 3029884969592856869) * 18446744073709551616 + 88956411166344432) * 18446744073709551616 + 939548423022353447) * 18446744073709551616 + 950345394961514769) * 18446744073709551616 + 4227616078068760970) * 18446744073709551616 + 689701734914205057) * 18446744073709551616 + 9243852917228028186) * 18446744073709551616 + 5332865126904902664) * 18446744073709551616 + 6370359569106916720) * 18446744073709551616 + 4652922650232945421) * 18446744073709551616 + 137595100500985760) * 18446744073709551616 + 5480670190544932925) * 18446744073709551616 + 12312974377593489921) * 18446744073709551616 + 15839445445312476508) * 18446744073709551616 + 1055168449611053714) * 18446744073709551616 + 9256292449706869203) * 18446744073709551616 + 1640337377996851982) * 18446744073709551616 + 10990504036468941248) * 18446744073709551616 + 8373793594420613142) * 18446744073709551616 + 14096316342836596352) * 18446744073709551616 + 11249148716524900469) * 18446744073709551616 + 2666383772081705283) * 18446744073709551616 + 10926303532639213680) * 18446744073709551616 + 2064122220973159059) * 18446744073709551616 + 17358323089972872084) * 18446744073709551616 + 10810644954439779868) * 18446744073709551616 + 9294366410538190464) * 18446744073709551616 + 16333291138872213933) * 18446744073709551616 + 505318012786056137) * 18446744073709551616 + 7797862394493206749) * 18446744073709551616 + 16852957786977447302) * 18446744073709551616 + 16379325490573050120) * 18446744073709551616 + 3963388048570373228) * 18446744073709551616 + 119372067512518328) * 18446744073709551616 + 7497695924833571890) * 18446744073709551616 + 1918643415252879873) * 18446744073709551616 + 10239500047268319833) * 18446744073709551616 + 875000252979490840) * 18446744073709551616 + 16744438118488441221) * 18446744073709551616 + 6269847605169246475) * 18446744073709551616 + 16474193538447276576) * 18446744073709551616 + 6855886801440174472) * 18446744073709551616 + 209314052794813254) * 18446744073709551616 + 2888744289057286232) * 18446744073709551616 + 7061840665396171330) * 18446744073709551616 + 12793043706199051440) * 18446744073709551616 + 1517027162423579380) * 18446744073709551616 + 4658063424403931793) * 18446744073709551616 + 11602738684413386771) * 18446744073709551616 + 10172548650548212032) * 18446744073709551616 + 11460817955332449075) * 18446744073709551616 + 344061418498167637) * 18446744073709551616 + 8081026564057534614) * 18446744073709551616 + 5332591622281994756) * 18446744073709551616 + 11771012249967299848) * 18446744073709551616 + 2673352890462017098) * 18446744073709551616 + 82782240055231573) * 18446744073709551616 + 7352307476383481890) * 18446744073709551616 + 5287301162587440321) * 18446744073709551616 + 1213159486739731804) * 18446744073709551616 + 596304809051038098) * 18446744073709551616 + 9241655474270068992) * 18446744073709551616 + 14934501006598223112) * 18446744073709551616 + 3517328718359900976) * 18446744073709551616 + 4496176260732483797) * 18446744073709551616 + 9365989706507683748) * 18446744073709551616 + 11677632898533062716) * 18446744073709551616 + 17600199746347127745) * 18446744073709551616 + 16252510017189019780) * 18446744073709551616 + 1084615564546554197) * 18446744073709551616 + 13866101670084231568) * 18446744073709551616 + 2630998576522246155) * 18446744073709551616 + 14512875613702779968) * 18446744073709551616 + 6658643208156838184) * 18446744073709551616 + 202467393808239421) * 18446744073709551616 + 1159221810064228441) * 18446744073709551616 + 16753576247695608322) * 18446744073709551616 + 13068325744500411636) * 18446744073709551616 + 1448083379592384075) * 18446744073709551616 + 4655546916877238886) * 18446744073709551616 + 2307187274007250963) * 18446744073709551616 + 10556478159904598368) * 18446744073709551616 + 10434630473945858123) * 18446744073709551616 + 336283470071075218) * 18446744073709551616 + 9809725096446255243) * 18446744073709551616 + 15060338031454079748) * 18446744073709551616 + 4648850118446875304) * 18446744073709551616 + 2257922144778348754) * 18446744073709551616 + 4665769352828814058) * 18446744073709551616 + 13260085389063514132) * 18446744073709551616 + 17600111771984593984) * 18446744073709551616 + 12188993694178893450) * 18446744073709551616 + 341446779236520643) * 18446744073709551616 + 9234042248534245505) * 18446744073709551616 + 9944252937121731075) * 18446744073709551616 + 10110589593931543616) * 18446744073709551616 + 1784551562048200748) * 18446744073709551616 + 54115770352796349) * 18446744073709551616 + 3172075824953442324) * 18446744073709551616 + 7593113844496572032) * 18446744073709551616 + 11751018704622769520) * 18446744073709551616 + 329563256539583050) * 18446744073709551616 + 10084446973853827) * 18446744073709551616 + 6557529808137169924) * 18446744073709551616 + 1880261664948881888) * 18446744073709551616 + 2311120940466995266) * 18446744073709551616 + 72174150874039296) * 18446744073709551616 + 5190399120613539868) * 18446744073709551616 + 10862745147334086656) * 18446744073709551616 + 16041260834269377112) * 18446744073709551616 + 459930165286279382) * 18446744073709551616 + 9237348480577306822) * 18446744073709551616 + 10809075783656151046) * 18446744073709551616 + 3756015710180525696) * 18446744073709551616 + 3471572038903185558) * 18446744073709551616 + 108381073092642305) * 18446744073709551616 + 12685517824288096295) * 18446744073709551616 + 12069734159134656513) * 18446744073709551616 + 3534202426435580912) * 18446744073709551616 + 604186106560258081) * 18446744073709551616 + 9241455706751500544) * 18446744073709551616 + 4324179670732173317) * 18446744073709551616 + 16762410805350506880) * 18446744073709551616 + 3186297039126301776) * 18446744073709551616 + 72752494046872583) * 18446744073709551616 + 16143167982863351840) * 18446744073709551616 + 648588783813524480) i
def s66Tags := dagTraceTags s66Mask 64 (dagTagBases s66StockWords ((((((20675154470204931 * 18446744073709551616 + 20763999339388134) * 18446744073709551616 + 2452307692417497) * 18446744073709551616 + 112198690761920956) * 18446744073709551616 + 2740495714609160192) * 18446744073709551616 + 4195004407368361469) * 18446744073709551616 + 15704132863225760258) ((((((1246357940551218275 * 18446744073709551616 + 777403921113398373) * 18446744073709551616 + 4618932745499728089) * 18446744073709551616 + 2436058308310782380) * 18446744073709551616 + 11974005387219396362) * 18446744073709551616 + 4197345289929078269) * 18446744073709551616 + 15992363617471056534) 64) 12 s66Data
def s66States := dagTrace s66Mask s66StockWords 12 s66Data
def s66MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s66Moves := dagMoves s66MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Autos : DagMovesOK s66Mask s66Goal 128 s66Moves := dagMovesOfCheck (by decide +kernel)
def s66Check := dagCheckNode s66Mask s66Goal s66Chart (dagKnownCloses s66Goal s66Cuts) 589 s66States s66Moves s66Links s66Sample s66Tags
def s66RootAt (token : Nat) : Bool :=
  let s := rootState s66StockWords 12 token
  !dagAllowedRoot s66Witnesses s.2.1 || dagLocal s66Mask s66Goal s66Chart (dagKnownCloses s66Goal s66Cuts) s ||
  dagRef 589 s66States s66Moves s66Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RootBlock0 : treeBlock 0 64 s66RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RootBlock64 : treeBlock 64 64 s66RootAt = true := by decide +kernel
theorem s66Roots : dagCheckRoots s66Mask s66Goal s66Chart (dagKnownCloses s66Goal s66Cuts) s66Witnesses (dagRef 589 s66States s66Moves s66Links 0) s66StockWords 12 = true := (@treeBlock_merge 0 64 64 s66RootAt s66RootBlock0 s66RootBlock64)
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
theorem s66Block576 : treeBlock 576 13 s66Check = true := by decide +kernel
theorem s66Blocks : treeBlock 0 589 s66Check = true := (@treeBlock_merge 0 288 301 s66Check (@treeBlock_merge 0 144 144 s66Check (@treeBlock_merge 0 64 80 s66Check (@treeBlock_merge 0 32 32 s66Check (@treeBlock_merge 0 16 16 s66Check s66Block0 s66Block16) (@treeBlock_merge 32 16 16 s66Check s66Block32 s66Block48)) (@treeBlock_merge 64 32 48 s66Check (@treeBlock_merge 64 16 16 s66Check s66Block64 s66Block80) (@treeBlock_merge 96 16 32 s66Check s66Block96 (@treeBlock_merge 112 16 16 s66Check s66Block112 s66Block128)))) (@treeBlock_merge 144 64 80 s66Check (@treeBlock_merge 144 32 32 s66Check (@treeBlock_merge 144 16 16 s66Check s66Block144 s66Block160) (@treeBlock_merge 176 16 16 s66Check s66Block176 s66Block192)) (@treeBlock_merge 208 32 48 s66Check (@treeBlock_merge 208 16 16 s66Check s66Block208 s66Block224) (@treeBlock_merge 240 16 32 s66Check s66Block240 (@treeBlock_merge 256 16 16 s66Check s66Block256 s66Block272))))) (@treeBlock_merge 288 144 157 s66Check (@treeBlock_merge 288 64 80 s66Check (@treeBlock_merge 288 32 32 s66Check (@treeBlock_merge 288 16 16 s66Check s66Block288 s66Block304) (@treeBlock_merge 320 16 16 s66Check s66Block320 s66Block336)) (@treeBlock_merge 352 32 48 s66Check (@treeBlock_merge 352 16 16 s66Check s66Block352 s66Block368) (@treeBlock_merge 384 16 32 s66Check s66Block384 (@treeBlock_merge 400 16 16 s66Check s66Block400 s66Block416)))) (@treeBlock_merge 432 80 77 s66Check (@treeBlock_merge 432 32 48 s66Check (@treeBlock_merge 432 16 16 s66Check s66Block432 s66Block448) (@treeBlock_merge 464 16 32 s66Check s66Block464 (@treeBlock_merge 480 16 16 s66Check s66Block480 s66Block496))) (@treeBlock_merge 512 32 45 s66Check (@treeBlock_merge 512 16 16 s66Check s66Block512 s66Block528) (@treeBlock_merge 544 16 29 s66Check s66Block544 (@treeBlock_merge 560 16 13 s66Check s66Block560 s66Block576))))))
theorem s66Known : Known s66Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s65Stock) s59Stock) s64Stock) s63Stock) s62Stock) s61Stock) s60Stock) s24Stock) s58Stock) s31Stock) s57Stock) s56Stock) s55Stock) s54Stock) s53Stock) s9Stock) s52Stock) s51Stock) s50Stock) s49Stock) s48Stock) s47Stock) s42Stock) s46Stock) s45Stock) s44Stock) s43Stock) s38Stock) s37Stock) s28Stock)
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((1229782964021563735 * 18446744073709551616 + 1519143638193741663) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  intro t h
  let raw : List (BitVec 128) := [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0)]
  let goal : BitVec 128 := (1229782964021563735 * 18446744073709551616 + 1519143638193741663)
  have root : Lower (fullMask 128) (raw.map BitVec.toNat) goal.toNat 13 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s66Stock
  exact hcsLower (n := 7) raw goal 13 _ (by decide +kernel) (by decide +kernel) root t h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [16, 4]⟩, ⟨.and, [14, 17]⟩, ⟨.not, [18]⟩], 19⟩
end PEqualNP.Outside.V_meta_97297__k13_aux

open PEqualNP.Outside.V_meta_97297__k13_aux in
theorem PEqualNP.Outside.V_meta_97297__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((1229782964021563735 * 18446744073709551616 + 1519143638193741663) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((1229782964021563735 * 18446744073709551616 + 1519143638193741663) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
