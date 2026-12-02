import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126494__k11.CertificateLibrary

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

def full : ℕ := ((0xffffff * 2 ^ 60 + 0xfffffffffffffff) * 2 ^ 60 + 0xfffffffffffffff)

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

def rowM : ℕ := ((0x1001 * 2 ^ 60 + 0x1001001001001) * 2 ^ 60 + 0x1001001001001)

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

end PEqualNP.Outside.V_meta_126494__k11.CertificateLibrary

namespace PEqualNP.Outside.V_meta_126494__k11.Certificate

open PEqualNP.Outside.V_meta_126494__k11.CertificateLibrary
abbrev LimbBank := Array (Array Nat)

def atLimb (bank : LimbBank) (i : Nat) : Nat :=
  (bank.getD (i/64) #[]).getD (i%64) 0

def limbRead (bank : LimbBank) (width index : Nat) : Nat :=
  let bit := width * index
  let slot := bit / 64
  let shift := bit % 64
  let low := atLimb bank slot
  let high := atLimb bank (slot+1)
  ((low >>> shift) ||| (high <<< (64-shift))) &&& ((1 <<< width)-1)

def limbLinks (index data : LimbBank) (indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat)
    (parent token : Nat) : Option (Nat × Nat) :=
  let entry := limbRead index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits)-1)
  let first := entry >>> sizeBits
  let width := tokenBits+destinationBits+autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := limbRead data width mid
        let key := code &&& ((1 <<< tokenBits)-1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits)-1),
            code >>> (tokenBits+destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) first (first+size)

structure SearchCertificate where
  mask : Nat
  roots : List Nat
  fuel : Nat
  count : Nat
  parentWidth : Nat
  tokenWidth : Nat
  indexWidth : Nat
  sizeWidth : Nat
  forest : LimbBank
  linkOffsets : LimbBank
  linkEntries : LimbBank
  sampleWidth : Nat
  samplePairs : Nat
  positiveTags : Nat
  negativeTags : Nat

def resultWord (d : SearchCertificate) := 18432388630850568576 &&& d.mask

def cutFact (d : SearchCertificate) : Nat × List Nat × Nat × Nat :=
  (d.mask,d.roots,d.fuel+1,resultWord d)

def trail (d : SearchCertificate) (i : Nat) : Nat × Nat :=
  let entry := limbRead d.forest (d.parentWidth+d.tokenWidth) i
  (entry &&& ((1 <<< d.parentWidth)-1), entry >>> d.parentWidth)

def nodeStates (d : SearchCertificate) := dagTrace d.mask d.roots d.fuel (trail d)

def edgeLinks (d : SearchCertificate) :=
  limbLinks d.linkOffsets d.linkEntries d.indexWidth d.sizeWidth d.tokenWidth
    d.parentWidth 0 (d.sizeWidth+1)

def nodeTags (d : SearchCertificate) :=
  dagTraceTags d.mask d.sampleWidth (dagTagBases d.roots d.positiveTags d.negativeTags
    d.sampleWidth) d.fuel (trail d)

def emptyMoves : Array (List (List (Nat × Nat) × List (Nat × Nat))) := #[]

def checkNode (d : SearchCertificate) (cuts : List (Nat × List Nat × Nat × Nat)) :=
  dagCheckNode d.mask (resultWord d) none (dagKnownCloses (resultWord d) cuts) d.count
    (nodeStates d) emptyMoves (edgeLinks d) (d.samplePairs,d.sampleWidth) (nodeTags d)

def checkRoot (d : SearchCertificate) (cuts : List (Nat × List Nat × Nat × Nat)) (token : Nat) :=
  let state := rootState d.roots d.fuel token
  !dagAllowedRoot [] state.2.1 ||
    dagLocal d.mask (resultWord d) none (dagKnownCloses (resultWord d) cuts) state ||
    dagRef d.count (nodeStates d) emptyMoves (edgeLinks d) 0 token state

def descriptorOK (d : SearchCertificate) (cuts : List (Nat × List Nat × Nat × Nat)) : Bool :=
  (d.mask &&& fullMask 64 == d.mask) && (resultWord d &&& d.mask == resultWord d) &&
    (resultWord d != 0) && (resultWord d != d.mask) &&
      (d.roots.all (fun w => w &&& d.mask == w)) && decide d.roots.Nodup &&
      cuts.all (fun c => d.mask &&& c.1 == c.1)

set_option maxRecDepth 100000 in
theorem certificateLower (d : SearchCertificate) (cuts : List (Nat × List Nat × Nat × Nat))
    (known : Known cuts) (ok : descriptorOK d cuts = true)
    (roots : treeBlock 0 (2^d.roots.length) (checkRoot d cuts) = true)
    (nodes : treeBlock 0 d.count (checkNode d cuts) = true) :
    Lower d.mask d.roots (resultWord d) (d.fuel+1) := by
  simp only [descriptorOK,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨mask,goal⟩,nz⟩,nm⟩,stock⟩,nd⟩,sub⟩ := ok
  apply lowerDag (mask := d.mask) (goal := resultWord d) (stock := d.roots) (width := 64)
    (fuel := d.fuel) (count := d.count) (bounds := cuts) (witnesses := [])
    (forest := trail d) (moves := emptyMoves) (links := edgeLinks d) (tags := nodeTags d)
    (sample := (d.samplePairs,d.sampleWidth)) (chart := none)
    mask goal ⟨nz,nm⟩ _ _ (stockMaskedOfCheck stock) nd _ known _ roots nodes
  · intro c eq; cases eq
  · intro i m h; simp [emptyMoves] at h
  · rfl
  · intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp sub b hb)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0 : SearchCertificate := ⟨84215045,[67372036, 83887360, 84213760],3,1,1,3,2,1,#[#[0xe]],#[#[0x9]],#[#[0x7]],16,((((0x8068041a000 * 2 ^ 60 + 0x681418010600018) * 2 ^ 60 + 0x50480012080200) * 2 ^ 60 + 0x408050682018080) * 2 ^ 60 + 0x480412050200008),0xff3cfcf3e32c,0x809812225a66⟩
def c0 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r0At0 : treeBlock 0 8 (checkRoot d0 c0) = true := by decide +kernel
theorem r0 : treeBlock 0 8 (checkRoot d0 c0) = true := r0At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n0At0 : treeBlock 0 1 (checkNode d0 c0) = true := by decide +kernel
theorem n0 : treeBlock 0 1 (checkNode d0 c0) = true := n0At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0 : Lower d0.mask d0.roots (resultWord d0) (d0.fuel+1) :=
  certificateLower d0 c0 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r0 n0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1 : SearchCertificate := ⟨2694881440,[2155905152, 2684395520, 2694840320],3,1,1,3,2,1,#[#[0xe]],#[#[0x9]],#[#[0x7]],16,((((0xa87c1a1f028 * 2 ^ 60 + 0x7c1e1d028741e17) * 2 ^ 60 + 0x685c0a170a81c1) * 2 ^ 60 + 0xa070787c2a1d068) * 2 ^ 60 + 0x742a170781c0a07),0xff3cf838e7e7,0x8094566a1422⟩
def c1 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1At0 : treeBlock 0 8 (checkRoot d1 c1) = true := by decide +kernel
theorem r1 : treeBlock 0 8 (checkRoot d1 c1) = true := r1At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n1At0 : treeBlock 0 1 (checkNode d1 c1) = true := by decide +kernel
theorem n1 : treeBlock 0 1 (checkNode d1 c1) = true := n1At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1 : Lower d1.mask d1.roots (resultWord d1) (d1.fuel+1) :=
  certificateLower d1 c1 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r1 n1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2 : SearchCertificate := ⟨65535,[43690, 52428, 61680, 65280],7,493,9,12,15,5,#[#[0x8048040200201e00,0x406c020260100f00,0x2056010270080f80,0x131b0098a804c500,0x995804c9c0263e0,0x589c02c42016200,0x525a0192c00b158,0x200f01004808020,0x100f80806c04026,0x808c500405602027,0xc0463e0231b0118a,0x20262001195808c9,0xc0131580989c04c4,0xf00c0680725a0292,0xc806054030260180,0x3c0331a0181b00c0,0x320199500cc98066,0x9600d8800666c033,0x980801004c3801c,0x6c0403202015010,0x31e0218e810c7008,0x310010cc80865404,0x24b008c640462a02,0xa06c0502602e1c01,0x533602993014c500,0x2b150158980ac400,0x164b00ac6c056320,0xc03c060080361c0,0x63280301b0180c8,0x3199018ca80c652,0x1a4b00cc5206620,0xe06c07c3803499,0x73250398c81cc5,0x203c9601d8d80ec4,0x40230e00f26c0793,0x781003a0801c0400,0x5408029040140200,0x200419b020cd4100,0x9a8224b010c6a086,0xc941262809c38044,0x6640933104998024,0x63004b1282588012,0xc960258c812c6209,0x803c140120ac3804,0x403e0a01b0500982,0xa6200501582809c1,0x531582989c14c420,0x2c0381725a0a92c0,0x160540b026058090,0xb6260581b02c0c8,0x5b1b02d8c816c54,0x30044198700b92c,0x1866c0c3320618a,0x40c62a063148318a,0x8064990324b018c6,0x34cd81a04a0dc3,0xc81b2580d63606b1,0x200ec3806c9b0364,0x14070090380441c0,0x95038ca41c6500e3,0x4b01cc6c0e635071,0x600fc380749a83a,0x6200781903c0c41e,0xb1883d8c01ec4a0f],#[0x30e01f2580f63207,0x261000f0800484,0x270800f84006c2,0x8c968424b0200561,0x44068220241100e0,0x2206c110320880f0,0x12c3808c9b0464c8,0x900f04807424038,0x48c782463a1231c,0x2526c1293509310,0x4130310981804f0e,0x20999884ccc02606,0x48530e0272581333,0x6c280261400f0a00,0x56140270a00f8500,0x1a0a8090540382a0,0x150540982a03c150,0x8802c628160080b0,0x68180280c496059,0x1c0d31806589032,0x49806cc90360681a,0x24b03cc401e3340e,0x6650220101131408,0x692c1231808c0c04,0x381809cc704c0382,0xac0d0540502a3301,0x580382c63015b120,0x34930169920b40d0,0x1a9980d4ca068638,0xe8c707463839630,0x7a0503c6281d194,0x3d3301e8180f404,0x61f18f0f8c507cc6,0xe10a4b07cc403e32,0xa08a638453282118,0x604903024b141218,0x302631412d8c0926,0x141418c0986604c0,0x70ac6505463028b,0x660570302b80e15c,0x6202c18a1618c0ae,0x98e16e4b0b0c4c58,0x58a0be6505f3282d,0xcc60613303081818,0x8630331981980c0c,0x580c1accc0d26506,0xb00a8d801c6c0243,0xdb2586c6203618a1,0x6f02a3780d1bc0a0,0x39c961bd880de628,0x1d8040e8c6073330,0x8f6c60790303c808,0x87b6203d98a1ec04,0xe400181f98c0fb25,0xe2124b100c408001,0xd10c050860284200,0x388863043b1221c0,0x30449922240d1100,0xe23a4b1186688a9,0xcc11e0608f31c470,0x6489303449014248,0x344a008250cc126,0x18e26a4c12a04895,0xd8c1366609b6284d],#[0x2060a10105031427,0x263050998284c714,0x2c9628989944c40a,0x9c0a14ec50a501c5,0x54660aa030553142,0xac330560182b18c1,0x588182bc0a15cc60,0x2c588162628b102a,0x168018b402859c96,0xb532a5a98d2d409,0x5c8182e64b16ac4,0x2f40217a038ba63,0xc180c60bf92c5eb1,0x58c26206118f3080,0x28640143180418d2,0x1832589192068c80,0xc9196068ca01c653,0x38d03346649832c,0x3306898c3440d1a0,0x80c34c0d1a4020d2,0xd8a1ac650d663069,0x2654d96306b99835,0xc0106dc96365881b,0xfc96371881b8654d,0x840c1c2030df00c6,0xcb258e3008719983,0xea92c7318a398cc1,0x7718e3b0071d4020,0x488c723c668f0328,0x2766392832491012,0x95231ca09924ec09,0x4c518e624092b064,0x2690c93380398e32,0x49cd024e481]],#[#[0xa5e0ad001a0001,0x131a202c40488071,0x8302c9e4f508b98f,0xa0f43d2670ccd181,0x7aa144f66954d1b7,0x912ee25dc0b99164,0x800afe15f44bd897,0x9860b0a16140c091,0x898f031646244c38,0xb8997032646444c7,0xcf819d133626644c,0xcf819f033e067c0,0xc0d181a1133e267c,0x9c0d20da30b46068,0x6d00d621a8234e16,0x26e40db0db413680,0x26fc2df05bb1b72,0x8e37144e281c21b8,0xb9c472c6e581ca0b,0x3aa17502e985d20,0x303b6875c8eb05d6,0xe713cc178c6f181e,0x5ed1bd817a46f481,0x8df303e607c44f80,0xe05fb0bee47d82f9,0x38a060bfe77f44f,0x909821114201824f,0xc10c8a19042e284c,0x7cf0f821d1436286,0x8ac1148a280c4c28,0x28d451a063214567,0xa28ec51c8a39046e,0x864908320863f147,0x49649245238a4704,0x14a629445278a4f0,0x704ae095c12b8255,0x5b04b6096452b8a5,0x25d24b8196c32d82,0x2691cd209a4130a,0x80e7004de19b0736,0x3b92760ce639cc13,0x3420a7d3cf819ec3,0x454806893d0e2a18,0x6414b8a9325260a4,0xa903510a9b3d322a,0x1ab85539ea7054a2,0xa2ad41598ab11560,0x7a1aec55c8ab7156,0x5862b0c15f92be0d,0x5960b245638ac51,0xf3d9e0b345658acb,0xe015b27b6036b0ac,0xae525ca0b8c57106,0x9ef40de42bacf748,0x8aff15fc1bf057a,0x8287040e061c0c18,0x18483080e0e1c183,0x4184830906120c24,0x24184830906120c2,0xc24184830906120c,0xc24184830906120,0x20c2418483090612,0x120c241848309061,0x6120c24184830906],#[0x6120c2418483090,0x906120c241848309,0x906120c24184830,0xb0c06161c2838487,0x830e0e1c0c381860,0x9031206202c3c387,0x89031206240c4818,0x389831306260c483,0x38a031406280c4c,0x5458a8315062a0c5,0xc6018c03170e2e0c,0xc6818d031816300,0x40c6818d031a0634,0x340c6818d031a063,0x6360c6c18d831a0e,0x63a0c7418d8b1b0,0xf063a2c7418e831d,0x21163e2c7c18f831,0x32306460c8c19183,0x832306460c8c1918,0x1832306460c8c191,0x91832306460c8c19,0x191832306460c8c1,0xc191832306460c8c,0x8c191832306460c8,0xc8c191832306460c,0xc8c191832306460,0x60c8c19183230646,0x4c0c981920b230e4,0x6500ca01930b2606,0x6500ca019403280,0x806500ca01940328,0x2b06522ca4194072,0x32b06560cac19583,0x832d06562cac1958,0x88331065e2cb4596,0x98833106620cc419,0x198833106620cc41,0x4198833106620cc4,0xc4198833106620cc,0xcc4198833106620c,0xcc4198833106620,0x20cc419883310662,0x660ccc1998331166,0x66a0cd419a833316,0x6720cdc59a8b350,0x906720ce419c8339,0x3906720ce419c833,0x33906720ce419c83,0x833906720ce419c8,0xc833906720ce419c,0x33906720ce419]],#[#[0x808024020100000f,0xc0a0360401301807,0x80802b0381381807,0xf0598d828c541262,0x38cac1a64e0c31,0xac22c4e1062107b1,0x101492d09c960498,0x130b8078580242a0,0x1386807c32036180,0xc543a6281c02b0d8,0x64e2031f0f98d878,0x62111b10088cac42,0xc960998ac4ac4e24,0x8078520342892d13,0xa0642c02a158130a,0x31e1798d0b80d85,0x99990c8ca86264c3,0xda4b06ac40343361,0x7204c380081be1c0,0x3c0361d8190e80a8,0x1f18e8f4c705e628,0x104cc8806543f31e,0x88c644362a21310,0x8300082361c1164b,0x61f8070f80347a01,0x3124c509006c4702,0x9898c404b3362519,0x6c4f632273151358,0x82961c1464b0a0c,0x1915007872034530,0xc7862628560362a8,0x654583292b99411c,0x6292db10168cc8b2,0xe1c17a4c8bb2585c,0xc0608001c320082f,0x6c5901a2c00c95,0x33253118c984c50c,0x2b1b1918809c6526,0xa24d8cf2646692c3,0x760346a00834e1c1,0x6d01e3600e9ac070,0x378149b80a0aa04c,0x104c68666287002a,0xe466c713352d193,0xa7592c3a31a9cd88,0x21a0041df0e0ed26,0x31c4094c003c4801,0xc0f264a783143901,0x6a7c3323d9989e8c,0x303f3129f5880a06,0x1aa058c900c627f6,0x21078708292c343,0x268500f42004854,0x274400fa1c06d0c,0x98a874c511405689,0xcc9cc263e5b31b1a,0x8c428b6203c1959c,0xf92c47315a3589d1,0x90092440392125a8,0x540c928054930264,0x846321e3144b01b2,0x9862a4bb13124c74,0x4dc962698d932c64,0x8e40343e0109cc38],#[0xc40524a01d4e808,0xa03364f999278c5,0xa51314a858a12ec4,0x92964b148c64a362,0x3440010a7c385349,0x52a80252e00c90c0,0x195098c260c509c0,0x102a4cd946634a23,0x4c959258ab636553,0x10afc385749b2b6,0x11580080ec03442,0x81a91006564024b1,0xca13e64cb33143c,0x2c40b632a5a994ad,0x86365bb1aa918993,0xde1c2ea4d573258b,0xd009496022220085,0x7c064bd0315e0181,0xa931e4d18a1400d5,0x5fb102e0c996e64a,0x3098c582c60c0625,0x189258ae63561b19,0xec60090a8043170e,0xf6480db2004d8e01,0xa3300ad9604eca01,0x7c8a636363151198,0x407d32b3a993944c,0x2b5cb13a6d88516c,0x733a4b59b258bf6,0x79a2034d0012678,0x628d403669819348,0x62032194974c9448,0xc992a98a54ac4a8c,0x4021af870d69366a,0x203ad801c2a80c89,0xe0352f012b68079b,0xd98e27cc651a6287,0x98c95ba63cdc31d6,0xab258de6206019aa,0xe1c387049b37e4d5,0x3b0129940744c010,0xb900c9c6062e2030,0x55663a8e3143401a,0x4e6331729982e8c9,0x56b3102b8cd5ce66,0xc3a24b1c0c4cdf62,0x3dd40121500874e1,0x3eed01b76009bac0,0x1478015bbc09ddc0,0x8f918c6c6e62a273,0x880d26565f327291,0xc56a76274e310a3d,0xe6bc96b364b15e,0xf3cc069e4024f1,0xc51ec054f50267a,0xc40823353b9988a,0xe92c6231aaed8c52,0xb8043a24d5c3262c,0xea4b1f2c40f83147,0xfac48fc0347d8143,0x347f80e3f98c1,0x8199a40a4c202649,0x3e0c51ee01103024,0x20cc510592c82310],#[0x10832883808418c6,0x47b8044298c21206,0xe42e4b208c40f931,0xc21c0610d31c8600,0x40fa3147b80443cc,0x348801442e4b20ac,0xe44d8c224c49110,0x4c22c649150348a0,0x661193288c18e45e,0x31c8e18e46d8c234,0x1447d8a23c6511d,0xccc2440612101090,0xa0351c0089231848,0x631e9298a4840aa3,0x4c964a18824e64d2,0x880424c6511e0189,0x3e0312b3289518e4,0x2c31c9180e498ca2,0x94b144a18a25ac51,0x4bc0c25cc511d00c,0x23a0193163098198,0x134330998184c98a,0x893006494c626ac6,0xe49c032646312e01,0xc26cc513431c9800,0x51293189418c4dd8,0x309d00e4e4072706,0x44f58c2786613b0,0xc52740551e00e9c0,0xc4d3f6209718ecf8,0x31c9d8085064b280,0x80c4f98a28665142,0xca27a0512e3288f,0xc06141634a2b1451,0xe318a431851ccc28,0x48184c98a23c0193,0xfcc9296c614a330a,0x9865148028a000c4,0x41324a699852d8a2,0x8c00453c0929c031,0x5440aa840355000e,0x2a925953620a918a,0x122018950065540a,0xaab00d4ac03a3201,0x6565882b06295702,0x92860315501cad49,0x615701ca88084ec0,0x28ae8085718c2b66,0x9454cca2bc021583,0x8c2be0615a334aa1,0x3d610128d004581,0x620b118a56c09a8c,0x80e4c0042c925963,0xd8c2cc0616563097,0xe03d310128d80458,0x8620b018a57009ac,0x3814520072d32596,0xa64c2c8c6165330a,0xd80516b028b500e5,0x6f630b73125b40d2,0xb91925c40d2e0039,0x5d0092e866973930,0x208c40f93147c004,0x17731cbb00e5d64b],#[0x47c0045e4cc2f006,0x45d64b20ac40fa31,0xc2f86497b034bd01,0x497f034bf0085f4c,0x28c118e6064c3000,0x146158c308661836,0xc731006187010c33,0x118b630c5198624,0x3149900ec7c0360c,0xb136318831265586,0x8c731e0398e92cc6,0x665191028c831462,0x3030c749a6498a31,0xb0186558c3286619,0x3189330c6197330c,0x2a6518d318cc8146,0x8e624cd0186618a3,0xc780d58403b04011,0x675883386299b02a,0x2466312c00ccf496,0x1a1024d000667c0a,0xac198a4b40361001,0x669188346655a231,0x93206319f010d2c9,0x39a6030cd808628c,0x1cd400e69d8c3466,0x46958d33c6399d3,0xc7b0862950011d48,0x259aa620d319364c,0x6309998e4d007357,0x46a8cc35a061ac,0x8c7b0a6293501185,0x1259af620d39936b,0xc030ca194654c736,0x88086c24c356661a,0xd00d366051b2028d,0x6e039b6630dab126,0xba930dc9926e00d3,0x7c8046ec09376669,0x5d64b216c40fa314,0x37c631bd034de00e,0x1c1034e00086fccc,0x8e219470d8c38403,0x471d8c38c661c562,0x6b886299100dbb80,0x59c9620e419559cc,0x109eb12510063952,0x8a5140361a011cb0,0x88398655ae31ae29,0xc4992318e7496735,0x18e780672c04316,0x18e7440c390039d0,0x98a394651d2330e6,0x26295601de980473,0x1626e3310658c76f,0x499452c0a3a9259d,0x280761e011d5330a,0x8ec41a231deb18a5,0x98328ebc9674989b,0xea1987540c32ec51,0x764073b0021d7630,0x3b6651da00ced18e,0x9dc024ee19a76c06,0x4ee98e774c73ba63],#[0x677c043be649de02,0x33c0639de010ee80,0x49e000cee8067740,0x1cf080e788c93c20,0x1278c033c6639e20,0xc93ca049e4324ef0,0x21e501cef008788,0x24f318e788073c8,0x98e7a0073ce649e6,0x4c93bc049e800cf3,0xc021e7324f50127a,0x731cf48087a8c73b,0x6012788c93d6049e,0xb0c73c4039e7324f,0x1e731cf580e7]],28,((((((((0x78201 * 2 ^ 60 + 0xc08068201608030) * 2 ^ 60 + 0x200a08020200608) * 2 ^ 60 + 0x102002080701c1) * 2 ^ 60 + 0xa070601c1607050) * 2 ^ 60 + 0x1c12070201c0407) * 2 ^ 60 + 0x81c0007060201) * 2 ^ 60 + 0x408048200008078) * 2 ^ 60 + 0x1c0c070281c0607),(0xffc00f0003ff0 * 2 ^ 60 + 0xf003ff0f003ff0f),(0xf03f0e8ee3888 * 2 ^ 60 + 0xed9a644db55522b)⟩
def c2 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2At0 : treeBlock 0 16 (checkRoot d2 c2) = true := by decide +kernel
theorem r2 : treeBlock 0 16 (checkRoot d2 c2) = true := r2At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At0 : treeBlock 0 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At24 : treeBlock 24 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At48 : treeBlock 48 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At72 : treeBlock 72 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At96 : treeBlock 96 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At120 : treeBlock 120 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At144 : treeBlock 144 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At168 : treeBlock 168 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At192 : treeBlock 192 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At216 : treeBlock 216 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At240 : treeBlock 240 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At264 : treeBlock 264 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At288 : treeBlock 288 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At312 : treeBlock 312 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At336 : treeBlock 336 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At360 : treeBlock 360 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At384 : treeBlock 384 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At408 : treeBlock 408 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At432 : treeBlock 432 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At456 : treeBlock 456 24 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At480 : treeBlock 480 13 (checkNode d2 c2) = true := by decide +kernel
theorem n2 : treeBlock 0 493 (checkNode d2 c2) = true := (@treeBlock_merge 0 240 253 (checkNode d2 c2) (@treeBlock_merge 0 120 120 (checkNode d2 c2) (@treeBlock_merge 0 48 72 (checkNode d2 c2) (@treeBlock_merge 0 24 24 (checkNode d2 c2) n2At0 n2At24) (@treeBlock_merge 48 24 48 (checkNode d2 c2) n2At48 (@treeBlock_merge 72 24 24 (checkNode d2 c2) n2At72 n2At96))) (@treeBlock_merge 120 48 72 (checkNode d2 c2) (@treeBlock_merge 120 24 24 (checkNode d2 c2) n2At120 n2At144) (@treeBlock_merge 168 24 48 (checkNode d2 c2) n2At168 (@treeBlock_merge 192 24 24 (checkNode d2 c2) n2At192 n2At216)))) (@treeBlock_merge 240 120 133 (checkNode d2 c2) (@treeBlock_merge 240 48 72 (checkNode d2 c2) (@treeBlock_merge 240 24 24 (checkNode d2 c2) n2At240 n2At264) (@treeBlock_merge 288 24 48 (checkNode d2 c2) n2At288 (@treeBlock_merge 312 24 24 (checkNode d2 c2) n2At312 n2At336))) (@treeBlock_merge 360 48 85 (checkNode d2 c2) (@treeBlock_merge 360 24 24 (checkNode d2 c2) n2At360 n2At384) (@treeBlock_merge 408 24 61 (checkNode d2 c2) n2At408 (@treeBlock_merge 432 24 37 (checkNode d2 c2) n2At432 (@treeBlock_merge 456 24 13 (checkNode d2 c2) n2At456 n2At480))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2 : Lower d2.mask d2.roots (resultWord d2) (d2.fuel+1) :=
  certificateLower d2 c2 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r2 n2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d3 : SearchCertificate := ⟨2863311530,[2290649224, 2694881440, 2852170240, 2863267840],4,1,1,4,2,1,#[#[0x1e]],#[#[0x9]],#[#[0xf]],52,(((((((((((((((0x48740a1d * 2 ^ 60 + 0x1874021d0a86c2) * 2 ^ 60 + 0x21b0786c1a1b048) * 2 ^ 60 + 0x6c0a1b0186c021b) * 2 ^ 60 + 0xa8641e19068641) * 2 ^ 60 + 0x619028640619008) * 2 ^ 60 + 0x6422170785c1a17) * 2 ^ 60 + 0x585c12170285c0) * 2 ^ 60 + 0x6170085c2a13078) * 2 ^ 60 + 0x4c1a130584c1213) * 2 ^ 60 + 0x284c02130a81c2) * 2 ^ 60 + 0x2070681c1607048) * 2 ^ 60 + 0x1c02070787c2a1d) * 2 ^ 60 + 0x6874161b088641) * 2 ^ 60 + 0x2190a85c2213018) * 2 ^ 60 + 0x4c1e070281c0607),(((0xfffffff * 2 ^ 60 + 0xfc0ff8ffffe0000) * 2 ^ 60 + 0xfc0f0001fe03fe) * 2 ^ 60 + 0x270ff01fffff93f),(((0xc08101 * 2 ^ 60 + 0x304b083870f0f0) * 2 ^ 60 + 0xeb444b4e8c9ca8e) * 2 ^ 60 + 0x2622254a4a0490d)⟩
def c3 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r3At0 : treeBlock 0 16 (checkRoot d3 c3) = true := by decide +kernel
theorem r3 : treeBlock 0 16 (checkRoot d3 c3) = true := r3At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n3At0 : treeBlock 0 1 (checkNode d3 c3) = true := by decide +kernel
theorem n3 : treeBlock 0 1 (checkNode d3 c3) = true := n3At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3 : Lower d3.mask d3.roots (resultWord d3) (d3.fuel+1) :=
  certificateLower d3 c3 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r3 n3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d4 : SearchCertificate := ⟨4294967295,[2863311530, 3435973836, 4042322160, 4278255360, 4294901760],9,1874,11,12,18,6,#[#[0x120040200080f800,0xc0080980100f0020,0x102700203e00406,0x262a004c50008158,0xc9c0098f80131b00,0x801620002656004,0x2c5600589c00b1,0x803c0149680192c,0xf80201b0040260,0x1400405600809c01,0xe008c6c0118a8023,0x119580232700463,0x2627004c42009880,0x25a00a4b00131580,0x980180f00301a007,0x303200605400c0,0x663c00cc680181b,0xccc8019950033260,0x1080362000666c00,0xc006c6e00d8cc01b,0x130e401e1c00392,0x2015004026008010,0x3700806c0100c80,0x3e010c780218e804,0xc0219900432a0086,0x4621008c40010cd,0x8c6e0118cc023158,0xe00249b80492c00,0x980502600b872013,0xa6280140d80281,0x14ccc02993805315,0xb1000533700a66c0,0x3200ac5401589802,0x80158d802b198056,0x2e1c00593300b25,0x601e00c01001b0e4,0x6500180d80301900,0xc80319500632900c,0x80662100cc40018c,0xcc6e0198cc03314,0xb0e00349900692c0,0x8a00703600f87201,0x500e63201cc54039,0x1ccdc0399980732,0x3c9600763600ec40,0xc3800f26c01e4c80,0x380200200461c807,0xc0400f00801d0100,0x802901005002007,0x66c020cd4040150,0x8840431000833701,0xa808633010c56021,0x112580218dc0431,0x270e40461c008937,0x98d8093150126280,0x31012656024c9c04,0xe025880049998093,0x4b18809630012c4,0x992d0132580258c8,0x2602803c0561c00,0x9c0500f80a01b014,0x80a6200140560280,0x14c5602989c05310,0xc03805c9680a92c0],#[0x980b01201601e02,0xa01604e02c098058,0x2c0c80581580b02,0x581b80b036016066,0x62a016c4e02d8980,0x6602d8c805b1580b,0x5b1b80b636016c,0xb93301725a02e4b,0x987202f0e005c9b8,0xcc80618a00c01101,0x480c33701866c030,0x18c560318a80631,0x324b00631b80c633,0x61c00c9370192640,0x3301a04a0370e406,0x34cdc0699b00d3,0x6b1b00d63301ac4,0xd93301b2640364b0,0x8720370e006c9b00,0x440700800e00f01d,0xe01301c0240380,0x1c64e038c540718a,0x8ca80719480e3280,0x1b00e63501c65603,0xd01d2580398dc073,0x3a4dc0749980e92,0x781800fc3901d870,0x3301e06403c0c40,0x4203d8800781b80f,0xc07b1380f62501ec,0xf63101ec6003d8a,0xec6e03d8cc07b190,0xe007c9680f92c01,0x981000f02187203f,0x2003e04006c0800,0x424b008015810027,0x80901100e02325a0,0x3202203c04406808,0xc0464c80881b0110,0x961c811c3802326,0x201e02403a048070,0x63c048c740918e01,0xd40931001231f024,0x1293702526c04a4,0x2606004f0e40961c,0xccc4098190130310,0x9681392c02666604,0x302801e0530e009c,0x5007c0a00d81401,0xa80701502b02804e,0x1302a02405403c0,0x3c05406c0a80d015,0xc0a81301501f02a0,0x1602b02a05405409,0xc06c0580d00b0140,0x8d80b31001631e02,0x201731402f870059,0x3187005d8c80bb1,0x618800c01b01801e,0x9928193140338700,0x1e0358700664c80c,0x698800d19b01a0,0xd99481b31403787,0xc00f03925806ccc4],#[0x3e07006c0e00981,0x800e01581c027038,0x81c627038c420718,0x3b25a0724b00e315,0x58980e81b01d0320,0x1b01d63203ac5407,0x603d8700764b00eb,0x7f0e00f31481e33,0x61c01f93203e66c,0x3140400240800401,0x6a080ca410194020,0x10496020636040c,0x210320420600870e,0x2c6008589410b100,0xe010c9602163204,0xc02392d04525808b,0x486380900701261,0x970e01249b02431d,0x49602533104a0600,0x1b04c02609803c13,0x609809c1300f8260,0x1400f02701a04e05,0x80360500680a00a0,0xc6c0a18801419902,0x501481b029c38050,0x29632052c480a4c,0x5406c0a80781561c,0xcc5015e1c02a6200,0x1c02b93205664a0a,0x586340b0078166,0xb404816e1c02c62,0x699882d32905a628,0x62005c66c0ba4b01,0x6c0bcc5017e1c02e,0x1861c02f63205e6,0x313140638700c188,0x463c0c8c701961c0,0x8d41931003232806,0x88333140678700c9,0x692580cd8c01999,0xd00641a00883400d,0x61c03492c06803a0,0x1107201a0e70e01c,0x40ec0741c80c8390,0x1e61c03b31e07606,0xc32807863c0f00d8,0x8700f18a41e31003,0xa01f61c03d31407b,0x3e63507cc400f80,0x7e0240fc0441fe1c,0xc0c01f81303f01e0,0x9283f31407e0640f,0x7e66a0fccc41f9,0xfd8c81fb1803f62,0x161c041c3807f258,0x62008466c108c502,0x581098c821315042,0x82218a044c380852,0x4531c08b8701118d,0xac40114ca02298f0,0x4423e1c04563508,0xc04792c08e03211c,0x98c68128c702561,0x380442700684ec38],#[0xe04f01009e03a1,0x280a066c140c5028,0x1424c8283190506,0x2932005101c0a387,0x20310a4054148020,0xc60148cc02919305,0x642980885392c0a4,0x536260a606c14c0,0xa6c6c14d8c829b15,0xe4d02ae1c05392c0,0x8f0573140ae06415,0xae64c15cc942b9,0x15d8802b99905733,0xbc960576320aec4a,0x6300b00781630e02,0x6c1664f02c31e058,0x82de1c05ac380b20,0x5c01e0b987016e4c,0x8c40170c782e18c8,0x4b02e31485c6280b,0x605e6300bd870172,0xc26501830e02fc9,0x840943080c86100d,0xc06200c0c40521,0x200c665018c09031,0xc190c503261c0636,0x32e1c0646320c866,0x56200ca03c194070,0x3819b0e032b1a86,0x50330180660260cc,0x666260cc662198c,0xce62819e4b033318,0xccac339938673150,0x960676260cec4019,0x80d0c401a24b433c,0x1ab0e03498a069c3,0x519406a31e0d4638,0x6350d4c521a98803,0x221ac03435e1c06a,0x3581286b0190d60,0x6cc380d72641ae4b,0xb2641b58d836c9a0,0xe03849806fc380d,0x48716280e26501c7,0xe401a1cb0e038b1,0xd00d43900e872011,0x1887400d0e80101,0x300e8c4c1d0cc03a,0xa1d40443ac960746,0x3a8148750250ea03,0x592c0eac6c1d5880,0x8701d64d83ac9907,0xd83bb180766240ed,0x783360f18701dcc,0xf98701ee4c03d61c,0x18983e19887c0300,0x1c07d92c0f8c601f,0x80fc6521f8ca03f6,0x2024b03f99887fc3,0x1888002510001a,0x1a1040302080d44,0x40208cd841012082,0x841807083635104c,0x8331410605620c0a],#[0x6c4020cc7c4198a8,0x4b441c9608362b10,0x84336108050212,0x10b8702118d44231,0x14c504281b08501a,0xb1008533210a6542,0x3810b2582158c842,0x421e5004301a086c,0x4398a08702a10e03,0x732b10e64e21cc54,0x25a21e4b043b1008,0xd444310088336111,0x893141138702218,0x1662822d8804561c,0xd8c045b1008b3311,0x1c08b92c116c6422,0x111a02023403446e,0x2340744680908d01,0x761c08d92c11a062,0x3c11c0382380404,0x3824190047ca008e,0x489990916341206,0x93c381232642464b,0xa0222570e0498080,0x344b81509501912,0x9703512e06225c,0x12ec6225d8c04bb1,0x630e04bc96097632,0x31e09803c1300182,0x3c13727826a4f04c,0x826d8c04d99809b0,0x4e00909cc3c136c7,0xdc38139258270c50,0x2582780c04f49e09,0x805000f0a031c13f,0xa192d1412582818,0x4602228e4b05161c,0x80a05280f0a50311,0x150a602914c05029,0xe14c63a2980d8530,0x29f0e0534960a631,0x3b128a762414e06c,0x63114ec6029d8985,0x7029e4b053b190a7,0x45400e0a80081518,0xa803215003c2a007,0x6542a0ca45401b0,0xe05449b0a892c15,0x28a932415206c2a7,0x152c402a4c985499,0xa64c054c960a9632,0xc9b0a99321532622,0x1e1540102ab0e054,0xc2a8cd4550150aa0,0x554988aa92c15466,0xb6201566622af0e0,0x8702ae4b055b188a,0x6c560098ac00f159,0x8ac02715803e2b00,0x5b25a2b24b056015,0x4068568090ad00e1,0x1b0ad03215a03c2b,0x815b26c2b64c8568,0x2b80745700e0aec3],#[0x718e8ae31c15c03c,0x93515cc402b8c785,0x622bf0e05749b0ae,0x8579988af33015e0,0xb0c3815f2582bccc,0x362c004c580078,0xac580138b001f16,0xd0b101216201c2c4,0x16204c2c40785880,0xc80d8590140b202a,0x81a0b30281678702,0x301686482d0c7059,0x2d18d85a1990b43,0x5ab180b562416b87,0x603616c0202d98f0,0x382df0e05b49b0b,0xc05b99a0b702816e,0xb83361700482e24,0x712642e24c05c319,0x58a05c9980b9c381,0x40bac3c172c602e,0xc174c622e80745d0,0x2ef0e05d4988ba92,0xe49e0bb340176050,0x32917864c2f0c785,0x702f24b05e3100bc,0x45f31e0bd63417b8,0xbe63217c63a2f807,0xd2642fa4b05f31b0,0x946049a0bfc3817,0xb0c062018064a300,0x18126c3024c86031,0x8c706100e8c2c38,0x3140c231e18463a3,0x2c184c543098a461,0x830c07061e1c0c29,0x624a00c363418663,0x43311886603100c4,0xc4a311880621990c,0xc8623188c4630188,0xc503c18b2583118,0x8c04a31a4f06299e,0xa06461c0c60291,0x1e0c962819065032,0xd194c78324cf0648,0x328094650088ca00,0x60080cb00c196052,0x62919a0643370e06,0x6a3380406761c0cd,0x8678180cfc3819cc,0xcf31e19e63a33c0c,0xec4033ccc4679928,0x8c867b180cf62619,0xb0d1c3819f25833d,0x1a32643464b068b1,0x500706a61c0d2c38,0x190d69301aac683,0x281ae05035f0e06b,0x23670e06bb148d76,0x6d01a8d901d1b203,0xdc381b6068368070,0x64a374c506e8190d,0x806e9990dd32a1ba,0xdd6261bac4a3758],#[0xbac643758c46eb18,0x80f06f61c0dd92c1,0x9e0de9301bcc7837,0x81bf26437c0d86fc,0x384cc4708180e1c3,0x14960e16301c2c4c,0x281c78703880d87,0x5438cca8718150e3,0x72e1c0e392c1c6c,0xe60191cd2583940c,0xe06a3980c4730128,0xc0738120e70181c,0xa0e831c1d00683a0,0x1d20563a40a874b1,0xa589c74b100e9314,0x19b0ea92d1d32583,0x261d60103af0e075,0xa3ac0a4758140eb0,0x75b100eb3361d666,0xd00c1db8703ae4b0,0x483b4064768068e,0xd4768188ed0251da,0xee92c1dac6c3b58,0xdc0603b809077006,0x18d0778080ef6341,0x958f032a1e06363c,0xd1e12583c1880781,0x3c58d878b1a8f192,0x919b0f2c381e3258,0xc381e52643c98c87,0x643d24b07a0190f4,0x7a8190f5c381e92,0xf592c1eac643d588,0xf2783d80f07b61c0,0xe07b80f0f701c1e,0xe0fa6281f20503e7,0x1f603c3ec0747d81,0xf58807e8040fd025,0x4968fd92c1fac563,0x111fe0103ff0e07f,0x3fd8947fb100ff0,0x7fb1a8ff6321fec6,0x13402018703fe4b0,0x324098f080b1810,0xc881018102029204,0x103c382052584080,0x926040c0d08180c,0x18808218f10401e2,0xe105c3820926441,0x20c6784180f0830,0x41cc7883e1e10663,0x3c9610762020e63e,0x31e2138704224b48,0x704264b084b10109,0x85ca010a6302158,0xc01a21801c4300f,0xa0624300988600e9,0x448700810e01c21,0x490e02821c03a438,0x21c0804380d48701,0x3c0a08780810f041,0x1b11002a2200984,0x32222c4c4470e088,0x84480708961c1116],#[0x8919511203622406,0x393222664844f0e0,0x66c4500a88a61c11,0xb08ab18915c38228,0x91601322c01e45a4,0x2c04e45807c8b00d,0xa88b81311702b2,0x1c11803623003c46,0x8232664464c688ce,0x4680d08d00811ac3,0xde1c11a93223406c,0x936236c6446c0608,0x704700788e61c11b,0x8f49611d33123b8,0x1e62923cc50478ca,0xec6247ccc08fe1c1,0x449000692092c23,0x5122035240062480,0x2452584898809119,0x900409261c12392d,0xe1c1246362480224,0x2b24a65449407c92,0x849588492b101253,0x9331b12692d24b25,0x763624f87049a4b0,0x184a70e093c9612,0xd89480d129018252,0x92b0322560604ae4,0x5b8704ae4b095998,0xc0c49681492d01e2,0x9692f92c25e0104b,0xc2626624c70e0984,0x4d30e09918a13292,0xb008136031268052,0x3626e0544dc0789,0x544dcc789b98e937,0x89cb191386262706,0x3932927206c4e407,0x464a4e80c89d1951,0xa89d80f13b93227,0x893c33627666a4ec,0x27c03c4f58c49e19,0xc689f98e13e040,0x194142040284c785,0x4028c03c5164f0a2,0x8520c94a399a1460,0xa499514931429387,0xa31429402452a4b0,0xc48540040a7c9614,0x90b380e16692c2a2,0x16c92c2d526059cc,0xe86605b4c70b600e,0x4cc0bab1417431c2,0x9617e0292fcc605d,0xc3026546040a0bfc,0x6298c0c449618792,0x902018e92c316038,0x62032665464e4b0c,0x6866a4b0cbc96193,0xd131819b6243360,0xa392c344654688c5,0xb25868cc50d18131,0x40d418e1a501034,0x61ab6243546606a4],#[0x3946287280a0dd49,0x364b0e618a1cc92c,0x4961d26303a00387,0x303aec4875c0a0eb,0x770c90ee01a1db6,0xf180e1e20183c066,0xa92c3c86287918a0,0x207ae4b0f518a1e,0xc0f79981ef3243de,0x1f201c3e20207c58,0xf2c607d24b0f918a,0x18a10100820092c3,0x8a20a92c41062882,0x41cc4883a4b1051,0x86d8a10d01420f63,0xe31321c624436638,0x33044465087a4b10,0x6088c09111b18222,0x1133182253244460,0x2a32445325889e4b,0xec608bd8a1170142,0x4b11c18a23831c46,0x824892c48c0188f6,0x4a1258930ca12500,0x8a4b12d98a25b92c,0x80826492c4c46289,0x1a4ce04a99c02133,0x9a1881339922673,0x354962693144d202,0xf92c4da6389b18c1,0xc409bc06537808a6,0x913949626f6264de,0xa7431c4e92589cd8,0xea01a9d64b13a18e,0xcc753d98a27b0294,0x8a27d3284f92589e,0x8506c689fe4b13e9,0xa140a14231828331,0x849628f62850e050,0x92c520c40a40c794,0x60a5ccc14b820293,0x14e00e29b92c534c,0x9f32453c630a7a4b,0x6660a8e4c15098c2,0x4b1580142a563054,0x2b692c566638aca,0x582052afe4b15b31,0x140c161314ac1620,0x42c692c58a628b,0x2458c628b1809563,0x8b19881631932c63,0x643102c801159125,0xd92c596020b264b1,0x628b3c0a967806ac,0xc16a8182d592c59e,0x2df3145be650b618,0xc004ab8002170496,0x588170808ae16205,0x6ae692c5cb258b8,0xc5e4c60bbc041748,0xbdc0a17b0082f592,0xd4962f76205ee64a,0x6345fc038bf18917,0x38c3a4b184808306],#[0x188b1831063061c0,0x1262062463cc480c,0x3258c980a18b4963,0x4595c9632a92c65,0x33331a666022ccc,0x672c48cde4b199b1,0xf18819e18f33c010,0xb1033f93067b258c,0x24686048d0a4b19f,0x8d14075a298c3440,0xa2b1534562068a62,0xd624694038d224b1,0x628d418c1a7b1834,0xb1a83133506206a0,0x3549306a7260d4a4,0xac068d54071aa98e,0x8cc1acc9635602a6,0x9235d6246b8060d6,0xc6ca650d8e4c1ae9,0xddd8a1bb19437631,0xe00837b92c6f2c60,0x92c6f8c40df0ca9b,0x60e04061bf80637f,0x1c44963843147086,0x89034712050e2407,0xec60e29891c50203,0x101c781438f01c71,0x6395324720630e40,0x73c63ae724b1cdc9,0xad891d3c963a3030,0xb123ac330759258e,0x30761258eb8c71d6,0xefd8c1ddb143b10,0xe43143c531c77e02,0x1328796660f24c71,0x660f4cca1e91983d,0xb1eb3103d63147ac,0x3d96207b2650f624,0xc6628f8c0a1ee496,0x98c1f2c963e36207,0x103e801c7ce060f9,0x47de050fbe4b1f43,0xfe0071fc3123f003,0xc98c3f90407f0068,0x24800080ff0cc1f,0x59014c7602c96402,0x20631840762480f2,0x1292c81a63903007,0x60390640a20980e4,0x4b20e31041c92c83,0x242803085005109a,0x85a0390b0cc21419,0xe58c21b00c43092c,0x49643c92c872c4d0,0x1c8840391064b220,0xd148022294964463,0x291934523148a404,0x46308a7259149882,0x3915a4b22ac9645,0x922d80645800d8ae,0x46292c8ba0551740,0xce661194ca632008,0xc0c2351984686298,0x1446e3288da0611a],#[0x68e86291d009a3a3,0x1d64b23a31047432,0x100cc7792c8ec061,0x1c9120392100724,0x5925a4b24ac9648c,0x251c9649f03093b2,0xa901c94e08128c0a,0x40212b4102564964,0x8825d00c4b200c96,0x84c392c9792592e9,0x9a20813381026180,0x798da6981b4d3040,0x4964df01e9bf2593,0x289d725938c04271,0x93e58c2763124ec0,0x7f3144fc6269f525,0x7620a0f25941a4b2,0x394364b28549650,0x968899250e318a1c,0xd1392ca24c414440,0x2cc414580aa8b00c,0xc09a8d81251b92ca,0x1051b325a3662946,0xca3a03b4764b28db,0x4840c29080cd1f92,0x7c9652b030a54661,0x29a692594cc0a29,0x49769882de808589,0x2f2b105dd010bb86,0xef620bd86297b0c6,0xc41870c930c81a5,0xc932198c631318c4,0x731314e62639c80,0xc639bb1]],#[#[0x74c0552001500001,0x19d40505c0e9602,0x920aa6023db07b5,0x310e5c3e160d4903,0x814c5bd21489c496,0x9071d21af60651b1,0x8244204147f471d9,0x9021514844420d10,0x238148d0422a2886,0xb089546247388f4a,0x89a5026414974725,0x3c428a14a0c72792,0x429b14a5c429310a,0xab08aa422a414a80,0x10ae4e2b414ab472,0xb3c22cb10b2c02c7,0xc62e310b7c42d138,0x2f340bbc42ed08b9,0xf00c14a30308c0c0,0xc74031520c3c630,0xb0432a08ca4131d3,0xc33704ccc43300cc,0x5008d24734414ce0,0x8d98135934d4873,0xde8536944da40367,0x523861ce10237f14,0x3a414e84339f08e3,0xcee473ac34ea43,0xf3083c714f0c43c,0x9093e208f8023d43,0x14011cff053ed3cf,0x122504024091d020,0x3d0bc742a1506cf4,0x140344a191145436,0x4745709150345305,0x46d0d18ca4600d16,0xb3d210747f151c0f,0xd2c0349f45268548,0x2014c4112f864b32,0x84d74535814c9353,0xf83d3cc54f00d3a0,0x4544015091d41c24,0x4cc6525394883511,0x4d53b194e8153905,0x5540553c554e0550,0x839590456011554b,0x55f4e578155d8256,0xecc5aa45670e58b4,0x15e33974d05c7316,0x20398410602397c5,0x158d86632118b846,0x924664511904463c,0x4a65e0d950a64f15,0x67a059b8c66b0d98,0x915a250688059ecd,0x1adca6b215a79469,0x4ce6cd19b1486c11,0x46eb11ba426e121b,0x329c0c06f341bbc,0xdc3c470f01c3427,0xc88071a21c584713,0x4073309cb8572231,0x74b15d18573545cd,0xe49d6457521dd402],#[0xddd4d7720ddc0275,0x60778c31e2437821,0x67aa39ea4179f29e,0xcd29f04c7be0dee0,0x35f7cb7de05f5c77,0x1407fb29fdc47ea,0xc580b42028180516,0x8333a0b078203206,0x712124e8460e1045,0x21b0686a0a16cf85,0x4c58853a1f878723,0x48af1626d48980e2,0xd31233c48c81e2d1,0x1638c48de1635c78,0x41848fc2a3b108e7,0x8491516438790a12,0x92a1648c791e1646,0xc12504b93d124bce,0x659519563e540694,0x14197e1e5ec39761,0x39944664c1986366,0xb7126cc49a82e694,0xa724e9c8066ecd9,0x7acc9de3676459d7,0xca0f3680cc9f732,0xa2f0e8b03a281287,0x22a8fc3a352a8c83,0xe94c3a4f129303a4,0x7c3a5c0e9643a560,0x1a630a9881a62029,0x690a9a01a660a994,0x29b00a6b069ac0a,0x9b00a6c029b00a6c,0xa6c029b00a6c02,0xa6c029b00a6c029b,0xc029b00a6c029b00,0xa9b01a6c029b00a6,0xbc1a6f029bc0a6d0,0x1a72069c02a70029,0x74029d00a74029cc,0xa9d02a74029d00a,0x9e00a78029e00a76,0xa78029e00a7802,0xa7b069e03a78029e,0x69fc1a7c0e9f00,0xaa082a8202a041a8,0x1c1a8702a181a840,0x1a8b0aa281a880aa,0x8f02a3c0a8e06a34,0x6a540a920ea3c3a,0xa680a980aa582a95,0x80a9c0aa6c1a9a06,0xa9e02a780a9e02a7,0x10ea783a9e02a780,0x6aa02aa50ea901aa,0xb81aad06aac2aaa0,0xab106ac40aaf0aa,0xb202ac80ab202ac8,0x2ac80ab202ac80a,0xacc0ab206ac80ab2,0x41ab502acc2ab302,0xab602ad80ab602ad,0x606ad80ab602ad80,0x2adc0ab702adc0ab],#[0xdc3ab702adc0ab70,0xabd0aaec2aba06a,0xc202b041abf0aafc,0x2b140ac406b082a,0xb200ac60ab141ac5,0x42ac806b200ac802,0xacb02b2c0acb02b2,0xd06b301acc02b2c1,0x6b4c1ad206b384ac,0x542ad502b540ad40,0xad906b640ad70ab,0xdd0ab740ada0eb68,0x2b882ae106b7c2a,0xb900ae402b900ae4,0x40ae70ab9c0ae40e,0xae902ba40ae902ba,0xe02bac3aea06ba41,0x6bbc0aee06bb80ae,0xcc3af302bc03aef0,0x2af80ebe00af60ab,0xfe02bf80afd06bec,0x2bf80afe02bf80a,0xbf80afe02bf80afe,0x45aff0abf81afe02,0xb0806c182b0602c0,0xb0ec242b0902c240,0x2c403b0e0ac380b0,0x681b1906c5c2b131,0x2b1b06c6c0b1b02c,0x1f02c7c0b1e06c70,0x6c800b2002c7c1b,0xc8c3b210ac840b20,0xc0b2606c980b2602,0xb2902ca40b270ac9,0x902ca40b2902ca40,0x6ca42b2902ca40b2,0xb42b2d02cb01b2b0,0xb3306cbc4b2f02c,0x3906cdc2b340ecd0,0x2cec0b3a06ce80b,0xcec1b3b02cec0b3b,0x81b3c0acf00b3c02,0xb4002d000b3f06cf,0x202d002b4002d000,0x6d0c1b4302d081b4,0x303b4a0ad241b441,0x3b510ad401b4f06d,0x5f02d742b561ed4c,0x1ed8c7b610ad7c2b,0xdcc0b7302dc42b6a,0xc1b7312dcc0b7302,0xb7c0ade82b780add,0x212e080b7f0edf81,0xae280b880ae182b8,0x382b8d06e301b8a0,0xb9106e401b9002e,0x9806e504b920ae48,0x6e780b9c0ae643b,0xe880ba00ae7c1b9e,0x42ba406e882ba202,0xbab0aea42ba70ae9,0x10aec40bb006eb43,0x6ee00bb412ecc1bb,0xe80bba02ee41bb80],#[0x1bbb02eec0bba06e,0xbe02ef02bbc02eec,0x6f042bbf0aef81b,0xf284bc906f105bc3,0xc1bce06f380bce02,0xbd10ef401bd002f3,0x90af601bd50ef501,0x2f807bdd0ef6c2bd,0xbc1bed0af9c6be70,0x1bf31afcc0bf00ef,0xfe0aff41bfa0efe4,0xf0040c00070000b,0x1c2c06070102c01,0x82c0a030280c0907,0xc0c0b0300c0c0302,0x9030601c121b0384,0x706c6c190b0640c1,0x900c23070881c210,0xc270b0942c24070,0x2e070ac3c290b0a4,0xb0d43c34070bc5c,0xfc1c3b130e81c38,0x2c43071042c4007,0xc49071201c460b11,0xc0712c1c4a071280,0x31381c4e031341c4,0x482c4f0f13c0c4f0,0x2c56031502c54031,0x59071601c5803158,0x71880c600b1686c,0x1900c640318c1c62,0x81c66031941c6407,0xc69031a01c670719,0x9031a40c69031a40,0x71a82c6a031a41c6,0xbc2c6d0b1b40c6c0,0xc780b1dc1c711b1,0x7b031ec0c7a071e8,0xb20c0c7d1b1ec2c,0x21c0c850b2140c83,0x86c89072201c8707,0xc93132442c900722,0xb0b2642c980725c1,0xb2900c9e1b2741c9,0x9c2ca7032981ca40,0x1caa0b2a41ca9032,0xb40b2b86cad072b0,0xb2e42cb70b2d81c,0x3081cc1072f44cbb,0x82cc6033102cc307,0xcca033280cc80b31,0xb0b32c0cca073280,0x333c0ccd0b3340cc,0x3c0ccf0333c0ccf0,0x1ccf0333c0ccf033,0xd0033400cd00333c,0x33400cd0033400c,0x34c0cd2073402cd0,0x46cd80735c1cd313,0xce20b3841cdf0b36,0x8033982ce40b3900,0x73c00cee0b3a06ce,0xd42cf20f3c41cf00,0xcf7033dc0cf7033],#[0xfc033e82cf70f3dc,0x73f00cfc033f00c,0x3f80cfd073f40cfc,0x2cff073fc0cfe07,0xd050b40c2d020740,0x8074200d070741c0,0x74241d09034240d0,0x2c1d0b0342c0d0a0,0x2d0f074342d0c074,0x150744c2d1207440,0x345c0d17034581d,0x45c0d170345c0d17,0x40d170b45c0d1703,0xd190b4640d190346,0xb0346c0d1b0346c0,0x34742d1b0b46c0d1,0x8c0d210b47c2d1f0,0x1d25034940d230b4,0x260b4980d2603494,0x34ac0d2a074a02d,0x4bc2d2f034ac4d2b,0xc2d37034d42d3113,0xd3b034ec0d390b4d,0xb134ec0d3b034ec0,0x75042d40074fc1d3,0x241d48075104d430,0xd4c035300d4a0b5,0x4f035381d4c0b530,0x35442d500753c1d,0x5543d540754c1d53,0x81d5a035680d580b,0xd5b0356c0d5b0356,0xe035702d5c0356c1,0xf5880d5f0f5781d5,0x940d65035940d620,0x1d670b5942d65035,0x6c035b00d6a0b5a4,0x35c00d6d0f5b01d,0x5c00d70035c00d70,0x3d710f5c40d7007,0xd7a035dc3d77035d,0xa035e80d7a035e80,0x35e81d7a035e80d7,0xf80d7e035ec3d7b0,0xd800f5f82d7e035,0x850360c2d830360c,0x36140d85036140d,0x61c0d87036142d85,0x43d8b0b62c0d8713,0xd92036480d900b63,0x90765c2d96076484,0x76742d9a0f6680d9,0x800da0036800d9f0,0xda0076800da0036,0xa1036840da103684,0xf6a43da70b6846d,0x6d02db0136bc1dac,0xdb60b6d80db603,0xdbb036ec0db80f6e,0xd076f01dbc036ec1,0xf7080dc1076f83db,0x203dc60b7141dc20,0x2dcc077300dcb077,0xd2037402dcf07734],#[0xb7486dd2037480d,0x7842ddd137683dd8,0x1de40378c1de303,0xde6037941de50379,0x7037981de6037980,0xb7a81de80b79c1de,0xc82def0f7b42deb0,0x2df9077d83df40b7,0xfe037f02dfc037e8,0xb7f82dfe037f80d,0x8104e04038082e00,0x40e09038201e0803,0xe0a0b8280e090782,0xd0b8301e0c038300,0x783c0e0f0383c0e0,0x481e100b8400e0f0,0x1e16078541e130b8,0x18038600e180385c,0x38680e1a038602e,0x8701e1b078681e1a,0x2e20038743e1d03,0xe26078980e221388,0x80b89c1e270389c0,0x78a80e2a038a80e2,0xac1e2b038ac0e2a0,0x1e2c0b8b00e2c038,0x31078bc2e2f038b8,0x78e02e321b8c80e,0x8f80e3c0b8ec1e3a,0x80e3e038f80e3e03,0xe410f8f83e3e038f,0x70b9142e44079100,0x39280e49079240e4,0x280e4a039280e4a0,0xe4d0392c2e4a079,0x4d039340e4d03934,0x39340e4d039340e,0x9340e4d039340e4d,0x3e53079403e4d0f,0xe5b039642e570b95,0xd039740e5c0796c1,0xf9742e5d039740e5,0x942e630b9881e5f0,0x2e680799c1e67039,0x6b139ac0e6b039a4,0xb9dc1e711b9bc2e,0x9f41e7d039e83e78,0xc0e801f9fc1e7e07,0xe8f1ba342e871ba1,0xa0ba641e960fa541,0xfa7c1e9d0ba701e9,0x9c1ea607a8c3ea00,0x3eae0fab41ea817a,0xb603ad80eb40bac4,0x7ae86eb80bad82e,0xb0c0ec303b042ec0,0x40ec407b0c1ec303,0xec703b1c0ec50bb1,0x703b1c0ec703b1c0,0x3b1c0ec703b1c0ec,0x1c0ec703b1c0ec70,0xec703b1c0ec703b,0xc703b1c0ec703b1c,0x3b1c1ec703b1c0e],#[0xb282ec80bb200ec8,0x81ece03b302ecc03,0xecf0bb3c0ecf03b3,0x103b440ed103b440,0x3b440ed103b440ed,0x440ed103b440ed10,0xed103b440ed103b,0xd103b440ed103b44,0x3b440ed103b440e,0xb440ed103b440ed1,0x40ed103b440ed103,0xed103b440ed103b4,0x103b440ed103b440,0x3b440ed103b440ed,0x480ed107b440ed10,0xed207b480ed203b,0xd303b4c0ed303b4c,0x3b4c0ed303b4c0e,0xb4c0ed303b4c0ed3,0xc0ed303b4c0ed303,0xed303b4c0ed303b4,0x303b4c0ed303b4c0,0x3b4c0ed303b4c0ed,0x4c0ed303b4c0ed30,0xed303b4c0ed303b,0xd303b4c0ed303b4c,0x3b4c0ed303b4c0e,0xb4c0ed303b4c0ed3,0xc0ed303b4c0ed303,0xed403b500ed307b4,0x403b500ed403b500,0x3b500ed403b500ed,0x500ed403b500ed40,0xed403b500ed403b,0xd503b501ed403b50,0x3b540ed503b540e,0xb540ed503b540ed5,0x81ed603b541ed503,0xeda03b641ed70bb5,0xa03b680eda03b680,0x3b6c1eda07b680ed,0x740edd03b701edc0,0x2ee003b743edd03b,0xe303b8c0ee207b80,0x3b8c0ee303b8c0e,0xb8c0ee303b8c0ee3,0xc0ee303b8c0ee303,0xee303b8c0ee303b8,0x403b900ee307b8c0,0x3b900ee403b900ee,0x900ee403b900ee40,0xee403b900ee403b,0xe407b900ee403b90,0x3b980ee603b941e,0xb980ee603b980ee6,0xc2ee703b9c0ee607,0xeea03ba41ee903b9,0xb03bac0eeb03ba81,0x3bac0eeb03bac0ee,0xac0eeb03bac0eeb0,0x1eeb03bac0eeb03b,0xed07bb01eec03bac,0x3bb80eee03bb80e,0xbbc2eee07bb80eee],#[0x40ef103bc40ef103,0xef203bc41ef103bc,0x207bc80ef203bc80,0x3bd00ef403bcc1ef,0xd00ef403bd00ef40,0xef403bd00ef403b,0xf503bd40ef407bd0,0x3bd80ef507bd40e,0xbd80ef603bd80ef6,0x80ef603bd80ef603,0xef703bd81ef603bd,0x803be00ef707bdc0,0x3be80ef907be01ef,0xec0efa07be80efa0,0xefb07bec0efb03b,0xfc03bf00efc03bf0,0x3bf00efc03bf00e,0xbf00efc03bf00efc,0xefc03bf00efc03,0xefd03bf01efc03bf,0xd07bf40efd03bf40,0x3bf80efe03bf80ef,0xf80efe03bf80efe0,0xefe03bf80efe03b,0xfe03bf80efe03bf8,0x3bf80efe03bf80e,0xbf80efe03bf80efe,0x80efe03bf80efe03,0xefe03bf80efe03bf,0xe03bf80efe03bf80,0x3bf80efe03bf80ef,0xf80efe03bf80efe0,0xefe03bf80efe03b,0xfe03bf80efe03bf8,0x3bf80efe03bf80e,0xbf80efe03bf80efe,0x80efe03bf80efe03,0xefe03bf80efe03bf,0xe03bf80efe03bf80,0x3bf80efe03bf80ef,0xf80efe03bf80efe0,0xefe03bf80efe03b,0xfe03bf80efe03bf8,0x3bf80efe03bf80e,0xbf80efe03bf80efe,0x80efe03bf80efe03,0xefe03bf80efe03bf,0xe03bf80efe03bf80,0x3bf80efe03bf80ef,0xf80efe03bf80efe0,0xefe03bf80efe03b,0xfe03bf80efe03bf8,0x3bf80efe03bf80e,0xbf80efe03bf80efe,0x80efe03bf80efe03,0xefe03bf80efe03bf,0xe03bf80efe03bf80,0x3bf80efe03bf80ef,0xf80efe03bf80efe0,0xefe03bf80efe03b,0xfe03bf80efe03bf8,0x3bf80efe03bf80e,0xbf80efe03bf80efe,0x80efe03bf80efe03],#[0xefe03bf80efe03bf,0x3c000eff07bf81,0x3c000f0003c000f0,0xf0003c000f000,0xf0103c040f0007c,0x10bc040f0103c04,0x7c100f0307c0c0f,0xc180f0507c140f04,0x80f0603c180f0603,0xf0803c200f060bc1,0x803c200f0803c200,0x3c200f0803c200f0,0x200f0803c200f080,0xf0803c200f0803c,0x803c200f0803c20,0x3c200f]],#[#[0x80240080400001f,0x80d80401300601e0,0x2b00e04e01807c02,0x6028c540498a0080,0x699380c31f01663,0x62101ec40038cac,0x2580498ac08b1381,0x4c0a80781492d027,0x81801f02e0360580,0x366280680ac0c813,0x8c7c0e98d81c3150,0x1002032b03e64e07,0xb046c4e08988410b,0x9a4b412c9602462,0x481302801e04e034,0x360560640a80a81,0x4c0b8c781698d02c,0x81899903032a05e6,0x34621066c400c8cd,0xf2580d98dc1ab198,0x201ce1c838c3806,0x903c02a07604c0e8,0x7e06e0f80d81e81,0x4c782018e82d314,0x19904332a08463e1,0x2108cc40114cdc22,0xe1258cc243158476,0x2649b84b92c094c6,0xe00809d8721370e0,0x1e1040382000682,0xd82801984f026084,0x8533150a46281440,0xac66c154ccc2a193,0x58982c3100573370,0x1985b6320b4c5416,0x30bd2581758d82e3,0x1870e43061c05f93,0x180f03b01a0c4010,0x3140ca06c1900c83,0x52198ca02798f02f,0x3499906832a0ce6,0x6c6290d6c421a988,0xf2581b98dc36b198,0xe438e1c0709320d,0xc04300e0600101cb,0xd003419c0643300,0xd4c543a18a073036,0x1948773250ec6321,0x200f266e1e0ccc2d,0x41f24b03db1b07a6,0x3fe1c07e9360fb26,0xd01a1020102030e4,0x3c20c0744100e03,0xa03201308501f108,0x8802a10e0522180,0xa063e110c681898a,0x8cd84499a8693260,0x1088c62011666e22,0x511ec662398ac46b,0x24a4b048b1b89063,0xae1c894c3812726e,0x1208a01e0c80204,0x4c2240943980f051,0x44b18a08b0271140],#[0x9932713063625cc5,0x866626ccc44d1958,0x89c4eb1005d33513,0x90a063113ec60279,0x1452581f98d450b1,0x9403c5261c0a392d,0xf8a701b14c0262,0x141540562a409c54,0xe1a8c6c1998a81b3,0x4b19588c3270e863,0xd627158c422ad880,0x25a2be4b0573158a,0x48590078b100e161,0x8b50261680262cc0,0x700562dc0a85b013,0xc0d85d0198b90321,0x8a81c31417806e2e,0xd08e636118c641a1,0x1acc9c2998f85231,0xb99b88d3330ea656,0x62a17cc4e2f58984,0x663058c8603158bf,0x6231b8c3636184c,0xc793318d25a3164b,0x58723270e06449b8,0x441d80681d00819,0xb8760290a803e32c,0x19a664330c504c01,0xf58806799b8ce336,0xb150d062917cc422,0x371a6c663498ac68,0xe35a4c86ac960d46,0x6ce1c8d8c381af26,0xc01909001e078020,0x661680a46d01286,0x646018a8bf31411c,0x8d231b1a2634340c,0xba66e370cd86d999,0x18d86fb198de6201,0x998e29321c325838,0x91cb8703924d871c,0xd40240f8040e6c3,0x40080e700f07a01a,0x131d40243a40447,0x4e15407c2480d8eb,0xc4781987802b0da0,0xed3151d86282640d,0xe6503b8c9c669930,0xcac789950f03291d,0x38c2621182c403c8,0x1e6c6a36d8ac69b1,0xda4b07ab1b8f4636,0xc9b8f89331ef25a3,0x81f78723eb0e07c,0x212803c1b0048200,0x3700d8570130ac02,0x102712004a1e407c,0x623f00c04d01589,0xd47f8198fe0321fa,0x8c331420006e1740,0xb863c350c6c6218a,0xc98799928dd31f1,0x109016201ea64e3d,0xb208c4e40d894813],#[0x41d8c48331810562,0x231a909633210c64,0x92d2172584298dc7,0x1e43b0e486e1c10c,0xc8880d91001321e0,0x1402b22604e44807,0x66360dcc541098a1,0xcac4919385e31f09,0x38c5621156c40274,0x22b2584058ac7b31,0x600488b80711692d,0x81911a01e2320344,0x250446284700d88d,0x22b18803d19486f3,0x6f3148d562518cc4,0xd932204c6e3dd8cc,0x87247f0e08f49b11,0x642f809823008241,0x12201d2420381900,0x3c06e1c00949180f,0x4c646398a8ad3141,0x8f12531d24863833,0xb1ac64a49cc7c931,0x40ccd47c1998df32,0xec9612862020866e,0x93725526c4a64d48,0x104b70e49661c12b,0xc3d80e84c00f0480,0x2f03125c06024c09,0xc6281f80d4980191,0xc746b98d8c831515,0x890532b1f264e380,0x1c866a4c8ccc9899,0xa989894b1291e620,0x49693392c256c4e4,0x1326c01e4d70e09a,0xe4e407c9c00d9370,0x1298a13b02b27404,0x31f09a6360e0c54,0xc401fccac3899386,0xac6c3138c962115e,0x11f92d22b2583958,0x7c0244f403c9e007,0x406ca000d13f0132,0x1314301f28403c50,0xb28c05451409ca20,0xe4c541318a14702,0x919386131f09c636,0x333128662200cac3,0x4028ccdc5119a895,0xc6cb138ca621160c,0xfb6331f4c623998a,0xd2584318dc85b1a8,0x4cc9649892092d22,0x413493726726a4b6,0x29406c5240d0a401,0x358d8a631014b31e,0x98a14b00e29d8705,0x382a2c64541890a7,0x5500d8a980f152c,0xab98a156c382aac4,0xac382b3264560c94,0xc40570cd8ad80f15,0x50ae01315ec382ba],#[0x1613312c065257cc,0xc802658c03cb1496,0xc09cb300f96501b2,0x8f95531b2d005659,0x2be656574c9cab9,0x5ad89cb531096962,0x749696d92c2d8c56,0x3192e006c5bc0c8b,0x545c5898a798e94c,0xba31b1736322e4c,0x773362ed8705d64b,0x38705e18a4b8b101,0xcd8bc18c9723142f,0x817cc382f72645e8,0x2fe6285f8048be80,0xcd880c0994980328,0x496183636304c6a5,0x2929a01a6170e0c2,0x861c0c8c30181600,0xc119297a31e2e862,0x9625310c4060cc98,0x25862d8c8c531818,0x84b4b1018dc38319,0x18862b308c4e5d58,0xd4c4063e4b4c7496,0xcc50c880e190c382,0x9a99331d3246385a,0x32b8706524d8c49,0x65ccc4b618a19603,0xc80799892c328c4c,0x1f33603666804cc,0x366780acce81399c,0xcab19395231f29c6,0x766212dac40568ca,0xd2585f18acbcb139,0x78cf80d19092d31,0x1623352bc662680,0x318c6a6158c4b731,0x624d4cac9898f92c,0x81b1a20343420506,0x3634ac40690cc8d1,0x86a00d8d3e1c1a66,0xd5b191aa62435262,0xe03635a03c6b30e0,0x6286c30e0d7b101a,0xe0d9c991b2325362,0x1b631a36a03c6d30,0x720246e30e0dbb10,0xcc4dd9949ba3143,0x9b1b603237b2586f,0x63818706fd880df1,0x708cd8e098a1b903,0x2b101c4c38386c64,0xc3838e62871b0e0e,0x3c724c70d200d1c8,0x4e63101cb3283946,0xa801239d8707358d,0x2c60740cc4e798a1,0x44e98069d292c3a,0x31d601d3aa032750,0x36e6646c4ca8d799,0x1d8a8e2b131ba336,0xc961cf636398c647,0x2834a6487630e0eb],#[0x7058a0dfb121a93,0xe118e1bb03434c03,0x9c383af258734cc0,0x3276c044ed0069d,0xa8d39931dd01d3b8,0x1b43363606646b0c,0x8cc647118a8e0313,0x70e0ec4961c86363,0x1e1bd34037067876,0xe3bc064749900e73,0x7830e0ea3101df31,0x19941e231e3c206c,0xc383cac52791880f,0x507a30e0f398a1e6,0xf5b1a9ea6203d20,0xed01137c0107b30e,0x4c7bc078f70091,0xc50f90191f10303e,0xa9f53313e864a7cc,0x3f0c607dd880fb19,0xef0e0fd4961f9632,0x8041fcc383da06c7,0x143dc06c788098ef,0x47fd880ff19b1fd3,0x1496201632400c5,0xf0363c603080f0e1,0xc6c800ca50218a1e,0xd8f8808206c3840a,0x20831e40e6387c00,0x16c6a82988104994,0x806506808a0cc384,0x951e43263a862883,0x3e666c7a8cc8f39,0x8298c9023151bf62,0xeb14210c3841f258,0x1c400668794090f,0x68844c70fa0201f5,0xff18e1eb030424c,0x262a3ee66c82ccc,0xa65084f0e107c962,0x750a808a1400d40,0xb1e63323c0628858,0x3f8c52701880f419,0x424b10331b20362a,0xe2170104278708,0x3c3f46807b0cf10c,0xc864c50f100720c6,0xe31921b62843466,0xf01c43d8708764c9,0x548840211032021,0xc112193223031444,0xa2792c44cc60894c,0x5406c8a406514008,0x4cd90c9931c13144,0x1522b6263a6c4088,0xc45cc6c8b58c9163,0x7f4c611861c22f92,0x10042319343c4018,0x2a44004a868068e,0x3c8ccc5119019222,0x11b1932353254686,0x3833243e6628dccc,0x6c648e98951cb102,0x311ee1c23c92c47],#[0xe23f63047c0787f8,0x48406c9064f12031,0xcd8d8e9b101ff31a,0x61c22b3144878708,0x1443603080003922,0x48d0cd91898ca2c3,0xe1804246c3848b26,0x701e44a038804038,0x6288900d90e01324,0x751b98e24831945a,0x23f33549263c900c,0x96c509298811b19b,0xb0e126c9624c6294,0x8a23534043e63893,0xa4a125893d8c1171,0x8e58d917b1020231,0xe818251c3849b264,0xd474680948ca10,0x529540952a00ca53,0x8fe18c9c43144ac0,0x3062043c66480cc6,0xd26c9124c921c962,0x612b806251c3848,0x2273404b2048960,0x4a128093a4f11e32,0x730e12db1025a328,0xb1925e3364ba6289,0x1e4c20389830e12f,0x9918d531b102620,0x3381326601c4cb87,0xa3314d26289a00c1,0x2589b18c135b1326,0xa8f180725a0084db,0xa6f3154dc6289980,0xe26569c0c9d0d98e,0x24b139b132726204,0x1c2766204eb25a9d,0x4f38709e0c513be,0x9e8c713381b26801,0xeb1027c3284f663c,0xc384fec6a9f98a53,0x32a0804540806a80,0x92d98a2840255060,0xc56204d266c98ccc,0xc549d98a5373141,0x4c942c9627d6324f,0x41e432450f870a1a,0x4dec688658a12e99,0x6cca0f280d288934,0xb1b2886204fc6648,0x34517870a2a4c944,0x89900c12f00e2703,0x3f99827132843463,0x592c519260a258a1,0x6c9b00a146e1c28,0x814719421d31e4d6,0xa9062951ec50a198,0x2401aa470e14631a,0x40d54a00ea930115,0x951e63264b8628a5,0x443cc54719881301,0x9e58d93bb1aa7463,0x6e1c28b93550f258,0x6344da680994cf14],#[0x10a470f14031e275,0x14c018a9700d52c0,0x9b630534c4ca64cc,0xc03aa740454e4962,0xc5150014a9f02553,0xd2763194dc63071c,0x542c40a58cd93c18,0x924c951c962a2636,0x18c2a6c3854b26ca,0x3054ec489bcc9102,0xc78c0311631a2a86,0x53b102a933652e06,0xb3365558708c58a5,0x48ab30e1543102a,0xc11a1942710184e0,0x2aec38542c40ab64,0x44628abc0c102807,0x98c158b132b03315,0x10272324567258ac,0x84e6030ad30e151b,0xa90c514d01b29b02,0x699aab632956a650,0xc38562c6cac98a15,0x58ae0cc55298a2b7,0x55d812aba00d5732,0xc831457a06aaf00c,0xe64a9d0c910318d1,0x895533102793264e,0x6246635558c62aa9,0x4ea648ad30e15749,0xdf0f159ca029c340,0x80d2be018573880a,0x2058266cb000915f,0x76f0e161b1aac26,0xf809ac400e39201,0x602b58a0549e8069,0x63eb20c556398a2c,0x811c195a49327592,0xacc92c596c56b298,0x9e66cb380a166c96,0xb0e168b1aad06205,0x720700c394010b4,0xa3e203087c045040,0xb500d93d8132d301,0xb9992d632a5aa628,0x6325b0c408e0cd96,0x70b6a4b0fb31b2d9,0x168b202dc0345b78,0x900e396010b7650,0x628b7c0a96f00d2,0xcad71193ae13155c,0x6ae592c5c8c40b8c,0x5b803cb380717349,0xa58d5743102e7336,0x1227c0185d5870b,0x205d9870bacc5134,0x2b14041608042ed6,0x6f80e2d401259e02,0xf3315dc628b9c075,0xc64bc58c1783102e,0x717a61c2f392c5e4,0xaf60105ea01ab180,0xf203abe00497b808,0xcc996118a2fa0315],#[0x952e83295c065098,0x54fac4c731881759,0xbee4b17731b2ed63,0xf00e2fd0105f9870,0x3283d4648bfc0f17,0x808298917099a2d5,0x13f1922d601c6012,0xd70285b2038c0590,0x6c68c08c717101a2,0x74f580d2c300860,0xa2e90294c804cb44,0x44063a82cc68e698,0x18818219927f326,0x49930592c602c54c,0x28470038c1f0e183,0x4b28ca1840082e30,0x7dc962f06365b465,0xb01c613870c164d5,0x54c2c06585008ac,0xa0f61931db314618,0x2db32a5a4652b30c,0xd466ab94cd132999,0x1898e73102ec3365,0x1c2fc92c500c6483,0x5cc668b34ca184e,0xc380c586806af364,0xb18f1cf31461e06a,0x6205dc64cbb4c954,0x64c498c588b18310,0x18a4962a5635626c,0x1703c62c018c570e,0xcc80c618f11098e3,0x4f14b81431993c45,0x831b03c444020c6a,0x63cc78c758c18e19,0x94040e800431fc3c,0x1522301e6400248,0x32642628bbc0c94c,0xcc618818f99b2483,0x91e1c32292c638c6,0x32664a060c924f1,0x258c898c5883102f,0x48e880432731c64d,0x2f102665003c8980,0x3464ec64c558898a,0xa4b194b1031d32b6,0x1429b01c65725aca,0x6659870c48c514c8,0xc90cc58998a2f202,0x7818b2e01165b258,0x32a44e63c748c519,0x6ac8d8c58a31029c,0x59549832692c4a0c,0xb993565b264cb24c,0x7278bcccc0ed61c2,0xcc99881433001e65,0x41dac3862ac40bd0,0x664050a04098d480,0xd40c99a015333029,0x98f33631d66a06cb,0x36506c4c7558819b,0xace70e19c49630d6,0x9d01b33700e66c01,0x933253a654758c51],#[0xc4aced890d2b102f,0xc15031533d626678,0x34063267ec62cf98,0x85870d064b187b1b,0x714080d3430086,0x1934601e68a03ad1,0xa692652d200d9a38,0xa11894b2b1034a32,0x6e1c34c936697258,0x36694034d24065a,0x48a78c74b318a34e,0x5a899335032569e6,0x536326a4c40a80ca,0xd262d564c1aa4963,0xe1ac49b3579326a,0xf2f501a6b4010d67,0x6b8054d1c099ad80,0x9d881af19b35d335,0x498b5f92c5f4c625,0x1e674024d870e1b0,0x8d78099ae812b4e0,0x8799ab623312d062,0x86356c8c62d8d881,0x1ed9b0e1b2c9635,0x7db480db680136ce,0xb6c02b6d604eda80,0xbe64ed04c7d9c18d,0xd884b4b1036332b6,0x9631062b5f6c4e75,0x26de01cdba4b5b6c,0xdc8079b880d37001,0x5992b740366e6064,0x6252d4c40d48ca5a,0x6cdd64c950b14a85,0x1a380cb77c386ed2,0x7a01e6f203ade007,0x6628d800c5a9814b,0xc75bd98e2633192d,0x2863256fa63cdf0,0x6ff26add64b1bf31,0x30065c0e1c380936,0x18a358035704062d,0x31706660a88c74b6,0xa94cd5c29993843,0xc031337f6256ecc4,0x800f70f870e1a4b1,0x3ee2806dc4809b8,0x6dc6815b8c027716,0xb4d32768463ece4c,0xb0c425b5881ac995,0x64b153315a876273,0x938e00e6ef25adb,0x672203ce40069c78,0xd84cc5c981539202,0xe31896e6206ca66a,0x9316dd258c518d57,0x6ce500a1c349ab81,0x1cb61c31633672a0,0x9931c730068e5c0a,0x4648bf80c9073123,0x8d9ce19939b33073,0x439900c73d870e75,0x740c60e7d8911419,0x8c0d9d10083a163c],#[0xe3a5c3874926ce,0x30750668e9c0a1d3,0x4eaccd9d50123a99,0xd74993ad930758c6,0x330750048ebf0e1,0x878ec98c1d8b143b,0x79da80ebb4008767,0xaff3312de6287d80,0x6f258ed58d9db318,0x80a1dce1c3b89317,0x43bc93c776680ee,0x677a63c8a8044b80,0x920cc5df994bbe32,0xc963c062077c664,0x634776060f0b0e1e,0x4af14075e231e3c3,0x4f218c9713147520,0x7062054e652f18c7,0x3258f218d9e3b193,0x4d1e5e1c3ca93279,0xb3cd02576203af32,0x5106325c8c51de81,0x3d88116194bce325,0xc9936f92c7a0c6cf,0x247a7870f4a4d9e8,0x2ef8079ea00ebcc6,0xb998a3be03677806,0x631d7aa6387a8c64,0xc4ce3d881eb98f3d,0xa9ecb14bd862878e,0x3dcc387b7258f698,0xbc638ed80f1ee80e,0x4049f04a03df6347,0x14bb502675603ce7,0x476a064f840c5e18,0xf88cc18019297431,0x719abe43327c6662,0x6307ccc4af958811,0x6afa58c9f4318be7,0x1c761c3ea92c7a4c,0xec33c7d6078efc0d,0xc04afb64f1f03183,0xcd9db9993ef0297d,0x4a0f6252eac40f00,0x7cb26cf6e4c917b1,0xc0a1aa0123f0c38,0x8143cf934793260d,0x28770078eb00d1f8,0xfcd8a1e3b123f23,0xd20123e6640794c6,0x6287ea678fd00f1,0x1af49901fb31e3d,0xa5fc812bf80117ee,0x39e31e72c634fe80,0xecc40ebccd9d2999,0xe4c918314a106252,0x63f0c387a726cf2,0x86cc048ff0041fd8,0xf04d01dc99e35a02,0x318a3ea9407b9278,0x6207fc064ff70e1e,0x210030e1ffb14b70,0x20131abc76208020,0xa901d2ee01100f0e],#[0x6290140ca020182,0xc960398f40631d79,0x1f6335812663020,0x818c6102d89a0531,0x3f0e20749640d632,0x8149e500d2f00110,0x2080c66cffcc5118,0x50464b20831b3cc6,0x399b413c3882526,0x931c82a0390530e2,0x6610598d2041a040,0xca0bc98410628804,0x3c992c814c6d0600,0x186510680a20ce1c,0xd8a1e531040b3368,0x1c417635838c5306,0x583e03b0780660ee,0x798c64bc98a42003,0x3102aa3357fa63a,0x93682726af2e4b20,0x690840720ce1c414,0x20732040363c8440,0x23c3879cc410770f,0x803aa24034bd0044,0xc521201930102546,0x942732a84c64b094,0x854c4b0a58821419,0xb58c61631842b626,0x61c42f92c85cc650,0x3c8206310c40f218,0xd0d24f219c984326,0x12b1b3cf62086a06,0xd31c86f8710da4ca,0x6290e00c2131a042,0x9a1c998c2732a7a0,0x43c92c876c610e98,0x22c4adbd8821e81b,0xc0221f61c4296368,0x1543f0285140325e,0x5824632f44c52200,0xd0ca61619424832,0x599b433335882655,0x62a876c510d98821,0x7110e4b21d31b442,0x2151a042d3288898,0x4692c7a46291140c,0x20631200962380cc,0xc94be18a44a03589,0x246335846662a2c,0x828c4d04d895e9b1,0x2c0621f61c43792c,0xb2044d0308980491,0x408898790f250217,0x913cc722701a446c,0xef004bd50088a0c6,0x102a82a036c8003d,0x64f14cc5229015c5,0xb22ab13c5462048e,0x21100e8af25b15a4,0xea632f58c5181019,0x70e16cb194583363,0x1445b0268b401116,0x57ae6291740a62e0,0x1818822f99b45e33],#[0x7806462c388c3259,0x198c801b18c0322,0x4b198091e100d465,0x1f58194680318ce0,0x6963571ec405fcc5,0x18711ae4b23531b4,0xc23681246c00c7f,0xa45a31c76c0791b8,0x8b60391c004237b1,0x4803cc0004471634,0x98abd831460604e8,0x2b8e66551c8c6def,0x910989e3ab104743,0xc080447792d8ed25,0xd0128b8021140034,0xc6af658823798a45,0xe23d4964796368f0,0xc163197b46291ef0,0xfac651f0cda04992,0x4c923fe1c47e9328,0x91eb00d3040111c,0x68d26292000ca2f0,0xf818823c194c0232,0x1e1c482932903258,0x118a202060c0224,0x292100ca2f809458,0xa3c98ec7331c8d46,0x8663290ac411f0c7,0x40212230e243c964,0x4f23a19448903c8a,0xa48c01e91603922a,0x8c263d150c70c218,0x64d5edc9646b620,0x80848dc3890b26d2,0x348fc6512380a22a,0xb2400f247b1447d3,0x49812c9201e92203,0xc31930a6292480aa,0x63d164c762b18e1e,0xd201b193f86208c4,0x47f6368f6c6b1d98,0x680392370e1ee496,0xd8d22b98e46d0247,0x8c9400890f2811d,0x43e4056b4c04d620,0xc4c7df618abe231,0xb315c9562091264f,0x1c93125b25e4b24,0x3cc7c0d92000f237,0x1f1b1031b33647c6,0x9b0119340112670e,0x863cf90c5182012c,0x8824219348032584,0x949e63093ac4b271,0x9432592818d64fb1,0x740c11c00e4a2c38,0x9a0304330464638b,0x3c948c6128c0c251,0x129c0a65300cca56,0xc418a4a903295006,0x533060a64a8e4c74,0xc4af958824e19949,0xe255496485626902,0x4ad0349580312af0],#[0x120112ba4c212b14,0xc0793200ca3a0113,0x8a49d03251804b2b,0x596063d008c65f31,0x2c58821319541732,0x9e1c4b293295d259,0x3085c6392d00725,0x7909cc725a81e496,0x25c61e4b763096c6,0x1e02b48202662802,0x263cfb4c55f398a3,0x88245193cba31f97,0x6cbc92c81ac572ed,0x858638fa0c525ec9,0xe18da19194c3431d,0x8044bec3896f26d2,0x3060c04a8ec044c5,0x92900d64f81949e0,0x41192cbf31e7d262,0x2625980c41218c9a,0x63930b0e260c964b,0xc261b1842832885c,0x4a00309892812ca4,0x8c01d3118c26281e,0x409a6400ecc701a9,0x8a4c703299406332,0x192e6608f0c74c61,0x940cd65099949933,0x549642f62a7d4c40,0x93297d2632f24c25,0x38fdf0e22349acc1,0x24c19e3c203c9960,0xcc01097b27921d8c,0x803d33807666808c,0xd668014ccf02876,0xcd20407ba06d344,0x47a63a634c526982,0xc18a9c7310307331,0xc96488632906c630,0x107ef8712ce4c655,0x93540a26580e4d40,0x5119e4d604c77e06,0x80369ae05530a4f2,0xc4d3670e1b4c964d,0xe1b54964db6329b4,0x4de0349ba0393730,0xdd259380caa6f81b,0x6a70e1c4a69367,0x993ef6209c464938,0x69ca0553930e271c,0x39f0e1b5c964e633,0x3b14b6c6209cc04d,0xf9d32593a18c65,0x3f3b006e75809cea,0xe77815cee0279da0,0xe13279b863f364c6,0x2c4263988272195c,0x4b128b15a136273b,0x54f00267e125adb6,0x9d266b39ccc67881,0x998d584b1898f620,0x49ac8d9316dd258c,0x209e606d3c807a55,0x53d4c6a7a61c3716],#[0x7be1c3726209ec66,0xa0369f20693e0042,0x2652b18d9aa3104f,0x527e80c4fcc389f7,0x4ff9369fcc64d0cc,0xe6c4140407a8061c,0xc528161c4186256,0x98cad32986a63add,0x89f60354124b2819,0x4198a1bab1050532,0x461c4ae635a0ec53,0x620a126613fc07a8,0x1b42e4b285318b76,0x687018d0d011a180,0xf731e9e863543c0d,0xc41400caa7e1934,0x4b15731aa8d63132,0xe437935833262dde,0xa11879410d028119,0xc8025bd80450bc40,0x15c8e02783401af,0x2a650635414c525a,0xb44a4b288b105103,0xbe18a28e018a2725,0xd008a298709b1891,0x6b4580468a80837,0x228c61c51763695e,0xd1901f51e01a6480,0x72635418c5193815,0xccae8d19542d31f9,0x13d1d621a38c4146,0xda3d2590b98ae20b,0x948044c980451f92,0xd98c3f3314520032,0x33285a63d070c660,0x4941d8821719b48f,0x29031b4ba626818c,0xf69368fd2654864b,0x6c6d4540429161c1,0xe25849ad2492ca4,0x4b0340a2c039497,0xa4e03149803261e2,0xc58d5bf31052801a,0x98a50dc38a5326d2,0x1ea20038650021bf,0x94ac0ca950185170,0x9018ed1a31c70062,0x9620a5866348cc7a,0x6394bb0e296c9652,0xc698014d2f01ea36,0x26532532a6294c40,0x30655450ca689194,0xd895c0b10291331a,0x15522629a3cc5100,0x8a1b2590758c692b,0x47d8a289994508c3,0xf00ed32008a5b881,0x31d7ea62ae0cc516,0x412d4cae48193c38,0x699c9652a626a12c,0xaf3285640514d24b,0xa6294d70e1c23102,0x4b295b1353633170,0xa2b002932e0114de],#[0x8e46530ecca29c18,0xd98825c19b248332,0x4964b6636872c52f,0x3ca738714b24ca85,0x94ec0c69d014d360,0x999982b332933062,0x9335a6e6654d4cc6,0xc630f18a5c33102b,0xe285c96446635a72,0x52d930a686794330,0xec414f407a9e008,0x40228661c52e9327,0x1953e02a42804c6f,0xea8063b4fc0d9490,0x771882a119554131,0x54962ba6364a6c54,0xea8001b3b30e1c,0x64858c98ee98a541,0xaa1b131b86205286,0xbd636a88c649598a,0x20113b70e1c5c962,0xcaa280f21401a78,0x5547329a8c06d078,0x4a8c5266d882a419,0xbb0e223c9b3f992c,0xd547019a8401d3,0x253386295240caa4,0x8fe98812b194d4a3,0x2549b54b93277325,0x201aa080113bf0e2,0x5507809aa600f29,0xdaa719ad4932aa9a,0x2bb63533ac4153cc,0x1d8711224d5c6496,0x8c52a781354e025a,0x9ad5033152a64a67,0x1840c4ae358815e9,0x43e4b22531ad5163,0xb98f55201ea05871,0x4098cc6ae418812,0x34c2d8f2aa18e553,0x1c8b1055531a4300,0x5663c65c68155003,0xc06d31c0d5ee8045,0x8812c18e99f3143e,0xac6d632896c54d99,0xaae0813c24b263b1,0x8002249c9e558328,0x198b5a3146180626,0x317d6c4132ccda49,0x33c64b1243194926,0x64320558018a5f26,0x2620ab403d5664f2,0x813258d626314b9,0x5298e1e55c334ab6,0x55d325844632e4cc,0xbd8794ea502ae012,0x64b2b019555f314a,0x96563314ac402558,0x4abe6515880d2b24,0x594042b000e56333,0x318a566624ac2669,0x1cacf26159e4b2b,0x595aa4c2b4992568],#[0x2b698e56c01cad72,0x6f31cad72595b8cc,0x4c615c4cc2b83145,0x4b2b9814d6f008ae,0x5570314aea0515d2,0xaea0215de4b2bb19,0xd0c72bb18e573010,0x496571314aeec695,0x14af40395e58c2bc,0x15e40c2bdc965723,0xbe02057b930af066,0xa029ada0115ae4b2,0xc415f8caabec9657,0xa2bf18e58092cafe,0x56e314b00c515f4c,0x4069604cc2c0c96,0x4c52c2318583624b,0x1358792cb0c65561,0x4b15259624c52c40,0x6200d2c580858802,0x499a585328b18639,0x334b1a021618072c,0x2963d892c7198587,0x2c849859092cb1e6,0x8b330b2205163804,0x801d6440a2c88085,0x32c9c96592314b1,0xe59592cb28629630,0xb26c516518a2cb00,0x5cc52cbb18595634,0x814598930b312596,0x34b36c61669892cc,0x1678cc2ce99259c0,0xd0b145a001cb3e03,0x131db446296800aa,0x6516898a2d1c965a,0xb2d218a5a3634b42,0x5a4328b4c0216964,0x5066169cc92d299a,0xc072d50085a9630b,0x85ad92cb586296a,0x2b5cc616b0cc2d50,0x6be4b2d718a5a901,0x80085af930b5a661,0x34b50039684062d,0x49688c62d8b145a7,0x2d918a5aa02ab466,0xb4314b560556ce4b,0x8c516b0c72dac965,0x8d2d9b145ad31cb6,0x45b7630b6cc496d5,0xb746396e58a2dc01,0xe4c52d08075bb624,0xc965bc626b746556,0x34b766696f8ca2de,0x97018c2df9985bd9,0xe19925c2030b8204,0xf008b88c61708042,0x117164b2e08155b,0xb2e21935c302ab80,0x5c6930b8ac6171a4,0x726317200a2e3992,0x98c2e4b145bf31cb,0x85ba00cb4201972],#[0x4b8405572cc72e08,0x6ec092e6c965cc31,0xe00c5cd630b9c019,0x10b7a64973e4b2d,0x1d744ca2e80085d0,0x2e59955c9314b620,0xc5328ba263974a4b,0x462974a4d2e6b145,0x62e9c985d392cb9,0x65d4314b9c6696f8,0xbaac697518a2eac9,0x60042ebc965d6314,0x12dd9008bae6517,0x20bb864976cc6aed,0x977cc52ef0085dd6,0xef9985d931cbc125,0x231cbb40517858c2,0x65178e4b2f098a5e,0x46f1c985e0330bba,0x5d4314bca0337900,0xcec4d799882ec995,0x58a2d118c5e892cb,0x105e9624b746396e,0xabb80397aa4b2f33,0x7acc72f398a5db02,0x6c965e9329bd863b,0x314bde0537b8036f,0x537a1882d198d5d5,0x2ee99a5ea92cb7ac,0xf0314bbc0557b64c,0x66517ca4b2f898ed,0xc72fac965f4314be,0xa5f331cbe8c5177c,0xbc06397d98a2fb31,0xdcc62fab1a5f2628,0x3185b6624bc86517,0x1cbf20517dc072fc,0x1784ca2fd0145b60,0xdcb145e8934bf6c5,0xd634bec6496e8c72,0x2597ecc52dd98e5b,0x82fe98f5e202abf9,0x5be31cbff2597f98,0xff2697f18d2f199a,0xd8d2f731a600040b,0x18601330bdec697b,0xcc07259804023013,0x8164b30100460401,0x318c605930c06c61,0x624c1063181cc930,0x497200a30380e5c8,0x305198609930bcac,0xc028bccc4982d8c,0x6c51808ca2f398c6,0xc62d118c5e8624c1,0x660a314bd203168c,0xc16629838c7306c9,0x3e4c30699860f92c,0x155eb00cbd4c618,0x2cc20c41838cab02,0x97b4c92f600c6119,0x7c9a611634c0a66,0xf324bdc0317b8093,0x2598480a6d30045e],#[0xa709b10612634b3b,0x615030b3d2598518,0x2403184cc92e6006,0x8c52d5015614024c,0x12e18008c2f25985,0x6c36649868c530c8,0x87a4b30eb1061c32,0x818d592314c3e023,0x92cc40c41860caaf,0x31858c6311008621,0x31031061a32abe20,0x93314c4801b88e4b,0x2c417c8c9b0b98d5,0xab0e99a62392cc4,0xe62792cc4c629894,0xc4c6516980431280,0xa0cc314018627334,0x18c622010c52c616,0x28ba00217cc062d6,0x96ccc62d918c62a3,0x1649662b314b5a64,0xc324c5c04b8b4023,0x6298c004717b105d,0x831699562b31ab28,0x5b4318c652598c58,0x6801b8ce4b318b10,0xc9ada98d595314c,0x9a63392cc64c418b,0x8c6a021894043179,0x77cc92fa18c62732,0x698e5e0330bea649,0x1cb500218d98c31,0x21868c7317014628,0x2ee00e629012c360,0x1c010c6f2598d8c5,0xf2618bcca30e98e6,0xa30f18e638010c6,0x63a325b2c0118e4,0xb6ec618f24b31db1,0xf589318194635028,0x98e63e01cb6e0398,0x34c64c698f0c731d,0x18fc0431100e63f6,0x1500e5d0010bec63,0x629c7cc41900043,0xc69904c7320c9664,0x731a31a624628c46,0x644630c86c619080,0x2e62990c03722818,0xd8831b19364631eb,0x9460231cc9125991,0xcc920519224c3009,0x708042e018e5bf31,0x298e5c3010b82021,0x330c95259915882e,0x4192e4b32300464a,0x326808e4c92cc8ec,0x4b32ab8c63d660c5,0xe6619324b3243106,0x4c30199a605328c6,0x8d9c92cc92629936,0xc9e635664c532700,0x464b32831064232a,0x145f7324bf26319],#[0x34ca602194989327,0x9948036d31986513,0x1e99365431eb3462,0x7930cad259955883,0x3d818ca30398e65,0xb32c31059b314c74,0x5a601ccaf2619664,0xb60499664c32d012,0x40772e18c656930c,0x10654319cbc62997,0x4cc32599818ab2fb,0x988072db3125fa32,0xf994663624cba039,0x328cc8c619800732,0x2998c06732b18661,0xb33b1064f31dccc6,0xc8328cd32599a189,0xec499aa4c3043145,0xc933618e66b930cc,0x566e034cda0399a0,0xcd6c415a8c533781,0x940a33519867092c,0xb18672030ce26619,0x24b6ec619cd89334,0x19d40a33ac986743,0x3280e676328b4c02,0x8328ad72599dcc73,0x119e98c33cb1467,0xb337b12e78314ad8,0xe7c010ceb2619ee4,0x8c6359e4c5336008,0xe4b33f31067d32ac,0x85e1624bf66319f,0xcd02031a000333e0,0x9ecca34119867d31,0x198a664019cfec51,0x626cf4c418acc774,0x5182cca342496682,0x34280e684630c14c,0x88040d0e069a180a,0x6039a298c344b126,0xc634682068c028d1,0xa69092cd1e649a38,0xd232596e0c634819,0x498d34918ed8d314,0xc692324d26061a,0x2cb8e651a458c2c5,0x9a558934a18e6949,0x4b99869692cd2a03,0x832ad32639a61893,0x61a60cd34d49669,0x634e314696330d36,0x69d630b58661a70c,0x7e639a7cc734f008,0x64c2fb9926a0628b,0x986a131ccca0399d,0x8d46651a758c3511,0xa90cc30380e69d62,0x3146a5328d40c61,0x314d3c055a98cc35,0x21aa64b3543106a7,0x34f8156aa328d3c0,0xac92cd56c415c0c5,0xa051aa8c734f80e6],#[0x4d354b146a8628d5,0x6ae314d26025ab2,0xd26039ac24b357b1,0xbd8c3590186b1630,0x18a69701ed66039a,0x28d6b259ad1882b9,0x1ac18c3589986970,0x5b81a6b6028d6b26,0x3318d66669ae1893,0xc51a758934c80e6a,0xd35c80e6a0628d48,0x6bc318d76081ae80,0x7e049af81035e998,0xc73604966a1008d,0x966c131dd44629b0,0xd86c49b040c3614,0xb18c736280e6c463,0x318e6c792cd3a629,0x1cd8f261b08cc36,0x69b10ca3648146c8,0x3628156ca01cd866,0xc632ad97259a8cc5,0x6669b364b3663106,0xa366c9a6c7634d9,0x86d0324d9e061b38,0xda2639b480736899,0x4e4b3403106d032a,0x1946d3930da8031b,0x2ad48629b558c367,0x1b5e4b36b3136cf3,0x5018a6d031cdac06,0x7330db1259b44cab,0x1ba940236c4986d,0x736cc966d202ad92,0x6db31cdb4039b680,0xa6c69b64cd36d98e,0x24b35318a6d8934d,0x46d4634db8661b7,0x6dbe629b7809b6e8,0xb8a4b370b106e032,0x398a6e3630b50661,0x314dc9259b74cab5,0x39b964b36f9956a8,0x35498a6e700ddcc0,0xe800cdcb259b9188,0x2049ba00337099a6,0x4b3750156aa008dd,0xa6ec010dd4039bae,0xdda653a38c537599,0x3d883771986bc92c,0x1986bd92cddec53a,0xcde0661bb8c6378,0x1bc40c3778126ed0,0x7418e6f3328de406,0x300cdd2639bd18a3,0x4d5d80237a00c6f,0x837b9936f6314dea,0x6fa030df3259be18,0xecc55aad88362318,0xcc537e00cefb92cd,0xc6fb92cd58c415d,0xcdd4021be18d37a0,0xbf40736d98e6eb31,0xa98e6de010dfc039],#[0x31cdc0021b7cc737,0x39be18a37098e6f7,0x37cb146e231cdfe0,0xe3010df46516a004,0xa653ab4c53621946,0xca37600870092cdf,0xe6e6010dcac51c00,0xdf9269b9d8a36d98,0xbd88380c966ae314,0x98ef01314e05259a,0x28e05259ac18830b,0x9ac4c53818185cd3,0x82814704930e0925,0x2620e0e039c18103,0x661c0ccc3844966b,0x4384820702630e10,0x70b00cd9c639c280,0xa2639b3cc738600c,0x5883631956d031cd,0x966b4620e1d259c3,0xad6ac415ecc5387c,0xb4d8a387c9670e62,0x8820710010e08661,0x314da8c51738c738,0x29c481035cc9668b,0x3898206ba92cd186,0x8d314e2806d5f002,0x7259c558db84b106,0x8c389814712010d7,0x8706030e0a061c41,0xe0ec55ad988388b1,0xdd8838b80f71692c,0x808717034e31259a,0x2cd70c41c58ca38c,0x9c6c0a38d31871a9,0x3698a71d630e38c4,0xe314e3d259c28cab,0xc49a6e4b38fb1366,0xa38f81a6d5028e3e,0x71e31cd34021c818,0x94c61c864b32e18a,0xa4b33c98a721324d,0x96723620e40035c8,0x4e44c69c80063924,0xc964b33d31072493,0x398c72601ce4ac61,0x25cfa011ca0c939,0x29ca9882ee192729,0x39600cf2b92ccfc6,0x22620d966339fcc5,0x4c69cae4b325b137,0xaaf1c985fc324e5,0x872f92ce5cc41cb4,0xbfa019cbcc739680,0xc409b9801257e008,0x310733325e64629c,0x14e6c03bcd64b39a,0x5c8d882ff18cd7f3,0x4c80e73792ce64c5,0x314e70033c35893,0xc4dc91882ff98cd8,0xc39a31a73792ce1c,0x6c4630e74661ce40,0x8f261b3589366312],#[0x8c733280e72d010d,0x94e81314e5e639cb,0x9cca011c9e4b3859,0xc318d39449670c02,0x118a5dc01ce76061,0x92ce7263bcc0c734,0x51ca40a39898e73c,0x39519473a628d886,0x3d028e68c51cf0cc,0x1269cb18d39ab147,0xa79f496683314e7,0x62c329e7c629cfc,0xe4b259b5d8a74231,0x358d30799a73c930,0x98a73f330db0c698,0x28bc7261c9a4b342,0x16b4cc30799a5cd3,0x6c31a5c531cd8f26,0x3628c0a651780cc3,0xc41d000a3a00086d,0x43a1192741324e82,0x744620e84011d0c0,0x8a039d14c63a2312,0x8c53a180f74231ce,0x14744328e8ec41d1,0x8e90651d200d3a3b,0xd24c93a398c74631,0x531274a620e92011,0x624e84649d2cc63a,0x39d08c73a618c744,0x3a618e744328e946,0x45318e9a039d34c9,0x8649d14c63a280e7,0xc73a600e74501ce9,0xe742324e9a631d34,0xe9c051d38c73a118,0x41883a798a744624,0x98c750324e9e649d,0xea0c51d10ca3a8]],52,(((((((((((((((0x88202008 * 2 ^ 60 + 0x78201c08068201) * 2 ^ 60 + 0x608030200a08020) * 2 ^ 60 + 0x200608010200208) * 2 ^ 60 + 0xa81c28070881c2) * 2 ^ 60 + 0x70701c1a07060) * 2 ^ 60 + 0x1c16070501c1207) * 2 ^ 60 + 0x201c04070081c0) * 2 ^ 60 + 0x70787c1c1e0a8) * 2 ^ 60 + 0x741a1d0a070181c) * 2 ^ 60 + 0x586c141a088641) * 2 ^ 60 + 0x219080602a170a0) * 2 ^ 60 + 0x580c160884c0613) * 2 ^ 60 + 0x80480412060201) * 2 ^ 60 + 0x408048200008078) * 2 ^ 60 + 0x1c0c070281c0607),(((0x3ffff00fff0003 * 2 ^ 60 + 0xff80f0000fffff0) * 2 ^ 60 + 0x700f000ffff0c7f) * 2 ^ 60 + 0xf000fffecb4c0f),((((0xc00f0 * 2 ^ 60 + 0xa2ea003c00fc3) * 2 ^ 60 + 0x5d00e83b8ce23f0) * 2 ^ 60 + 0x708e36609930c15) * 2 ^ 60 + 0x4dad5a54acb4c2b)⟩
def c4 : List (Nat × List Nat × Nat × Nat) := [cutFact d2,cutFact d0,cutFact d3,cutFact d1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r4At0 : treeBlock 0 32 (checkRoot d4 c4) = true := by decide +kernel
theorem r4 : treeBlock 0 32 (checkRoot d4 c4) = true := r4At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At0 : treeBlock 0 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At24 : treeBlock 24 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At48 : treeBlock 48 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At72 : treeBlock 72 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At96 : treeBlock 96 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At120 : treeBlock 120 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At144 : treeBlock 144 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At168 : treeBlock 168 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At192 : treeBlock 192 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At216 : treeBlock 216 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At240 : treeBlock 240 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At264 : treeBlock 264 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At288 : treeBlock 288 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At312 : treeBlock 312 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At336 : treeBlock 336 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At360 : treeBlock 360 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At384 : treeBlock 384 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At408 : treeBlock 408 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At432 : treeBlock 432 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At456 : treeBlock 456 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At480 : treeBlock 480 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At504 : treeBlock 504 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At528 : treeBlock 528 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At552 : treeBlock 552 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At576 : treeBlock 576 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At600 : treeBlock 600 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At624 : treeBlock 624 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At648 : treeBlock 648 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At672 : treeBlock 672 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At696 : treeBlock 696 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At720 : treeBlock 720 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At744 : treeBlock 744 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At768 : treeBlock 768 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At792 : treeBlock 792 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At816 : treeBlock 816 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At840 : treeBlock 840 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At864 : treeBlock 864 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At888 : treeBlock 888 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At912 : treeBlock 912 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At936 : treeBlock 936 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At960 : treeBlock 960 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At984 : treeBlock 984 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1008 : treeBlock 1008 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1032 : treeBlock 1032 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1056 : treeBlock 1056 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1080 : treeBlock 1080 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1104 : treeBlock 1104 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1128 : treeBlock 1128 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1152 : treeBlock 1152 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1176 : treeBlock 1176 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1200 : treeBlock 1200 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1224 : treeBlock 1224 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1248 : treeBlock 1248 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1272 : treeBlock 1272 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1296 : treeBlock 1296 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1320 : treeBlock 1320 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1344 : treeBlock 1344 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1368 : treeBlock 1368 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1392 : treeBlock 1392 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1416 : treeBlock 1416 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1440 : treeBlock 1440 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1464 : treeBlock 1464 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1488 : treeBlock 1488 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1512 : treeBlock 1512 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1536 : treeBlock 1536 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1560 : treeBlock 1560 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1584 : treeBlock 1584 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1608 : treeBlock 1608 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1632 : treeBlock 1632 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1656 : treeBlock 1656 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1680 : treeBlock 1680 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1704 : treeBlock 1704 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1728 : treeBlock 1728 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1752 : treeBlock 1752 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1776 : treeBlock 1776 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1800 : treeBlock 1800 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1824 : treeBlock 1824 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1848 : treeBlock 1848 24 (checkNode d4 c4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At1872 : treeBlock 1872 2 (checkNode d4 c4) = true := by decide +kernel
theorem n4 : treeBlock 0 1874 (checkNode d4 c4) = true := (@treeBlock_merge 0 936 938 (checkNode d4 c4) (@treeBlock_merge 0 456 480 (checkNode d4 c4) (@treeBlock_merge 0 216 240 (checkNode d4 c4) (@treeBlock_merge 0 96 120 (checkNode d4 c4) (@treeBlock_merge 0 48 48 (checkNode d4 c4) (@treeBlock_merge 0 24 24 (checkNode d4 c4) n4At0 n4At24) (@treeBlock_merge 48 24 24 (checkNode d4 c4) n4At48 n4At72)) (@treeBlock_merge 96 48 72 (checkNode d4 c4) (@treeBlock_merge 96 24 24 (checkNode d4 c4) n4At96 n4At120) (@treeBlock_merge 144 24 48 (checkNode d4 c4) n4At144 (@treeBlock_merge 168 24 24 (checkNode d4 c4) n4At168 n4At192)))) (@treeBlock_merge 216 120 120 (checkNode d4 c4) (@treeBlock_merge 216 48 72 (checkNode d4 c4) (@treeBlock_merge 216 24 24 (checkNode d4 c4) n4At216 n4At240) (@treeBlock_merge 264 24 48 (checkNode d4 c4) n4At264 (@treeBlock_merge 288 24 24 (checkNode d4 c4) n4At288 n4At312))) (@treeBlock_merge 336 48 72 (checkNode d4 c4) (@treeBlock_merge 336 24 24 (checkNode d4 c4) n4At336 n4At360) (@treeBlock_merge 384 24 48 (checkNode d4 c4) n4At384 (@treeBlock_merge 408 24 24 (checkNode d4 c4) n4At408 n4At432))))) (@treeBlock_merge 456 240 240 (checkNode d4 c4) (@treeBlock_merge 456 120 120 (checkNode d4 c4) (@treeBlock_merge 456 48 72 (checkNode d4 c4) (@treeBlock_merge 456 24 24 (checkNode d4 c4) n4At456 n4At480) (@treeBlock_merge 504 24 48 (checkNode d4 c4) n4At504 (@treeBlock_merge 528 24 24 (checkNode d4 c4) n4At528 n4At552))) (@treeBlock_merge 576 48 72 (checkNode d4 c4) (@treeBlock_merge 576 24 24 (checkNode d4 c4) n4At576 n4At600) (@treeBlock_merge 624 24 48 (checkNode d4 c4) n4At624 (@treeBlock_merge 648 24 24 (checkNode d4 c4) n4At648 n4At672)))) (@treeBlock_merge 696 120 120 (checkNode d4 c4) (@treeBlock_merge 696 48 72 (checkNode d4 c4) (@treeBlock_merge 696 24 24 (checkNode d4 c4) n4At696 n4At720) (@treeBlock_merge 744 24 48 (checkNode d4 c4) n4At744 (@treeBlock_merge 768 24 24 (checkNode d4 c4) n4At768 n4At792))) (@treeBlock_merge 816 48 72 (checkNode d4 c4) (@treeBlock_merge 816 24 24 (checkNode d4 c4) n4At816 n4At840) (@treeBlock_merge 864 24 48 (checkNode d4 c4) n4At864 (@treeBlock_merge 888 24 24 (checkNode d4 c4) n4At888 n4At912)))))) (@treeBlock_merge 936 456 482 (checkNode d4 c4) (@treeBlock_merge 936 216 240 (checkNode d4 c4) (@treeBlock_merge 936 96 120 (checkNode d4 c4) (@treeBlock_merge 936 48 48 (checkNode d4 c4) (@treeBlock_merge 936 24 24 (checkNode d4 c4) n4At936 n4At960) (@treeBlock_merge 984 24 24 (checkNode d4 c4) n4At984 n4At1008)) (@treeBlock_merge 1032 48 72 (checkNode d4 c4) (@treeBlock_merge 1032 24 24 (checkNode d4 c4) n4At1032 n4At1056) (@treeBlock_merge 1080 24 48 (checkNode d4 c4) n4At1080 (@treeBlock_merge 1104 24 24 (checkNode d4 c4) n4At1104 n4At1128)))) (@treeBlock_merge 1152 120 120 (checkNode d4 c4) (@treeBlock_merge 1152 48 72 (checkNode d4 c4) (@treeBlock_merge 1152 24 24 (checkNode d4 c4) n4At1152 n4At1176) (@treeBlock_merge 1200 24 48 (checkNode d4 c4) n4At1200 (@treeBlock_merge 1224 24 24 (checkNode d4 c4) n4At1224 n4At1248))) (@treeBlock_merge 1272 48 72 (checkNode d4 c4) (@treeBlock_merge 1272 24 24 (checkNode d4 c4) n4At1272 n4At1296) (@treeBlock_merge 1320 24 48 (checkNode d4 c4) n4At1320 (@treeBlock_merge 1344 24 24 (checkNode d4 c4) n4At1344 n4At1368))))) (@treeBlock_merge 1392 240 242 (checkNode d4 c4) (@treeBlock_merge 1392 120 120 (checkNode d4 c4) (@treeBlock_merge 1392 48 72 (checkNode d4 c4) (@treeBlock_merge 1392 24 24 (checkNode d4 c4) n4At1392 n4At1416) (@treeBlock_merge 1440 24 48 (checkNode d4 c4) n4At1440 (@treeBlock_merge 1464 24 24 (checkNode d4 c4) n4At1464 n4At1488))) (@treeBlock_merge 1512 48 72 (checkNode d4 c4) (@treeBlock_merge 1512 24 24 (checkNode d4 c4) n4At1512 n4At1536) (@treeBlock_merge 1560 24 48 (checkNode d4 c4) n4At1560 (@treeBlock_merge 1584 24 24 (checkNode d4 c4) n4At1584 n4At1608)))) (@treeBlock_merge 1632 120 122 (checkNode d4 c4) (@treeBlock_merge 1632 48 72 (checkNode d4 c4) (@treeBlock_merge 1632 24 24 (checkNode d4 c4) n4At1632 n4At1656) (@treeBlock_merge 1680 24 48 (checkNode d4 c4) n4At1680 (@treeBlock_merge 1704 24 24 (checkNode d4 c4) n4At1704 n4At1728))) (@treeBlock_merge 1752 48 74 (checkNode d4 c4) (@treeBlock_merge 1752 24 24 (checkNode d4 c4) n4At1752 n4At1776) (@treeBlock_merge 1800 24 50 (checkNode d4 c4) n4At1800 (@treeBlock_merge 1824 24 26 (checkNode d4 c4) n4At1824 (@treeBlock_merge 1848 24 2 (checkNode d4 c4) n4At1848 n4At1872))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4 : Lower d4.mask d4.roots (resultWord d4) (d4.fuel+1) :=
  certificateLower d4 c4 (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b1) b3) b0) b2) (by decide +kernel) r4 n4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d5 : SearchCertificate := ⟨18446744073709551615,[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320],10,0,1,1,1,1,#[],#[],#[],52,(((((((((((((((0x1a8f4683c * 2 ^ 60 + 0x188e460381a8dc6) * 2 ^ 60 + 0x836188cc6032078) * 2 ^ 60 + 0xbc1c2e128b41a2d) * 2 ^ 60 + 0x120b0182c058ac1) * 2 ^ 60 + 0x42a108a41229100) * 2 ^ 60 + 0xa04a27120980c26) * 2 ^ 60 + 0x1088c0623100880) * 2 ^ 60 + 0x4220787c1c1e0a8) * 2 ^ 60 + 0x741a1d0a070181c) * 2 ^ 60 + 0x586c141a088641) * 2 ^ 60 + 0x219080602a170a0) * 2 ^ 60 + 0x580c160884c0613) * 2 ^ 60 + 0x80480412060201) * 2 ^ 60 + 0x408048200008078) * 2 ^ 60 + 0x1c0c070281c0607),(((((0xfff * 2 ^ 60 + 0xfffc000000ff000) * 2 ^ 60 + 0x3ffff00f0ffe03) * 2 ^ 60 + 0xff80f0ccfc1c3f0) * 2 ^ 60 + 0x700f0fc31ff0c7f) * 2 ^ 60 + 0xfaab2d32cb4c0f),(((((0xff2 * 2 ^ 60 + 0x8ba8000000ff000) * 2 ^ 60 + 0xa2ea0000d7403) * 2 ^ 60 + 0x5d00e8ccfc1c3f0) * 2 ^ 60 + 0x708e00c30570c15) * 2 ^ 60 + 0x4daab2d32cb4c2b)⟩
def c5 : List (Nat × List Nat × Nat × Nat) := [cutFact d4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r5At0 : treeBlock 0 64 (checkRoot d5 c5) = true := by decide +kernel
theorem r5 : treeBlock 0 64 (checkRoot d5 c5) = true := r5At0
theorem n5 : treeBlock 0 0 (checkNode d5 c5) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5 : Lower d5.mask d5.roots (resultWord d5) (d5.fuel+1) :=
  certificateLower d5 c5 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b4) (by decide +kernel) r5 n5

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 6 → Bool) : Bool := (18432388630850568576 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[
  ⟨.or,[1,3]⟩,
  ⟨.and,[0,2]⟩,
  ⟨.or,[3,7]⟩,
  ⟨.or,[0,2]⟩,
  ⟨.or,[9,1]⟩,
  ⟨.and,[10,3]⟩,
  ⟨.not,[11]⟩,
  ⟨.and,[8,12]⟩,
  ⟨.or,[4,5]⟩,
  ⟨.or,[14,13]⟩,
  ⟨.and,[6,15]⟩], 16⟩

set_option maxRecDepth 12000 in
theorem upper : HasCircuitSize 6 target 11 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo,witness]
  · decide +kernel

theorem lower (t : ℕ) (h : HasCircuitSize 6 target t) : 11 ≤ t := by
  let raw : List (BitVec (2^6)) := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
  let goal : BitVec (2^6) := 18432388630850568576
  have cert : Lower (fullMask 64) d5.roots goal.toNat 11 := b5
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) cert
  exact hcsLower raw goal 11 target (by decide +kernel) (by decide +kernel) root t h

end PEqualNP.Outside.V_meta_126494__k11.Certificate

open PEqualNP.Outside.V_meta_126494__k11.Certificate in
theorem PEqualNP.Outside.V_meta_126494__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630850568576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630850568576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨upper, lower⟩
