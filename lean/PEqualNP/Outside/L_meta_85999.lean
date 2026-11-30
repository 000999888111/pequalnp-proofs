import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_85999_aux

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

def sBase : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def sGoal : Nat := 0xeee8eaa8eee0e080
def emptyMoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def emptyMoves := dagMoves emptyMoveCert
theorem emptyAutos (m g : Nat) : DagMovesOK m g 64 emptyMoves := dagMovesOfCheck rfl
def s0Mask : Nat := 0x222200002222
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [2, 3, 5]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 4, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Witnesses := unpackWitnesses s0StockWords [6665, 268805, 543237]
def s0Sample : (Nat × Nat) := (0x8b40a2904894420d108b4122d028b4022900894020d108a41229108940a25048340a0d, 16)
def s0Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s0Tags := dagTraceTags s0Mask 16 (dagTagBases s0StockWords 0xefbcdf73becf 0x182824124205 16) 3 s0Data
def s0States := dagTrace s0Mask s0StockWords 3 s0Data
def s0Check := dagCheckNode s0Mask s0Goal none (dagKnownCloses s0Goal s0Cuts) 1 s0States emptyMoves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool := let s := rootState s0StockWords 3 token; !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal none (dagKnownCloses s0Goal s0Cuts) s || dagRef 1 s0States emptyMoves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 8 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal none (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 1 s0States emptyMoves s0Links 0) s0StockWords 3 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0B0 : treeBlock 0 1 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 1 s0Check = true := s0B0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s0Mask s0Goal) _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp only [s0Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s1Mask : Nat := 0x44444444
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [2, 3, 4]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 4, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Witnesses := unpackWitnesses s1StockWords [7178, 269318, 535558]
def s1Sample : (Nat × Nat) := (0x10780c1a05058240e09078141e03078041a01058040e09068141a090580c16050380c0e, 16)
def s1Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s1Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s1Tags := dagTraceTags s1Mask 16 (dagTagBases s1StockWords 0xefbcdf73becf 0x182824124205 16) 3 s1Data
def s1States := dagTrace s1Mask s1StockWords 3 s1Data
def s1Check := dagCheckNode s1Mask s1Goal none (dagKnownCloses s1Goal s1Cuts) 1 s1States emptyMoves s1Links s1Sample s1Tags
def s1RootAt (token : Nat) : Bool := let s := rootState s1StockWords 3 token; !dagAllowedRoot s1Witnesses s.2.1 || dagLocal s1Mask s1Goal none (dagKnownCloses s1Goal s1Cuts) s || dagRef 1 s1States emptyMoves s1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RootBlock0 : treeBlock 0 8 s1RootAt = true := by decide +kernel
theorem s1Roots : dagCheckRoots s1Mask s1Goal none (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 1 s1States emptyMoves s1Links 0) s1StockWords 3 = true := s1RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1B0 : treeBlock 0 1 s1Check = true := by decide +kernel
theorem s1Blocks : treeBlock 0 1 s1Check = true := s1B0
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s1Mask s1Goal) _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · simp only [s1Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s2Mask : Nat := 0x4444444400000000
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [2, 3, 4]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 4, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Witnesses := unpackWitnesses s2StockWords [23594, 285734, 551974]
def s2Sample : (Nat × Nat) := (0x110f84c3a150d8642e190f8543e130f8443a110d8442e190e8543a190d84c36150b84c2e, 16)
def s2Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s2Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s2Tags := dagTraceTags s2Mask 16 (dagTagBases s2StockWords 0xefbcdf73becf 0x182824124205 16) 3 s2Data
def s2States := dagTrace s2Mask s2StockWords 3 s2Data
def s2Check := dagCheckNode s2Mask s2Goal none (dagKnownCloses s2Goal s2Cuts) 1 s2States emptyMoves s2Links s2Sample s2Tags
def s2RootAt (token : Nat) : Bool := let s := rootState s2StockWords 3 token; !dagAllowedRoot s2Witnesses s.2.1 || dagLocal s2Mask s2Goal none (dagKnownCloses s2Goal s2Cuts) s || dagRef 1 s2States emptyMoves s2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootBlock0 : treeBlock 0 8 s2RootAt = true := by decide +kernel
theorem s2Roots : dagCheckRoots s2Mask s2Goal none (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 1 s2States emptyMoves s2Links 0) s2StockWords 3 = true := s2RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2B0 : treeBlock 0 1 s2Check = true := by decide +kernel
theorem s2Blocks : treeBlock 0 1 s2Check = true := s2B0
theorem s2Known : Known s2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s2Mask s2Goal) _ _ _ s2Known _ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2StockWords; decide +kernel
  · decide +kernel
  · simp only [s2Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s3Mask : Nat := 0x22222222
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [2, 3, 4]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 4, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := []
def s3Witnesses := unpackWitnesses s3StockWords [6665, 268805, 535045]
def s3Sample : (Nat × Nat) := (0x8740a1904854220d08874121d02874021900854020d088641219088540a15048340a0d, 16)
def s3Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s3Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s3Tags := dagTraceTags s3Mask 16 (dagTagBases s3StockWords 0xefbcdf73becf 0x182824124205 16) 3 s3Data
def s3States := dagTrace s3Mask s3StockWords 3 s3Data
def s3Check := dagCheckNode s3Mask s3Goal none (dagKnownCloses s3Goal s3Cuts) 1 s3States emptyMoves s3Links s3Sample s3Tags
def s3RootAt (token : Nat) : Bool := let s := rootState s3StockWords 3 token; !dagAllowedRoot s3Witnesses s.2.1 || dagLocal s3Mask s3Goal none (dagKnownCloses s3Goal s3Cuts) s || dagRef 1 s3States emptyMoves s3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootBlock0 : treeBlock 0 8 s3RootAt = true := by decide +kernel
theorem s3Roots : dagCheckRoots s3Mask s3Goal none (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 1 s3States emptyMoves s3Links 0) s3StockWords 3 = true := s3RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3B0 : treeBlock 0 1 s3Check = true := by decide +kernel
theorem s3Blocks : treeBlock 0 1 s3Check = true := s3B0
theorem s3Known : Known s3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s3Mask s3Goal) _ _ _ s3Known _ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3StockWords; decide +kernel
  · decide +kernel
  · simp only [s3Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s4Mask : Nat := 0xaa000000aa
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [1, 2, 5]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 4, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Witnesses := unpackWitnesses s4StockWords [3589, 265731, 542211]
def s4Sample : (Nat × Nat) := (0x89c06250288c42071089c0a270189c02250088c0207108940a251088c06230281c0607, 16)
def s4Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s4Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s4Tags := dagTraceTags s4Mask 16 (dagTagBases s4StockWords 0xefbcdf73becf 0x182824124205 16) 3 s4Data
def s4States := dagTrace s4Mask s4StockWords 3 s4Data
def s4Check := dagCheckNode s4Mask s4Goal none (dagKnownCloses s4Goal s4Cuts) 1 s4States emptyMoves s4Links s4Sample s4Tags
def s4RootAt (token : Nat) : Bool := let s := rootState s4StockWords 3 token; !dagAllowedRoot s4Witnesses s.2.1 || dagLocal s4Mask s4Goal none (dagKnownCloses s4Goal s4Cuts) s || dagRef 1 s4States emptyMoves s4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock0 : treeBlock 0 8 s4RootAt = true := by decide +kernel
theorem s4Roots : dagCheckRoots s4Mask s4Goal none (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 1 s4States emptyMoves s4Links 0) s4StockWords 3 = true := s4RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4B0 : treeBlock 0 1 s4Check = true := by decide +kernel
theorem s4Blocks : treeBlock 0 1 s4Check = true := s4B0
theorem s4Known : Known s4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s4Mask s4Goal) _ _ _ s4Known _ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4StockWords; decide +kernel
  · decide +kernel
  · simp only [s4Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s5Mask : Nat := 0xf000f0
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 4]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 4, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Witnesses := unpackWitnesses s5StockWords [3590, 265733, 535045]
def s5Sample : (Nat × Nat) := (0x205c0a160305428070a05c0c170285c08160205408070a0580c160a0540a150301c0a07, 16)
def s5Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s5Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s5Tags := dagTraceTags s5Mask 16 (dagTagBases s5StockWords 0xefbcdf73becf 0x182824124205 16) 3 s5Data
def s5States := dagTrace s5Mask s5StockWords 3 s5Data
def s5Check := dagCheckNode s5Mask s5Goal none (dagKnownCloses s5Goal s5Cuts) 1 s5States emptyMoves s5Links s5Sample s5Tags
def s5RootAt (token : Nat) : Bool := let s := rootState s5StockWords 3 token; !dagAllowedRoot s5Witnesses s.2.1 || dagLocal s5Mask s5Goal none (dagKnownCloses s5Goal s5Cuts) s || dagRef 1 s5States emptyMoves s5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5RootBlock0 : treeBlock 0 8 s5RootAt = true := by decide +kernel
theorem s5Roots : dagCheckRoots s5Mask s5Goal none (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 1 s5States emptyMoves s5Links 0) s5StockWords 3 = true := s5RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5B0 : treeBlock 0 1 s5Check = true := by decide +kernel
theorem s5Blocks : treeBlock 0 1 s5Check = true := s5B0
theorem s5Known : Known s5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s5Mask s5Goal) _ _ _ s5Known _ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5StockWords; decide +kernel
  · decide +kernel
  · simp only [s5Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s6Mask : Nat := 0xf0f000000000000
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 3]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 4, s6Goal)
def s6Cuts : List (Nat × List Nat × Nat × Nat) := []
def s6Witnesses := unpackWitnesses s6StockWords [26162, 288305, 553521]
def s6Sample : (Nat × Nat) := (0x180ec623a190e470331c0ec643b188ec603a180e460331c0e8643a1c0e46239190cc6233, 16)
def s6Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s6Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s6Tags := dagTraceTags s6Mask 16 (dagTagBases s6StockWords 0xefbcdf73becf 0x182824124205 16) 3 s6Data
def s6States := dagTrace s6Mask s6StockWords 3 s6Data
def s6Check := dagCheckNode s6Mask s6Goal none (dagKnownCloses s6Goal s6Cuts) 1 s6States emptyMoves s6Links s6Sample s6Tags
def s6RootAt (token : Nat) : Bool := let s := rootState s6StockWords 3 token; !dagAllowedRoot s6Witnesses s.2.1 || dagLocal s6Mask s6Goal none (dagKnownCloses s6Goal s6Cuts) s || dagRef 1 s6States emptyMoves s6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootBlock0 : treeBlock 0 8 s6RootAt = true := by decide +kernel
theorem s6Roots : dagCheckRoots s6Mask s6Goal none (dagKnownCloses s6Goal s6Cuts) s6Witnesses (dagRef 1 s6States emptyMoves s6Links 0) s6StockWords 3 = true := s6RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6B0 : treeBlock 0 1 s6Check = true := by decide +kernel
theorem s6Blocks : treeBlock 0 1 s6Check = true := s6B0
theorem s6Known : Known s6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s6Mask s6Goal) _ _ _ s6Known _ s6Roots s6Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6StockWords; decide +kernel
  · decide +kernel
  · simp only [s6Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s7Mask : Nat := 0xf0f0
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 3]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 4, s7Goal)
def s7Cuts : List (Nat × List Nat × Nat × Nat) := []
def s7Witnesses := unpackWitnesses s7StockWords [3590, 265733, 530949]
def s7Sample : (Nat × Nat) := (0x203c0a0e0303418070603c0c0f0283c080e020340807060380c0e060340a0d0301c0a07, 16)
def s7Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s7Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s7Tags := dagTraceTags s7Mask 16 (dagTagBases s7StockWords 0xefbcdf73becf 0x182824124205 16) 3 s7Data
def s7States := dagTrace s7Mask s7StockWords 3 s7Data
def s7Check := dagCheckNode s7Mask s7Goal none (dagKnownCloses s7Goal s7Cuts) 1 s7States emptyMoves s7Links s7Sample s7Tags
def s7RootAt (token : Nat) : Bool := let s := rootState s7StockWords 3 token; !dagAllowedRoot s7Witnesses s.2.1 || dagLocal s7Mask s7Goal none (dagKnownCloses s7Goal s7Cuts) s || dagRef 1 s7States emptyMoves s7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7RootBlock0 : treeBlock 0 8 s7RootAt = true := by decide +kernel
theorem s7Roots : dagCheckRoots s7Mask s7Goal none (dagKnownCloses s7Goal s7Cuts) s7Witnesses (dagRef 1 s7States emptyMoves s7Links 0) s7StockWords 3 = true := s7RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7B0 : treeBlock 0 1 s7Check = true := by decide +kernel
theorem s7Blocks : treeBlock 0 1 s7Check = true := s7B0
theorem s7Known : Known s7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s7Mask s7Goal) _ _ _ s7Known _ s7Roots s7Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7StockWords; decide +kernel
  · decide +kernel
  · simp only [s7Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s8Mask : Nat := 0xff000000000000
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 2]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 4, s8Goal)
def s8Cuts : List (Nat × List Nat × Nat × Nat) := []
def s8Witnesses := unpackWitnesses s8StockWords [26162, 288305, 551473]
def s8Sample : (Nat × Nat) := (0x180dc6236190d468331a0dc6437188dc6036180d460331a0d864361a0d46235190cc6233, 16)
def s8Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s8Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s8Tags := dagTraceTags s8Mask 16 (dagTagBases s8StockWords 0xefbcdf73becf 0x182824124205 16) 3 s8Data
def s8States := dagTrace s8Mask s8StockWords 3 s8Data
def s8Check := dagCheckNode s8Mask s8Goal none (dagKnownCloses s8Goal s8Cuts) 1 s8States emptyMoves s8Links s8Sample s8Tags
def s8RootAt (token : Nat) : Bool := let s := rootState s8StockWords 3 token; !dagAllowedRoot s8Witnesses s.2.1 || dagLocal s8Mask s8Goal none (dagKnownCloses s8Goal s8Cuts) s || dagRef 1 s8States emptyMoves s8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8RootBlock0 : treeBlock 0 8 s8RootAt = true := by decide +kernel
theorem s8Roots : dagCheckRoots s8Mask s8Goal none (dagKnownCloses s8Goal s8Cuts) s8Witnesses (dagRef 1 s8States emptyMoves s8Links 0) s8StockWords 3 = true := s8RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8B0 : treeBlock 0 1 s8Check = true := by decide +kernel
theorem s8Blocks : treeBlock 0 1 s8Check = true := s8B0
theorem s8Known : Known s8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s8Mask s8Goal) _ _ _ s8Known _ s8Roots s8Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s8StockWords; decide +kernel
  · decide +kernel
  · simp only [s8Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s9Mask : Nat := 0x4444444444444444
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [2, 3, 4, 5]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 4, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s9Witnesses := unpackWitnesses s9StockWords [7178, 269318, 535558]
def s9Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s9Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s9States := dagTrace s9Mask s9StockWords 3 s9Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Roots : dagCheckRoots s9Mask s9Goal none (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 0 s9States emptyMoves s9Links 0) s9StockWords 3 = true := by decide +kernel
theorem s9Blocks : treeBlock 0 0 (dagCheckNode s9Mask s9Goal none (dagKnownCloses s9Goal s9Cuts) 0 s9States emptyMoves s9Links (0, 0) (fun _ => [])) = true := rfl
theorem s9Known : Known s9Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s9Mask s9Goal) _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9StockWords; decide +kernel
  · decide +kernel
  · simp only [s9Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s10Mask : Nat := 0x2222222222222222
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [2, 3, 4, 5]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 5, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s10Witnesses := unpackWitnesses s10StockWords [6665, 268805, 535045, 805381]
def s10Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s10Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s10States := dagTrace s10Mask s10StockWords 4 s10Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Roots : dagCheckRoots s10Mask s10Goal none (dagKnownCloses s10Goal s10Cuts) s10Witnesses (dagRef 0 s10States emptyMoves s10Links 0) s10StockWords 4 = true := by decide +kernel
theorem s10Blocks : treeBlock 0 0 (dagCheckNode s10Mask s10Goal none (dagKnownCloses s10Goal s10Cuts) 0 s10States emptyMoves s10Links (0, 0) (fun _ => [])) = true := rfl
theorem s10Known : Known s10Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s10Mask s10Goal) _ _ _ s10Known _ s10Roots s10Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10StockWords; decide +kernel
  · decide +kernel
  · simp only [s10Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s11Mask : Nat := 0xa0a0a0a0a0a0a0a
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [1, 3, 4, 5]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 4, s11Goal)
def s11Cuts : List (Nat × List Nat × Nat × Nat) := []
def s11Witnesses := unpackWitnesses s11StockWords [17953, 274961, 537097, 804355]
def s11Sample : (Nat × Nat) := (0x108ec223b048ec063b098e41639008e41633008cc622b098ac022b088a406290888c12231886c021b108640619188ec263b058ec4239088e41239108cc2233018cc422b048ac062b188a41629008a462230988c16230088c221b0486c061b188642619058640219188e46233098cc162b108a412291088c06230986c161b088641219, 58)
def s11Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def s11Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s11Tags := dagTraceTags s11Mask 58 (dagTagBases s11StockWords 0xffff0ffffe03fc3fe03ffe007fe0ffe7cffc7e1fe73fc7cf38fc7f073c 0x8040a924902328121aa324264ce0a2501024244885147490582531631c 58) 3 s11Data
def s11States := dagTrace s11Mask s11StockWords 3 s11Data
def s11Check := dagCheckNode s11Mask s11Goal none (dagKnownCloses s11Goal s11Cuts) 1 s11States emptyMoves s11Links s11Sample s11Tags
def s11RootAt (token : Nat) : Bool := let s := rootState s11StockWords 3 token; !dagAllowedRoot s11Witnesses s.2.1 || dagLocal s11Mask s11Goal none (dagKnownCloses s11Goal s11Cuts) s || dagRef 1 s11States emptyMoves s11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11RootBlock0 : treeBlock 0 16 s11RootAt = true := by decide +kernel
theorem s11Roots : dagCheckRoots s11Mask s11Goal none (dagKnownCloses s11Goal s11Cuts) s11Witnesses (dagRef 1 s11States emptyMoves s11Links 0) s11StockWords 3 = true := s11RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11B0 : treeBlock 0 1 s11Check = true := by decide +kernel
theorem s11Blocks : treeBlock 0 1 s11Check = true := s11B0
theorem s11Known : Known s11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s11Mask s11Goal) _ _ _ s11Known _ s11Roots s11Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11StockWords; decide +kernel
  · decide +kernel
  · simp only [s11Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s12Mask : Nat := 0xaa00aa00aa00aa
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [1, 2, 4, 5]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 5, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact]
def s12Witnesses := unpackWitnesses s12StockWords [3589, 265731, 535045, 804355]
def s12Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s12Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s12States := dagTrace s12Mask s12StockWords 4 s12Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Roots : dagCheckRoots s12Mask s12Goal none (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 0 s12States emptyMoves s12Links 0) s12StockWords 4 = true := by decide +kernel
theorem s12Blocks : treeBlock 0 0 (dagCheckNode s12Mask s12Goal none (dagKnownCloses s12Goal s12Cuts) 0 s12States emptyMoves s12Links (0, 0) (fun _ => [])) = true := rfl
theorem s12Known : Known s12Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s12Mask s12Goal) _ _ _ s12Known _ s12Roots s12Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s12StockWords; decide +kernel
  · decide +kernel
  · simp only [s12Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s13Mask : Nat := 0xaaaa0000aaaa
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [1, 2, 3, 5]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 5, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s13Witnesses := unpackWitnesses s13StockWords [3589, 265731, 530949, 804355]
def s13Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s13Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s13States := dagTrace s13Mask s13StockWords 4 s13Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Roots : dagCheckRoots s13Mask s13Goal none (dagKnownCloses s13Goal s13Cuts) s13Witnesses (dagRef 0 s13States emptyMoves s13Links 0) s13StockWords 4 = true := by decide +kernel
theorem s13Blocks : treeBlock 0 0 (dagCheckNode s13Mask s13Goal none (dagKnownCloses s13Goal s13Cuts) 0 s13States emptyMoves s13Links (0, 0) (fun _ => [])) = true := rfl
theorem s13Known : Known s13Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s13Mask s13Goal) _ _ _ s13Known _ s13Roots s13Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s13StockWords; decide +kernel
  · decide +kernel
  · simp only [s13Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s14Mask : Nat := 0x55555555
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [1, 2, 3, 4]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 5, s14Goal)
def s14Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s14Witnesses := unpackWitnesses s14StockWords [7180, 269322, 531462, 797702]
def s14Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s14Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s14States := dagTrace s14Mask s14StockWords 4 s14Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Roots : dagCheckRoots s14Mask s14Goal none (dagKnownCloses s14Goal s14Cuts) s14Witnesses (dagRef 0 s14States emptyMoves s14Links 0) s14StockWords 4 = true := by decide +kernel
theorem s14Blocks : treeBlock 0 0 (dagCheckNode s14Mask s14Goal none (dagKnownCloses s14Goal s14Cuts) 0 s14States emptyMoves s14Links (0, 0) (fun _ => [])) = true := rfl
theorem s14Known : Known s14Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s14Mask s14Goal) _ _ _ s14Known _ s14Roots s14Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s14StockWords; decide +kernel
  · decide +kernel
  · simp only [s14Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s15Mask : Nat := 0x5555555500000000
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [1, 2, 3, 4]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 5, s15Goal)
def s15Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s15Witnesses := unpackWitnesses s15StockWords [23596, 285738, 547878, 814118]
def s15Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s15Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s15States := dagTrace s15Mask s15StockWords 4 s15Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Roots : dagCheckRoots s15Mask s15Goal none (dagKnownCloses s15Goal s15Cuts) s15Witnesses (dagRef 0 s15States emptyMoves s15Links 0) s15StockWords 4 = true := by decide +kernel
theorem s15Blocks : treeBlock 0 0 (dagCheckNode s15Mask s15Goal none (dagKnownCloses s15Goal s15Cuts) 0 s15States emptyMoves s15Links (0, 0) (fun _ => [])) = true := rfl
theorem s15Known : Known s15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s15Mask s15Goal) _ _ _ s15Known _ s15Roots s15Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s15StockWords; decide +kernel
  · decide +kernel
  · simp only [s15Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s16Mask : Nat := 0xaaaaaaaa
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [1, 2, 3, 4]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 5, s16Goal)
def s16Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact]
def s16Witnesses := unpackWitnesses s16StockWords [3589, 265731, 530949, 797189]
def s16Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s16Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s16States := dagTrace s16Mask s16StockWords 4 s16Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Roots : dagCheckRoots s16Mask s16Goal none (dagKnownCloses s16Goal s16Cuts) s16Witnesses (dagRef 0 s16States emptyMoves s16Links 0) s16StockWords 4 = true := by decide +kernel
theorem s16Blocks : treeBlock 0 0 (dagCheckNode s16Mask s16Goal none (dagKnownCloses s16Goal s16Cuts) 0 s16States emptyMoves s16Links (0, 0) (fun _ => [])) = true := rfl
theorem s16Known : Known s16Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s16Mask s16Goal) _ _ _ s16Known _ s16Roots s16Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s16StockWords; decide +kernel
  · decide +kernel
  · simp only [s16Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s17Mask : Nat := 0xcc00cc00cc00cc
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 2, 4, 5]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 4, s17Goal)
def s17Cuts : List (Nat × List Nat × Nat × Nat) := []
def s17Witnesses := unpackWitnesses s17StockWords [3590, 265731, 535558, 804355]
def s17Sample : (Nat × Nat) := (0x110dc2437030dc0637098d80436130cc04331909c26270109c24230308c64171305c04171105806161101c2407190dc4c37098dc4436090d80c36110cc2433018cc44270309c06271908c4c230988c04230905c0c170185c6416130582616010584c070981c0407190d84c36190cc26331309c44230188c2617090580c160301c0607, 58)
def s17Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def s17Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s17Tags := dagTraceTags s17Mask 58 (dagTagBases s17StockWords 0xfff80ffff003f83fc1f3fe03f8f1cfce7ffc70fff27fcffcf8fff873f3 0x8286ad24c193b0123506a42a52b18220a0442449121861010824892131 58) 3 s17Data
def s17States := dagTrace s17Mask s17StockWords 3 s17Data
def s17Check := dagCheckNode s17Mask s17Goal none (dagKnownCloses s17Goal s17Cuts) 1 s17States emptyMoves s17Links s17Sample s17Tags
def s17RootAt (token : Nat) : Bool := let s := rootState s17StockWords 3 token; !dagAllowedRoot s17Witnesses s.2.1 || dagLocal s17Mask s17Goal none (dagKnownCloses s17Goal s17Cuts) s || dagRef 1 s17States emptyMoves s17Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17RootBlock0 : treeBlock 0 16 s17RootAt = true := by decide +kernel
theorem s17Roots : dagCheckRoots s17Mask s17Goal none (dagKnownCloses s17Goal s17Cuts) s17Witnesses (dagRef 1 s17States emptyMoves s17Links 0) s17StockWords 3 = true := s17RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17B0 : treeBlock 0 1 s17Check = true := by decide +kernel
theorem s17Blocks : treeBlock 0 1 s17Check = true := s17B0
theorem s17Known : Known s17Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s17Mask s17Goal) _ _ _ s17Known _ s17Roots s17Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s17StockWords; decide +kernel
  · decide +kernel
  · simp only [s17Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s18Mask : Nat := 0x333300003333
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 2, 3, 5]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 5, s18Goal)
def s18Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s18Witnesses := unpackWitnesses s18StockWords [6668, 268809, 530949, 805381]
def s18Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s18Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s18States := dagTrace s18Mask s18StockWords 4 s18Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Roots : dagCheckRoots s18Mask s18Goal none (dagKnownCloses s18Goal s18Cuts) s18Witnesses (dagRef 0 s18States emptyMoves s18Links 0) s18StockWords 4 = true := by decide +kernel
theorem s18Blocks : treeBlock 0 0 (dagCheckNode s18Mask s18Goal none (dagKnownCloses s18Goal s18Cuts) 0 s18States emptyMoves s18Links (0, 0) (fun _ => [])) = true := rfl
theorem s18Known : Known s18Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s18Mask s18Goal) _ _ _ s18Known _ s18Roots s18Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s18StockWords; decide +kernel
  · decide +kernel
  · simp only [s18Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s19Mask : Nat := 0xcccc0000cccc
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 2, 3, 5]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 4, s19Goal)
def s19Cuts : List (Nat × List Nat × Nat × Nat) := []
def s19Witnesses := unpackWitnesses s19StockWords [3590, 265731, 531462, 804355]
def s19Sample : (Nat × Nat) := (0x110bc142f030bc062f058b8042e130ac042b1509c16270109c14230308c540f1303c040f11038060e1101c1407150bc4c2f058bc442e050b80c2e110ac142b018ac44270309c06271508c4c230588c04230503c0c0f0183c540e13038160e010384c070581c0407150b84c2e150ac162b1309c44230188c160f050380c0e0301c0607, 58)
def s19Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def s19Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s19Tags := dagTraceTags s19Mask 58 (dagTagBases s19StockWords 0xfff80ffff003f83fc1f3fe03f8f1cfce7ffc70fff27fcffcf8fff873f3 0x8286ad24c193b0123506a42a52b18220a0442449121861010824892131 58) 3 s19Data
def s19States := dagTrace s19Mask s19StockWords 3 s19Data
def s19Check := dagCheckNode s19Mask s19Goal none (dagKnownCloses s19Goal s19Cuts) 1 s19States emptyMoves s19Links s19Sample s19Tags
def s19RootAt (token : Nat) : Bool := let s := rootState s19StockWords 3 token; !dagAllowedRoot s19Witnesses s.2.1 || dagLocal s19Mask s19Goal none (dagKnownCloses s19Goal s19Cuts) s || dagRef 1 s19States emptyMoves s19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootBlock0 : treeBlock 0 16 s19RootAt = true := by decide +kernel
theorem s19Roots : dagCheckRoots s19Mask s19Goal none (dagKnownCloses s19Goal s19Cuts) s19Witnesses (dagRef 1 s19States emptyMoves s19Links 0) s19StockWords 3 = true := s19RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19B0 : treeBlock 0 1 s19Check = true := by decide +kernel
theorem s19Blocks : treeBlock 0 1 s19Check = true := s19B0
theorem s19Known : Known s19Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s19Mask s19Goal) _ _ _ s19Known _ s19Roots s19Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s19StockWords; decide +kernel
  · decide +kernel
  · simp only [s19Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s20Mask : Nat := 0x33333333
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 2, 3, 4]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 5, s20Goal)
def s20Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact]
def s20Witnesses := unpackWitnesses s20StockWords [6668, 268809, 530949, 797189]
def s20Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s20Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s20States := dagTrace s20Mask s20StockWords 4 s20Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Roots : dagCheckRoots s20Mask s20Goal none (dagKnownCloses s20Goal s20Cuts) s20Witnesses (dagRef 0 s20States emptyMoves s20Links 0) s20StockWords 4 = true := by decide +kernel
theorem s20Blocks : treeBlock 0 0 (dagCheckNode s20Mask s20Goal none (dagKnownCloses s20Goal s20Cuts) 0 s20States emptyMoves s20Links (0, 0) (fun _ => [])) = true := rfl
theorem s20Known : Known s20Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s20Mask s20Goal) _ _ _ s20Known _ s20Roots s20Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s20StockWords; decide +kernel
  · decide +kernel
  · simp only [s20Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s21Mask : Nat := 0xcccccccc
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 2, 3, 4]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 5, s21Goal)
def s21Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s21Witnesses := unpackWitnesses s21StockWords [3590, 265731, 531462, 797702]
def s21Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s21Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s21States := dagTrace s21Mask s21StockWords 4 s21Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Roots : dagCheckRoots s21Mask s21Goal none (dagKnownCloses s21Goal s21Cuts) s21Witnesses (dagRef 0 s21States emptyMoves s21Links 0) s21StockWords 4 = true := by decide +kernel
theorem s21Blocks : treeBlock 0 0 (dagCheckNode s21Mask s21Goal none (dagKnownCloses s21Goal s21Cuts) 0 s21States emptyMoves s21Links (0, 0) (fun _ => [])) = true := rfl
theorem s21Known : Known s21Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s21Mask s21Goal) _ _ _ s21Known _ s21Roots s21Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s21StockWords; decide +kernel
  · decide +kernel
  · simp only [s21Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s22Mask : Nat := 0xcccccccc00000000
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 2, 3, 4]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 5, s22Goal)
def s22Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s22Witnesses := unpackWitnesses s22StockWords [17954, 285738, 547878, 814118]
def s22Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s22Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s22States := dagTrace s22Mask s22StockWords 4 s22Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Roots : dagCheckRoots s22Mask s22Goal none (dagKnownCloses s22Goal s22Cuts) s22Witnesses (dagRef 0 s22States emptyMoves s22Links 0) s22StockWords 4 = true := by decide +kernel
theorem s22Blocks : treeBlock 0 0 (dagCheckNode s22Mask s22Goal none (dagKnownCloses s22Goal s22Cuts) 0 s22States emptyMoves s22Links (0, 0) (fun _ => [])) = true := rfl
theorem s22Known : Known s22Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s22Mask s22Goal) _ _ _ s22Known _ s22Roots s22Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s22StockWords; decide +kernel
  · decide +kernel
  · simp only [s22Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s23Mask : Nat := 0xf000f000f000f00
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 1, 4, 5]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 4, s23Goal)
def s23Cuts : List (Nat × List Nat × Nat × Nat) := []
def s23Witnesses := unpackWitnesses s23StockWords [12824, 275480, 537097, 807433]
def s23Sample : (Nat × Nat) := (0x140ec303b050ec123b058e8103a150e41639040e4702b040ac3029050a4701b1506c101b14068121a1406414191c0ec543b058ec503a0c0e8143a140e43039048e4502b050ac122b1c0a45429058a410290c06c141b0486c701a15068161a0406870190586410191c0e8543a1c0e4542b058ac5029048a4161b0c068141a0c0641219, 58)
def s23Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def s23Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s23Tags := dagTraceTags s23Mask 58 (dagTagBases s23StockWords 0xfff80ffff003f83fe1fffe03ffe1ffc67cfc70fe3673cffcf8fff873f3 0x8246ad24c193d0101502242244a0a2b0a164264c9650640108248920b1 58) 3 s23Data
def s23States := dagTrace s23Mask s23StockWords 3 s23Data
def s23Check := dagCheckNode s23Mask s23Goal none (dagKnownCloses s23Goal s23Cuts) 1 s23States emptyMoves s23Links s23Sample s23Tags
def s23RootAt (token : Nat) : Bool := let s := rootState s23StockWords 3 token; !dagAllowedRoot s23Witnesses s.2.1 || dagLocal s23Mask s23Goal none (dagKnownCloses s23Goal s23Cuts) s || dagRef 1 s23States emptyMoves s23Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23RootBlock0 : treeBlock 0 16 s23RootAt = true := by decide +kernel
theorem s23Roots : dagCheckRoots s23Mask s23Goal none (dagKnownCloses s23Goal s23Cuts) s23Witnesses (dagRef 1 s23States emptyMoves s23Links 0) s23StockWords 3 = true := s23RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23B0 : treeBlock 0 1 s23Check = true := by decide +kernel
theorem s23Blocks : treeBlock 0 1 s23Check = true := s23B0
theorem s23Known : Known s23Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s23Mask s23Goal) _ _ _ s23Known _ s23Roots s23Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s23StockWords; decide +kernel
  · decide +kernel
  · simp only [s23Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s24Mask : Nat := 0xf000f000f000f0
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 1, 4, 5]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 5, s24Goal)
def s24Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact]
def s24Witnesses := unpackWitnesses s24StockWords [3590, 265733, 535045, 805381]
def s24Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s24Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s24States := dagTrace s24Mask s24StockWords 4 s24Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Roots : dagCheckRoots s24Mask s24Goal none (dagKnownCloses s24Goal s24Cuts) s24Witnesses (dagRef 0 s24States emptyMoves s24Links 0) s24StockWords 4 = true := by decide +kernel
theorem s24Blocks : treeBlock 0 0 (dagCheckNode s24Mask s24Goal none (dagKnownCloses s24Goal s24Cuts) 0 s24States emptyMoves s24Links (0, 0) (fun _ => [])) = true := rfl
theorem s24Known : Known s24Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s24Mask s24Goal) _ _ _ s24Known _ s24Roots s24Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s24StockWords; decide +kernel
  · decide +kernel
  · simp only [s24Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s25Mask : Nat := 0xf0f00000f0f0000
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [0, 1, 3, 5]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 5, s25Goal)
def s25Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact]
def s25Witnesses := unpackWitnesses s25StockWords [12824, 275480, 537105, 812563]
def s25Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s25Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s25States := dagTrace s25Mask s25StockWords 4 s25Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Roots : dagCheckRoots s25Mask s25Goal none (dagKnownCloses s25Goal s25Cuts) s25Witnesses (dagRef 0 s25States emptyMoves s25Links 0) s25StockWords 4 = true := by decide +kernel
theorem s25Blocks : treeBlock 0 0 (dagCheckNode s25Mask s25Goal none (dagKnownCloses s25Goal s25Cuts) 0 s25States emptyMoves s25Links (0, 0) (fun _ => [])) = true := rfl
theorem s25Known : Known s25Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s6Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s25Mask s25Goal) _ _ _ s25Known _ s25Roots s25Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s25StockWords; decide +kernel
  · decide +kernel
  · simp only [s25Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s26Mask : Nat := 0xf0f00000f0f0
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 1, 3, 5]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 5, s26Goal)
def s26Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact]
def s26Witnesses := unpackWitnesses s26StockWords [3590, 265733, 530949, 805381]
def s26Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s26Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s26States := dagTrace s26Mask s26StockWords 4 s26Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Roots : dagCheckRoots s26Mask s26Goal none (dagKnownCloses s26Goal s26Cuts) s26Witnesses (dagRef 0 s26States emptyMoves s26Links 0) s26StockWords 4 = true := by decide +kernel
theorem s26Blocks : treeBlock 0 0 (dagCheckNode s26Mask s26Goal none (dagKnownCloses s26Goal s26Cuts) 0 s26States emptyMoves s26Links (0, 0) (fun _ => [])) = true := rfl
theorem s26Known : Known s26Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s26Mask s26Goal) _ _ _ s26Known _ s26Roots s26Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s26StockWords; decide +kernel
  · decide +kernel
  · simp only [s26Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s27Mask : Nat := 0xf0f0f0f00000000
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 1, 3, 4]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 5, s27Goal)
def s27Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact]
def s27Witnesses := unpackWitnesses s27StockWords [17954, 280097, 545313, 816170]
def s27Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s27Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s27States := dagTrace s27Mask s27StockWords 4 s27Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Roots : dagCheckRoots s27Mask s27Goal none (dagKnownCloses s27Goal s27Cuts) s27Witnesses (dagRef 0 s27States emptyMoves s27Links 0) s27StockWords 4 = true := by decide +kernel
theorem s27Blocks : treeBlock 0 0 (dagCheckNode s27Mask s27Goal none (dagKnownCloses s27Goal s27Cuts) 0 s27States emptyMoves s27Links (0, 0) (fun _ => [])) = true := rfl
theorem s27Known : Known s27Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s6Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s27Mask s27Goal) _ _ _ s27Known _ s27Roots s27Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s27StockWords; decide +kernel
  · decide +kernel
  · simp only [s27Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s28Mask : Nat := 0xf0f0f0f0
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [0, 1, 3, 4]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 5, s28Goal)
def s28Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact]
def s28Witnesses := unpackWitnesses s28StockWords [3590, 265733, 530949, 797189]
def s28Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s28Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s28States := dagTrace s28Mask s28StockWords 4 s28Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Roots : dagCheckRoots s28Mask s28Goal none (dagKnownCloses s28Goal s28Cuts) s28Witnesses (dagRef 0 s28States emptyMoves s28Links 0) s28StockWords 4 = true := by decide +kernel
theorem s28Blocks : treeBlock 0 0 (dagCheckNode s28Mask s28Goal none (dagKnownCloses s28Goal s28Cuts) 0 s28States emptyMoves s28Links (0, 0) (fun _ => [])) = true := rfl
theorem s28Known : Known s28Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s28Mask s28Goal) _ _ _ s28Known _ s28Roots s28Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s28StockWords; decide +kernel
  · decide +kernel
  · simp only [s28Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s29Mask : Nat := 0xff000000ff
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [0, 1, 2, 5]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 5, s29Goal)
def s29Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact]
def s29Witnesses := unpackWitnesses s29StockWords [3590, 265733, 527875, 804355]
def s29Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s29Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s29States := dagTrace s29Mask s29StockWords 4 s29Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Roots : dagCheckRoots s29Mask s29Goal none (dagKnownCloses s29Goal s29Cuts) s29Witnesses (dagRef 0 s29States emptyMoves s29Links 0) s29StockWords 4 = true := by decide +kernel
theorem s29Blocks : treeBlock 0 0 (dagCheckNode s29Mask s29Goal none (dagKnownCloses s29Goal s29Cuts) 0 s29States emptyMoves s29Links (0, 0) (fun _ => [])) = true := rfl
theorem s29Known : Known s29Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s29Mask s29Goal) _ _ _ s29Known _ s29Roots s29Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s29StockWords; decide +kernel
  · decide +kernel
  · simp only [s29Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s30Mask : Nat := 0xff000000ff0000
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [0, 1, 2, 5]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 5, s30Goal)
def s30Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact]
def s30Witnesses := unpackWitnesses s30StockWords [10772, 273428, 535057, 812563]
def s30Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s30Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s30States := dagTrace s30Mask s30StockWords 4 s30Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Roots : dagCheckRoots s30Mask s30Goal none (dagKnownCloses s30Goal s30Cuts) s30Witnesses (dagRef 0 s30States emptyMoves s30Links 0) s30StockWords 4 = true := by decide +kernel
theorem s30Blocks : treeBlock 0 0 (dagCheckNode s30Mask s30Goal none (dagKnownCloses s30Goal s30Cuts) 0 s30States emptyMoves s30Links (0, 0) (fun _ => [])) = true := rfl
theorem s30Known : Known s30Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s30Mask s30Goal) _ _ _ s30Known _ s30Roots s30Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s30StockWords; decide +kernel
  · decide +kernel
  · simp only [s30Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s31Mask : Nat := 0xff000000ff00
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 1, 2, 5]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 4, s31Goal)
def s31Cuts : List (Nat × List Nat × Nat × Nat) := []
def s31Witnesses := unpackWitnesses s31StockWords [6668, 269324, 530953, 807433]
def s31Sample : (Nat × Nat) := (0x140bc182f050bc122f058b8102e150b4162d040b4582b040ac1829050a4580f1503c100f14038120e14034140d160bc542f058bc502e060b8142e140b4182d048b4502b050ac122b160a45429058a410290603c140f0483c580e15038160e04038580d05834100d160b8542e160b4542b058ac5029048a4160f06038140e06034120d, 58)
def s31Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def s31Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s31Tags := dagTraceTags s31Mask 58 (dagTagBases s31StockWords 0xfff80ffff003f83fe1fffe03ffe1ffc67cfc70fe3673cffcf8fff873f3 0x8246ad24c193d0101502242244a0a2b0a164264c9650640108248920b1 58) 3 s31Data
def s31States := dagTrace s31Mask s31StockWords 3 s31Data
def s31Check := dagCheckNode s31Mask s31Goal none (dagKnownCloses s31Goal s31Cuts) 1 s31States emptyMoves s31Links s31Sample s31Tags
def s31RootAt (token : Nat) : Bool := let s := rootState s31StockWords 3 token; !dagAllowedRoot s31Witnesses s.2.1 || dagLocal s31Mask s31Goal none (dagKnownCloses s31Goal s31Cuts) s || dagRef 1 s31States emptyMoves s31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RootBlock0 : treeBlock 0 16 s31RootAt = true := by decide +kernel
theorem s31Roots : dagCheckRoots s31Mask s31Goal none (dagKnownCloses s31Goal s31Cuts) s31Witnesses (dagRef 1 s31States emptyMoves s31Links 0) s31StockWords 3 = true := s31RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31B0 : treeBlock 0 1 s31Check = true := by decide +kernel
theorem s31Blocks : treeBlock 0 1 s31Check = true := s31B0
theorem s31Known : Known s31Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s31Mask s31Goal) _ _ _ s31Known _ s31Roots s31Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s31StockWords; decide +kernel
  · decide +kernel
  · simp only [s31Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s32Mask : Nat := 0xff00ff
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [0, 1, 2, 4]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 5, s32Goal)
def s32Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact]
def s32Witnesses := unpackWitnesses s32StockWords [3590, 265733, 527875, 797189]
def s32Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s32Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s32States := dagTrace s32Mask s32StockWords 4 s32Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Roots : dagCheckRoots s32Mask s32Goal none (dagKnownCloses s32Goal s32Cuts) s32Witnesses (dagRef 0 s32States emptyMoves s32Links 0) s32StockWords 4 = true := by decide +kernel
theorem s32Blocks : treeBlock 0 0 (dagCheckNode s32Mask s32Goal none (dagKnownCloses s32Goal s32Cuts) 0 s32States emptyMoves s32Links (0, 0) (fun _ => [])) = true := rfl
theorem s32Known : Known s32Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s32Mask s32Goal) _ _ _ s32Known _ s32Roots s32Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s32StockWords; decide +kernel
  · decide +kernel
  · simp only [s32Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s33Mask : Nat := 0xff00ff00000000
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [0, 1, 2, 4]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 5, s33Goal)
def s33Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact]
def s33Witnesses := unpackWitnesses s33StockWords [17954, 280097, 543265, 814118]
def s33Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s33Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s33States := dagTrace s33Mask s33StockWords 4 s33Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Roots : dagCheckRoots s33Mask s33Goal none (dagKnownCloses s33Goal s33Cuts) s33Witnesses (dagRef 0 s33States emptyMoves s33Links 0) s33StockWords 4 = true := by decide +kernel
theorem s33Blocks : treeBlock 0 0 (dagCheckNode s33Mask s33Goal none (dagKnownCloses s33Goal s33Cuts) 0 s33States emptyMoves s33Links (0, 0) (fun _ => [])) = true := rfl
theorem s33Known : Known s33Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s33Mask s33Goal) _ _ _ s33Known _ s33Roots s33Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s33StockWords; decide +kernel
  · decide +kernel
  · simp only [s33Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s34Mask : Nat := 0xffff
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [0, 1, 2, 3]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 5, s34Goal)
def s34Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact]
def s34Witnesses := unpackWitnesses s34StockWords [3590, 265733, 527875, 793093]
def s34Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s34Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s34States := dagTrace s34Mask s34StockWords 4 s34Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Roots : dagCheckRoots s34Mask s34Goal none (dagKnownCloses s34Goal s34Cuts) s34Witnesses (dagRef 0 s34States emptyMoves s34Links 0) s34StockWords 4 = true := by decide +kernel
theorem s34Blocks : treeBlock 0 0 (dagCheckNode s34Mask s34Goal none (dagKnownCloses s34Goal s34Cuts) 0 s34States emptyMoves s34Links (0, 0) (fun _ => [])) = true := rfl
theorem s34Known : Known s34Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34StockWords s34Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s34Mask s34Goal) _ _ _ s34Known _ s34Roots s34Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s34StockWords; decide +kernel
  · decide +kernel
  · simp only [s34Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s35Mask : Nat := 0xffff00000000
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 1, 2, 3]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 6, s35Goal)
def s35Cuts : List (Nat × List Nat × Nat × Nat) := []
def s35Witnesses := unpackWitnesses s35StockWords [17954, 280097, 543265, 807457]
def s35Sample : (Nat × Nat) := (0x140bc482f110bc422f100b8542d130b4402d160ac4c2b100ac4829110a458271509c40271409444251408c4823160bc542f130bc502e120b8442e140b4482d108b4502b110ac422b160a45429100a448271109c4227160944c251009454231308c4023160b8542e130b8582d150ac5029108a44c271209442251108c4223, 56)
def s35Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2b0560ac1582b0560ac1582b0560ac1582b0560ac1582b0541a43406804e198328640c618c1106013c2704d09812c2580a841a001 0x540212312249342a0108cc911b1a2231844c50540210b18203303e05078070ec981c3243606868070cb18186242e068580a0a8041492d27258498ac8b13906211ec4038cac69938c31f1663628c54498a0802b0e04e1807c280d840130601e0802408040000f 11 5 12 6 1 6
def s35Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x126926347314318c126609028400e224c0e6487034300e198c0ac485034201410020525a192c0b158589c2c421620099584c9c263e131b098a84c5020561027080f8406c2026100f080484020201e0 i
def s35Tags := dagTraceTags s35Mask 56 (dagTagBases s35StockWords 0xfff80fffe00fe0ff07cff81f8f1cf8e73fc71c7e93f7fffe3ffff1ff 0x8486ad24c24dc042d41a90932b18264a464249669210000009040025 56) 5 s35Data
def s35States := dagTrace s35Mask s35StockWords 5 s35Data
def s35Check := dagCheckNode s35Mask s35Goal none (dagKnownCloses s35Goal s35Cuts) 37 s35States emptyMoves s35Links s35Sample s35Tags
def s35RootAt (token : Nat) : Bool := let s := rootState s35StockWords 5 token; !dagAllowedRoot s35Witnesses s.2.1 || dagLocal s35Mask s35Goal none (dagKnownCloses s35Goal s35Cuts) s || dagRef 37 s35States emptyMoves s35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35RootBlock0 : treeBlock 0 16 s35RootAt = true := by decide +kernel
theorem s35Roots : dagCheckRoots s35Mask s35Goal none (dagKnownCloses s35Goal s35Cuts) s35Witnesses (dagRef 37 s35States emptyMoves s35Links 0) s35StockWords 5 = true := s35RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35B0 : treeBlock 0 32 s35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35B32 : treeBlock 32 5 s35Check = true := by decide +kernel
theorem s35Blocks : treeBlock 0 37 s35Check = true := (@treeBlock_merge 0 32 5 s35Check s35B0 s35B32)
theorem s35Known : Known s35Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35StockWords s35Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s35Mask s35Goal) _ _ _ s35Known _ s35Roots s35Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s35StockWords; decide +kernel
  · decide +kernel
  · simp only [s35Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s36Mask : Nat := 0xffff000000000000
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [0, 1, 2, 3]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 5, s36Goal)
def s36Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact]
def s36Witnesses := unpackWitnesses s36StockWords [26162, 288305, 551473, 815665]
def s36Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s36Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s36States := dagTrace s36Mask s36StockWords 4 s36Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Roots : dagCheckRoots s36Mask s36Goal none (dagKnownCloses s36Goal s36Cuts) s36Witnesses (dagRef 0 s36States emptyMoves s36Links 0) s36StockWords 4 = true := by decide +kernel
theorem s36Blocks : treeBlock 0 0 (dagCheckNode s36Mask s36Goal none (dagKnownCloses s36Goal s36Cuts) 0 s36States emptyMoves s36Links (0, 0) (fun _ => [])) = true := rfl
theorem s36Known : Known s36Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s6Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36StockWords s36Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s36Mask s36Goal) _ _ _ s36Known _ s36Roots s36Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s36StockWords; decide +kernel
  · decide +kernel
  · simp only [s36Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s37Mask : Nat := 0xa5a5a5a5
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [1, 0, 3, 4]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 6, s37Goal)
def s37Cuts : List (Nat × List Nat × Nat × Nat) := []
def s37Witnesses := unpackWitnesses s37StockWords [3589, 265730, 530949, 797189]
def s37Sample : (Nat × Nat) := (0xc07c241f0507c0a1f08074101d0006820170105c30150905400150403c040f0c034140d0003424070501c00070c0740a1d08068101a0106824170285c20150503c0a0f0403404070c068241a050680a15028340a07, 38)
def s37Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2b0560ac1582b0560ac1582b0560ac1582b0560ac1582b0541a43406804e194518a113e27c0f05d0b816c2d05812c2580a841a001 0x540212312249342a0108d8c1101821328400207e4c0f0121d3343802054020d8121b3343403068ca0cb18186242e068580a0a8041492d27258498ac8b13906211ec4038cac69938c31f1663628c54498a0802b0e04e1807c280d840130601e0802408040000f 11 5 12 6 1 6
def s37Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x1269263078183cca1c020e930681234cd18020c3344194198c0ac485034201410020525a192c0b158589c2c421620099584c9c263e131b098a84c5020561027080f8406c2026100f080484020201e0 i
def s37Tags := dagTraceTags s37Mask 38 (dagTagBases s37StockWords 0xfff00ff0f3f83e3e3bafdfffc7f1fce31cfb79 0xc9624a50c2912ca42a8100004241d829583258 38) 5 s37Data
def s37States := dagTrace s37Mask s37StockWords 5 s37Data
def s37Check := dagCheckNode s37Mask s37Goal none (dagKnownCloses s37Goal s37Cuts) 37 s37States emptyMoves s37Links s37Sample s37Tags
def s37RootAt (token : Nat) : Bool := let s := rootState s37StockWords 5 token; !dagAllowedRoot s37Witnesses s.2.1 || dagLocal s37Mask s37Goal none (dagKnownCloses s37Goal s37Cuts) s || dagRef 37 s37States emptyMoves s37Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37RootBlock0 : treeBlock 0 16 s37RootAt = true := by decide +kernel
theorem s37Roots : dagCheckRoots s37Mask s37Goal none (dagKnownCloses s37Goal s37Cuts) s37Witnesses (dagRef 37 s37States emptyMoves s37Links 0) s37StockWords 5 = true := s37RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37B0 : treeBlock 0 32 s37Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37B32 : treeBlock 32 5 s37Check = true := by decide +kernel
theorem s37Blocks : treeBlock 0 37 s37Check = true := (@treeBlock_merge 0 32 5 s37Check s37B0 s37B32)
theorem s37Known : Known s37Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37StockWords s37Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s37Mask s37Goal) _ _ _ s37Known _ s37Roots s37Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s37StockWords; decide +kernel
  · decide +kernel
  · simp only [s37Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s38Mask : Nat := 0x4848484848484848
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [0, 2, 3, 4, 5]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 6, s38Goal)
def s38Cuts : List (Nat × List Nat × Nat × Nat) := []
def s38Witnesses := unpackWitnesses s38StockWords [531462, 797702, 1066499]
def s38Sample : (Nat × Nat) := (0xc3e018ec2636130cc1633058b84c2b098ac0c2313078261e058780616018384c3e098ec163b030d80633030b8062b1308c26230588c0c1e0186c4c16098584c0e058384c36098cc4c2e058ac06230986c161b030580c0e, 39)
def s38Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x330cc330c8711bcad2acab0ac2b0ac2b0ac2a1a46638ce217cdd26c9b06c1b0685a0681a0681915c9703e0960d803 0x880a108142301c440208c0a108082201c4202070090b0181c0263403c60048e19a200283e0385c070f0149d01d380226e4c0d01a19630300685c020b18a173342c06054cd8a19a9333424064440c480180f02a1c03c364b063100b314140521002448040892c0ec4018c50281284009060100807c080f0001d 10 4 12 6 1 5
def s38Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x28f00e74043a051301c9814c407620231930801a418c1e068f334281814cd8666a333418190c0c46060302a180f0e4b04c40231410148802052581620098a0409420121008080f80078003a0 i
def s38Tags := dagTraceTags s38Mask 39 (dagTagBases s38StockWords 0x7fc1ff81f0f87be0f31d8eef3199b691f942fa1adc0d7a0bc 0x921021540212102111018210208924b0952aa1b69ed5aabc 39) 5 s38Data
def s38States := dagTrace s38Mask s38StockWords 5 s38Data
def s38Check := dagCheckNode s38Mask s38Goal none (dagKnownCloses s38Goal s38Cuts) 36 s38States emptyMoves s38Links s38Sample s38Tags
def s38RootAt (token : Nat) : Bool := let s := rootState s38StockWords 5 token; !dagAllowedRoot s38Witnesses s.2.1 || dagLocal s38Mask s38Goal none (dagKnownCloses s38Goal s38Cuts) s || dagRef 36 s38States emptyMoves s38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38RootBlock0 : treeBlock 0 32 s38RootAt = true := by decide +kernel
theorem s38Roots : dagCheckRoots s38Mask s38Goal none (dagKnownCloses s38Goal s38Cuts) s38Witnesses (dagRef 36 s38States emptyMoves s38Links 0) s38StockWords 5 = true := s38RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38B0 : treeBlock 0 32 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38B32 : treeBlock 32 4 s38Check = true := by decide +kernel
theorem s38Blocks : treeBlock 0 36 s38Check = true := (@treeBlock_merge 0 32 4 s38Check s38B0 s38B32)
theorem s38Known : Known s38Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38StockWords s38Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s38Mask s38Goal) _ _ _ s38Known _ s38Roots s38Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s38StockWords; decide +kernel
  · decide +kernel
  · simp only [s38Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s39Mask : Nat := 0x5a5a00005a5a
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [0, 1, 2, 3, 5]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 6, s39Goal)
def s39Cuts : List (Nat × List Nat × Nat × Nat) := []
def s39Witnesses := unpackWitnesses s39StockWords [269324, 793606, 1066499]
def s39Sample : (Nat × Nat) := (0x162e020b8582b130ac022b120a41829018a448230488c0c2312038120e01838482e060b80c2e108ac122b018ac5829058a402291308c16230088c580e13038160e02038582e130b8162b108a412291088c0623060380c0e, 39)
def s39Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x330cc330c8711bcad2b42d0b42d0acab0ac2839c64388a027c5e16cdb06c1a1681a0681a0681915c9703e0960d803 0x88091081223324440488d89108122262442648818c0f998180242c06079898e9931802638c68680c0d99a1903030c685c0a0d313193193003a5cc50b18a176342c060558d8a31a9363424c4c44c6480190f0311c060364b063100b3290862a28c5048040892c0ec4018c50281284009060100807c080f0001b 10 4 12 6 1 5
def s39Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x624f31264c932c616330b31350c9a8c69333493133cc65e03af6342818158d86c6a36341b130cc646064303118180e4b04c402329118a0802052581620098a0409420121008080f8007800360 i
def s39Tags := dagTraceTags s39Mask 39 (dagTagBases s39StockWords 0x7ff1ffe1fcff1ffe3fe7803f007e0fe3ffc7fe79ff03fe07c 0x1a492499a8a2492caaa4ed67126e0e449256662c4a63b647c 39) 5 s39Data
def s39States := dagTrace s39Mask s39StockWords 5 s39Data
def s39Check := dagCheckNode s39Mask s39Goal none (dagKnownCloses s39Goal s39Cuts) 36 s39States emptyMoves s39Links s39Sample s39Tags
def s39RootAt (token : Nat) : Bool := let s := rootState s39StockWords 5 token; !dagAllowedRoot s39Witnesses s.2.1 || dagLocal s39Mask s39Goal none (dagKnownCloses s39Goal s39Cuts) s || dagRef 36 s39States emptyMoves s39Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RootBlock0 : treeBlock 0 32 s39RootAt = true := by decide +kernel
theorem s39Roots : dagCheckRoots s39Mask s39Goal none (dagKnownCloses s39Goal s39Cuts) s39Witnesses (dagRef 36 s39States emptyMoves s39Links 0) s39StockWords 5 = true := s39RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39B0 : treeBlock 0 32 s39Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39B32 : treeBlock 32 4 s39Check = true := by decide +kernel
theorem s39Blocks : treeBlock 0 36 s39Check = true := (@treeBlock_merge 0 32 4 s39Check s39B0 s39B32)
theorem s39Known : Known s39Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39StockWords s39Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s39Mask s39Goal) _ _ _ s39Known _ s39Roots s39Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s39StockWords; decide +kernel
  · decide +kernel
  · simp only [s39Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s40Mask : Nat := 0x5a5a5a5a
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [0, 1, 2, 3, 4]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 6, s40Goal)
def s40Cuts : List (Nat × List Nat × Nat × Nat) := []
def s40Witnesses := unpackWitnesses s40StockWords [269324, 793606, 1059846]
def s40Sample : (Nat × Nat) := (0x261e05878081e0e06c021b0a06418190186422160605806160a038120e01838281e060780c1e0886c121b0186c38190986416190086438160985808160e038160e02038381e0986c161b0886412190a0580c16060380c0e, 39)
def s40Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x330cc330cc330cc330c8711bcad2acab0ac2a1a466390a227cde16cdb06c1b0685a0681a0681915c9703e0960d803 0x88061080c23324446308cc91098c223244263058040c00e200263c03460049018c1f0103c63074040e1981b324300305cc60d012990193001a5cc50b004173182c02054c68a18c93318240644409880090f0111c020364b0631004315166282803848040892c0ec4018c50280884009060100807c080f0001b 10 4 12 6 1 5
def s40Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x324d19264c6326313010998c48042466113248812bc065e01af318280814c686632331818190c0986024301118080e4b04c40231410070802052581620098a0404420121008080f8007800360 i
def s40Tags := dagTraceTags s40Mask 39 (dagTagBases s40StockWords 0x7ff1fff1fcff1fff1fe7c1ff01fc3fe3ffc3fe78f803f80f0 0x4a492669a852492a9aa46ca7116c3f049259262e4d63ba4f0 39) 5 s40Data
def s40States := dagTrace s40Mask s40StockWords 5 s40Data
def s40Check := dagCheckNode s40Mask s40Goal none (dagKnownCloses s40Goal s40Cuts) 36 s40States emptyMoves s40Links s40Sample s40Tags
def s40RootAt (token : Nat) : Bool := let s := rootState s40StockWords 5 token; !dagAllowedRoot s40Witnesses s.2.1 || dagLocal s40Mask s40Goal none (dagKnownCloses s40Goal s40Cuts) s || dagRef 36 s40States emptyMoves s40Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40RootBlock0 : treeBlock 0 32 s40RootAt = true := by decide +kernel
theorem s40Roots : dagCheckRoots s40Mask s40Goal none (dagKnownCloses s40Goal s40Cuts) s40Witnesses (dagRef 36 s40States emptyMoves s40Links 0) s40StockWords 5 = true := s40RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40B0 : treeBlock 0 32 s40Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40B32 : treeBlock 32 4 s40Check = true := by decide +kernel
theorem s40Blocks : treeBlock 0 36 s40Check = true := (@treeBlock_merge 0 32 4 s40Check s40B0 s40B32)
theorem s40Known : Known s40Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40StockWords s40Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s40Mask s40Goal) _ _ _ s40Known _ s40Roots s40Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s40StockWords; decide +kernel
  · decide +kernel
  · simp only [s40Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s41Mask : Nat := 0x5a5a5a5a00000000
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [0, 1, 2, 3, 4]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 5, s41Goal)
def s41Cuts : List (Nat × List Nat × Nat × Nat) := []
def s41Witnesses := unpackWitnesses s41StockWords [280097, 807457, 1076262]
def s41Sample : (Nat × Nat) := (0x483e1e0ec423b1a0e45839188d858361a0cc4c331a0b8622b160ac4c2b1e0a448291208c683e160f84c3e188ec7839108e47836120d842331e0b8482e108ac6229160a462231308c783e188e46836130d86233160b84c2e108a44223, 41)
def s41Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xb2cb29a288a07593c3 0x56284b2840103e3033142e2923251829101f081e001b 6 2 11 4 1 4
def s41Data : (Nat → Nat × Nat) := fun i => decodeNode 4 15 0x18a219428105c606c50b148b251052207c00f001b0 i
def s41Tags := dagTraceTags s41Mask 41 (dagTagBases s41StockWords 0x1ff01ff01f0f87efc7cc7432071b05b39fe7cfcefaf37e393e93 0xaac93495d04a144a44846deff5b2db002208004484840293493 41) 4 s41Data
def s41States := dagTrace s41Mask s41StockWords 4 s41Data
def s41Check := dagCheckNode s41Mask s41Goal none (dagKnownCloses s41Goal s41Cuts) 11 s41States emptyMoves s41Links s41Sample s41Tags
def s41RootAt (token : Nat) : Bool := let s := rootState s41StockWords 4 token; !dagAllowedRoot s41Witnesses s.2.1 || dagLocal s41Mask s41Goal none (dagKnownCloses s41Goal s41Cuts) s || dagRef 11 s41States emptyMoves s41Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41RootBlock0 : treeBlock 0 32 s41RootAt = true := by decide +kernel
theorem s41Roots : dagCheckRoots s41Mask s41Goal none (dagKnownCloses s41Goal s41Cuts) s41Witnesses (dagRef 11 s41States emptyMoves s41Links 0) s41StockWords 4 = true := s41RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41B0 : treeBlock 0 11 s41Check = true := by decide +kernel
theorem s41Blocks : treeBlock 0 11 s41Check = true := s41B0
theorem s41Known : Known s41Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41StockWords s41Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s41Mask s41Goal) _ _ _ s41Known _ s41Roots s41Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s41StockWords; decide +kernel
  · decide +kernel
  · simp only [s41Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s42Mask : Nat := 0x8844884488448844
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [2, 0, 4, 5]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 5, s42Goal)
def s42Cuts : List (Nat × List Nat × Nat × Nat) := []
def s42Witnesses := unpackWitnesses s42StockWords [7691, 269830, 535558, 808459]
def s42Sample : (Nat × Nat) := (0x643f130fc163f110ec243b010d8442f030bc642b130ac042b0907c0c1f1906c041b110584c0f0103c643b058ec4436090d80c36130bc162f110ac161f0906c64161305804160303c6436130d8162b0586c241603058160f, 39)
def s42Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6318940e1 0x159420103c524c94414800f 5 2 11 3 1 4
def s42Data : (Nat → Nat × Nat) := fun i => decodeNode 2 13 0x1946043c52b25414a03c i
def s42Tags := dagTraceTags s42Mask 39 (dagTagBases s42StockWords 0xffe03fc0e1f83e7c7dbbeffbc7c4cf38ce7d7e7 0xd2c5a94cc1112848311080004280ca0a44182a2 39) 4 s42Data
def s42States := dagTrace s42Mask s42StockWords 4 s42Data
def s42Check := dagCheckNode s42Mask s42Goal none (dagKnownCloses s42Goal s42Cuts) 6 s42States emptyMoves s42Links s42Sample s42Tags
def s42RootAt (token : Nat) : Bool := let s := rootState s42StockWords 4 token; !dagAllowedRoot s42Witnesses s.2.1 || dagLocal s42Mask s42Goal none (dagKnownCloses s42Goal s42Cuts) s || dagRef 6 s42States emptyMoves s42Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42RootBlock0 : treeBlock 0 16 s42RootAt = true := by decide +kernel
theorem s42Roots : dagCheckRoots s42Mask s42Goal none (dagKnownCloses s42Goal s42Cuts) s42Witnesses (dagRef 6 s42States emptyMoves s42Links 0) s42StockWords 4 = true := s42RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42B0 : treeBlock 0 6 s42Check = true := by decide +kernel
theorem s42Blocks : treeBlock 0 6 s42Check = true := s42B0
theorem s42Known : Known s42Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42StockWords s42Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s42Mask s42Goal) _ _ _ s42Known _ s42Roots s42Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s42StockWords; decide +kernel
  · decide +kernel
  · simp only [s42Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s43Mask : Nat := 0x55aa000055aa
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [0, 1, 2, 3, 5]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 5, s43Goal)
def s43Cuts : List (Nat × List Nat × Nat × Nat) := []
def s43Witnesses := unpackWitnesses s43StockWords [265733, 527875, 1066499]
def s43Sample : (Nat × Nat) := (0x40b858271509c02271409418250189450230508c0a23140380a0e0183842070601c1407140b8182e050b842270289c06271609402251508c022316038540e040380207160b8542e108940a251088c062306038140e0281c0607, 40)
def s43Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2ca689649247993c3 0x2409120488934381819880a04c402518120807c203c0017 6 2 12 4 1 4
def s43Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x93c9a30306c4080988129024203e007800b8 i
def s43Tags := dagTraceTags s43Mask 40 (dagTagBases s43StockWords 0xffc0ffc3f08038e03b0cfe3fff3fcff1fffcff3f7fc71fc4f3 0x692492b3a0eda3e2bb0c44524a224a2289249115125c1d44f3 40) 4 s43Data
def s43States := dagTrace s43Mask s43StockWords 4 s43Data
def s43Check := dagCheckNode s43Mask s43Goal none (dagKnownCloses s43Goal s43Cuts) 10 s43States emptyMoves s43Links s43Sample s43Tags
def s43RootAt (token : Nat) : Bool := let s := rootState s43StockWords 4 token; !dagAllowedRoot s43Witnesses s.2.1 || dagLocal s43Mask s43Goal none (dagKnownCloses s43Goal s43Cuts) s || dagRef 10 s43States emptyMoves s43Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43RootBlock0 : treeBlock 0 32 s43RootAt = true := by decide +kernel
theorem s43Roots : dagCheckRoots s43Mask s43Goal none (dagKnownCloses s43Goal s43Cuts) s43Witnesses (dagRef 10 s43States emptyMoves s43Links 0) s43StockWords 4 = true := s43RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43B0 : treeBlock 0 10 s43Check = true := by decide +kernel
theorem s43Blocks : treeBlock 0 10 s43Check = true := s43B0
theorem s43Known : Known s43Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43StockWords s43Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s43Mask s43Goal) _ _ _ s43Known _ s43Roots s43Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s43StockWords; decide +kernel
  · decide +kernel
  · simp only [s43Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s44Mask : Nat := 0x55aa55aa
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [0, 1, 2, 3, 4]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 5, s44Goal)
def s44Cuts : List (Nat × List Nat × Nat × Nat) := []
def s44Witnesses := unpackWitnesses s44StockWords [265733, 527875, 1059333]
def s44Sample : (Nat × Nat) := (0x9878101e08868181a0186838170085c30150605406150c0380a0e0183822070601c14070c078181e05078381a09868101a0885c0a170185c38150985402150e038100e0981c02070e078301a050682617088540a1506038140e0281c0607, 42)
def s44Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xccc3 0x5f3e17 4 2 5 2 1 4
def s44Data : (Nat → Nat × Nat) := fun i => decodeNode 1 6 0x3ef2e i
def s44Tags := dagTraceTags s44Mask 42 (dagTagBases s44StockWords 0x3ff03ffc3f0f838fc0ce331fff8ffe7ffe3fff8ff3c1f1c0fcc73 0x2949269ab6055a3f44ce30524945221a884928a2316a9702ecc73 42) 4 s44Data
def s44States := dagTrace s44Mask s44StockWords 4 s44Data
def s44Check := dagCheckNode s44Mask s44Goal none (dagKnownCloses s44Goal s44Cuts) 3 s44States emptyMoves s44Links s44Sample s44Tags
def s44RootAt (token : Nat) : Bool := let s := rootState s44StockWords 4 token; !dagAllowedRoot s44Witnesses s.2.1 || dagLocal s44Mask s44Goal none (dagKnownCloses s44Goal s44Cuts) s || dagRef 3 s44States emptyMoves s44Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44RootBlock0 : treeBlock 0 32 s44RootAt = true := by decide +kernel
theorem s44Roots : dagCheckRoots s44Mask s44Goal none (dagKnownCloses s44Goal s44Cuts) s44Witnesses (dagRef 3 s44States emptyMoves s44Links 0) s44StockWords 4 = true := s44RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44B0 : treeBlock 0 3 s44Check = true := by decide +kernel
theorem s44Blocks : treeBlock 0 3 s44Check = true := s44B0
theorem s44Known : Known s44Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44StockWords s44Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s44Mask s44Goal) _ _ _ s44Known _ s44Roots s44Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s44StockWords; decide +kernel
  · decide +kernel
  · simp only [s44Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s45Mask : Nat := 0x55aa55aa00000000
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [0, 1, 2, 3, 4]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45StockWords, 5, s45Goal)
def s45Cuts : List (Nat × List Nat × Nat × Nat) := []
def s45Witnesses := unpackWitnesses s45StockWords [280097, 543265, 1078314]
def s45Sample : (Nat × Nat) := (0x503e188e8583a1e0dc42371c0d458351c0cc54331c0b862271609c54271e09450251408c703e160f8543e1e0e8503a188dc7835108d442331e0b8502e1089c62251609462231508c783e1c0e8543a188d46233160b8542e108944223, 41)
def s45Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xb2cb29a288a07593c3 0x298a1265080103c9819880ac52432518148807c203c0017 6 2 12 4 1 4
def s45Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x6288328501059303620262913251029101f001e00170 i
def s45Tags := dagTraceTags s45Mask 41 (dagTagBases s45StockWords 0x1ff01ff01f0e040f860e64f3f73be4bbe7e7f3cfba3f7e0f3e33 0xaac92c95b0b7dffa65e6190a2922420022080048890400b3433 41) 4 s45Data
def s45States := dagTrace s45Mask s45StockWords 4 s45Data
def s45Check := dagCheckNode s45Mask s45Goal none (dagKnownCloses s45Goal s45Cuts) 11 s45States emptyMoves s45Links s45Sample s45Tags
def s45RootAt (token : Nat) : Bool := let s := rootState s45StockWords 4 token; !dagAllowedRoot s45Witnesses s.2.1 || dagLocal s45Mask s45Goal none (dagKnownCloses s45Goal s45Cuts) s || dagRef 11 s45States emptyMoves s45Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45RootBlock0 : treeBlock 0 32 s45RootAt = true := by decide +kernel
theorem s45Roots : dagCheckRoots s45Mask s45Goal none (dagKnownCloses s45Goal s45Cuts) s45Witnesses (dagRef 11 s45States emptyMoves s45Links 0) s45StockWords 4 = true := s45RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45B0 : treeBlock 0 11 s45Check = true := by decide +kernel
theorem s45Blocks : treeBlock 0 11 s45Check = true := s45B0
theorem s45Known : Known s45Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45StockWords s45Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s45Mask s45Goal) _ _ _ s45Known _ s45Roots s45Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s45StockWords; decide +kernel
  · decide +kernel
  · simp only [s45Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s46Mask : Nat := 0xaaaa555500000000
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [1, 2, 3, 0]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46StockWords, 6, s46Goal)
def s46Cuts : List (Nat × List Nat × Nat × Nat) := []
def s46Witnesses := unpackWitnesses s46StockWords [23596, 285738, 547878, 812578]
def s46Sample : (Nat × Nat) := (0x188fc583f150fc4c3f140f4483d140ec443b160e45439100e44837110dc5835130d44035150cc4c33100cc402e188f4583d188ec543b140e46237130dc4835110cc502e120b8442e188e46235188cc582e150b84c2e, 38)
def s46Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2b0560ac1582b0560ac1582b0560ac1582b0560ac1582b0541a0530a604a18c508a00be17c0f05c1342642c0570ac1580a841a001 0x540212198230304463884070a804206303e06078ca0e8081c31838c5054020db181a3303205060070b80c173282c01858c70a8041492d27258498ac8b13906211ec4038cac69938c31f1663628c54498a0802b0e04e1807c280d840130601e0802408040000f 11 5 12 6 1 6
def s46Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x6613030998e480724c60f030799438041cc50c6304998240a100388328318e10020525a192c0b158589c2c421620099584c9c263e131b098a84c5020561027080f8406c2026100f080484020201e0 i
def s46Tags := dagTraceTags s46Mask 38 (dagTagBases s46StockWords 0xffffeff8e3ff807e1e7fc1f1c775fcc63cdbcf 0x80000a40e1ab12161065496443214c52b04a43 38) 5 s46Data
def s46States := dagTrace s46Mask s46StockWords 5 s46Data
def s46Check := dagCheckNode s46Mask s46Goal none (dagKnownCloses s46Goal s46Cuts) 37 s46States emptyMoves s46Links s46Sample s46Tags
def s46RootAt (token : Nat) : Bool := let s := rootState s46StockWords 5 token; !dagAllowedRoot s46Witnesses s.2.1 || dagLocal s46Mask s46Goal none (dagKnownCloses s46Goal s46Cuts) s || dagRef 37 s46States emptyMoves s46Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46RootBlock0 : treeBlock 0 16 s46RootAt = true := by decide +kernel
theorem s46Roots : dagCheckRoots s46Mask s46Goal none (dagKnownCloses s46Goal s46Cuts) s46Witnesses (dagRef 37 s46States emptyMoves s46Links 0) s46StockWords 5 = true := s46RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46B0 : treeBlock 0 32 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46B32 : treeBlock 32 5 s46Check = true := by decide +kernel
theorem s46Blocks : treeBlock 0 37 s46Check = true := (@treeBlock_merge 0 32 5 s46Check s46B0 s46B32)
theorem s46Known : Known s46Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46StockWords s46Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s46Mask s46Goal) _ _ _ s46Known _ s46Roots s46Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s46StockWords; decide +kernel
  · decide +kernel
  · simp only [s46Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s47Mask : Nat := 0x1111222211112222
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [0, 2, 3, 4, 5]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 5, s47Goal)
def s47Cuts : List (Nat × List Nat × Nat × Nat) := []
def s47Witnesses := unpackWitnesses s47StockWords [268809, 530949, 1067525]
def s47Sample : (Nat × Nat) := (0x1c0b4682d0e0b4022d1e0a460290c0a40a291e09460250a09412251e034420d0c034280d1e0b4422d048b40a2d1c0a402291a09402250e034020d108a41229108940a25048340a0d, 32)
def s47Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2040810204080e992a3e64783 0x61922cc618648a318599228c6132688628399419880a04a401918068807c203c0017 7 2 12 4 1 4
def s47Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x1925324863124d1b1433286c40809480c900d203e007800b8 i
def s47Tags := dagTraceTags s47Mask 32 (dagTagBases s47StockWords 0xfff0ff3c00000000ff0ffcf3f0fff3cfffffffff 0xccccca28eeeb8a80aa9aa89269a992851114757f 32) 4 s47Data
def s47States := dagTrace s47Mask s47StockWords 4 s47Data
def s47Check := dagCheckNode s47Mask s47Goal none (dagKnownCloses s47Goal s47Cuts) 13 s47States emptyMoves s47Links s47Sample s47Tags
def s47RootAt (token : Nat) : Bool := let s := rootState s47StockWords 4 token; !dagAllowedRoot s47Witnesses s.2.1 || dagLocal s47Mask s47Goal none (dagKnownCloses s47Goal s47Cuts) s || dagRef 13 s47States emptyMoves s47Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47RootBlock0 : treeBlock 0 32 s47RootAt = true := by decide +kernel
theorem s47Roots : dagCheckRoots s47Mask s47Goal none (dagKnownCloses s47Goal s47Cuts) s47Witnesses (dagRef 13 s47States emptyMoves s47Links 0) s47StockWords 4 = true := s47RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47B0 : treeBlock 0 13 s47Check = true := by decide +kernel
theorem s47Blocks : treeBlock 0 13 s47Check = true := s47B0
theorem s47Known : Known s47Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47StockWords s47Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s47Mask s47Goal) _ _ _ s47Known _ s47Roots s47Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s47StockWords; decide +kernel
  · decide +kernel
  · simp only [s47Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s48Mask : Nat := 0x5050a0a05050a0a
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [0, 1, 3, 4, 5]
def s48Fact : (Nat × List Nat × Nat × Nat) := (s48Mask, s48StockWords, 6, s48Goal)
def s48Cuts : List (Nat × List Nat × Nat × Nat) := []
def s48Witnesses := unpackWitnesses s48StockWords [275480, 537618, 1066499]
def s48Sample : (Nat × Nat) := (0x203a058e8702b190ac022b180a43029018a460230908c122318068121a01868603a0c0e8243a108ac122b018ac7029058a402291908c16230088c701a19068201a05868703a190e8162b108a412291088c06230c068241a, 39)
def s48Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x330cc330c8711bcad2b42d0b42d0acab0ac2839c64388a027c5e16cdb0685a0681a0681a0681915c9703e0960d803 0x88091081223324440488d89108122262442648818c0f998180242c06079898e9931802638c68680c0d99a19030312685c0d0d31299325300525d880b18a179342c060564d8a49a9393424c4a44c9480190f0311c060364b063148462116c4028c5048040892c0ec4018c50281284009060100807c080f00017 10 4 12 6 1 5
def s48Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x624f31264c932c616330b31350c9a8c6933349312bcc95e052f9342818164d8726a39341b128cc946064303118180e4b04c522620118a0802052581620098a0409420121008080f80078002e0 i
def s48Tags := dagTraceTags s48Mask 39 (dagTagBases s48StockWords 0x7ff1ffe1fcc01f803f07fe3ffc7fcfe3ffc7fe79ff03fe07c 0x1a492499a8b6d3893b06c452594d49451256562a4963b627c 39) 5 s48Data
def s48States := dagTrace s48Mask s48StockWords 5 s48Data
def s48Check := dagCheckNode s48Mask s48Goal none (dagKnownCloses s48Goal s48Cuts) 36 s48States emptyMoves s48Links s48Sample s48Tags
def s48RootAt (token : Nat) : Bool := let s := rootState s48StockWords 5 token; !dagAllowedRoot s48Witnesses s.2.1 || dagLocal s48Mask s48Goal none (dagKnownCloses s48Goal s48Cuts) s || dagRef 36 s48States emptyMoves s48Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootBlock0 : treeBlock 0 32 s48RootAt = true := by decide +kernel
theorem s48Roots : dagCheckRoots s48Mask s48Goal none (dagKnownCloses s48Goal s48Cuts) s48Witnesses (dagRef 36 s48States emptyMoves s48Links 0) s48StockWords 5 = true := s48RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48B0 : treeBlock 0 32 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48B32 : treeBlock 32 4 s48Check = true := by decide +kernel
theorem s48Blocks : treeBlock 0 36 s48Check = true := (@treeBlock_merge 0 32 4 s48Check s48B0 s48B32)
theorem s48Known : Known s48Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : Lower s48Mask s48StockWords s48Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s48Mask s48Goal) _ _ _ s48Known _ s48Roots s48Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s48StockWords; decide +kernel
  · decide +kernel
  · simp only [s48Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s49Mask : Nat := 0x5500aa005500aa
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [0, 1, 2, 4, 5]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49StockWords, 5, s49Goal)
def s49Cuts : List (Nat × List Nat × Nat × Nat) := []
def s49Witnesses := unpackWitnesses s49StockWords [265733, 527875, 1066499]
def s49Sample : (Nat × Nat) := (0x80d868271909c02271809428250189460230908c0a23180580a160185842070a01c2407180d82836090d842270289c06271a09402251908c02231a05864160805802071a0d86436108940a251088c06230a05824160281c0607, 40)
def s49Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2ca689649247993c3 0x2409120488934381819880a04c402518120807c203c0017 6 2 12 4 1 4
def s49Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x93c9a30306c4080988129024203e007800b8 i
def s49Tags := dagTraceTags s49Mask 40 (dagTagBases s49StockWords 0xffc0ffc3f08038e03b0cfe3fff3fcff1fffcff3f7fc71fc4f3 0x692492b3a0eda3e2bb0c44524a224a2289249115125c1d44f3 40) 4 s49Data
def s49States := dagTrace s49Mask s49StockWords 4 s49Data
def s49Check := dagCheckNode s49Mask s49Goal none (dagKnownCloses s49Goal s49Cuts) 10 s49States emptyMoves s49Links s49Sample s49Tags
def s49RootAt (token : Nat) : Bool := let s := rootState s49StockWords 4 token; !dagAllowedRoot s49Witnesses s.2.1 || dagLocal s49Mask s49Goal none (dagKnownCloses s49Goal s49Cuts) s || dagRef 10 s49States emptyMoves s49Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49RootBlock0 : treeBlock 0 32 s49RootAt = true := by decide +kernel
theorem s49Roots : dagCheckRoots s49Mask s49Goal none (dagKnownCloses s49Goal s49Cuts) s49Witnesses (dagRef 10 s49States emptyMoves s49Links 0) s49StockWords 4 = true := s49RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49B0 : treeBlock 0 10 s49Check = true := by decide +kernel
theorem s49Blocks : treeBlock 0 10 s49Check = true := s49B0
theorem s49Known : Known s49Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : Lower s49Mask s49StockWords s49Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s49Mask s49Goal) _ _ _ s49Known _ s49Roots s49Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s49StockWords; decide +kernel
  · decide +kernel
  · simp only [s49Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s50Mask : Nat := 0x5555aaaa
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50StockWords : List Nat := projectDAGStock s50Mask sBase [0, 1, 2, 3, 4]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50StockWords, 5, s50Goal)
def s50Cuts : List (Nat × List Nat × Nat × Nat) := []
def s50Witnesses := unpackWitnesses s50StockWords [265733, 527875, 793093]
def s50Sample : (Nat × Nat) := (0x8078161e0a068121a0186830160285806160e03c020f0c034280d0183428070901c12070c078281e09078381a08068161a0e05820160483c0a0f0183c380d05834020d0581c02070e078301a09068281609058160f048340a0d0281c0607, 42)
def s50Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xccc3 0x5f3e0f 4 2 5 2 1 4
def s50Data : (Nat → Nat × Nat) := fun i => decodeNode 1 6 0x3ef1e i
def s50Tags := dagTraceTags s50Mask 42 (dagTagBases s50StockWords 0x3fc03fc03e0f8f8fcfce731fff8ffe7fffc7ffe3fcc03fc03fc1f 0x292dbec43e054a1969ac608a51494246490a242a2c56d2413bc1f 42) 4 s50Data
def s50States := dagTrace s50Mask s50StockWords 4 s50Data
def s50Check := dagCheckNode s50Mask s50Goal none (dagKnownCloses s50Goal s50Cuts) 3 s50States emptyMoves s50Links s50Sample s50Tags
def s50RootAt (token : Nat) : Bool := let s := rootState s50StockWords 4 token; !dagAllowedRoot s50Witnesses s.2.1 || dagLocal s50Mask s50Goal none (dagKnownCloses s50Goal s50Cuts) s || dagRef 3 s50States emptyMoves s50Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50RootBlock0 : treeBlock 0 32 s50RootAt = true := by decide +kernel
theorem s50Roots : dagCheckRoots s50Mask s50Goal none (dagKnownCloses s50Goal s50Cuts) s50Witnesses (dagRef 3 s50States emptyMoves s50Links 0) s50StockWords 4 = true := s50RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50B0 : treeBlock 0 3 s50Check = true := by decide +kernel
theorem s50Blocks : treeBlock 0 3 s50Check = true := s50B0
theorem s50Known : Known s50Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : Lower s50Mask s50StockWords s50Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s50Mask s50Goal) _ _ _ s50Known _ s50Roots s50Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s50StockWords; decide +kernel
  · decide +kernel
  · simp only [s50Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s51Mask : Nat := 0x5555aaaa00000000
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51StockWords : List Nat := projectDAGStock s51Mask sBase [0, 1, 2, 3, 4]
def s51Fact : (Nat × List Nat × Nat × Nat) := (s51Mask, s51StockWords, 5, s51Goal)
def s51Cuts : List (Nat × List Nat × Nat × Nat) := []
def s51Witnesses := unpackWitnesses s51StockWords [280097, 543265, 807457]
def s51Sample : (Nat × Nat) := (0x180f8683a1c0d8782f108bc702d1a0b4702b190ac7829180a468271909c78251809460231c0f8683e190f8783a180e87836180d8782d108b4422b1c0a442271a09464231e0f8703a190e86836190d84229108944223, 38)
def s51Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2cb2996492485a3c3 0x258a12c4086283c9618c70ac5446291b140807c203c000f 6 2 12 4 1 4
def s51Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x1883b14392c463898a8b149628203e00780078 i
def s51Tags := dagTraceTags s51Mask 38 (dagTagBases s51StockWords 0x38003f80f8dfe0f9e392f87b9e69af999fe57e47ffc07f07 0x3dffffcbf8354495230149515429000882004a0200003407 38) 4 s51Data
def s51States := dagTrace s51Mask s51StockWords 4 s51Data
def s51Check := dagCheckNode s51Mask s51Goal none (dagKnownCloses s51Goal s51Cuts) 10 s51States emptyMoves s51Links s51Sample s51Tags
def s51RootAt (token : Nat) : Bool := let s := rootState s51StockWords 4 token; !dagAllowedRoot s51Witnesses s.2.1 || dagLocal s51Mask s51Goal none (dagKnownCloses s51Goal s51Cuts) s || dagRef 10 s51States emptyMoves s51Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootBlock0 : treeBlock 0 32 s51RootAt = true := by decide +kernel
theorem s51Roots : dagCheckRoots s51Mask s51Goal none (dagKnownCloses s51Goal s51Cuts) s51Witnesses (dagRef 10 s51States emptyMoves s51Links 0) s51StockWords 4 = true := s51RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51B0 : treeBlock 0 10 s51Check = true := by decide +kernel
theorem s51Blocks : treeBlock 0 10 s51Check = true := s51B0
theorem s51Known : Known s51Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : Lower s51Mask s51StockWords s51Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s51Mask s51Goal) _ _ _ s51Known _ s51Roots s51Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s51StockWords; decide +kernel
  · decide +kernel
  · simp only [s51Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s52Mask : Nat := 0x1111111122222222
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52StockWords : List Nat := projectDAGStock s52Mask sBase [0, 2, 3, 4, 5]
def s52Fact : (Nat × List Nat × Nat × Nat) := (s52Mask, s52StockWords, 5, s52Goal)
def s52Cuts : List (Nat × List Nat × Nat × Nat) := []
def s52Witnesses := unpackWitnesses s52StockWords [268809, 530949, 797189]
def s52Sample : (Nat × Nat) := (0x1c074681d16074021d1e0646019140640a191e05460151205412151e034500d12034220d1e074221d048740a1d1c06402191a054021516034020d088641219088540a15048340a0d, 32)
def s52Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2040810204080e992a3e64783 0x61922cc618648a318599228c6132688634399a1a4b0a04a401918068807c203c000f 7 2 12 4 1 4
def s52Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x1925324863124d1b1a33347258809480c900d203e00780078 i
def s52Tags := dagTraceTags s52Mask 32 (dagTagBases s52StockWords 0xfff0ff3cff0ffcf3f0fff3cfffffffff 0xeeee8a80ccc9ca28aa9ca89269aa92851111757f 32) 4 s52Data
def s52States := dagTrace s52Mask s52StockWords 4 s52Data
def s52Check := dagCheckNode s52Mask s52Goal none (dagKnownCloses s52Goal s52Cuts) 13 s52States emptyMoves s52Links s52Sample s52Tags
def s52RootAt (token : Nat) : Bool := let s := rootState s52StockWords 4 token; !dagAllowedRoot s52Witnesses s.2.1 || dagLocal s52Mask s52Goal none (dagKnownCloses s52Goal s52Cuts) s || dagRef 13 s52States emptyMoves s52Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52RootBlock0 : treeBlock 0 32 s52RootAt = true := by decide +kernel
theorem s52Roots : dagCheckRoots s52Mask s52Goal none (dagKnownCloses s52Goal s52Cuts) s52Witnesses (dagRef 13 s52States emptyMoves s52Links 0) s52StockWords 4 = true := s52RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52B0 : treeBlock 0 13 s52Check = true := by decide +kernel
theorem s52Blocks : treeBlock 0 13 s52Check = true := s52B0
theorem s52Known : Known s52Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : Lower s52Mask s52StockWords s52Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s52Mask s52Goal) _ _ _ s52Known _ s52Roots s52Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s52StockWords; decide +kernel
  · decide +kernel
  · simp only [s52Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s53Mask : Nat := 0x4444444488888888
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53StockWords : List Nat := projectDAGStock s53Mask sBase [0, 2, 3, 4, 5]
def s53Fact : (Nat × List Nat × Nat × Nat) := (s53Mask, s53StockWords, 5, s53Goal)
def s53Cuts : List (Nat × List Nat × Nat × Nat) := []
def s53Witnesses := unpackWitnesses s53StockWords [265731, 538131, 800267]
def s53Sample : (Nat × Nat) := (0x443e130e8263a058e85436098d8642e058b8061f1906c541b1905c4c170585c540f1303c260f1101c643e150f84c3e110e84436110b8261f0587c061b0185c060f1301c26070581c643a150e86436130d8542e130b8261b0586c26170583c0607, 43)
def s53Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x92492491e7193c3 0x8028380e1a4b0a054401e18070807c203c000f 6 2 12 4 1 4
def s53Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x14401c925880a880f100e203e00780078 i
def s53Tags := dagTraceTags s53Mask 43 (dagTagBases s53StockWords 0x7f801f807e0fcfc3ef0f39e7c77bd19ea3e7fef7cf3807fe07f81f 0x653dbf827e02650a082a28324c208292900242010501ac2407d81f 43) 4 s53Data
def s53States := dagTrace s53Mask s53StockWords 4 s53Data
def s53Check := dagCheckNode s53Mask s53Goal none (dagKnownCloses s53Goal s53Cuts) 9 s53States emptyMoves s53Links s53Sample s53Tags
def s53RootAt (token : Nat) : Bool := let s := rootState s53StockWords 4 token; !dagAllowedRoot s53Witnesses s.2.1 || dagLocal s53Mask s53Goal none (dagKnownCloses s53Goal s53Cuts) s || dagRef 9 s53States emptyMoves s53Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock0 : treeBlock 0 32 s53RootAt = true := by decide +kernel
theorem s53Roots : dagCheckRoots s53Mask s53Goal none (dagKnownCloses s53Goal s53Cuts) s53Witnesses (dagRef 9 s53States emptyMoves s53Links 0) s53StockWords 4 = true := s53RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53B0 : treeBlock 0 9 s53Check = true := by decide +kernel
theorem s53Blocks : treeBlock 0 9 s53Check = true := s53B0
theorem s53Known : Known s53Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : Lower s53Mask s53StockWords s53Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s53Mask s53Goal) _ _ _ s53Known _ s53Roots s53Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s53StockWords; decide +kernel
  · decide +kernel
  · simp only [s53Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s54Mask : Nat := 0x50505050a0a0a0a0
abbrev s54Goal : Nat := sGoal &&& s54Mask
abbrev s54StockWords : List Nat := projectDAGStock s54Mask sBase [0, 1, 3, 4, 5]
def s54Fact : (Nat × List Nat × Nat × Nat) := (s54Mask, s54StockWords, 5, s54Goal)
def s54Cuts : List (Nat × List Nat × Nat × Nat) := []
def s54Witnesses := unpackWitnesses s54StockWords [265733, 530949, 797189]
def s54Sample : (Nat × Nat) := (0x120f858361a0b8781f0287c681d1607468171305c781512054580f1303c780d1203448071a0f8583e130f87836120d8782e120b8781d028740a171a0540a0f160344c071e0f86836130d8582e130b80a15028340a07, 38)
def s54Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2cb2996492485a3c3 0x258a12c4086283c9618c70ac5446291b140807c203c000f 6 2 12 4 1 4
def s54Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x1883b14392c463898a8b149628203e00780078 i
def s54Tags := dagTraceTags s54Mask 38 (dagTagBases s54StockWords 0x38003f80f8dfe0f9e392f87b9e69af999fe57e47ffc07f07 0x3dffffcbf8354495230149515429000882004a0200003407 38) 4 s54Data
def s54States := dagTrace s54Mask s54StockWords 4 s54Data
def s54Check := dagCheckNode s54Mask s54Goal none (dagKnownCloses s54Goal s54Cuts) 10 s54States emptyMoves s54Links s54Sample s54Tags
def s54RootAt (token : Nat) : Bool := let s := rootState s54StockWords 4 token; !dagAllowedRoot s54Witnesses s.2.1 || dagLocal s54Mask s54Goal none (dagKnownCloses s54Goal s54Cuts) s || dagRef 10 s54States emptyMoves s54Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54RootBlock0 : treeBlock 0 32 s54RootAt = true := by decide +kernel
theorem s54Roots : dagCheckRoots s54Mask s54Goal none (dagKnownCloses s54Goal s54Cuts) s54Witnesses (dagRef 10 s54States emptyMoves s54Links 0) s54StockWords 4 = true := s54RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54B0 : treeBlock 0 10 s54Check = true := by decide +kernel
theorem s54Blocks : treeBlock 0 10 s54Check = true := s54B0
theorem s54Known : Known s54Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : Lower s54Mask s54StockWords s54Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s54Mask s54Goal) _ _ _ s54Known _ s54Roots s54Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s54StockWords; decide +kernel
  · decide +kernel
  · simp only [s54Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s55Mask : Nat := 0x55005500aa00aa
abbrev s55Goal : Nat := sGoal &&& s55Mask
abbrev s55StockWords : List Nat := projectDAGStock s55Mask sBase [0, 1, 2, 4, 5]
def s55Fact : (Nat × List Nat × Nat × Nat) := (s55Mask, s55StockWords, 5, s55Goal)
def s55Cuts : List (Nat × List Nat × Nat × Nat) := []
def s55Witnesses := unpackWitnesses s55StockWords [265733, 527875, 797189]
def s55Sample : (Nat × Nat) := (0x100d826361a05c64171305c02171805448150185448071101c2207180d84836110d822170285c06171a0542615008544c070981c02071a0d86436130d82617088540a150281c0607, 32)
def s55Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x34d34d2e99e7193c3 0x9324401225890e0308624398c1a4b0ac4a431a180d0807c203c000f 6 2 12 4 1 4
def s55Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x1892b1243189258989498d101a203e00780078 i
def s55Tags := dagTraceTags s55Mask 32 (dagTagBases s55StockWords 0xc00e00e0ff8ff8fcfffffffffc7fc7f33ff1ff1f 0xbb6e24e0721932d82944a4a658a256714491db1f 32) 4 s55Data
def s55States := dagTrace s55Mask s55StockWords 4 s55Data
def s55Check := dagCheckNode s55Mask s55Goal none (dagKnownCloses s55Goal s55Cuts) 10 s55States emptyMoves s55Links s55Sample s55Tags
def s55RootAt (token : Nat) : Bool := let s := rootState s55StockWords 4 token; !dagAllowedRoot s55Witnesses s.2.1 || dagLocal s55Mask s55Goal none (dagKnownCloses s55Goal s55Cuts) s || dagRef 10 s55States emptyMoves s55Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock0 : treeBlock 0 32 s55RootAt = true := by decide +kernel
theorem s55Roots : dagCheckRoots s55Mask s55Goal none (dagKnownCloses s55Goal s55Cuts) s55Witnesses (dagRef 10 s55States emptyMoves s55Links 0) s55StockWords 4 = true := s55RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55B0 : treeBlock 0 10 s55Check = true := by decide +kernel
theorem s55Blocks : treeBlock 0 10 s55Check = true := s55B0
theorem s55Known : Known s55Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : Lower s55Mask s55StockWords s55Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s55Mask s55Goal) _ _ _ s55Known _ s55Roots s55Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s55StockWords; decide +kernel
  · decide +kernel
  · simp only [s55Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s56Mask : Nat := 0x55550000aaaa
abbrev s56Goal : Nat := sGoal &&& s56Mask
abbrev s56StockWords : List Nat := projectDAGStock s56Mask sBase [0, 1, 2, 3, 5]
def s56Fact : (Nat × List Nat × Nat × Nat) := (s56Mask, s56StockWords, 5, s56Goal)
def s56Cuts : List (Nat × List Nat × Nat × Nat) := []
def s56Witnesses := unpackWitnesses s56StockWords [265733, 527875, 793093]
def s56Sample : (Nat × Nat) := (0x100b8162e1603c540f1303c020f14034480d0183448071101c1207140b8482e110b8120f0283c060f16034160d008344c070581c0207160b8542e130b8160f048340a0d0281c0607, 32)
def s56Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x34d34d2e99e7193c3 0x9324401225890e0308624398c1a4b0ac4a431a180d0807c203c000f 6 2 12 4 1 4
def s56Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x1892b1243189258989498d101a203e00780078 i
def s56Tags := dagTraceTags s56Mask 32 (dagTagBases s56StockWords 0xc00e00e0ff8ff8fcfffffffffc7fc7f33ff1ff1f 0xbb6e24e0721932d82944a4a658a256714491db1f 32) 4 s56Data
def s56States := dagTrace s56Mask s56StockWords 4 s56Data
def s56Check := dagCheckNode s56Mask s56Goal none (dagKnownCloses s56Goal s56Cuts) 10 s56States emptyMoves s56Links s56Sample s56Tags
def s56RootAt (token : Nat) : Bool := let s := rootState s56StockWords 4 token; !dagAllowedRoot s56Witnesses s.2.1 || dagLocal s56Mask s56Goal none (dagKnownCloses s56Goal s56Cuts) s || dagRef 10 s56States emptyMoves s56Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56RootBlock0 : treeBlock 0 32 s56RootAt = true := by decide +kernel
theorem s56Roots : dagCheckRoots s56Mask s56Goal none (dagKnownCloses s56Goal s56Cuts) s56Witnesses (dagRef 10 s56States emptyMoves s56Links 0) s56StockWords 4 = true := s56RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56B0 : treeBlock 0 10 s56Check = true := by decide +kernel
theorem s56Blocks : treeBlock 0 10 s56Check = true := s56B0
theorem s56Known : Known s56Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Stock : Lower s56Mask s56StockWords s56Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s56Mask s56Goal) _ _ _ s56Known _ s56Roots s56Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s56StockWords; decide +kernel
  · decide +kernel
  · simp only [s56Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s57Mask : Nat := 0xc3c3c3c3
abbrev s57Goal : Nat := sGoal &&& s57Mask
abbrev s57StockWords : List Nat := projectDAGStock s57Mask sBase [0, 1, 3, 4]
def s57Fact : (Nat × List Nat × Nat × Nat) := (s57Mask, s57StockWords, 6, s57Goal)
def s57Cuts : List (Nat × List Nat × Nat × Nat) := []
def s57Witnesses := unpackWitnesses s57StockWords [3590, 265729, 531462, 797702]
def s57Sample : (Nat × Nat) := (0xc07c221f0487c0c1f08078101e0006420170085c30160885800160403c020f0c038120e0003822070481c00070c0780c1e0806410190086422170305c20160483c0c0f0403802070c0642219048640c16030380c07, 38)
def s57Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2b0560ac1582b0560ac1582b0560ac1582b0560ac1582b0541a43406804e194518a113e27c0f05d0b816c2d05812c2580a841a001 0x540212312249342a0108d8c1101821328400207e4c0f0121d3343802054020d8121b3343403068ca0cb18186242e068580a0a8041492d27258498ac8b13906211ec4038cac69938c31f1663628c54498a0802b0e04e1807c280d840130601e0802408040000f 11 5 12 6 1 6
def s57Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x1269263078183cca1c020e930681234cd18020c3344194198c0ac485034201410020525a192c0b158589c2c421620099584c9c263e131b098a84c5020561027080f8406c2026100f080484020201e0 i
def s57Tags := dagTraceTags s57Mask 38 (dagTagBases s57StockWords 0xfff00ff0f3f83e3e3bafdfffc7f1fce31cfb79 0xc9624a50c2912ca42a8100004241d829583258 38) 5 s57Data
def s57States := dagTrace s57Mask s57StockWords 5 s57Data
def s57Check := dagCheckNode s57Mask s57Goal none (dagKnownCloses s57Goal s57Cuts) 37 s57States emptyMoves s57Links s57Sample s57Tags
def s57RootAt (token : Nat) : Bool := let s := rootState s57StockWords 5 token; !dagAllowedRoot s57Witnesses s.2.1 || dagLocal s57Mask s57Goal none (dagKnownCloses s57Goal s57Cuts) s || dagRef 37 s57States emptyMoves s57Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RootBlock0 : treeBlock 0 16 s57RootAt = true := by decide +kernel
theorem s57Roots : dagCheckRoots s57Mask s57Goal none (dagKnownCloses s57Goal s57Cuts) s57Witnesses (dagRef 37 s57States emptyMoves s57Links 0) s57StockWords 5 = true := s57RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57B0 : treeBlock 0 32 s57Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57B32 : treeBlock 32 5 s57Check = true := by decide +kernel
theorem s57Blocks : treeBlock 0 37 s57Check = true := (@treeBlock_merge 0 32 5 s57Check s57B0 s57B32)
theorem s57Known : Known s57Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Stock : Lower s57Mask s57StockWords s57Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s57Mask s57Goal) _ _ _ s57Known _ s57Roots s57Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s57StockWords; decide +kernel
  · decide +kernel
  · simp only [s57Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s58Mask : Nat := 0x2828282828282828
abbrev s58Goal : Nat := sGoal &&& s58Mask
abbrev s58StockWords : List Nat := projectDAGStock s58Mask sBase [1, 2, 3, 4, 5]
def s58Fact : (Nat × List Nat × Nat × Nat) := (s58Mask, s58StockWords, 5, s58Goal)
def s58Cuts : List (Nat × List Nat × Nat × Nat) := []
def s58Witnesses := unpackWitnesses s58StockWords [530949, 797189, 1066499]
def s58Sample : (Nat × Nat) := (0x28f4063b098d41633058b4262b018940a2309874161d01854060d098ec163b028d40633028b4062b0988c162302874061b09854160d098cc162b0289406230986c161b028540a0d, 32)
def s58Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x34d34ba679c713343 0x4b1c401c4b1c381c431c381c362a2b2a202a1808101f081e001d 6 2 11 4 1 4
def s58Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0x63998e50397152654815201040f803c00e8 i
def s58Tags := dagTraceTags s58Mask 32 (dagTagBases s58StockWords 0xff0ff0f0f0ef0e8eccdccd4daaf28b23550d74dc 0x2488228818441144810288237efd77dc 32) 4 s58Data
def s58States := dagTrace s58Mask s58StockWords 4 s58Data
def s58Check := dagCheckNode s58Mask s58Goal none (dagKnownCloses s58Goal s58Cuts) 10 s58States emptyMoves s58Links s58Sample s58Tags
def s58RootAt (token : Nat) : Bool := let s := rootState s58StockWords 4 token; !dagAllowedRoot s58Witnesses s.2.1 || dagLocal s58Mask s58Goal none (dagKnownCloses s58Goal s58Cuts) s || dagRef 10 s58States emptyMoves s58Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58RootBlock0 : treeBlock 0 32 s58RootAt = true := by decide +kernel
theorem s58Roots : dagCheckRoots s58Mask s58Goal none (dagKnownCloses s58Goal s58Cuts) s58Witnesses (dagRef 10 s58States emptyMoves s58Links 0) s58StockWords 4 = true := s58RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58B0 : treeBlock 0 10 s58Check = true := by decide +kernel
theorem s58Blocks : treeBlock 0 10 s58Check = true := s58B0
theorem s58Known : Known s58Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Stock : Lower s58Mask s58StockWords s58Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s58Mask s58Goal) _ _ _ s58Known _ s58Roots s58Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s58StockWords; decide +kernel
  · decide +kernel
  · simp only [s58Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s59Mask : Nat := 0x3c3c3c3c
abbrev s59Goal : Nat := sGoal &&& s59Mask
abbrev s59StockWords : List Nat := projectDAGStock s59Mask sBase [1, 0, 2, 3, 4]
def s59Fact : (Nat × List Nat × Nat × Nat) := (s59Mask, s59StockWords, 6, s59Goal)
def s59Cuts : List (Nat × List Nat × Nat × Nat) := []
def s59Witnesses := unpackWitnesses s59StockWords [268812, 793093, 1059333]
def s59Sample : (Nat × Nat) := (0x261d05874081d0e06c041b0a068181a0186824150605406150a034140d01834281d060740a1d0906c141b0186c381a09868161a0106838150985408150e034160d02034381d0986c161b09068141a0a0540a15060340a0d, 39)
def s59Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x330cc330cc330cc330c8711bcad2acab0ac2a1a466390a227cde16cdb06c1b0685a0681a0681915c9703e0960d803 0x88061080c23324446308cc91098c223244263058040c00e200263c03460049018c1f0103c63074040e1981b324300305cc60d012990193001a5cc50b004173182c02054c68a18c93318240644409880090f0111c020364b0631004315166282803848040892c0ec4018c50280884009060100807c080f0001b 10 4 12 6 1 5
def s59Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x324d19264c6326313010998c48042466113248812bc065e01af318280814c686632331818190c0986024301118080e4b04c40231410070802052581620098a0404420121008080f8007800360 i
def s59Tags := dagTraceTags s59Mask 39 (dagTagBases s59StockWords 0x7ff1fff1fcff1fff1fe7c1ff01fc3fe3ffc3fe78f803f80f0 0x4a492669a852492a9aa46ca7116c3f049259262e4d63ba4f0 39) 5 s59Data
def s59States := dagTrace s59Mask s59StockWords 5 s59Data
def s59Check := dagCheckNode s59Mask s59Goal none (dagKnownCloses s59Goal s59Cuts) 36 s59States emptyMoves s59Links s59Sample s59Tags
def s59RootAt (token : Nat) : Bool := let s := rootState s59StockWords 5 token; !dagAllowedRoot s59Witnesses s.2.1 || dagLocal s59Mask s59Goal none (dagKnownCloses s59Goal s59Cuts) s || dagRef 36 s59States emptyMoves s59Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59RootBlock0 : treeBlock 0 32 s59RootAt = true := by decide +kernel
theorem s59Roots : dagCheckRoots s59Mask s59Goal none (dagKnownCloses s59Goal s59Cuts) s59Witnesses (dagRef 36 s59States emptyMoves s59Links 0) s59StockWords 5 = true := s59RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59B0 : treeBlock 0 32 s59Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59B32 : treeBlock 32 4 s59Check = true := by decide +kernel
theorem s59Blocks : treeBlock 0 36 s59Check = true := (@treeBlock_merge 0 32 4 s59Check s59B0 s59B32)
theorem s59Known : Known s59Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59Stock : Lower s59Mask s59StockWords s59Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s59Mask s59Goal) _ _ _ s59Known _ s59Roots s59Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s59StockWords; decide +kernel
  · decide +kernel
  · simp only [s59Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s60Mask : Nat := 0x8822882288228822
abbrev s60Goal : Nat := sGoal &&& s60Mask
abbrev s60StockWords : List Nat := projectDAGStock s60Mask sBase [2, 1, 4, 5]
def s60Fact : (Nat × List Nat × Nat × Nat) := (s60Mask, s60StockWords, 5, s60Goal)
def s60Cuts : List (Nat × List Nat × Nat × Nat) := []
def s60Witnesses := unpackWitnesses s60StockWords [7691, 269829, 535045, 805381]
def s60Sample : (Nat × Nat) := (0x188fc163f108ec223b008d4422f028bc622b008ac22250887c0a1f1886c021b10854020f188ec163b108d42235028d4162f108ac622500894161f0886c6215008540a0f188d4162b108940a250586c221502854160f, 38)
def s60Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x10840e1 0x78a962938a000f 5 2 11 2 1 4
def s60Data : (Nat → Nat × Nat) := fun i => decodeNode 1 12 0xc55c53c5101e i
def s60Tags := dagTraceTags s60Mask 38 (dagTagBases s60StockWords 0xffc0ff83c3e0fbe1e8ef7bdc6652739ccf77b7 0xa50aa3128245a244c844000444124084020112 38) 4 s60Data
def s60States := dagTrace s60Mask s60StockWords 4 s60Data
def s60Check := dagCheckNode s60Mask s60Goal none (dagKnownCloses s60Goal s60Cuts) 4 s60States emptyMoves s60Links s60Sample s60Tags
def s60RootAt (token : Nat) : Bool := let s := rootState s60StockWords 4 token; !dagAllowedRoot s60Witnesses s.2.1 || dagLocal s60Mask s60Goal none (dagKnownCloses s60Goal s60Cuts) s || dagRef 4 s60States emptyMoves s60Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootBlock0 : treeBlock 0 16 s60RootAt = true := by decide +kernel
theorem s60Roots : dagCheckRoots s60Mask s60Goal none (dagKnownCloses s60Goal s60Cuts) s60Witnesses (dagRef 4 s60States emptyMoves s60Links 0) s60StockWords 4 = true := s60RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60B0 : treeBlock 0 4 s60Check = true := by decide +kernel
theorem s60Blocks : treeBlock 0 4 s60Check = true := s60B0
theorem s60Known : Known s60Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Stock : Lower s60Mask s60StockWords s60Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s60Mask s60Goal) _ _ _ s60Known _ s60Roots s60Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s60StockWords; decide +kernel
  · decide +kernel
  · simp only [s60Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s61Mask : Nat := 0xcc330000cc33
abbrev s61Goal : Nat := sGoal &&& s61Mask
abbrev s61StockWords : List Nat := projectDAGStock s61Mask sBase [0, 2, 1, 5]
def s61Fact : (Nat × List Nat × Nat × Nat) := (s61Mask, s61StockWords, 5, s61Goal)
def s61Cuts : List (Nat × List Nat × Nat × Nat) := []
def s61Witnesses := unpackWitnesses s61StockWords [18980, 269322, 531460, 805381]
def s61Sample : (Nat × Nat) := (0x120bc422f050bc0a2f100b8162e020b8402b008ac00251503c080f0083c480e02838000e150bc162f120b8142e108ac142b10094082500894140f0283c540e05838080e150b8542b058ac4825108940a250583c140e, 38)
def s61Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x10840e1 0x73294c80f 5 2 6 2 1 4
def s61Data : (Nat → Nat × Nat) := fun i => decodeNode 1 7 0x9b2e49e i
def s61Tags := dagTraceTags s61Mask 38 (dagTagBases s61StockWords 0xffc0ff83f3fefff1fe3fe7ff3fe7fc7e33f87e 0xc924aa13609083516e39216212451522922a2e 38) 4 s61Data
def s61States := dagTrace s61Mask s61StockWords 4 s61Data
def s61Check := dagCheckNode s61Mask s61Goal none (dagKnownCloses s61Goal s61Cuts) 4 s61States emptyMoves s61Links s61Sample s61Tags
def s61RootAt (token : Nat) : Bool := let s := rootState s61StockWords 4 token; !dagAllowedRoot s61Witnesses s.2.1 || dagLocal s61Mask s61Goal none (dagKnownCloses s61Goal s61Cuts) s || dagRef 4 s61States emptyMoves s61Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61RootBlock0 : treeBlock 0 16 s61RootAt = true := by decide +kernel
theorem s61Roots : dagCheckRoots s61Mask s61Goal none (dagKnownCloses s61Goal s61Cuts) s61Witnesses (dagRef 4 s61States emptyMoves s61Links 0) s61StockWords 4 = true := s61RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61B0 : treeBlock 0 4 s61Check = true := by decide +kernel
theorem s61Blocks : treeBlock 0 4 s61Check = true := s61B0
theorem s61Known : Known s61Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Stock : Lower s61Mask s61StockWords s61Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s61Mask s61Goal) _ _ _ s61Known _ s61Roots s61Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s61StockWords; decide +kernel
  · decide +kernel
  · simp only [s61Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s62Mask : Nat := 0xcc33cc33
abbrev s62Goal : Nat := sGoal &&& s62Mask
abbrev s62StockWords : List Nat := projectDAGStock s62Mask sBase [0, 2, 1, 4]
def s62Fact : (Nat × List Nat × Nat × Nat) := (s62Mask, s62StockWords, 5, s62Goal)
def s62Cuts : List (Nat × List Nat × Nat × Nat) := []
def s62Witnesses := unpackWitnesses s62StockWords [10772, 269322, 531460, 797189]
def s62Sample : (Nat × Nat) := (0x281f0887c141f0287c201e05878081e0806c021b0a068221a0006800150203c020f0a0380a0e00038161f0a078141e0886c141b08068161a08054081500854140f0283c160e02038161b050682815088540a150583c140e, 39)
def s62Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6318940e1 0x17122018304c4078407000f 5 2 11 3 1 4
def s62Data : (Nat → Nat × Nat) := fun i => decodeNode 2 13 0x312606304c81e407203c i
def s62Tags := dagTraceTags s62Mask 39 (dagTagBases s62StockWords 0xfff83ff0f9ffefff1f8ff83fe1fcff8c7133e5e 0xc961154030480055158e49164094a2a51524b4e 39) 4 s62Data
def s62States := dagTrace s62Mask s62StockWords 4 s62Data
def s62Check := dagCheckNode s62Mask s62Goal none (dagKnownCloses s62Goal s62Cuts) 6 s62States emptyMoves s62Links s62Sample s62Tags
def s62RootAt (token : Nat) : Bool := let s := rootState s62StockWords 4 token; !dagAllowedRoot s62Witnesses s.2.1 || dagLocal s62Mask s62Goal none (dagKnownCloses s62Goal s62Cuts) s || dagRef 6 s62States emptyMoves s62Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62RootBlock0 : treeBlock 0 16 s62RootAt = true := by decide +kernel
theorem s62Roots : dagCheckRoots s62Mask s62Goal none (dagKnownCloses s62Goal s62Cuts) s62Witnesses (dagRef 6 s62States emptyMoves s62Links 0) s62StockWords 4 = true := s62RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62B0 : treeBlock 0 6 s62Check = true := by decide +kernel
theorem s62Blocks : treeBlock 0 6 s62Check = true := s62B0
theorem s62Known : Known s62Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Stock : Lower s62Mask s62StockWords s62Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s62Mask s62Goal) _ _ _ s62Known _ s62Roots s62Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s62StockWords; decide +kernel
  · decide +kernel
  · simp only [s62Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s63Mask : Nat := 0xcc33cc3300000000
abbrev s63Goal : Nat := sGoal &&& s63Mask
abbrev s63StockWords : List Nat := projectDAGStock s63Mask sBase [0, 2, 1, 4]
def s63Fact : (Nat × List Nat × Nat × Nat) := (s63Mask, s63StockWords, 5, s63Goal)
def s63Cuts : List (Nat × List Nat × Nat × Nat) := []
def s63Witnesses := unpackWitnesses s63StockWords [18980, 281121, 546337, 816170]
def s63Sample : (Nat × Nat) := (0x683f188fc543f180f8483e180ec423b1a0e8623a100e84035120bc422f1a0b8402e188ac402b18094683e150f8623b150ec603a180d44835108d4542f120b8422b1a094622510094543a1a0d46235150b8542b120944225, 39)
def s63Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6312840e1 0x158e201c3c4a4ca4414800f 5 2 11 3 1 4
def s63Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0x63900e4c4a59490524078 i
def s63Tags := dagTraceTags s63Mask 39 (dagTagBases s63StockWords 0xffe03fc0e1ffbf7c7133e0f9c7dddf31ce6f7b7 0xd5856b066040002841322450825112144842511 39) 4 s63Data
def s63States := dagTrace s63Mask s63StockWords 4 s63Data
def s63Check := dagCheckNode s63Mask s63Goal none (dagKnownCloses s63Goal s63Cuts) 6 s63States emptyMoves s63Links s63Sample s63Tags
def s63RootAt (token : Nat) : Bool := let s := rootState s63StockWords 4 token; !dagAllowedRoot s63Witnesses s.2.1 || dagLocal s63Mask s63Goal none (dagKnownCloses s63Goal s63Cuts) s || dagRef 6 s63States emptyMoves s63Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63RootBlock0 : treeBlock 0 16 s63RootAt = true := by decide +kernel
theorem s63Roots : dagCheckRoots s63Mask s63Goal none (dagKnownCloses s63Goal s63Cuts) s63Witnesses (dagRef 6 s63States emptyMoves s63Links 0) s63StockWords 4 = true := s63RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63B0 : treeBlock 0 6 s63Check = true := by decide +kernel
theorem s63Blocks : treeBlock 0 6 s63Check = true := s63B0
theorem s63Known : Known s63Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Stock : Lower s63Mask s63StockWords s63Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s63Mask s63Goal) _ _ _ s63Known _ s63Roots s63Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s63StockWords; decide +kernel
  · decide +kernel
  · simp only [s63Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s64Mask : Nat := 0x8888222288882222
abbrev s64Goal : Nat := sGoal &&& s64Mask
abbrev s64StockWords : List Nat := projectDAGStock s64Mask sBase [2, 3, 1, 5]
def s64Fact : (Nat × List Nat × Nat × Nat) := (s64Mask, s64StockWords, 6, s64Goal)
def s64Cuts : List (Nat × List Nat × Nat × Nat) := []
def s64Witnesses := unpackWitnesses s64StockWords [6665, 268805, 536069, 805381]
def s64Sample : (Nat × Nat) := (0x263f108ec123b108dc0a37008cc022d028a412250487c0a1f0086c021710834263b098dc4233108b4122d028b4022900894261f0486c0a17008342633108a41229108940a250986c2617048340a0d, 35)
def s64Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9209209209209209209209209209209209208e28c18a18628418217e27c17a17627417216e26c16a16626416216206206015e15835805615414e34c14634604414213c33a13433212c32c02a1034001 0x3331c64038ccca191943131c60020c4ca180142f3285c020bcc71700e2d01c58020b40a160142b02854020ac071500e2902850038a40414008150084ec489e4d1318e2501c2a01090c91231a233284402084c610b14203343e02054020f0121e3343a05070070d80c1b3283406864070c0061831c2e068580a0a8041492d27258498ac8b13906211ec4038cac69938c31f1663628c54498a0802b0e04e1807c280d840130601e0802408040000f 12 5 12 6 1 6
def s64Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x3289cca26328900a2331c840720028780a1d01c6c071a01060041793448c71201c498d0e32838040e62830cd0c01030cd08028200708328180d0601c18c704034100a040080a4b4192c058ac162705884162004cac132704c7c131b04c541314040ac10270407c101b0404c100f0402410080403c0 i
def s64Tags := dagTraceTags s64Mask 35 (dagTagBases s64StockWords 0xff83fc3e1f8f7074338dd9ed65cd76bb637 0x5004c014100060443083008421049008411 35) 5 s64Data
def s64States := dagTrace s64Mask s64StockWords 5 s64Data
def s64Check := dagCheckNode s64Mask s64Goal none (dagKnownCloses s64Goal s64Cuts) 52 s64States emptyMoves s64Links s64Sample s64Tags
def s64RootAt (token : Nat) : Bool := let s := rootState s64StockWords 5 token; !dagAllowedRoot s64Witnesses s.2.1 || dagLocal s64Mask s64Goal none (dagKnownCloses s64Goal s64Cuts) s || dagRef 52 s64States emptyMoves s64Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64RootBlock0 : treeBlock 0 16 s64RootAt = true := by decide +kernel
theorem s64Roots : dagCheckRoots s64Mask s64Goal none (dagKnownCloses s64Goal s64Cuts) s64Witnesses (dagRef 52 s64States emptyMoves s64Links 0) s64StockWords 5 = true := s64RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64B0 : treeBlock 0 32 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64B32 : treeBlock 32 20 s64Check = true := by decide +kernel
theorem s64Blocks : treeBlock 0 52 s64Check = true := (@treeBlock_merge 0 32 20 s64Check s64B0 s64B32)
theorem s64Known : Known s64Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Stock : Lower s64Mask s64StockWords s64Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s64Mask s64Goal) _ _ _ s64Known _ s64Roots s64Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s64StockWords; decide +kernel
  · decide +kernel
  · simp only [s64Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s65Mask : Nat := 0xc0c03030c0c0303
abbrev s65Goal : Nat := sGoal &&& s65Mask
abbrev s65StockWords : List Nat := projectDAGStock s65Mask sBase [0, 3, 1, 5]
def s65Fact : (Nat × List Nat × Nat × Nat) := (s65Mask, s65StockWords, 5, s65Goal)
def s65Cuts : List (Nat × List Nat × Nat × Nat) := []
def s65Witnesses := unpackWitnesses s65StockWords [21032, 275474, 537608, 807433]
def s65Sample : (Nat × Nat) := (0x140ec423b090ec123b100e8263a040e84033008cc00291906c101b0086c501a04868001a190ec263b140e8243a108cc2433100a41029008a4241b0486c641a09868101a190e86433098cc5029108a412290986c241a, 38)
def s65Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x10840e1 0x73294c80f 5 2 6 2 1 4
def s65Data : (Nat → Nat × Nat) := fun i => decodeNode 1 7 0x9b2e49e i
def s65Tags := dagTraceTags s65Mask 38 (dagTagBases s65StockWords 0xffc0ff83f3fefff1fe3fe7ff3fe7fc7e33f87e 0xc924aa13609083516e39216212451522922a2e 38) 4 s65Data
def s65States := dagTrace s65Mask s65StockWords 4 s65Data
def s65Check := dagCheckNode s65Mask s65Goal none (dagKnownCloses s65Goal s65Cuts) 4 s65States emptyMoves s65Links s65Sample s65Tags
def s65RootAt (token : Nat) : Bool := let s := rootState s65StockWords 4 token; !dagAllowedRoot s65Witnesses s.2.1 || dagLocal s65Mask s65Goal none (dagKnownCloses s65Goal s65Cuts) s || dagRef 4 s65States emptyMoves s65Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65RootBlock0 : treeBlock 0 16 s65RootAt = true := by decide +kernel
theorem s65Roots : dagCheckRoots s65Mask s65Goal none (dagKnownCloses s65Goal s65Cuts) s65Witnesses (dagRef 4 s65States emptyMoves s65Links 0) s65StockWords 4 = true := s65RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65B0 : treeBlock 0 4 s65Check = true := by decide +kernel
theorem s65Blocks : treeBlock 0 4 s65Check = true := s65B0
theorem s65Known : Known s65Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Stock : Lower s65Mask s65StockWords s65Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s65Mask s65Goal) _ _ _ s65Known _ s65Roots s65Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s65StockWords; decide +kernel
  · decide +kernel
  · simp only [s65Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s66Mask : Nat := 0xcc003300cc0033
abbrev s66Goal : Nat := sGoal &&& s66Mask
abbrev s66StockWords : List Nat := projectDAGStock s66Mask sBase [0, 2, 1, 5]
def s66Fact : (Nat × List Nat × Nat × Nat) := (s66Mask, s66StockWords, 5, s66Goal)
def s66Cuts : List (Nat × List Nat × Nat × Nat) := []
def s66Witnesses := unpackWitnesses s66StockWords [18980, 273426, 535556, 805381]
def s66Sample : (Nat × Nat) := (0x120dc4237090dc0a37100d82636020d84033008cc00251905c08170085c4816028580016190dc2637120d82436108cc24331009408250089424170285c6416098580816190d86433098cc4825108940a250985c2416, 38)
def s66Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x10840e1 0x73294c80f 5 2 6 2 1 4
def s66Data : (Nat → Nat × Nat) := fun i => decodeNode 1 7 0x9b2e49e i
def s66Tags := dagTraceTags s66Mask 38 (dagTagBases s66StockWords 0xffc0ff83f3fefff1fe3fe7ff3fe7fc7e33f87e 0xc924aa13609083516e39216212451522922a2e 38) 4 s66Data
def s66States := dagTrace s66Mask s66StockWords 4 s66Data
def s66Check := dagCheckNode s66Mask s66Goal none (dagKnownCloses s66Goal s66Cuts) 4 s66States emptyMoves s66Links s66Sample s66Tags
def s66RootAt (token : Nat) : Bool := let s := rootState s66StockWords 4 token; !dagAllowedRoot s66Witnesses s.2.1 || dagLocal s66Mask s66Goal none (dagKnownCloses s66Goal s66Cuts) s || dagRef 4 s66States emptyMoves s66Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RootBlock0 : treeBlock 0 16 s66RootAt = true := by decide +kernel
theorem s66Roots : dagCheckRoots s66Mask s66Goal none (dagKnownCloses s66Goal s66Cuts) s66Witnesses (dagRef 4 s66States emptyMoves s66Links 0) s66StockWords 4 = true := s66RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66B0 : treeBlock 0 4 s66Check = true := by decide +kernel
theorem s66Blocks : treeBlock 0 4 s66Check = true := s66B0
theorem s66Known : Known s66Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Stock : Lower s66Mask s66StockWords s66Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s66Mask s66Goal) _ _ _ s66Known _ s66Roots s66Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s66StockWords; decide +kernel
  · decide +kernel
  · simp only [s66Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s67Mask : Nat := 0xcccc3333
abbrev s67Goal : Nat := sGoal &&& s67Mask
abbrev s67StockWords : List Nat := projectDAGStock s67Mask sBase [0, 2, 3, 1]
def s67Fact : (Nat × List Nat × Nat × Nat) := (s67Mask, s67StockWords, 5, s67Goal)
def s67Cuts : List (Nat × List Nat × Nat × Nat) := []
def s67Witnesses := unpackWitnesses s67StockWords [6668, 268809, 530949, 797700]
def s67Sample : (Nat × Nat) := (0x241f0607c121f0287c261e04078081e0406c021b06068121a0006808170085c181602858001600034261f09078181e0906c121b09868101a0905c0a1709858081604034080d00834261b09068261709058180d048340a0d, 39)
def s67Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6312840e1 0x5c9102430a881a103800f 5 2 10 3 1 4
def s67Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0x32481240a883440e2078 i
def s67Tags := dagTraceTags s67Mask 39 (dagTagBases s67StockWords 0xffffbff8f1ffe0ff0f9ff83fe1fcff8c63333d7 0x88003550f0cac4150819492c20a829c529198d3 39) 4 s67Data
def s67States := dagTrace s67Mask s67StockWords 4 s67Data
def s67Check := dagCheckNode s67Mask s67Goal none (dagKnownCloses s67Goal s67Cuts) 6 s67States emptyMoves s67Links s67Sample s67Tags
def s67RootAt (token : Nat) : Bool := let s := rootState s67StockWords 4 token; !dagAllowedRoot s67Witnesses s.2.1 || dagLocal s67Mask s67Goal none (dagKnownCloses s67Goal s67Cuts) s || dagRef 6 s67States emptyMoves s67Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67RootBlock0 : treeBlock 0 16 s67RootAt = true := by decide +kernel
theorem s67Roots : dagCheckRoots s67Mask s67Goal none (dagKnownCloses s67Goal s67Cuts) s67Witnesses (dagRef 6 s67States emptyMoves s67Links 0) s67StockWords 4 = true := s67RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67B0 : treeBlock 0 6 s67Check = true := by decide +kernel
theorem s67Blocks : treeBlock 0 6 s67Check = true := s67B0
theorem s67Known : Known s67Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Stock : Lower s67Mask s67StockWords s67Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s67Mask s67Goal) _ _ _ s67Known _ s67Roots s67Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s67StockWords; decide +kernel
  · decide +kernel
  · simp only [s67Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s68Mask : Nat := 0xcccc333300000000
abbrev s68Goal : Nat := sGoal &&& s68Mask
abbrev s68StockWords : List Nat := projectDAGStock s68Mask sBase [0, 2, 3, 1]
def s68Fact : (Nat × List Nat × Nat × Nat) := (s68Mask, s68StockWords, 5, s68Goal)
def s68Cuts : List (Nat × List Nat × Nat × Nat) := []
def s68Witnesses := unpackWitnesses s68StockWords [18980, 281121, 545313, 812577]
def s68Sample : (Nat × Nat) := (0x190fc583f140f8483e140ec423b160e8403a120dc4237160d84036100cc402d120a45025190f8583e190ec503a190dc4836108cc502d120b4422d160a44029160944025190e86436190cc582d140a44229120944225, 38)
def s68Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x10840e1 0x78f2c74e3800f 5 2 10 2 1 4
def s68Data : (Nat → Nat × Nat) := fun i => decodeNode 1 11 0xc7b8ef1c81e i
def s68Tags := dagTraceTags s68Mask 38 (dagTagBases s68StockWords 0xfff8fe0383fc1bc7c9cf0f5cdcd4f333caff3f 0x8000a80381a88544a1852a244a848110009005 38) 4 s68Data
def s68States := dagTrace s68Mask s68StockWords 4 s68Data
def s68Check := dagCheckNode s68Mask s68Goal none (dagKnownCloses s68Goal s68Cuts) 4 s68States emptyMoves s68Links s68Sample s68Tags
def s68RootAt (token : Nat) : Bool := let s := rootState s68StockWords 4 token; !dagAllowedRoot s68Witnesses s.2.1 || dagLocal s68Mask s68Goal none (dagKnownCloses s68Goal s68Cuts) s || dagRef 4 s68States emptyMoves s68Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68RootBlock0 : treeBlock 0 16 s68RootAt = true := by decide +kernel
theorem s68Roots : dagCheckRoots s68Mask s68Goal none (dagKnownCloses s68Goal s68Cuts) s68Witnesses (dagRef 4 s68States emptyMoves s68Links 0) s68StockWords 4 = true := s68RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68B0 : treeBlock 0 4 s68Check = true := by decide +kernel
theorem s68Blocks : treeBlock 0 4 s68Check = true := s68B0
theorem s68Known : Known s68Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68Stock : Lower s68Mask s68StockWords s68Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s68Mask s68Goal) _ _ _ s68Known _ s68Roots s68Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s68StockWords; decide +kernel
  · decide +kernel
  · simp only [s68Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s69Mask : Nat := 0x3333cccc
abbrev s69Goal : Nat := sGoal &&& s69Mask
abbrev s69StockWords : List Nat := projectDAGStock s69Mask sBase [1, 0, 2, 3, 4]
def s69Fact : (Nat × List Nat × Nat × Nat) := (s69Mask, s69StockWords, 5, s69Goal)
def s69Cuts : List (Nat × List Nat × Nat × Nat) := []
def s69Witnesses := unpackWitnesses s69StockWords [265734, 527875, 793606]
def s69Sample : (Nat × Nat) := (0x8074161d0a06414190186430150305406150e03c040f0c038280e0183828070881c14070c074281d0887438190806416190e05420150503c0c0f0183c380e05838040e0581c04070e074301908864281508854160f050380c0e0301c0607, 42)
def s69Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xccc3 0x5f3e0f 4 2 5 2 1 4
def s69Data : (Nat → Nat × Nat) := fun i => decodeNode 1 6 0x3ef1e i
def s69Tags := dagTraceTags s69Mask 42 (dagTagBases s69StockWords 0x3fc03fc03e0f8f8fcfce731fff8ffe7fffc7ffe3fcc03fc03fc1f 0x292dbec43e054a1969ac608a51494246490a242a2c56d2413bc1f 42) 4 s69Data
def s69States := dagTrace s69Mask s69StockWords 4 s69Data
def s69Check := dagCheckNode s69Mask s69Goal none (dagKnownCloses s69Goal s69Cuts) 3 s69States emptyMoves s69Links s69Sample s69Tags
def s69RootAt (token : Nat) : Bool := let s := rootState s69StockWords 4 token; !dagAllowedRoot s69Witnesses s.2.1 || dagLocal s69Mask s69Goal none (dagKnownCloses s69Goal s69Cuts) s || dagRef 3 s69States emptyMoves s69Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69RootBlock0 : treeBlock 0 32 s69RootAt = true := by decide +kernel
theorem s69Roots : dagCheckRoots s69Mask s69Goal none (dagKnownCloses s69Goal s69Cuts) s69Witnesses (dagRef 3 s69States emptyMoves s69Links 0) s69StockWords 4 = true := s69RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69B0 : treeBlock 0 3 s69Check = true := by decide +kernel
theorem s69Blocks : treeBlock 0 3 s69Check = true := s69B0
theorem s69Known : Known s69Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Stock : Lower s69Mask s69StockWords s69Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s69Mask s69Goal) _ _ _ s69Known _ s69Roots s69Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s69StockWords; decide +kernel
  · decide +kernel
  · simp only [s69Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s70Mask : Nat := 0x3333cccc00000000
abbrev s70Goal : Nat := sGoal &&& s70Mask
abbrev s70StockWords : List Nat := projectDAGStock s70Mask sBase [1, 0, 2, 3, 4]
def s70Fact : (Nat × List Nat × Nat × Nat) := (s70Mask, s70StockWords, 6, s70Goal)
def s70Cuts : List (Nat × List Nat × Nat × Nat) := []
def s70Witnesses := unpackWitnesses s70StockWords [280098, 547882, 810022]
def s70Sample : (Nat × Nat) := (0x180f46839150e47035130d4782f110bc702e1a0b8702b188ac4c2b1a09c62271509c60231c0f4683d188f47839180e47835180d4542f130bc782e110b8442b1109c62231508c4c231e0f47039188e46835188d4542e130b8542b1309c4423, 42)
def s70Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x3c0780f01e03c0780f01e03c0780f01e03c0780f01e03c0780f01e03b0f41e43c0780700e01c0380700e01b8760ea1d41a0721602b8560ac0561a8348680ce194518a3044170cb943a003 0x68c60cd8a194983163442628c1891849a213145ec60b80c169942c01057260a8091499a28010426289c091399a260184c650958c123122303444050864b1049a9f9313cc6a758c4e19a9b3310925a6a4b0cb10183142e0105a4b4ac961462b26c4e498848b101032b1e64e38c7c698d8c31516628280ac48138801f0e0361804c280784009060100807c080f0000f 11 5 12 6 1 6
def s70Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x18c21628824c1f6347a4d14630440c113284004109303c090f33438040e33428ca086301d8907034180a0692c124d439310d8d436310ccd433310e4b0262008c5020080a4b4192c058ac162705884162004cac132704c7c131b04c541314040ac10270407c101b0404c100f0402410080407c001e0003c0 i
def s70Tags := dagTraceTags s70Mask 42 (dagTagBases s70StockWords 0x3e003f803e0e7f0f9f0e727e3b9fa27afe7fff9ff9c1ffc07fc1f 0x357b7f913e035429542c51326153064a00242004280a84806ec1f 42) 5 s70Data
def s70States := dagTrace s70Mask s70StockWords 5 s70Data
def s70Check := dagCheckNode s70Mask s70Goal none (dagKnownCloses s70Goal s70Cuts) 53 s70States emptyMoves s70Links s70Sample s70Tags
def s70RootAt (token : Nat) : Bool := let s := rootState s70StockWords 5 token; !dagAllowedRoot s70Witnesses s.2.1 || dagLocal s70Mask s70Goal none (dagKnownCloses s70Goal s70Cuts) s || dagRef 53 s70States emptyMoves s70Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70RootBlock0 : treeBlock 0 32 s70RootAt = true := by decide +kernel
theorem s70Roots : dagCheckRoots s70Mask s70Goal none (dagKnownCloses s70Goal s70Cuts) s70Witnesses (dagRef 53 s70States emptyMoves s70Links 0) s70StockWords 5 = true := s70RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70B0 : treeBlock 0 32 s70Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70B32 : treeBlock 32 21 s70Check = true := by decide +kernel
theorem s70Blocks : treeBlock 0 53 s70Check = true := (@treeBlock_merge 0 32 21 s70Check s70B0 s70B32)
theorem s70Known : Known s70Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70Stock : Lower s70Mask s70StockWords s70Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s70Mask s70Goal) _ _ _ s70Known _ s70Roots s70Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s70StockWords; decide +kernel
  · decide +kernel
  · simp only [s70Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s71Mask : Nat := 0xcc00cc0033003300
abbrev s71Goal : Nat := sGoal &&& s71Mask
abbrev s71StockWords : List Nat := projectDAGStock s71Mask sBase [0, 2, 4, 1]
def s71Fact : (Nat × List Nat × Nat × Nat) := (s71Mask, s71StockWords, 5, s71Goal)
def s71Cuts : List (Nat × List Nat × Nat × Nat) := []
def s71Witnesses := unpackWitnesses s71StockWords [6668, 268809, 537097, 808457]
def s71Sample : (Nat × Nat) := (0x150fc383f0c0f8183e0c0ec123b0e0e8103a060bc122f0e0b8102e040ac101d06064300d150f8383e150ec303a150bc182e048ac301d06074121d0e06410190e034100d150e8542e150ac381d0c064121906034120d, 38)
def s71Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x10840e1 0x78f2c74e3800f 5 2 10 2 1 4
def s71Data : (Nat → Nat × Nat) := fun i => decodeNode 1 11 0xc7b8ef1c81e i
def s71Tags := dagTraceTags s71Mask 38 (dagTagBases s71StockWords 0xfff8fe0383fc1bc7c9cf0f5cdcd4f333caff3f 0x8000a80381a88544a1852a244a848110009005 38) 4 s71Data
def s71States := dagTrace s71Mask s71StockWords 4 s71Data
def s71Check := dagCheckNode s71Mask s71Goal none (dagKnownCloses s71Goal s71Cuts) 4 s71States emptyMoves s71Links s71Sample s71Tags
def s71RootAt (token : Nat) : Bool := let s := rootState s71StockWords 4 token; !dagAllowedRoot s71Witnesses s.2.1 || dagLocal s71Mask s71Goal none (dagKnownCloses s71Goal s71Cuts) s || dagRef 4 s71States emptyMoves s71Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71RootBlock0 : treeBlock 0 16 s71RootAt = true := by decide +kernel
theorem s71Roots : dagCheckRoots s71Mask s71Goal none (dagKnownCloses s71Goal s71Cuts) s71Witnesses (dagRef 4 s71States emptyMoves s71Links 0) s71StockWords 4 = true := s71RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71B0 : treeBlock 0 4 s71Check = true := by decide +kernel
theorem s71Blocks : treeBlock 0 4 s71Check = true := s71B0
theorem s71Known : Known s71Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71Stock : Lower s71Mask s71StockWords s71Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s71Mask s71Goal) _ _ _ s71Known _ s71Roots s71Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s71StockWords; decide +kernel
  · decide +kernel
  · simp only [s71Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s72Mask : Nat := 0x1111111144444444
abbrev s72Goal : Nat := sGoal &&& s72Mask
abbrev s72StockWords : List Nat := projectDAGStock s72Mask sBase [1, 2, 3, 4, 5]
def s72Fact : (Nat × List Nat × Nat × Nat) := (s72Mask, s72StockWords, 5, s72Goal)
def s72Cuts : List (Nat × List Nat × Nat × Nat) := []
def s72Witnesses := unpackWitnesses s72StockWords [269322, 531462, 797702]
def s72Sample : (Nat × Nat) := (0x1c078681e16078041e1e068601a140680c1a1e05860161205814161e038500e12038240e1e078241e050780c1e1c068041a1a058041616038040e09068141a090580c16050380c0e, 32)
def s72Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2040810204080e992a3e64783 0x61922cc618648a318599228c6132688634399a1a4b0a04a401918068807c203c000f 7 2 12 4 1 4
def s72Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x1925324863124d1b1a33347258809480c900d203e00780078 i
def s72Tags := dagTraceTags s72Mask 32 (dagTagBases s72StockWords 0xfff0ff3cff0ffcf3f0fff3cfffffffff 0xeeee8a80ccc9ca28aa9ca89269aa92851111757f 32) 4 s72Data
def s72States := dagTrace s72Mask s72StockWords 4 s72Data
def s72Check := dagCheckNode s72Mask s72Goal none (dagKnownCloses s72Goal s72Cuts) 13 s72States emptyMoves s72Links s72Sample s72Tags
def s72RootAt (token : Nat) : Bool := let s := rootState s72StockWords 4 token; !dagAllowedRoot s72Witnesses s.2.1 || dagLocal s72Mask s72Goal none (dagKnownCloses s72Goal s72Cuts) s || dagRef 13 s72States emptyMoves s72Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72RootBlock0 : treeBlock 0 32 s72RootAt = true := by decide +kernel
theorem s72Roots : dagCheckRoots s72Mask s72Goal none (dagKnownCloses s72Goal s72Cuts) s72Witnesses (dagRef 13 s72States emptyMoves s72Links 0) s72StockWords 4 = true := s72RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72B0 : treeBlock 0 13 s72Check = true := by decide +kernel
theorem s72Blocks : treeBlock 0 13 s72Check = true := s72B0
theorem s72Known : Known s72Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72Stock : Lower s72Mask s72StockWords s72Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s72Mask s72Goal) _ _ _ s72Known _ s72Roots s72Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s72StockWords; decide +kernel
  · decide +kernel
  · simp only [s72Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s73Mask : Nat := 0xf00f0000f00f
abbrev s73Goal : Nat := sGoal &&& s73Mask
abbrev s73StockWords : List Nat := projectDAGStock s73Mask sBase [0, 1, 2, 5]
def s73Fact : (Nat × List Nat × Nat × Nat) := (s73Mask, s73StockWords, 5, s73Goal)
def s73Cuts : List (Nat × List Nat × Nat × Nat) := []
def s73Witnesses := unpackWitnesses s73StockWords [6668, 269324, 530945, 804355]
def s73Sample : (Nat × Nat) := (0x442f108bc182f018bc402e010b8402d008b400231603c040f0083c440e01838000e10834060d00034582f110b8182e108b4182d1008c04230088c180f0183c580e01038580d00834582e160b444231088c062306038180d, 39)
def s73Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6312840e1 0x159220243c524c94412800f 5 2 11 3 1 4
def s73Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0x6490124c52592904a4078 i
def s73Tags := dagTraceTags s73Mask 39 (dagTagBases s73StockWords 0xff803fc0f9fefffc7f8ff3f8e7f2f79f8f3f9bd 0xca49350af0408054558e50b24250a288ac2288c 39) 4 s73Data
def s73States := dagTrace s73Mask s73StockWords 4 s73Data
def s73Check := dagCheckNode s73Mask s73Goal none (dagKnownCloses s73Goal s73Cuts) 6 s73States emptyMoves s73Links s73Sample s73Tags
def s73RootAt (token : Nat) : Bool := let s := rootState s73StockWords 4 token; !dagAllowedRoot s73Witnesses s.2.1 || dagLocal s73Mask s73Goal none (dagKnownCloses s73Goal s73Cuts) s || dagRef 6 s73States emptyMoves s73Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73RootBlock0 : treeBlock 0 16 s73RootAt = true := by decide +kernel
theorem s73Roots : dagCheckRoots s73Mask s73Goal none (dagKnownCloses s73Goal s73Cuts) s73Witnesses (dagRef 6 s73States emptyMoves s73Links 0) s73StockWords 4 = true := s73RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73B0 : treeBlock 0 6 s73Check = true := by decide +kernel
theorem s73Blocks : treeBlock 0 6 s73Check = true := s73B0
theorem s73Known : Known s73Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73Stock : Lower s73Mask s73StockWords s73Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s73Mask s73Goal) _ _ _ s73Known _ s73Roots s73Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s73StockWords; decide +kernel
  · decide +kernel
  · simp only [s73Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s74Mask : Nat := 0xa0aa0a00a0aa0a0
abbrev s74Goal : Nat := sGoal &&& s74Mask
abbrev s74StockWords : List Nat := projectDAGStock s74Mask sBase [2, 1, 3, 4, 5]
def s74Fact : (Nat × List Nat × Nat × Nat) := (s74Mask, s74StockWords, 5, s74Goal)
def s74Cuts : List (Nat × List Nat × Nat × Nat) := []
def s74Witnesses := unpackWitnesses s74StockWords [265733, 530949, 1067525]
def s74Sample : (Nat × Nat) := (0x88ec2639028bc622d1889c262708894621b02864260f088342207188ec263b088e42233028b40a2718894221b1886426190283c2607188e46233098cc0a250986c2219028340a07, 32)
def s74Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x34d34d2e99e7193c3 0x4b1c401c4b2838104328381036202e29231e181e101f081e0017 6 2 11 4 1 4
def s74Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0x65159440213102c5258f103c40f803c00b8 i
def s74Tags := dagTraceTags s74Mask 32 (dagTagBases s74StockWords 0xfe0fe0f0c18f1cecf1ee9e8ead5d53693e70e313 0x190828c0df7f3dec00000000444405282080c213 32) 4 s74Data
def s74States := dagTrace s74Mask s74StockWords 4 s74Data
def s74Check := dagCheckNode s74Mask s74Goal none (dagKnownCloses s74Goal s74Cuts) 10 s74States emptyMoves s74Links s74Sample s74Tags
def s74RootAt (token : Nat) : Bool := let s := rootState s74StockWords 4 token; !dagAllowedRoot s74Witnesses s.2.1 || dagLocal s74Mask s74Goal none (dagKnownCloses s74Goal s74Cuts) s || dagRef 10 s74States emptyMoves s74Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74RootBlock0 : treeBlock 0 32 s74RootAt = true := by decide +kernel
theorem s74Roots : dagCheckRoots s74Mask s74Goal none (dagKnownCloses s74Goal s74Cuts) s74Witnesses (dagRef 10 s74States emptyMoves s74Links 0) s74StockWords 4 = true := s74RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74B0 : treeBlock 0 10 s74Check = true := by decide +kernel
theorem s74Blocks : treeBlock 0 10 s74Check = true := s74B0
theorem s74Known : Known s74Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Stock : Lower s74Mask s74StockWords s74Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s74Mask s74Goal) _ _ _ s74Known _ s74Roots s74Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s74StockWords; decide +kernel
  · decide +kernel
  · simp only [s74Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s75Mask : Nat := 0xf00f0000f00f0
abbrev s75Goal : Nat := sGoal &&& s75Mask
abbrev s75StockWords : List Nat := projectDAGStock s75Mask sBase [2, 0, 1, 4, 5]
def s75Fact : (Nat × List Nat × Nat × Nat) := (s75Mask, s75StockWords, 5, s75Goal)
def s75Cuts : List (Nat × List Nat × Nat × Nat) := []
def s75Witnesses := unpackWitnesses s75StockWords [265734, 527877, 1067525]
def s75Sample : (Nat × Nat) := (0x130cc20331909c62270989c08271809422250309448070901c2207180cc2433088cc48270309c0a27188944c25020944c070981c0807190cc6233098cc4c27120940a250301c0a07, 32)
def s75Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x34d34d2e99e7193c3 0x4e2440184e24381843243b1836202b252319180e101f081e0017 6 2 11 4 1 4
def s75Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0xc495924631310264a58c901c40f803c00b8 i
def s75Tags := dagTraceTags s75Mask 32 (dagTagBases s75StockWords 0xff8ff8fcc00e00e0fc7fc7f3ffffffff3ff1ff1f 0xb24934d87b3e22e0a8a496b21912626584c1dd1f 32) 4 s75Data
def s75States := dagTrace s75Mask s75StockWords 4 s75Data
def s75Check := dagCheckNode s75Mask s75Goal none (dagKnownCloses s75Goal s75Cuts) 10 s75States emptyMoves s75Links s75Sample s75Tags
def s75RootAt (token : Nat) : Bool := let s := rootState s75StockWords 4 token; !dagAllowedRoot s75Witnesses s.2.1 || dagLocal s75Mask s75Goal none (dagKnownCloses s75Goal s75Cuts) s || dagRef 10 s75States emptyMoves s75Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75RootBlock0 : treeBlock 0 32 s75RootAt = true := by decide +kernel
theorem s75Roots : dagCheckRoots s75Mask s75Goal none (dagKnownCloses s75Goal s75Cuts) s75Witnesses (dagRef 10 s75States emptyMoves s75Links 0) s75StockWords 4 = true := s75RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75B0 : treeBlock 0 10 s75Check = true := by decide +kernel
theorem s75Blocks : treeBlock 0 10 s75Check = true := s75B0
theorem s75Known : Known s75Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75Stock : Lower s75Mask s75StockWords s75Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s75Mask s75Goal) _ _ _ s75Known _ s75Roots s75Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s75StockWords; decide +kernel
  · decide +kernel
  · simp only [s75Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s76Mask : Nat := 0xf0ff0f0
abbrev s76Goal : Nat := sGoal &&& s76Mask
abbrev s76StockWords : List Nat := projectDAGStock s76Mask sBase [2, 0, 1, 3, 4]
def s76Fact : (Nat × List Nat × Nat × Nat) := (s76Mask, s76StockWords, 5, s76Goal)
def s76Cuts : List (Nat × List Nat × Nat × Nat) := []
def s76Witnesses := unpackWitnesses s76StockWords [265734, 527877, 793093]
def s76Sample : (Nat × Nat) := (0x201b08868181a030682419060640a190983c080f0c038240e02838300d088340c0d0901c22070601c301b0906c221b09868201a0986420190603c0c0f0283c080e0203426070201c261b0c068241a0c0642219060380c0e060340a0d0301c0a07, 43)
def s76Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x92491e71c7193c3 0x832438121a4b0a054401a18070807c203c000f 6 2 12 4 1 4
def s76Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x1926024d25880a880d100e203e00780078 i
def s76Tags := dagTraceTags s76Mask 43 (dagTagBases s76StockWords 0x7f001fc07c0fffe3ffcff9e3e3fcf7cce3e3fe7de6780ffe03f83f 0x64b6dfc17c02448604055032462a454490c52344a229b49203e83f 43) 4 s76Data
def s76States := dagTrace s76Mask s76StockWords 4 s76Data
def s76Check := dagCheckNode s76Mask s76Goal none (dagKnownCloses s76Goal s76Cuts) 9 s76States emptyMoves s76Links s76Sample s76Tags
def s76RootAt (token : Nat) : Bool := let s := rootState s76StockWords 4 token; !dagAllowedRoot s76Witnesses s.2.1 || dagLocal s76Mask s76Goal none (dagKnownCloses s76Goal s76Cuts) s || dagRef 9 s76States emptyMoves s76Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76RootBlock0 : treeBlock 0 32 s76RootAt = true := by decide +kernel
theorem s76Roots : dagCheckRoots s76Mask s76Goal none (dagKnownCloses s76Goal s76Cuts) s76Witnesses (dagRef 9 s76States emptyMoves s76Links 0) s76StockWords 4 = true := s76RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76B0 : treeBlock 0 9 s76Check = true := by decide +kernel
theorem s76Blocks : treeBlock 0 9 s76Check = true := s76B0
theorem s76Known : Known s76Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76Stock : Lower s76Mask s76StockWords s76Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s76Mask s76Goal) _ _ _ s76Known _ s76Roots s76Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s76StockWords; decide +kernel
  · decide +kernel
  · simp only [s76Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s77Mask : Nat := 0xf0ff0f000000000
abbrev s77Goal : Nat := sGoal &&& s77Mask
abbrev s77StockWords : List Nat := projectDAGStock s77Mask sBase [2, 0, 1, 3, 4]
def s77Fact : (Nat × List Nat × Nat × Nat) := (s77Mask, s77StockWords, 5, s77Goal)
def s77Cuts : List (Nat × List Nat × Nat × Nat) := []
def s77Witnesses := unpackWitnesses s77StockWords [281124, 547884, 810022]
def s77Sample : (Nat × Nat) := (0x603b188e8583a130e86439160e47033130cc482f1c0b8642e1c0b4622d130b464271889c582718094703b190ec623b180e86039180cc582f130bc482e120b4482718894582513094703a190e87039188e46433188cc582e130b8582d1309c4825, 43)
def s77Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x92492491e7193c3 0x8028380e1a4b0a054401e18070807c203c000f 6 2 12 4 1 4
def s77Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x14401c925880a880f100e203e00780078 i
def s77Tags := dagTraceTags s77Mask 43 (dagTagBases s77StockWords 0x7f801f807e0fcfc3ef0f39e7c77bd19ea3e7fef7cf3807fe07f81f 0x653dbf827e02650a082a28324c208292900242010501ac2407d81f 43) 4 s77Data
def s77States := dagTrace s77Mask s77StockWords 4 s77Data
def s77Check := dagCheckNode s77Mask s77Goal none (dagKnownCloses s77Goal s77Cuts) 9 s77States emptyMoves s77Links s77Sample s77Tags
def s77RootAt (token : Nat) : Bool := let s := rootState s77StockWords 4 token; !dagAllowedRoot s77Witnesses s.2.1 || dagLocal s77Mask s77Goal none (dagKnownCloses s77Goal s77Cuts) s || dagRef 9 s77States emptyMoves s77Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RootBlock0 : treeBlock 0 32 s77RootAt = true := by decide +kernel
theorem s77Roots : dagCheckRoots s77Mask s77Goal none (dagKnownCloses s77Goal s77Cuts) s77Witnesses (dagRef 9 s77States emptyMoves s77Links 0) s77StockWords 4 = true := s77RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77B0 : treeBlock 0 9 s77Check = true := by decide +kernel
theorem s77Blocks : treeBlock 0 9 s77Check = true := s77B0
theorem s77Known : Known s77Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Stock : Lower s77Mask s77StockWords s77Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s77Mask s77Goal) _ _ _ s77Known _ s77Roots s77Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s77StockWords; decide +kernel
  · decide +kernel
  · simp only [s77Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s78Mask : Nat := 0x505050550505050
abbrev s78Goal : Nat := sGoal &&& s78Mask
abbrev s78StockWords : List Nat := projectDAGStock s78Mask sBase [2, 1, 3, 4, 5]
def s78Fact : (Nat × List Nat × Nat × Nat) := (s78Mask, s78StockWords, 5, s78Goal)
def s78Cuts : List (Nat × List Nat × Nat × Nat) := []
def s78Witnesses := unpackWitnesses s78StockWords [269324, 531462, 797702]
def s78Sample : (Nat × Nat) := (0x100e8383a1c078641e15078081e18058441606058500e11038280e180e8503a110e8281e060780c1e19058381602058540e0e038080e1c0e8643a150e8381e0a0580c16060380c0e, 32)
def s78Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x34d34d2e99e7193c3 0x9624400c25890e0308324398c1a4b0a64a431918070807c203c000f 6 2 12 4 1 4
def s78Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x1892992431892588c9498c900e203e00780078 i
def s78Tags := dagTraceTags s78Mask 32 (dagTagBases s78StockWords 0xc00e00e0ff8ff8fcfc7fc7f3ffffffff3ff1ff1f 0xbb6e24e0721932d868c496b2192264654491db1f 32) 4 s78Data
def s78States := dagTrace s78Mask s78StockWords 4 s78Data
def s78Check := dagCheckNode s78Mask s78Goal none (dagKnownCloses s78Goal s78Cuts) 10 s78States emptyMoves s78Links s78Sample s78Tags
def s78RootAt (token : Nat) : Bool := let s := rootState s78StockWords 4 token; !dagAllowedRoot s78Witnesses s.2.1 || dagLocal s78Mask s78Goal none (dagKnownCloses s78Goal s78Cuts) s || dagRef 10 s78States emptyMoves s78Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78RootBlock0 : treeBlock 0 32 s78RootAt = true := by decide +kernel
theorem s78Roots : dagCheckRoots s78Mask s78Goal none (dagKnownCloses s78Goal s78Cuts) s78Witnesses (dagRef 10 s78States emptyMoves s78Links 0) s78StockWords 4 = true := s78RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78B0 : treeBlock 0 10 s78Check = true := by decide +kernel
theorem s78Blocks : treeBlock 0 10 s78Check = true := s78B0
theorem s78Known : Known s78Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78Stock : Lower s78Mask s78StockWords s78Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s78Mask s78Goal) _ _ _ s78Known _ s78Roots s78Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s78StockWords; decide +kernel
  · decide +kernel
  · simp only [s78Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s79Mask : Nat := 0x55005555005500
abbrev s79Goal : Nat := sGoal &&& s79Mask
abbrev s79StockWords : List Nat := projectDAGStock s79Mask sBase [3, 1, 2, 4, 5]
def s79Fact : (Nat × List Nat × Nat × Nat) := (s79Mask, s79StockWords, 5, s79Goal)
def s79Cuts : List (Nat × List Nat × Nat × Nat) := []
def s79Witnesses := unpackWitnesses s79StockWords [269324, 531466, 799754]
def s79Sample : (Nat × Nat) := (0x100d838361a078641e13078101e18068441a06068480e11038300e180d84836110d8301e06078141e19068381a040684c0e0e038100e1a0d86436130d8381e0c068141a06038140e, 32)
def s79Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x34d34d2e99e7193c3 0x9624400c25890e0308324398c1a4b0a64a431918070807c203c000f 6 2 12 4 1 4
def s79Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x1892992431892588c9498c900e203e00780078 i
def s79Tags := dagTraceTags s79Mask 32 (dagTagBases s79StockWords 0xc00e00e0ff8ff8fcfc7fc7f3ffffffff3ff1ff1f 0xbb6e24e0721932d868c496b2192264654491db1f 32) 4 s79Data
def s79States := dagTrace s79Mask s79StockWords 4 s79Data
def s79Check := dagCheckNode s79Mask s79Goal none (dagKnownCloses s79Goal s79Cuts) 10 s79States emptyMoves s79Links s79Sample s79Tags
def s79RootAt (token : Nat) : Bool := let s := rootState s79StockWords 4 token; !dagAllowedRoot s79Witnesses s.2.1 || dagLocal s79Mask s79Goal none (dagKnownCloses s79Goal s79Cuts) s || dagRef 10 s79States emptyMoves s79Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79RootBlock0 : treeBlock 0 32 s79RootAt = true := by decide +kernel
theorem s79Roots : dagCheckRoots s79Mask s79Goal none (dagKnownCloses s79Goal s79Cuts) s79Witnesses (dagRef 10 s79States emptyMoves s79Links 0) s79StockWords 4 = true := s79RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79B0 : treeBlock 0 10 s79Check = true := by decide +kernel
theorem s79Blocks : treeBlock 0 10 s79Check = true := s79B0
theorem s79Known : Known s79Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79Stock : Lower s79Mask s79StockWords s79Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s79Mask s79Goal) _ _ _ s79Known _ s79Roots s79Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s79StockWords; decide +kernel
  · decide +kernel
  · simp only [s79Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s80Mask : Nat := 0xcc00cccc00cc00
abbrev s80Goal : Nat := sGoal &&& s80Mask
abbrev s80StockWords : List Nat := projectDAGStock s80Mask sBase [3, 0, 2, 4, 5]
def s80Fact : (Nat × List Nat × Nat × Nat) := (s80Mask, s80StockWords, 6, s80Goal)
def s80Cuts : List (Nat × List Nat × Nat × Nat) := []
def s80Witnesses := unpackWitnesses s80StockWords [280098, 531466, 799754]
def s80Sample : (Nat × Nat) := (0x4437130cc16331909c16270508c141f190784c1e05878641b110684c0f110386437130dc4436110cc44271908c4c230588c161f05078141b19068161a0503c4c0e058386436130d864331309c44230586c141a0583c140e, 39)
def s80Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x330cc330cc330c8711bcad2b42d0acab0ac2929ca618ce037c5e16cdb06c1b0685a0681a0681915c9703e0960d803 0x8804108082331c440208cca10808220284203880cc0d0081f3303202058040f19a1d3283003870ca4d98e98012300605ccc0d314993293004a5e4b0b004173302c020564d4a31a933322466244cc080090f0111c020124b46c960c620166282809848040892c0ec4018c50280884009060100807c080f0000f 10 4 12 6 1 5
def s80Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x328e0146407326616330a99a4cca26653231d9314bcca5e04af3302808164d46c6a333219988ccc06024301118080e4b04c40231410130802052581620098a0404420121008080f80078001e0 i
def s80Tags := dagTraceTags s80Mask 39 (dagTagBases s80StockWords 0x7e01fe01f0e3f3c3e399379f463e8ff8adfa43d01fe01fe0f 0x68dffc25f011221042808112101280a10018905172003da0f 39) 5 s80Data
def s80States := dagTrace s80Mask s80StockWords 5 s80Data
def s80Check := dagCheckNode s80Mask s80Goal none (dagKnownCloses s80Goal s80Cuts) 36 s80States emptyMoves s80Links s80Sample s80Tags
def s80RootAt (token : Nat) : Bool := let s := rootState s80StockWords 5 token; !dagAllowedRoot s80Witnesses s.2.1 || dagLocal s80Mask s80Goal none (dagKnownCloses s80Goal s80Cuts) s || dagRef 36 s80States emptyMoves s80Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80RootBlock0 : treeBlock 0 32 s80RootAt = true := by decide +kernel
theorem s80Roots : dagCheckRoots s80Mask s80Goal none (dagKnownCloses s80Goal s80Cuts) s80Witnesses (dagRef 36 s80States emptyMoves s80Links 0) s80StockWords 5 = true := s80RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80B0 : treeBlock 0 32 s80Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80B32 : treeBlock 32 4 s80Check = true := by decide +kernel
theorem s80Blocks : treeBlock 0 36 s80Check = true := (@treeBlock_merge 0 32 4 s80Check s80B0 s80B32)
theorem s80Known : Known s80Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80Stock : Lower s80Mask s80StockWords s80Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s80Mask s80Goal) _ _ _ s80Known _ s80Roots s80Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s80StockWords; decide +kernel
  · decide +kernel
  · simp only [s80Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s81Mask : Nat := 0xf000f0f000f00
abbrev s81Goal : Nat := sGoal &&& s81Mask
abbrev s81StockWords : List Nat := projectDAGStock s81Mask sBase [3, 0, 1, 4, 5]
def s81Fact : (Nat × List Nat × Nat × Nat) := (s81Mask, s81StockWords, 6, s81Goal)
def s81Cuts : List (Nat × List Nat × Nat × Nat) := []
def s81Witnesses := unpackWitnesses s81StockWords [274968, 537624, 799241]
def s81Sample : (Nat × Nat) := (0x4033058cc60230508c12231906c621b0406c601a11068121a180644219050646033110cc42331908c62231008c16230c06c141b0486c641a05868101a188641619040646433188cc44231088c161b0c068141a0c0641219, 39)
def s81Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x330cc330c8711bcad2b42d0b42d0acab0ac2a19ce4388a027c5e16cdb0685a0681a0681a0681915c9703e0960d803 0x88091081223324440488d89108122262442648580c103181f3303004879898e9931802638c68680c0d99a19030312685c0d0d31299325300525d880b18a179342c048564d8a49a9393424c6244cc480130f0251c048124b46c960c62a16c4028c5048040892c0ec4018c50281284009060100807c080f0000f 10 4 12 6 1 5
def s81Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x624f31264c932c615330ab1350c9a8c6933349312bcc95e052f9342812164d8726a39341b188ccc4604c302518120e4b04c542620118a0802052581620098a0409420121008080f80078001e0 i
def s81Tags := dagTraceTags s81Mask 39 (dagTagBases s81StockWords 0x7c01fc01e0c7ff87ff3fffc7ffc7f3fc7ffc7f983fe03fe1f 0x536df849e02692649314a88a95955128a2a5658ac9207b61f 39) 5 s81Data
def s81States := dagTrace s81Mask s81StockWords 5 s81Data
def s81Check := dagCheckNode s81Mask s81Goal none (dagKnownCloses s81Goal s81Cuts) 36 s81States emptyMoves s81Links s81Sample s81Tags
def s81RootAt (token : Nat) : Bool := let s := rootState s81StockWords 5 token; !dagAllowedRoot s81Witnesses s.2.1 || dagLocal s81Mask s81Goal none (dagKnownCloses s81Goal s81Cuts) s || dagRef 36 s81States emptyMoves s81Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81RootBlock0 : treeBlock 0 32 s81RootAt = true := by decide +kernel
theorem s81Roots : dagCheckRoots s81Mask s81Goal none (dagKnownCloses s81Goal s81Cuts) s81Witnesses (dagRef 36 s81States emptyMoves s81Links 0) s81StockWords 5 = true := s81RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81B0 : treeBlock 0 32 s81Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81B32 : treeBlock 32 4 s81Check = true := by decide +kernel
theorem s81Blocks : treeBlock 0 36 s81Check = true := (@treeBlock_merge 0 32 4 s81Check s81B0 s81B32)
theorem s81Known : Known s81Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81Stock : Lower s81Mask s81StockWords s81Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s81Mask s81Goal) _ _ _ s81Known _ s81Roots s81Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s81StockWords; decide +kernel
  · decide +kernel
  · simp only [s81Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s82Mask : Nat := 0x555555550000
abbrev s82Goal : Nat := sGoal &&& s82Mask
abbrev s82StockWords : List Nat := projectDAGStock s82Mask sBase [4, 1, 2, 3, 5]
def s82Fact : (Nat × List Nat × Nat × Nat) := (s82Mask, s82StockWords, 5, s82Goal)
def s82Cuts : List (Nat × List Nat × Nat × Nat) := []
def s82Witnesses := unpackWitnesses s82StockWords [273428, 535570, 799762]
def s82Sample : (Nat × Nat) := (0x100b8382e16078541e13078201e14068441a0a0684816110583016140b8482e110b8301e0a078241e15068381a080684c160e0582016160b8542e130b8381e0c068241a0a0582416, 32)
def s82Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x34d34d2e99e7193c3 0x9624400c25890e0308324398c1a4b0a64a431918070807c203c000f 6 2 12 4 1 4
def s82Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x1892992431892588c9498c900e203e00780078 i
def s82Tags := dagTraceTags s82Mask 32 (dagTagBases s82StockWords 0xc00e00e0ff8ff8fcfc7fc7f3ffffffff3ff1ff1f 0xbb6e24e0721932d868c496b2192264654491db1f 32) 4 s82Data
def s82States := dagTrace s82Mask s82StockWords 4 s82Data
def s82Check := dagCheckNode s82Mask s82Goal none (dagKnownCloses s82Goal s82Cuts) 10 s82States emptyMoves s82Links s82Sample s82Tags
def s82RootAt (token : Nat) : Bool := let s := rootState s82StockWords 4 token; !dagAllowedRoot s82Witnesses s.2.1 || dagLocal s82Mask s82Goal none (dagKnownCloses s82Goal s82Cuts) s || dagRef 10 s82States emptyMoves s82Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82RootBlock0 : treeBlock 0 32 s82RootAt = true := by decide +kernel
theorem s82Roots : dagCheckRoots s82Mask s82Goal none (dagKnownCloses s82Goal s82Cuts) s82Witnesses (dagRef 10 s82States emptyMoves s82Links 0) s82StockWords 4 = true := s82RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B0 : treeBlock 0 10 s82Check = true := by decide +kernel
theorem s82Blocks : treeBlock 0 10 s82Check = true := s82B0
theorem s82Known : Known s82Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Stock : Lower s82Mask s82StockWords s82Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s82Mask s82Goal) _ _ _ s82Known _ s82Roots s82Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s82StockWords; decide +kernel
  · decide +kernel
  · simp only [s82Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s83Mask : Nat := 0xcccccccc0000
abbrev s83Goal : Nat := sGoal &&& s83Mask
abbrev s83StockWords : List Nat := projectDAGStock s83Mask sBase [4, 0, 2, 3, 5]
def s83Fact : (Nat × List Nat × Nat × Nat) := (s83Mask, s83StockWords, 6, s83Goal)
def s83Cuts : List (Nat × List Nat × Nat × Nat) := []
def s83Witnesses := unpackWitnesses s83StockWords [280098, 535570, 799762]
def s83Sample : (Nat × Nat) := (0x442f130ac262b1509c26270908c241f150784c1e09878541b110684c1711058542f130bc442e110ac44271508c4c230988c261f09078241b15068261a0905c4c1609858542e130b8542b1309c44230986c241a0985c2416, 39)
def s83Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x330cc330cc330c8711bcad2b42d0acab0ac2929ca618ce037c5e16cdb06c1b0685a0681a0681915c9703e0960d803 0x8804108082331c440208cca10808220284203880cc0d0081f3303202058040f19a1d3283003870ca4d98e98012300605ccc0d314993293004a5e4b0b004173302c020564d4a31a933322466244cc080090f0111c020124b46c960c620166282809848040892c0ec4018c50280884009060100807c080f0000f 10 4 12 6 1 5
def s83Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x328e0146407326616330a99a4cca26653231d9314bcca5e04af3302808164d46c6a333219988ccc06024301118080e4b04c40231410130802052581620098a0404420121008080f80078001e0 i
def s83Tags := dagTraceTags s83Mask 39 (dagTagBases s83StockWords 0x7e01fe01f0e3f3c3e399379f463e8ff8adfa43d01fe01fe0f 0x68dffc25f011221042808112101280a10018905172003da0f 39) 5 s83Data
def s83States := dagTrace s83Mask s83StockWords 5 s83Data
def s83Check := dagCheckNode s83Mask s83Goal none (dagKnownCloses s83Goal s83Cuts) 36 s83States emptyMoves s83Links s83Sample s83Tags
def s83RootAt (token : Nat) : Bool := let s := rootState s83StockWords 5 token; !dagAllowedRoot s83Witnesses s.2.1 || dagLocal s83Mask s83Goal none (dagKnownCloses s83Goal s83Cuts) s || dagRef 36 s83States emptyMoves s83Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83RootBlock0 : treeBlock 0 32 s83RootAt = true := by decide +kernel
theorem s83Roots : dagCheckRoots s83Mask s83Goal none (dagKnownCloses s83Goal s83Cuts) s83Witnesses (dagRef 36 s83States emptyMoves s83Links 0) s83StockWords 5 = true := s83RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83B0 : treeBlock 0 32 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83B32 : treeBlock 32 4 s83Check = true := by decide +kernel
theorem s83Blocks : treeBlock 0 36 s83Check = true := (@treeBlock_merge 0 32 4 s83Check s83B0 s83B32)
theorem s83Known : Known s83Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Stock : Lower s83Mask s83StockWords s83Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s83Mask s83Goal) _ _ _ s83Known _ s83Roots s83Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s83StockWords; decide +kernel
  · decide +kernel
  · simp only [s83Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s84Mask : Nat := 0xaaaaaaaaaaaaaaaa
abbrev s84Goal : Nat := sGoal &&& s84Mask
abbrev s84StockWords : List Nat := projectDAGStock s84Mask sBase [1, 2, 3, 4, 5]
def s84Fact : (Nat × List Nat × Nat × Nat) := (s84Mask, s84StockWords, 7, s84Goal)
def s84Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact, s12Fact, s13Fact, s16Fact, s11Fact]
def s84Witnesses := unpackWitnesses s84StockWords [3589, 265731, 530949, 797189, 1066499]
def s84Sample : (Nat × Nat) := (0x28d44233088cc0633058bc422d048b40a2d108ac122b018ac6229058a402291089c0a270189c62250089462230988c16230088c261f0587c221d048740a1d0886c121b0186c62190986416190086422170285c061718854261500854120f0283c060f05834020d0981c16070081c6239188d46233098cc162b108a41229108940a251088c06230986c161b0886412190985c221502854160f048340a0d0281c0607, 72)
def s84Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x119 0x71401f 3 1 10 1 1 3
def s84Data : (Nat → Nat × Nat) := fun i => decodeNode 1 11 0x31483e i
def s84Tags := dagTraceTags s84Mask 72 (dagTagBases s84StockWords 0xfffffe0000007ff000f00001ffff80780fe00ffc01ffe07c470f1c8f03e1f01fffa0c0ff78e39f8e1c739c3c93 0x44925001020072a000201059499302780ac00a4804a4404905051881010010082000402618288d82c51b0c1c91 72) 6 s84Data
def s84States := dagTrace s84Mask s84StockWords 6 s84Data
def s84Check := dagCheckNode s84Mask s84Goal none (dagKnownCloses s84Goal s84Cuts) 2 s84States emptyMoves s84Links s84Sample s84Tags
def s84RootAt (token : Nat) : Bool := let s := rootState s84StockWords 6 token; !dagAllowedRoot s84Witnesses s.2.1 || dagLocal s84Mask s84Goal none (dagKnownCloses s84Goal s84Cuts) s || dagRef 2 s84States emptyMoves s84Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84RootBlock0 : treeBlock 0 32 s84RootAt = true := by decide +kernel
theorem s84Roots : dagCheckRoots s84Mask s84Goal none (dagKnownCloses s84Goal s84Cuts) s84Witnesses (dagRef 2 s84States emptyMoves s84Links 0) s84StockWords 6 = true := s84RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84B0 : treeBlock 0 2 s84Check = true := by decide +kernel
theorem s84Blocks : treeBlock 0 2 s84Check = true := s84B0
theorem s84Known : Known s84Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s16Stock) s13Stock) s12Stock) s10Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Stock : Lower s84Mask s84StockWords s84Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s84Mask s84Goal) _ _ _ s84Known _ s84Roots s84Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s84StockWords; decide +kernel
  · decide +kernel
  · simp only [s84Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s85Mask : Nat := 0x3333333333333333
abbrev s85Goal : Nat := sGoal &&& s85Mask
abbrev s85StockWords : List Nat := projectDAGStock s85Mask sBase [0, 2, 3, 4, 5]
def s85Fact : (Nat × List Nat × Nat × Nat) := (s85Mask, s85StockWords, 6, s85Goal)
def s85Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact]
def s85Witnesses := unpackWitnesses s85StockWords [6668, 268809, 530949, 797189, 1067525]
def s85Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s85Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s85States := dagTrace s85Mask s85StockWords 5 s85Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85Roots : dagCheckRoots s85Mask s85Goal none (dagKnownCloses s85Goal s85Cuts) s85Witnesses (dagRef 0 s85States emptyMoves s85Links 0) s85StockWords 5 = true := by decide +kernel
theorem s85Blocks : treeBlock 0 0 (dagCheckNode s85Mask s85Goal none (dagKnownCloses s85Goal s85Cuts) 0 s85States emptyMoves s85Links (0, 0) (fun _ => [])) = true := rfl
theorem s85Known : Known s85Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s10Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85Stock : Lower s85Mask s85StockWords s85Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s85Mask s85Goal) _ _ _ s85Known _ s85Roots s85Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s85StockWords; decide +kernel
  · decide +kernel
  · simp only [s85Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s86Mask : Nat := 0xcccccccccccccccc
abbrev s86Goal : Nat := sGoal &&& s86Mask
abbrev s86StockWords : List Nat := projectDAGStock s86Mask sBase [0, 2, 3, 4, 5]
def s86Fact : (Nat × List Nat × Nat × Nat) := (s86Mask, s86StockWords, 7, s86Goal)
def s86Cuts : List (Nat × List Nat × Nat × Nat) := [s21Fact, s22Fact, s9Fact, s17Fact, s19Fact]
def s86Witnesses := unpackWitnesses s86StockWords [3590, 265731, 531462, 797702, 1066499]
def s86Sample : (Nat × Nat) := (0x58bc442e050b80c2e110ac142b018ac44270309c06271908c54231308c26230588c04230987c161f09078141e03078241b0506c061b19068541a09868161a0106824170305c0617190584c160985804160503c0c0f0183c540e13038160e010384c070981c16070101c643a150e86436130d86433098cc542e130b8542b058ac4c271108c06230986c161b09068141a0985c241603058160f050380c0e0301c0607, 72)
def s86Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xc0c0c0c0c0c0c0c0c0c0c01b01 0x5c96298ad2c40832b398f98c54a628402b180f8804c2010001f 8 4 12 4 1 5
def s86Data : (Nat → Nat × Nat) := fun i => decodeNode 1 13 0x92cb15d88265731f98acc5205701f809c02203e i
def s86Tags := dagTraceTags s86Mask 72 (dagTagBases s86StockWords 0xffff00000001fff0000000fffff001f80fe0fe00fff80fe1878f1cf1c0f807fffe6640ff8fffc7070e1e19fc93 0x493800c0c191f760000024a4a4a009580ac0a412525009448585181088080244902240268246c131224c089c91 72) 6 s86Data
def s86States := dagTrace s86Mask s86StockWords 6 s86Data
def s86Check := dagCheckNode s86Mask s86Goal none (dagKnownCloses s86Goal s86Cuts) 12 s86States emptyMoves s86Links s86Sample s86Tags
def s86RootAt (token : Nat) : Bool := let s := rootState s86StockWords 6 token; !dagAllowedRoot s86Witnesses s.2.1 || dagLocal s86Mask s86Goal none (dagKnownCloses s86Goal s86Cuts) s || dagRef 12 s86States emptyMoves s86Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86RootBlock0 : treeBlock 0 32 s86RootAt = true := by decide +kernel
theorem s86Roots : dagCheckRoots s86Mask s86Goal none (dagKnownCloses s86Goal s86Cuts) s86Witnesses (dagRef 12 s86States emptyMoves s86Links 0) s86StockWords 6 = true := s86RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86B0 : treeBlock 0 12 s86Check = true := by decide +kernel
theorem s86Blocks : treeBlock 0 12 s86Check = true := s86B0
theorem s86Known : Known s86Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s19Stock) s17Stock) s9Stock) s22Stock) s21Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86Stock : Lower s86Mask s86StockWords s86Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s86Mask s86Goal) _ _ _ s86Known _ s86Roots s86Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s86StockWords; decide +kernel
  · decide +kernel
  · simp only [s86Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s87Mask : Nat := 0xf0f0f0f0f0f0f0f0
abbrev s87Goal : Nat := sGoal &&& s87Mask
abbrev s87StockWords : List Nat := projectDAGStock s87Mask sBase [0, 1, 3, 4, 5]
def s87Fact : (Nat × List Nat × Nat × Nat) := (s87Mask, s87StockWords, 6, s87Goal)
def s87Cuts : List (Nat × List Nat × Nat × Nat) := [s24Fact]
def s87Witnesses := unpackWitnesses s87StockWords [3590, 265733, 530949, 797189, 1067525]
def s87Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s87Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s87States := dagTrace s87Mask s87StockWords 5 s87Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87Roots : dagCheckRoots s87Mask s87Goal none (dagKnownCloses s87Goal s87Cuts) s87Witnesses (dagRef 0 s87States emptyMoves s87Links 0) s87StockWords 5 = true := by decide +kernel
theorem s87Blocks : treeBlock 0 0 (dagCheckNode s87Mask s87Goal none (dagKnownCloses s87Goal s87Cuts) 0 s87States emptyMoves s87Links (0, 0) (fun _ => [])) = true := rfl
theorem s87Known : Known s87Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s24Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87Stock : Lower s87Mask s87StockWords s87Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s87Mask s87Goal) _ _ _ s87Known _ s87Roots s87Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s87StockWords; decide +kernel
  · decide +kernel
  · simp only [s87Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s88Mask : Nat := 0xff00ff00ff00ff
abbrev s88Goal : Nat := sGoal &&& s88Mask
abbrev s88StockWords : List Nat := projectDAGStock s88Mask sBase [0, 1, 2, 4, 5]
def s88Fact : (Nat × List Nat × Nat × Nat) := (s88Mask, s88StockWords, 8, s88Goal)
def s88Cuts : List (Nat × List Nat × Nat × Nat) := [s12Fact, s24Fact, s29Fact, s30Fact, s32Fact, s33Fact, s17Fact]
def s88Witnesses := unpackWitnesses s88StockWords [3590, 265733, 527875, 797189, 1066499]
def s88Sample : (Nat × Nat) := (0x108cc2433088cc06331209c44271089c0c270289c06271a09462251309440250209402251908c62231308c40230988c04230088c28170905c22170305c0a170185c6816190584c160985820160205804161a05462150985420150205402151301c26070201c04070081c6836190d84c361a0d46235190cc6233098cc4c271209442250289444231088c06230985c2816090580c160a0542215028540c070281c0607, 72)
def s88Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x590b03602b8d70ae15c2b8570ae15c2b8570ae15c2b8570ae15c2b8552aa14ca98530a253ca694d09652864148090120240480901202404357caddd92ac6544918eb97622c3140d801 0x3301866650c0cc190142f33062038c0cc1698d2f33c58648c24c17b12ad3305c050b0c916c982c62457870aa4c54c962462020628af0e1449623620406623cc51561c25315446287c0c4d0129600f1c010a70e14496216203c66234c5139a0a63143a07a64094a80c9200d4b26270cf5261c2392c44c4a85880d9988c314418707e4c4f4961d62738c426d880c1931a93032c4a60cf0a18d1201a2e0105a4c4ab13143262606a48098880410c381f258398946b100c314178702a4b04b12886200e63618c54298a04031060360803c08040001f 11 4 12 6 1 5
def s88Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x328c40a2001c7a4c19625640a17930558915c382f0e0ac38264b0934120c5089311f0e0692c1989466201b0e05931164b05627158845620164c0462510cf04008124c436260cc9830350c09830080f0e0292c09894262008c502c38064b0162505880131b04c541314040c4101b0403c10080407c0 i
def s88Tags := dagTraceTags s88Mask 72 (dagTagBases s88StockWords 0xfffffe000001fffc00f00001ffffc1fe03f80fff01fffffff1e3ffffc0fffff03fcf1fc7fffffff80ffe3ffe3f 0x8e3cf0070c21fdd8006030c9c6cf11be03b009aa213528a961a16e5548acab9234cb16c5b2d14a588652166e1b 72) 7 s88Data
def s88States := dagTrace s88Mask s88StockWords 7 s88Data
def s88Check := dagCheckNode s88Mask s88Goal none (dagKnownCloses s88Goal s88Cuts) 52 s88States emptyMoves s88Links s88Sample s88Tags
def s88RootAt (token : Nat) : Bool := let s := rootState s88StockWords 7 token; !dagAllowedRoot s88Witnesses s.2.1 || dagLocal s88Mask s88Goal none (dagKnownCloses s88Goal s88Cuts) s || dagRef 52 s88States emptyMoves s88Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88RootBlock0 : treeBlock 0 32 s88RootAt = true := by decide +kernel
theorem s88Roots : dagCheckRoots s88Mask s88Goal none (dagKnownCloses s88Goal s88Cuts) s88Witnesses (dagRef 52 s88States emptyMoves s88Links 0) s88StockWords 7 = true := s88RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88B0 : treeBlock 0 32 s88Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88B32 : treeBlock 32 20 s88Check = true := by decide +kernel
theorem s88Blocks : treeBlock 0 52 s88Check = true := (@treeBlock_merge 0 32 20 s88Check s88B0 s88B32)
theorem s88Known : Known s88Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s17Stock) s33Stock) s32Stock) s30Stock) s29Stock) s24Stock) s12Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88Stock : Lower s88Mask s88StockWords s88Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s88Mask s88Goal) _ _ _ s88Known _ s88Roots s88Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s88StockWords; decide +kernel
  · decide +kernel
  · simp only [s88Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s89Mask : Nat := 0xffff0000ffff
abbrev s89Goal : Nat := sGoal &&& s89Mask
abbrev s89StockWords : List Nat := projectDAGStock s89Mask sBase [0, 1, 2, 3, 5]
def s89Fact : (Nat × List Nat × Nat × Nat) := (s89Mask, s89StockWords, 8, s89Goal)
def s89Cuts : List (Nat × List Nat × Nat × Nat) := [s35Fact, s13Fact, s18Fact, s26Fact, s29Fact, s34Fact, s19Fact, s31Fact]
def s89Witnesses := unpackWitnesses s89StockWords [3590, 265733, 527875, 793093, 1066499]
def s89Sample : (Nat × Nat) := (0x160a45429100a41629040a402291209c44271089c0c270289c0627160944c251009408250089454231308c40230588c04230088c180f0503c120f0303c0a0f0183c580e150384c0e05838100e02038040e16034160d04034080d008344c070581c08070101c0207160b8542e130b8582d150ac162b140a44229048a44c271209442250289444231088c06230583c180e050380c0e06034120d028340c070281c0607, 72)
def s89Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x8c462311188442211084c2211088442210ec662cd286d2d10c1e01 0x1633c58cf1592c49881033128c51592c45880f33124c514631380f530314a4b1162034cc48314430e0f92c398dcd62030c98c33c2c020a92c2588083141e4b0662014cac43140c0c4201b04020001f 9 3 12 5 1 5
def s89Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x33cf92c76316031692c56205c38492c46374620433c3008392c26202314292c1620132b13141031101b1008101f0 i
def s89Tags := dagTraceTags s89Mask 72 (dagTagBases s89StockWords 0xfffffe000003fffc00fc0001ffff83fe03f803ff81ffffffc1e3ff03f07ffff07fb11fc7fffffff80ffc7ffe3f 0xe38e70070843edd800d80849c6ce237a03b0826d21352952c1a16e51546cab9469b116c514b08a5884a4166e1b 72) 7 s89Data
def s89States := dagTrace s89Mask s89StockWords 7 s89Data
def s89Check := dagCheckNode s89Mask s89Goal none (dagKnownCloses s89Goal s89Cuts) 23 s89States emptyMoves s89Links s89Sample s89Tags
def s89RootAt (token : Nat) : Bool := let s := rootState s89StockWords 7 token; !dagAllowedRoot s89Witnesses s.2.1 || dagLocal s89Mask s89Goal none (dagKnownCloses s89Goal s89Cuts) s || dagRef 23 s89States emptyMoves s89Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s89RootBlock0 : treeBlock 0 32 s89RootAt = true := by decide +kernel
theorem s89Roots : dagCheckRoots s89Mask s89Goal none (dagKnownCloses s89Goal s89Cuts) s89Witnesses (dagRef 23 s89States emptyMoves s89Links 0) s89StockWords 7 = true := s89RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s89B0 : treeBlock 0 23 s89Check = true := by decide +kernel
theorem s89Blocks : treeBlock 0 23 s89Check = true := s89B0
theorem s89Known : Known s89Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s31Stock) s19Stock) s34Stock) s29Stock) s26Stock) s18Stock) s13Stock) s35Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s89Stock : Lower s89Mask s89StockWords s89Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s89Mask s89Goal) _ _ _ s89Known _ s89Roots s89Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s89StockWords; decide +kernel
  · decide +kernel
  · simp only [s89Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s90Mask : Nat := 0xffff0000ffff0000
abbrev s90Goal : Nat := sGoal &&& s90Mask
abbrev s90StockWords : List Nat := projectDAGStock s90Mask sBase [0, 1, 2, 3, 5]
def s90Fact : (Nat × List Nat × Nat × Nat) := (s90Mask, s90StockWords, 6, s90Goal)
def s90Cuts : List (Nat × List Nat × Nat × Nat) := [s25Fact]
def s90Witnesses := unpackWitnesses s90StockWords [10772, 273428, 535057, 799249, 1074707]
def s90Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s90Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s90States := dagTrace s90Mask s90StockWords 5 s90Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90Roots : dagCheckRoots s90Mask s90Goal none (dagKnownCloses s90Goal s90Cuts) s90Witnesses (dagRef 0 s90States emptyMoves s90Links 0) s90StockWords 5 = true := by decide +kernel
theorem s90Blocks : treeBlock 0 0 (dagCheckNode s90Mask s90Goal none (dagKnownCloses s90Goal s90Cuts) 0 s90States emptyMoves s90Links (0, 0) (fun _ => [])) = true := rfl
theorem s90Known : Known s90Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s25Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90Stock : Lower s90Mask s90StockWords s90Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s90Mask s90Goal) _ _ _ s90Known _ s90Roots s90Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s90StockWords; decide +kernel
  · decide +kernel
  · simp only [s90Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s91Mask : Nat := 0xffffffff
abbrev s91Goal : Nat := sGoal &&& s91Mask
abbrev s91StockWords : List Nat := projectDAGStock s91Mask sBase [0, 1, 2, 3, 4]
def s91Fact : (Nat × List Nat × Nat × Nat) := (s91Mask, s91StockWords, 8, s91Goal)
def s91Cuts : List (Nat × List Nat × Nat × Nat) := [s14Fact, s16Fact, s20Fact, s21Fact, s28Fact, s32Fact, s34Fact]
def s91Witnesses := unpackWitnesses s91StockWords [3590, 265733, 527875, 793093, 1059333]
def s91Sample : (Nat × Nat) := (0x4068041a0e06426190806416190406402190a05c24170885c0c170285c06170e05826160805808160105838150985420150205402150603c140f0483c0c0f0283c060f0e038160e04038080e01038380d05834100d02034020d0981c16070201c04070081c381e0e074261b0586c301a09068141a0c06422190486426170a0582416030582815088540a150583c180e050380c0e06034120d028340c070281c0607, 72)
def s91Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xe8e8e8e8e8e8e8e8e8e8e8e8ccba9c7c5c3c0e01 0x10c383e4b0d62028c512f44458f50c383a4b0c62024c50fc383a4b0b62020c50dc38324b0b6201cc50ac38264b086201cc506c38164dc492c0d880231404020001f 8 3 12 5 1 4
def s91Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x1e8998f761c5c38925930e1c9636207870a4b13102314587064dcc9616202628402080f8 i
def s91Tags := dagTraceTags s91Mask 72 (dagTagBases s91StockWords 0xffffff000007fffc00ff0000ffff07fe03f800fffffffffe01ffffc0ffe0ffe0fdf1e3c73ffc1ffc1ffb8f1e3f 0x38e39c0210876dd800a60210e39c46da03b0209a529a522600b56e5455285528d1b162c5152d092d09c9870e1b 72) 7 s91Data
def s91States := dagTrace s91Mask s91StockWords 7 s91Data
def s91Check := dagCheckNode s91Mask s91Goal none (dagKnownCloses s91Goal s91Cuts) 19 s91States emptyMoves s91Links s91Sample s91Tags
def s91RootAt (token : Nat) : Bool := let s := rootState s91StockWords 7 token; !dagAllowedRoot s91Witnesses s.2.1 || dagLocal s91Mask s91Goal none (dagKnownCloses s91Goal s91Cuts) s || dagRef 19 s91States emptyMoves s91Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91RootBlock0 : treeBlock 0 32 s91RootAt = true := by decide +kernel
theorem s91Roots : dagCheckRoots s91Mask s91Goal none (dagKnownCloses s91Goal s91Cuts) s91Witnesses (dagRef 19 s91States emptyMoves s91Links 0) s91StockWords 7 = true := s91RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91B0 : treeBlock 0 19 s91Check = true := by decide +kernel
theorem s91Blocks : treeBlock 0 19 s91Check = true := s91B0
theorem s91Known : Known s91Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s34Stock) s32Stock) s28Stock) s21Stock) s20Stock) s16Stock) s14Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91Stock : Lower s91Mask s91StockWords s91Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s91Mask s91Goal) _ _ _ s91Known _ s91Roots s91Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s91StockWords; decide +kernel
  · decide +kernel
  · simp only [s91Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s92Mask : Nat := 0xffffffff00000000
abbrev s92Goal : Nat := sGoal &&& s92Mask
abbrev s92StockWords : List Nat := projectDAGStock s92Mask sBase [0, 1, 2, 3, 4]
def s92Fact : (Nat × List Nat × Nat × Nat) := (s92Mask, s92StockWords, 8, s92Goal)
def s92Cuts : List (Nat × List Nat × Nat × Nat) := [s35Fact, s15Fact, s22Fact, s27Fact, s33Fact, s36Fact]
def s92Witnesses := unpackWitnesses s92StockWords [17954, 280097, 543265, 807457, 1076262]
def s92Sample : (Nat × Nat) := (0x190dc6237130dc7836180d84836110d87835180d44835108d46033110cc4233160bc542f130bc782e140b8482e110b8782d140b4482d108b4502b110ac422b1c0a46229160a45429100a448271109c42271a0946225160944c251009464231888c54231308c40231e0f8783d1c0e8643a150e87039188e46836190d84c361a0d46235190cc6233160b8542e130b8582d150ac5029108a44c271209442251108c4223, 72)
def s92Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xb42d0b42d0b42d0b42d0b06c0b02c0b02c0b02b1ac2b0ac2b0ac2b09d21675194515043109306001 0x1ec3c74cc1a92c6588173352cc51cc386ccc560413c0d5102934075a92c61881533528c51992c61881333524c51792c598ad562050cc533144b0e0f635458a503313e4d8e92c358d8c3252e4b0a62024c50892c1d8ac662014c5040350c0ac201f04020001f 10 4 12 5 1 5
def s92Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x61e5ccc21870833144961e4b0cc40692c2b1595880a66253142e1c118a4866249361c960d8d8664a392c131008c505258162b0b1004c50206a102b080f84020203e0 i
def s92Tags := dagTraceTags s92Mask 72 (dagTagBases s92StockWords 0xfffc00000003fff0000003ffff8003f80fe0ffe3ff807f8307cf1cfe1ff870707ee73e93e1ff87fffffd18f1ff 0xd990440c0c63def0001103664b0213b00dc03542d5024b0b058b18a20988212158632692402400941420085025 72) 7 s92Data
def s92States := dagTrace s92Mask s92StockWords 7 s92Data
def s92Check := dagCheckNode s92Mask s92Goal none (dagKnownCloses s92Goal s92Cuts) 31 s92States emptyMoves s92Links s92Sample s92Tags
def s92RootAt (token : Nat) : Bool := let s := rootState s92StockWords 7 token; !dagAllowedRoot s92Witnesses s.2.1 || dagLocal s92Mask s92Goal none (dagKnownCloses s92Goal s92Cuts) s || dagRef 31 s92States emptyMoves s92Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92RootBlock0 : treeBlock 0 32 s92RootAt = true := by decide +kernel
theorem s92Roots : dagCheckRoots s92Mask s92Goal none (dagKnownCloses s92Goal s92Cuts) s92Witnesses (dagRef 31 s92States emptyMoves s92Links 0) s92StockWords 7 = true := s92RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92B0 : treeBlock 0 31 s92Check = true := by decide +kernel
theorem s92Blocks : treeBlock 0 31 s92Check = true := s92B0
theorem s92Known : Known s92Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s36Stock) s33Stock) s27Stock) s22Stock) s15Stock) s35Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92Stock : Lower s92Mask s92StockWords s92Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s92Mask s92Goal) _ _ _ s92Known _ s92Roots s92Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s92StockWords; decide +kernel
  · decide +kernel
  · simp only [s92Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s93Mask : Nat := 0xa5a5a5a5a5a5a5a5
abbrev s93Goal : Nat := sGoal &&& s93Mask
abbrev s93StockWords : List Nat := projectDAGStock s93Mask sBase [1, 0, 3, 4, 5]
def s93Fact : (Nat × List Nat × Nat × Nat) := (s93Mask, s93StockWords, 7, s93Goal)
def s93Cuts : List (Nat × List Nat × Nat × Nat) := [s37Fact]
def s93Witnesses := unpackWitnesses s93StockWords [3589, 265730, 530949, 797189, 1067525]
def s93Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s93Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s93States := dagTrace s93Mask s93StockWords 6 s93Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s93Roots : dagCheckRoots s93Mask s93Goal none (dagKnownCloses s93Goal s93Cuts) s93Witnesses (dagRef 0 s93States emptyMoves s93Links 0) s93StockWords 6 = true := by decide +kernel
theorem s93Blocks : treeBlock 0 0 (dagCheckNode s93Mask s93Goal none (dagKnownCloses s93Goal s93Cuts) 0 s93States emptyMoves s93Links (0, 0) (fun _ => [])) = true := rfl
theorem s93Known : Known s93Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s37Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s93Stock : Lower s93Mask s93StockWords s93Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s93Mask s93Goal) _ _ _ s93Known _ s93Roots s93Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s93StockWords; decide +kernel
  · decide +kernel
  · simp only [s93Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s94Mask : Nat := 0xaaaa5555aaaa5555
abbrev s94Goal : Nat := sGoal &&& s94Mask
abbrev s94StockWords : List Nat := projectDAGStock s94Mask sBase [1, 2, 3, 0, 5]
def s94Fact : (Nat × List Nat × Nat × Nat) := (s94Mask, s94StockWords, 7, s94Goal)
def s94Cuts : List (Nat × List Nat × Nat × Nat) := [s46Fact]
def s94Witnesses := unpackWitnesses s94StockWords [7180, 269322, 531462, 797188, 1074707]
def s94Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s94Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s94States := dagTrace s94Mask s94StockWords 6 s94Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s94Roots : dagCheckRoots s94Mask s94Goal none (dagKnownCloses s94Goal s94Cuts) s94Witnesses (dagRef 0 s94States emptyMoves s94Links 0) s94StockWords 6 = true := by decide +kernel
theorem s94Blocks : treeBlock 0 0 (dagCheckNode s94Mask s94Goal none (dagKnownCloses s94Goal s94Cuts) 0 s94States emptyMoves s94Links (0, 0) (fun _ => [])) = true := rfl
theorem s94Known : Known s94Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s46Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s94Stock : Lower s94Mask s94StockWords s94Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s94Mask s94Goal) _ _ _ s94Known _ s94Roots s94Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s94StockWords; decide +kernel
  · decide +kernel
  · simp only [s94Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s95Mask : Nat := 0xc3c3c3c3c3c3c3c3
abbrev s95Goal : Nat := sGoal &&& s95Mask
abbrev s95StockWords : List Nat := projectDAGStock s95Mask sBase [0, 1, 3, 4, 5]
def s95Fact : (Nat × List Nat × Nat × Nat) := (s95Mask, s95StockWords, 7, s95Goal)
def s95Cuts : List (Nat × List Nat × Nat × Nat) := [s57Fact]
def s95Witnesses := unpackWitnesses s95StockWords [3590, 265729, 531462, 797702, 1069577]
def s95Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s95Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s95States := dagTrace s95Mask s95StockWords 6 s95Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95Roots : dagCheckRoots s95Mask s95Goal none (dagKnownCloses s95Goal s95Cuts) s95Witnesses (dagRef 0 s95States emptyMoves s95Links 0) s95StockWords 6 = true := by decide +kernel
theorem s95Blocks : treeBlock 0 0 (dagCheckNode s95Mask s95Goal none (dagKnownCloses s95Goal s95Cuts) 0 s95States emptyMoves s95Links (0, 0) (fun _ => [])) = true := rfl
theorem s95Known : Known s95Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s57Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95Stock : Lower s95Mask s95StockWords s95Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s95Mask s95Goal) _ _ _ s95Known _ s95Roots s95Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s95StockWords; decide +kernel
  · decide +kernel
  · simp only [s95Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s96Mask : Nat := 0xcc33cc33cc33cc33
abbrev s96Goal : Nat := sGoal &&& s96Mask
abbrev s96StockWords : List Nat := projectDAGStock s96Mask sBase [0, 2, 1, 4, 5]
def s96Fact : (Nat × List Nat × Nat × Nat) := (s96Mask, s96StockWords, 7, s96Goal)
def s96Cuts : List (Nat × List Nat × Nat × Nat) := [s60Fact, s61Fact, s62Fact, s63Fact]
def s96Witnesses := unpackWitnesses s96StockWords [10772, 269322, 531460, 797189, 1067525]
def s96Sample : (Nat × Nat) := (0xa068221a00068601512054421500054540f0203c020f12038280e02838000e1a0f8543e188ec543b058ec603a050e86035120d442350a0d42235028d4542f058bc482e050b8422b050ac68251889440250209402250587c281e05078221b0506c541a08068161a1a054621508054081500854140f0283c540e05838080e150e86835188d4542e150ac162b12094422502894161b050682815088540a150583c140e, 72)
def s96Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x244891220b970e0701 0x40243b3436212e20231f1b1b13150b14001f 7 3 11 4 1 4
def s96Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0x1256693109c4058f963658a962840f8 i
def s96Tags := dagTraceTags s96Mask 72 (dagTagBases s96StockWords 0x3fffffc0000ff80fe03ffe003ffe0e07ce1fff81f83fc1f9c631fff07fe7f83ff739f1fc0e7f9fe63f86fde 0x1d23d715701304fb00d01294c0614b8060180101681a82b4169c6388ba02a449024942944448a16926452a25ce 72) 6 s96Data
def s96States := dagTrace s96Mask s96StockWords 6 s96Data
def s96Check := dagCheckNode s96Mask s96Goal none (dagKnownCloses s96Goal s96Cuts) 9 s96States emptyMoves s96Links s96Sample s96Tags
def s96RootAt (token : Nat) : Bool := let s := rootState s96StockWords 6 token; !dagAllowedRoot s96Witnesses s.2.1 || dagLocal s96Mask s96Goal none (dagKnownCloses s96Goal s96Cuts) s || dagRef 9 s96States emptyMoves s96Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootBlock0 : treeBlock 0 32 s96RootAt = true := by decide +kernel
theorem s96Roots : dagCheckRoots s96Mask s96Goal none (dagKnownCloses s96Goal s96Cuts) s96Witnesses (dagRef 9 s96States emptyMoves s96Links 0) s96StockWords 6 = true := s96RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96B0 : treeBlock 0 9 s96Check = true := by decide +kernel
theorem s96Blocks : treeBlock 0 9 s96Check = true := s96B0
theorem s96Known : Known s96Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s63Stock) s62Stock) s61Stock) s60Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96Stock : Lower s96Mask s96StockWords s96Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s96Mask s96Goal) _ _ _ s96Known _ s96Roots s96Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s96StockWords; decide +kernel
  · decide +kernel
  · simp only [s96Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s97Mask : Nat := 0xcccc3333cccc3333
abbrev s97Goal : Nat := sGoal &&& s97Mask
abbrev s97StockWords : List Nat := projectDAGStock s97Mask sBase [0, 2, 3, 1, 5]
def s97Fact : (Nat × List Nat × Nat × Nat) := (s97Mask, s97StockWords, 8, s97Goal)
def s97Cuts : List (Nat × List Nat × Nat × Nat) := [s64Fact, s18Fact, s65Fact, s66Fact, s67Fact, s68Fact]
def s97Witnesses := unpackWitnesses s97StockWords [6668, 268809, 530949, 797700, 1067525]
def s97Sample : (Nat × Nat) := (0x1905c08170085c4816060580a1600058500d12034420d00034643e160f8643b098ec503a090e86437098dc4836090d84233090cc502d120b4422d060b4122d028b45829100a41029008a4582510094082500894261f09078181e0906c121b19068261a0406824170285c641609858081616034100d02034020d190e86436190cc2633160b45029108a4122912094422502894261b09068261709058180d048340a0d, 72)
def s97Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xf8f8f8f8f8f8f1f0f0f0f0f0f0dbc3ab937b5c430f01 0x140304f0e1192c298813c38424b096204b0e0e33530c751c38424b086203f0e0e6352cc78e936364b0c6362ccd8ac38264b086201f0e0692c158ac46200ccac231f04c50001f 8 3 12 5 1 5
def s97Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x30fc387c386c38592c5c384936392c363633363c38292c26202c38192c162b1620132b131f1314101f0 i
def s97Tags := dagTraceTags s97Mask 72 (dagTagBases s97StockWords 0x1ffffff80003ff80fe1ffe0007ffc3c07801ff81ff87f83e3c67fff879f87f07fd239fe1e667fffcc63cffd7 0x91dd55c6602123bb008016ea0006b583c0780909013541483034065c8810ac5102682285244224588c52844dd3 72) 7 s97Data
def s97States := dagTrace s97Mask s97StockWords 7 s97Data
def s97Check := dagCheckNode s97Mask s97Goal none (dagKnownCloses s97Goal s97Cuts) 21 s97States emptyMoves s97Links s97Sample s97Tags
def s97RootAt (token : Nat) : Bool := let s := rootState s97StockWords 7 token; !dagAllowedRoot s97Witnesses s.2.1 || dagLocal s97Mask s97Goal none (dagKnownCloses s97Goal s97Cuts) s || dagRef 21 s97States emptyMoves s97Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97RootBlock0 : treeBlock 0 32 s97RootAt = true := by decide +kernel
theorem s97Roots : dagCheckRoots s97Mask s97Goal none (dagKnownCloses s97Goal s97Cuts) s97Witnesses (dagRef 21 s97States emptyMoves s97Links 0) s97StockWords 7 = true := s97RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97B0 : treeBlock 0 21 s97Check = true := by decide +kernel
theorem s97Blocks : treeBlock 0 21 s97Check = true := s97B0
theorem s97Known : Known s97Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s68Stock) s67Stock) s66Stock) s65Stock) s18Stock) s64Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97Stock : Lower s97Mask s97StockWords s97Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s97Mask s97Goal) _ _ _ s97Known _ s97Roots s97Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s97StockWords; decide +kernel
  · decide +kernel
  · simp only [s97Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s98Mask : Nat := 0x5a5a5a5a5a5a5a5a
abbrev s98Goal : Nat := sGoal &&& s98Mask
abbrev s98StockWords : List Nat := projectDAGStock s98Mask sBase [0, 1, 2, 3, 4, 5]
def s98Fact : (Nat × List Nat × Nat × Nat) := (s98Mask, s98StockWords, 8, s98Goal)
def s98Cuts : List (Nat × List Nat × Nat × Nat) := [s38Fact, s39Fact, s40Fact, s41Fact, s11Fact]
def s98Witnesses := unpackWitnesses s98StockWords [269324, 793606, 1059846, 1328643]
def s98Sample : (Nat × Nat) := (0x58ec7839108e42239048e47836120d82836030d84233088cc06331e0b8482e060b80c2e108ac122b018ac6229160a41629008a462231308c26230588c02231e078281e060780c1e0886c121b0186c62190e06426190586402191a0584c160e058261602058580e13038380e05838080e1e0f862391a0d84c36188cc2633160b84c2e058ac4229048a442230188c381e0986c161b0886412190a0580c16060380c0e, 72)
def s98Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x88220882208822088211805f170db16c1a16819164190605715c1615816058160328750d003 0x72531b940698a9c6216d881801b6993196346253176355d8816334564b5492c4d9052640458ad062a3d898e02a3409cc0262d884a62024cd4831f1cc6c662115880401f0c06c203f040f8003b 10 4 12 5 1 5
def s98Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0xc4336209b26498d21298e620519a224b4725836411b200d8ac6c54362618150c09c604c3621131008cd4463e231b131085880203e101b081f800f800760 i
def s98Tags := dagTraceTags s98Mask 72 (dagTagBases s98StockWords 0xfffffff000003ffe00fff0000ffff83f01fcf80ffe0fff07f0f9f3078f000f00ffecc10f87ffe1ffe0ffefe7cff870fff0ff00133ef0 0x664c998810c63ed4005528114c9cb13b01a8cc0a4c2a4a25a0a952478f088f08ef6cc10f809124e126528562c5b870f770f710933ef0 72) 7 s98Data
def s98States := dagTrace s98Mask s98StockWords 7 s98Data
def s98Check := dagCheckNode s98Mask s98Goal none (dagKnownCloses s98Goal s98Cuts) 29 s98States emptyMoves s98Links s98Sample s98Tags
def s98RootAt (token : Nat) : Bool := let s := rootState s98StockWords 7 token; !dagAllowedRoot s98Witnesses s.2.1 || dagLocal s98Mask s98Goal none (dagKnownCloses s98Goal s98Cuts) s || dagRef 29 s98States emptyMoves s98Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s98RootBlock0 : treeBlock 0 64 s98RootAt = true := by decide +kernel
theorem s98Roots : dagCheckRoots s98Mask s98Goal none (dagKnownCloses s98Goal s98Cuts) s98Witnesses (dagRef 29 s98States emptyMoves s98Links 0) s98StockWords 7 = true := s98RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s98B0 : treeBlock 0 29 s98Check = true := by decide +kernel
theorem s98Blocks : treeBlock 0 29 s98Check = true := s98B0
theorem s98Known : Known s98Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s41Stock) s40Stock) s39Stock) s38Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s98Stock : Lower s98Mask s98StockWords s98Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s98Mask s98Goal) _ _ _ s98Known _ s98Roots s98Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s98StockWords; decide +kernel
  · decide +kernel
  · simp only [s98Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s99Mask : Nat := 0x55aa55aa55aa55aa
abbrev s99Goal : Nat := sGoal &&& s99Mask
abbrev s99StockWords : List Nat := projectDAGStock s99Mask sBase [0, 1, 2, 3, 4, 5]
def s99Fact : (Nat × List Nat × Nat × Nat) := (s99Mask, s99StockWords, 8, s99Goal)
def s99Cuts : List (Nat × List Nat × Nat × Nat) := [s12Fact, s43Fact, s44Fact, s45Fact]
def s99Witnesses := unpackWitnesses s99StockWords [265733, 527875, 1059333, 1328643]
def s99Sample : (Nat × Nat) := (0xe0f8783a140e8303a050e86237098dc7835108d42235028d44233088cc06331e0b8502e060b8142e1089c0a270189c62251609402251888c54230988c02231e078301e06078141e1c068541a0e068261a0406822170285c061718854381509854021516038540e0e038100e0981c02071e0f8703a150e86235188cc2633160b8542e108940a251088c06230e078301a050682617088540a1506038140e0281c0607, 72)
def s99Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x23411a08d046823411a08d046823411a08d046822c5141890c4061850c086043021810c086043021810c086043021810c086043021810c086043021810c086043021810c086043021810c086043021810c086043021810827b4bd81e44ea4740b909c42e206f13591a44ce2641b2018c2c035c22c8d640ae25702b815c0a455202901480a0250025952068844402200fca7e03e09e84f407053519a80cc462220888bc0dc003 0x6493c63024639406233461334629406162860c405033c6092c5f62b5b6215a6205932b5831f5631b52315513145f94c5d6285e9315d6365c325553195bc4c5a9404f03c5994c58c4c5702456c4c55934543405333452c4c33334519404e03c50c384f6204e3144d0344cc384a620443144cc384b93549620433144b92c483144200847620413144ac384992c486354762040314460344502844c384392c4263541620403143fc383e92c3a6203fc383d92c39620373313ec383d92c3862036031320083c0243b3343ac383992c38620350313100837c383692c356203403433008323143100830f442fc382e9402d9362c6372b6292a6212962028337273292631f2531b24315233142203c2101a2000e1fc381e92c1d6351c62b1b6201a32b1931f18315173141602b1501f140131300f120091100810c380f92c0e62b0d6210c6200b32b0a31f0931b0831507314060310501b0400f030080203f0103e00037 13 5 12 7 1 6
def s99Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x49e59940b1281558a2ac962f94c5b262b18d96192acc4c57280aa5314e26270244f8989a4d131a0263344d89896501261c23620466288c0d10e1c1f92c3d870624b0c31a9862030068500a0a61c1292c24c6a49880918a12c3821870364b068120b33415870224b0431008c380f2581d880381a050080a6281002027a203c38072800e4d81b1b8362906c420d880199b833290663e0cc6c198a83314060780c068180703c3805258098d41315826200465608c7c118a82314040560807c10098200f0401208020161c0192c02c56058840b100132b0263e04c6c098a81314020620406c0807810080207e000f8001b80 i
def s99Tags := dagTraceTags s99Mask 72 (dagTagBases s99StockWords 0xfffffff000003ffc00fffc000ffff03f03f0f803c00ff80f38c38c87e3ff0f07ffe4f27ffe1ff8ffff0ffbcfcf07fc3ff007f0c73c73 0x659326c8c08c3ee800d74a04acb4e2b70360f903c24fe84f38c38cc122920a224a20921a0a04486151248944c506fc3db017b0c73c73 72) 7 s99Data
def s99States := dagTrace s99Mask s99StockWords 7 s99Data
def s99Check := dagCheckNode s99Mask s99Goal none (dagKnownCloses s99Goal s99Cuts) 101 s99States emptyMoves s99Links s99Sample s99Tags
def s99RootAt (token : Nat) : Bool := let s := rootState s99StockWords 7 token; !dagAllowedRoot s99Witnesses s.2.1 || dagLocal s99Mask s99Goal none (dagKnownCloses s99Goal s99Cuts) s || dagRef 101 s99States emptyMoves s99Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s99RootBlock0 : treeBlock 0 64 s99RootAt = true := by decide +kernel
theorem s99Roots : dagCheckRoots s99Mask s99Goal none (dagKnownCloses s99Goal s99Cuts) s99Witnesses (dagRef 101 s99States emptyMoves s99Links 0) s99StockWords 7 = true := s99RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s99B0 : treeBlock 0 32 s99Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s99B32 : treeBlock 32 32 s99Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s99B64 : treeBlock 64 32 s99Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s99B96 : treeBlock 96 5 s99Check = true := by decide +kernel
theorem s99Blocks : treeBlock 0 101 s99Check = true := (@treeBlock_merge 0 64 37 s99Check (@treeBlock_merge 0 32 32 s99Check s99B0 s99B32) (@treeBlock_merge 64 32 5 s99Check s99B64 s99B96))
theorem s99Known : Known s99Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s45Stock) s44Stock) s43Stock) s12Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s99Stock : Lower s99Mask s99StockWords s99Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s99Mask s99Goal) _ _ _ s99Known _ s99Roots s99Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s99StockWords; decide +kernel
  · decide +kernel
  · simp only [s99Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s100Mask : Nat := 0x5555aaaa5555aaaa
abbrev s100Goal : Nat := sGoal &&& s100Mask
abbrev s100StockWords : List Nat := projectDAGStock s100Mask sBase [0, 1, 2, 3, 4, 5]
def s100Fact : (Nat × List Nat × Nat × Nat) := (s100Mask, s100StockWords, 8, s100Goal)
def s100Cuts : List (Nat × List Nat × Nat × Nat) := [s48Fact, s13Fact, s47Fact, s49Fact, s50Fact, s51Fact]
def s100Witnesses := unpackWitnesses s100StockWords [265733, 527875, 793093, 1328643]
def s100Sample : (Nat × Nat) := (0x190f8383e1e0e8603a0c0e8243a1e0d860360a0d82436058bc782d108b4122d028b4422b048ac062b1c0a41629008a442270289c06271a09402251908c16230088c781e0c078281e09078701a19068381a08068161a1a05864160e05820160483c0a0f0183c380d05834020d0581c02071e0f8703a190e86836190d8162b108a41229108940a251088c06230e078301a09068281609058160f048340a0d0281c0607, 72)
def s100Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x350d4350d4350d4350d4350d4350d4350d4350d4323c8302c02f1b4ab2a4a729c2439024084df270dc064d723e0870d403 0x2592c486568cc512e202203c49e988f101081e2292c42628824b0f18a1f6203a010830e0fc9a9c3143d870764d4e3101bc3834c406f0e0cb101803135870664b0b81898c382ec405bd10ae20149352725848cd48995903141e0783b0e06c9a8c62b16c40280ac480f880080f8701a4b029958431406062080fc081f0002f 10 4 12 6 1 5
def s100Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x31029e992c408c9640c521870c935661c264d52c409c383e1c164b0b870462027a20f100726a392c199a8ccac6628303c1e1c0a4d44c56262010158807c40102c380c9604cac26281031081f800f8005e0 i
def s100Tags := dagTraceTags s100Mask 72 (dagTagBases s100StockWords 0xfffffff800003ffc00ffc00007ffc03e03e0fc3ff807fc3f39c39cc3fe07c783ffe6327fffe1c73ffff8ff0ff3003ffff8003fc1fc1f 0xb31924a463003ea800ffd020a7fbc43e03e06a34b01654a6b1431862920285129424124684605130a50a8b04b1002fdf58043bc1fc1f 72) 7 s100Data
def s100States := dagTrace s100Mask s100StockWords 7 s100Data
def s100Check := dagCheckNode s100Mask s100Goal none (dagKnownCloses s100Goal s100Cuts) 38 s100States emptyMoves s100Links s100Sample s100Tags
def s100RootAt (token : Nat) : Bool := let s := rootState s100StockWords 7 token; !dagAllowedRoot s100Witnesses s.2.1 || dagLocal s100Mask s100Goal none (dagKnownCloses s100Goal s100Cuts) s || dagRef 38 s100States emptyMoves s100Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s100RootBlock0 : treeBlock 0 64 s100RootAt = true := by decide +kernel
theorem s100Roots : dagCheckRoots s100Mask s100Goal none (dagKnownCloses s100Goal s100Cuts) s100Witnesses (dagRef 38 s100States emptyMoves s100Links 0) s100StockWords 7 = true := s100RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s100B0 : treeBlock 0 32 s100Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s100B32 : treeBlock 32 6 s100Check = true := by decide +kernel
theorem s100Blocks : treeBlock 0 38 s100Check = true := (@treeBlock_merge 0 32 6 s100Check s100B0 s100B32)
theorem s100Known : Known s100Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s51Stock) s50Stock) s49Stock) s47Stock) s13Stock) s48Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s100Stock : Lower s100Mask s100StockWords s100Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s100Mask s100Goal) _ _ _ s100Known _ s100Roots s100Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s100StockWords; decide +kernel
  · decide +kernel
  · simp only [s100Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s101Mask : Nat := 0x55555555aaaaaaaa
abbrev s101Goal : Nat := sGoal &&& s101Mask
abbrev s101StockWords : List Nat := projectDAGStock s101Mask sBase [0, 1, 2, 3, 4, 5]
def s101Fact : (Nat × List Nat × Nat × Nat) := (s101Mask, s101StockWords, 8, s101Goal)
def s101Cuts : List (Nat × List Nat × Nat × Nat) := [s15Fact, s16Fact, s52Fact, s53Fact, s54Fact, s55Fact, s56Fact]
def s101Witnesses := unpackWitnesses s101StockWords [265733, 527875, 793093, 1059333]
def s101Sample : (Nat × Nat) := (0x1101c22070481c703e1a0f8643e160f8543e130f8783a180e8503a110e87836180d84836110d8782e140b8482e110b8261f0587c781d08874121d02874221b0486c061b1c06426190586402190885c0a170185c68150985402150483c0a0f0183c580d05834020d1301c26070581c02071e0f8703a190e8543a1a0d86436130d8582e150b84c2e0986c161b0886412190985c221502854160f048340a0d0281c0607, 72)
def s101Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x5c2e170b85c2e170b85c2e170b85c2e170b85c2e170b856eb14395c4df6ea69aed46a03e9383c03 0x10c96206203c628864b0fb101d314412587d880e18a1e92c3ac4070c50ce1c1892c2cc406fd10d31e99c382f25855880c61c1792c28c405b0e0ac9614620278704a4dc8c96106201e6283b0e06c960c62b16c4028c50480408c380f26e1a4b02b100431406010080fc081f0001f 9 3 12 6 1 4
def s101Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x92cc92cb620b92ca620a314af44863d8c387c38692c6c38592c56205c383937392c362033143c38292c262b2620231420082c381937192c162013141008103f003e001f0 i
def s101Tags := dagTraceTags s101Mask 72 (dagTagBases s101StockWords 0x1ffff80000003ff0001fff87ffff003f8fe01ff87fffc0fc3c7f1cff87ffe03fffe3f0fffffffe1c38e3fffc93e00007ffffffc00fff 0x9ffff90204123ff0005c66459326013b0ac03354634a8098b465180ac55120145222d02685888e058a2b8dbc91600006fdfbedc00fff 72) 7 s101Data
def s101States := dagTrace s101Mask s101StockWords 7 s101Data
def s101Check := dagCheckNode s101Mask s101Goal none (dagKnownCloses s101Goal s101Cuts) 34 s101States emptyMoves s101Links s101Sample s101Tags
def s101RootAt (token : Nat) : Bool := let s := rootState s101StockWords 7 token; !dagAllowedRoot s101Witnesses s.2.1 || dagLocal s101Mask s101Goal none (dagKnownCloses s101Goal s101Cuts) s || dagRef 34 s101States emptyMoves s101Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s101RootBlock0 : treeBlock 0 64 s101RootAt = true := by decide +kernel
theorem s101Roots : dagCheckRoots s101Mask s101Goal none (dagKnownCloses s101Goal s101Cuts) s101Witnesses (dagRef 34 s101States emptyMoves s101Links 0) s101StockWords 7 = true := s101RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s101B0 : treeBlock 0 32 s101Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s101B32 : treeBlock 32 2 s101Check = true := by decide +kernel
theorem s101Blocks : treeBlock 0 34 s101Check = true := (@treeBlock_merge 0 32 2 s101Check s101B0 s101B32)
theorem s101Known : Known s101Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s56Stock) s55Stock) s54Stock) s53Stock) s52Stock) s16Stock) s15Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s101Stock : Lower s101Mask s101StockWords s101Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s101Mask s101Goal) _ _ _ s101Known _ s101Roots s101Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s101StockWords; decide +kernel
  · decide +kernel
  · simp only [s101Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s102Mask : Nat := 0x3c3c3c3c3c3c3c3c
abbrev s102Goal : Nat := sGoal &&& s102Mask
abbrev s102StockWords : List Nat := projectDAGStock s102Mask sBase [1, 0, 2, 3, 4, 5]
def s102Fact : (Nat × List Nat × Nat × Nat) := (s102Mask, s102StockWords, 7, s102Goal)
def s102Cuts : List (Nat × List Nat × Nat × Nat) := [s59Fact]
def s102Witnesses := unpackWitnesses s102StockWords [268812, 793093, 1059333, 1328643]
def s102Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s102Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s102States := dagTrace s102Mask s102StockWords 6 s102Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s102Roots : dagCheckRoots s102Mask s102Goal none (dagKnownCloses s102Goal s102Cuts) s102Witnesses (dagRef 0 s102States emptyMoves s102Links 0) s102StockWords 6 = true := by decide +kernel
theorem s102Blocks : treeBlock 0 0 (dagCheckNode s102Mask s102Goal none (dagKnownCloses s102Goal s102Cuts) 0 s102States emptyMoves s102Links (0, 0) (fun _ => [])) = true := rfl
theorem s102Known : Known s102Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s59Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s102Stock : Lower s102Mask s102StockWords s102Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s102Mask s102Goal) _ _ _ s102Known _ s102Roots s102Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s102StockWords; decide +kernel
  · decide +kernel
  · simp only [s102Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s103Mask : Nat := 0x3333cccc3333cccc
abbrev s103Goal : Nat := sGoal &&& s103Mask
abbrev s103StockWords : List Nat := projectDAGStock s103Mask sBase [1, 0, 2, 3, 4, 5]
def s103Fact : (Nat × List Nat × Nat × Nat) := (s103Mask, s103StockWords, 8, s103Goal)
def s103Cuts : List (Nat × List Nat × Nat × Nat) := [s70Fact, s69Fact, s19Fact]
def s103Witnesses := unpackWitnesses s103StockWords [265734, 527875, 793606, 1328643]
def s103Sample : (Nat × Nat) := (0x1e0e460390c0e422391e0d460350a0d42235150bc4c2f058bc782e110b8142e030b8442b050ac062b1109c0c270189c62231508c4c230588c04231e074301d0a074221d1c06462190e064201905864681518854381508054140f0303c060f150384c0e0e038160e010384c070581c04071e0f47039188e46835188d4542e130b8542b058ac4c271108c06230e074301908864281508854160f050380c0e0301c0607, 72)
def s103Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xea03a80ea03a80ea03a80ea03a80ea03a80ea03a80e80b9c1e607941e4078c1e207880e203880e00b743dd03740dd03644d807600d803582d5074c2d00f400cf07342cd03301c90f201c7071c0c703142c503101c20b002c003000c003000c003000bf06f81be02f80be02f80be02f80be02f80be02f80be02f80be02f80be02f80be02f80be02f80be02f80be02f80be02f80be02f80be02f80be02f80be02f80be02f80be02f80be02f80be02f80be02f80be02f41bd02f40b71ad81b506d01ac22ac1aa06a02a8029c1a11a840a1027c29c0e7009a0a5c3960654191123058c022c18b022c0890a240870a18185061408406100810e0017f05fc07f01fc07b11d857601d807409d007209c026f05b426d01a446901a40690190560117825e017025a09641560d44551013c24f013c04d092c22a845d30350003 0x162c48b201858b142c98a162650b1624580142c24c13d260ae62457b132b4cc54c63aaf62a55998a8cc6542062aa63c5749a2798d13d260ad9345619a2af0f154c78a934054b1aaa650150048a793052b182998a148060a59305249828e4c144650a263450e1e2800a140c809f0184f99427a4c13b260936314e314a6d8a12267a8a3354001e13cd00fe0789a93c4cc992624c52f2609462a4819ea58cc50a6328203d4ab1a25190127878926403f01e2470f5212828c63d479a1238d011a6548c63d4599522a4f112c608803043c982180910b280843404199a12cd00fa078829413d9991e8c9902054809313fc961f9880fa6287c01e3d9a41e8d20f2080783243b98c1d80d0ea0507431c38b101bccc4c862873630391941c5880dc66263314380189be4b0dcc40653143681b1b0078d72606a32434b181a1890ce068660283299e191880c66286292c30318959880a80626292c2fb18955880c2662530313061c17e4b0aec405e32a2eb181700c0b72605a0242c99a160040aec785692c2ab101480c4a98705392c29310140cc8a20545033c278041398c09ac484c0342580412a4dc9326a4893123c9691a4b08ac6e4463521b189098ac82c4e406211fb100f8cf47a66e3c3351d9988e8cac7264e3831f1b98d8d8c546a6283403d1981e0c80a86204e300261780f0b806c5a0342c012158078a803852c562862713b108998804a656243271198f888c6c4262a203140f8188780ac3a04e1c01f0d80d86804c3201e180090b80405a4b42b2581462b09b1384988422c401033107995838c9c1a63e0c31b0598a828c50120620802b0381381807c0a03604013018078080fc0207c0002f 14 6 12 8 1 7
def s103Data : (Nat → Nat × Nat) := fun i => decodeNode 8 20 0x628a5624a3930a162a98934949349233492c3c9163c919408e0248e9308c6288b9308a930899308663484c3c83640823287b9307a9304c629496284993c46932459314593045331456344464043c3c4264042c3d3f9413f3423f3403f32a3f63d3c32a3c93c3b6303b0303b93039024399403834038334389413502a359313492c34620343143401e34348323482f0402f3242d3182d0342c0282b31c296302632825620210312192c20620200362001e209301d3241d6301b6241b0341a0281a33c19620183141892c1233112c381192c1132a1163010030109300e0240e3340d0100d63c0c92c0b6200bc380a92c0a6200a02a0a33c08008086300562405034040080493703935039310392d0392c0363703635036310362b0362703621036200333d0333703335033310332b033270331f0331b03315033140303d0303c0302a03027030260301e0301b0301a030120300f0300e0362b0262702621026200232b023270231f0231b0231502314020310202b020270201f0201b020130200f02009020080292d0192c0162b016270162101620013310132b013270131f0131b0131501314010310102b010270101f0101b010130100f0103f0003e0002f00 i
def s103Tags := dagTraceTags s103Mask 72 (dagTagBases s103StockWords 0xffffffc000003ffc00ff00003ffe003e03e0f0ffc03fe1fe39e39c0ffe383c1fffe7927fffe1ffffffc1fe7ff300ffffc001ffc1fc1f 0xccd9272318313fd800ff10043fde083e03e0a8b482b2a52cb163188a521128949924924611204c8528448a24b100effbc021f7c1fc1f 72) 7 s103Data
def s103States := dagTrace s103Mask s103StockWords 7 s103Data
def s103Check := dagCheckNode s103Mask s103Goal none (dagKnownCloses s103Goal s103Cuts) 179 s103States emptyMoves s103Links s103Sample s103Tags
def s103RootAt (token : Nat) : Bool := let s := rootState s103StockWords 7 token; !dagAllowedRoot s103Witnesses s.2.1 || dagLocal s103Mask s103Goal none (dagKnownCloses s103Goal s103Cuts) s || dagRef 179 s103States emptyMoves s103Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103RootBlock0 : treeBlock 0 64 s103RootAt = true := by decide +kernel
theorem s103Roots : dagCheckRoots s103Mask s103Goal none (dagKnownCloses s103Goal s103Cuts) s103Witnesses (dagRef 179 s103States emptyMoves s103Links 0) s103StockWords 7 = true := s103RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103B0 : treeBlock 0 64 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103B64 : treeBlock 64 64 s103Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103B128 : treeBlock 128 51 s103Check = true := by decide +kernel
theorem s103Blocks : treeBlock 0 179 s103Check = true := (@treeBlock_merge 0 64 115 s103Check s103B0 (@treeBlock_merge 64 64 51 s103Check s103B64 s103B128))
theorem s103Known : Known s103Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s19Stock) s69Stock) s70Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103Stock : Lower s103Mask s103StockWords s103Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s103Mask s103Goal) _ _ _ s103Known _ s103Roots s103Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s103StockWords; decide +kernel
  · decide +kernel
  · simp only [s103Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl <;> decide +kernel
def s104Mask : Nat := 0xf0ff0f00f0ff0f0
abbrev s104Goal : Nat := sGoal &&& s104Mask
abbrev s104StockWords : List Nat := projectDAGStock s104Mask sBase [2, 0, 1, 3, 4, 5]
def s104Fact : (Nat × List Nat × Nat × Nat) := (s104Mask, s104StockWords, 8, s104Goal)
def s104Cuts : List (Nat × List Nat × Nat × Nat) := [s25Fact, s26Fact, s74Fact, s75Fact, s76Fact, s77Fact]
def s104Witnesses := unpackWitnesses s104StockWords [265734, 527877, 793093, 1329669]
def s104Sample : (Nat × Nat) := (0x188ec263b180e8303a090e860390c0e42239180cc2433088cc582f130bc482e060b80c2e120b4182d028b448270309c0a271889458251309408250c06c241b0886c701a19068261a08068701918864261908064180f0303c0a0f160384c0e02038580d020344c070981c08071c0e8643a1c0e46239190cc6233098cc582e130b8582d1309c482502894261b0c068241a0c0642219060380c0e060340a0d0301c0a07, 72)
def s104Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xb10b10b10b10b10b10b10b10b01af1af0af0ae1ae0ad1ad0ad0ad0ad0ad0ac1ac0ac0ac0ac0ac0ac0ac0ac0ac0ac0ac0ac0ac0ac0ab1ab0ab0ab0ab0ab0a92a90a90a72a70a70a70a70a70a70a70a70a52a50a50a32a129f29f09f09f09f09f09f09f09f09d29b29929909909729709529509509329309309219209209209209119109108c58a28648157c57c07b17386f46a56a06556055a65555144b64293c63843352c72572411b90fc03c003 0x72018723287102871024700086f92c6c626660186e63c650186e63c6d3346d6296a0286c63c6b3346b94067028693306a028693306831a683306702866330640286533063028646346331d6233d613365f9355d92c5c620533314e3143f6215b6205a31460031520254d0085fc3859314570315e0254c0085dc385862056331513254b3143fc385cc385b92c5a635596295862055331503254a314579355692c556205402a53c38529355192c506204f02a4ec384d6354c6294b6204a31448c384292c36620323362b31a4562141620493313931b353142a00e48c384092c3e631346202901a47c383d33d463312800e45c413c63d443364331a310362701a42c38419354092c3b631336203f3153002a2601a240083ec383d9373c92d3b92c3a3362f03639c4138336373142d03636c38359353492c336202c02a32c3831315303142f0312e0252d00f2c0082bc382a9352992c2862b27621266202502a2431423f44229412192c2062b1f6211e6201d33d1c31b1b3141ac381992c1863517629166201531f143151331412031110251000f0f0080ec380d9350c92c0b62b0a62109620083310731b063140502a0400e030080203f0103e0002f 12 4 12 7 1 5
def s104Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x651a809328045f92ca0c78f98a5db1e3a94072050c0cc179982e0285c660accc14b1a2631d4c67a8ccd8f01899c383004a630e0be1c1492c28c6a518a4a31014935272584d880981513c382526a4a4b093101202a25870418d48314906202062840cc4761c0dc381866233104599b0b31a178702a4d454960a31515870264dc4c968992c1266c27104419b08314118701e4d43c96076200f87018c54318a060310c04a1803c300406c380b26a164b02b15856210ac40140a8298a04f44072820e4b01b158362106c400ccf4198d83314078700a4b0131a8262904c4008c7c118a82314040620809410078200805870064d40c960162b02c420588009988131b02628040a80807010080207e000f8001780 i
def s104Tags := dagTraceTags s104Mask 72 (dagTagBases s104StockWords 0xffffffc00000fff800ffe0003ff800fe07c0ff1fe03ffff8f1c7fcf8ff1c3f87e7cfa733c7f8fff87f1f3e7ccf001fffc007ff01f83f 0xa49c938660d4fdf000ffe0023ff802fe07c0121241244490a142a84849089312464aa512c12026093102160c45001ffdc007fd01f83f 72) 7 s104Data
def s104States := dagTrace s104Mask s104StockWords 7 s104Data
def s104Check := dagCheckNode s104Mask s104Goal none (dagKnownCloses s104Goal s104Cuts) 115 s104States emptyMoves s104Links s104Sample s104Tags
def s104RootAt (token : Nat) : Bool := let s := rootState s104StockWords 7 token; !dagAllowedRoot s104Witnesses s.2.1 || dagLocal s104Mask s104Goal none (dagKnownCloses s104Goal s104Cuts) s || dagRef 115 s104States emptyMoves s104Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s104RootBlock0 : treeBlock 0 64 s104RootAt = true := by decide +kernel
theorem s104Roots : dagCheckRoots s104Mask s104Goal none (dagKnownCloses s104Goal s104Cuts) s104Witnesses (dagRef 115 s104States emptyMoves s104Links 0) s104StockWords 7 = true := s104RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s104B0 : treeBlock 0 32 s104Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s104B32 : treeBlock 32 32 s104Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s104B64 : treeBlock 64 32 s104Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s104B96 : treeBlock 96 19 s104Check = true := by decide +kernel
theorem s104Blocks : treeBlock 0 115 s104Check = true := (@treeBlock_merge 0 64 51 s104Check (@treeBlock_merge 0 32 32 s104Check s104B0 s104B32) (@treeBlock_merge 64 32 19 s104Check s104B64 s104B96))
theorem s104Known : Known s104Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s77Stock) s76Stock) s75Stock) s74Stock) s26Stock) s25Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s104Stock : Lower s104Mask s104StockWords s104Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s104Mask s104Goal) _ _ _ s104Known _ s104Roots s104Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s104StockWords; decide +kernel
  · decide +kernel
  · simp only [s104Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s105Mask : Nat := 0xffffffffffffffff
abbrev s105Goal : Nat := sGoal &&& s105Mask
abbrev s105StockWords : List Nat := projectDAGStock s105Mask sBase [0, 1, 2, 3, 4, 5]
def s105Fact : (Nat × List Nat × Nat × Nat) := (s105Mask, s105StockWords, 11, s105Goal)
def s105Cuts : List (Nat × List Nat × Nat × Nat) := [s88Fact, s89Fact, s91Fact, s92Fact, s97Fact, s98Fact, s99Fact, s100Fact, s101Fact, s103Fact, s104Fact, s84Fact, s86Fact, s93Fact, s94Fact, s95Fact, s96Fact, s102Fact, s37Fact, s38Fact, s39Fact, s46Fact, s48Fact, s57Fact, s59Fact, s64Fact, s80Fact, s81Fact, s83Fact, s85Fact, s87Fact, s90Fact, s10Fact, s12Fact, s14Fact, s18Fact, s20Fact, s24Fact, s25Fact, s26Fact, s28Fact, s29Fact, s30Fact, s36Fact, s42Fact, s58Fact, s71Fact, s72Fact, s73Fact, s74Fact, s78Fact, s79Fact, s82Fact, s0Fact, s1Fact, s3Fact, s4Fact, s5Fact, s6Fact, s7Fact, s8Fact, s11Fact, s23Fact, s31Fact]
def s105Witnesses := unpackWitnesses s105StockWords [3590, 265733, 527875, 793093, 1059333, 1328643]
def s105Sample : (Nat × Nat) := (0x2038040e16034380d05834100d02034020d1301c26070581c08070101c02071e0f8783d1c0e8643a150e87039188e46836190d84c361a0d46235190cc6233098cc582e150b84c2e160b4542b058ac5029108a412291309c4825108940a251108c42230188c381e0e074261b0586c301a09068141a0c06422190486426170a0582416030582815088540a150583c180e050380c0e06034120d028340c070281c0607, 72)
def s105Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x8c608c608c608c608c608c608c608c608c608c608c608c608c608c608c608c608c608c608c608c608c608c608c608c418c218c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208bc38bc08bc08bc08bc08b448b408b028ae18ac18ac08ac08ac08ac08a638a608a608a0389848980898089808980898089808980896189608960896089608960896089608960896089608960896089608960896089608960894189408940894089408940892189208920890188e188e088e088e088e088e088e088e088e088e08883888088808880882387a487a08781878087808780878087808761874187408740874087408740874086e38664866085e485e085e085e085e085e085e085e085e085e085e085e085e085e085e085a285a085a085628560852285208520852085208501850084e184c184a184a084a084a084a084628460842284208420842083e283e083c183c083c083c083c083c083a183a083a083a083a083a083a083a083a083a083a083a083a083a083a083a083a083a083a083a083a083a083a083a083a083a083a083a083a083a0838183808380838083808380838083808380838083808380838083808361834183408321830182e182a282a082a082a082a082a082a082a082a082a082a08281828082428221822082208220820181e181e081e081c181c081c081c081c081c081c081c081c081c081c081c081c081c081c081c081c081c081638160810380a380a0808180808080808080808080806180418040804080407fe37f647f607ee47ee07ee07ee07ee07ee07ee07ee07ee07e837e237e207da47da07da07da07d247d017cc27cc07cc07cc07c637c227c207c207c207c207c207b477b027ac27a827a617a417986782b77e2774576c47663760375c2756374c57406736572c5724472217185712370e270a270436fc46f636f036f006f006dca6c6b6bc56a6b6a416a216a0169c2698269616922692068a46881686168036784676166e466836661664165c46544654064e364c16463644163a56381634262c462c062a1628162806261616861606141610260845fc65f825ee55e835da75d625d415d405c485b485a48588e57c656a955895371530352c25282524251c4518250c6508250044fc24ec84e824e234e204dc34d444c674c604c034bc24b824b234aa44a814a614a0349c2498249614941492148a44862484148024800480047c247a147814761470346c246c046c04644460245c2450644c244824442442143a443a043434302426541e441644122406640033eab3e243d283cc33c823c803c043ae93ac13ac03a4439e339a239243920390139003846380237a337a0378137803688356934c5332d3266314930a52f892f612f412f022ec22ea12d892ca72c812c612c222c0129752732256e2332214f1e961c3319761868172a15ea142e126e10130e2f0d090be90b450a29090906f1056c031300370001 0x42c93442c940428f44422c383f692c42431542031440400f3f400840231a42a00840032442af48428f4441ec383f292c428f4441cc383f092c428f4441ac3841893d3ee92c426c38414349424934424940424940422f4441ec383ec92c422f4441cc383ea92c422f4441ac3841093d3e892c42062842063442063441ef4441cc383e692c41ef4441ac3840e93d3e492c41cf4441ac3840c93d3e292c418f44410c38418f4440ec38418f4440cc38416028412328414f44412c38410f4440ec38410f4440cc3840ef4440cc3840ac38408c3840662040493440234840494040494040033c402f4840063c3f80403fcc403fe94c3fc9303fac483f80493f89353f6f443f2c383ec92c3f6f443f0c383ea92c3f6f443eec383e892c3f46283f46343f46343f2f443f0c383e692c3f2f443eec383e492c3e06413f0f443eec383e292c3de6413ecf443eac383e692c3ecf443e8c383e492c3eaf443e8c383e292c3dc6413e6f443e4c383e292c3da6413e092c3de92c3dc6203e0c383de92c3da6203dc92c3da6203d8f443bcc3835892c2be64327662722c62121462035662021231437a6213546203783153523143ba92c3b892c3d8f443b6c3835092c27462722a6212106203d8f443c2c393b4c3839493738893337692d34e92c30a63d2a863327262720e62034c62020c3143ce62837431534a31427000f20a0083d663d3486203d233d2083143d6c383a26363d43363d2c383083483d00363466202063143446203c433d2043143723153423143ca03d26e00f20200837062134062029031f26c31b2283152003143ce63436e31533e31426a00f1fe0083ce63436c31533c31426800f1fc0083cc3143c803d26601926200d3c092c3caf483c863d26431a26201a3c60083c4f443be92c30634833a92c1fa6203c2f4433892c3c2f4433692c1f86203c06313346203be3311f631436a31533231426000f36831533031425e00f3bcf443b6c383a093736692d32e92c2ba63728a62b25a6272266211f46203bcf443b4c3839e93736492d32c92c30463d2b863728862b2586272246211f26203ba63d32a6203023493b833d1f03143b6f443b4c383ae93736292d32892c30063d2d263728662b2566272226211ee6203266203246202fe34936092c1ec62032292c3b262632092c31e62025431b3ae92c2fc3493ac33d1ea3143b06363aa0493ae92c2fa3493a833d3acc383aa9373a892c3a60363a092c39e92c2f834939c33d1e83143a4c483a234839a0312f604939833d3a125039ef442f434939633139cf4439a94339892d39692c394f443923311e6314390025394f4438e3311e431438c325392f44390c4338ec3838c92c38a036384642388f44382642388f4435e92c2f23491e231437e636386336386358385250382f44380c3837e62035c3142f004937c0331e0008366c38376f44364c3837b25037894937494136e935376f44362c3835e9322ec6492526251de620374c4136c936372f49370f4436ec4e36c94e2ea3552e865536a04e368042367250364f44362c382e664925062535a33636002535ec3835c63635a620358f44356c43350c3834c94334693733a92d32e92c1dc620358f4434ec3834493733892d32c92c2e463d2a66271da620357250354f4435263d34a63533e62932a6202e23491d8314350f4434ec3834893733692d32892c2e063d2c46372aa62b2a46272206211d662031c33731232b30e31f34d25034a93534892c33c62a2de3491d4314347250344f44342c3d340c3833e94233c6423346202dc3491d231433b250338f44336c383349362da6491d062031032933204233003632ef4432cc3832a93732892c2d863d2c06372ae62b21e6211ce62031833731432b30c31f32603732402b32201f32001b31e00931c92c31a63d318620316631314620312c3831062030ec3830c92c30af44304c382f89432e492c30292c2e262030af44300c382fc9432f29332ec92d2e092c2de6203083482ea6212dc62030633c24e31b2e892d2da92c304f44302c43300c382fa9432f49372e692d2d892c2fe02b2fcc382fa92c2f92502f693d2f492c2f2f442f06422ee01c2ecf442eac432e8c392e6c382e4f442e2c432e0c382de9432dc9372da92d2d892c2d292c2d063d2c46202d66362c23142d4c482ce3492d292c2cc63d2c06202d0c382ce9372cc92c2ca3362c8c482c69482c492c2c263d2c06202bf2502ba92c2bf2502b892c2bcc482b03142b663d2bb2502b8f442b46312ae6202b692d2b492c2b293c2b06312ae6202ac6312aa6202acc382aac3829e3422a8f442a692c29c3422a8f442a492c2a6f442a4c382a23422963362a004e2940422a23142a004929f25029cf4429ac3829833329631429404928ac38280930288c3827e930286c3827c930292648290f4428e63e28c63c28462428b250288f44286c38284936282636280f4427ec3827c92c27a62b278620277250274f4425ac38246342277250272f44258c3824434227094126a935275250272f44256c3825292c21c620234314270c4126893624003626ef4926cf4426ac4e26894e26663e24e35526433e26203e24803523e03423200823031426004e25e04225c01225b250258f44256c3825092c21a62023c33622e314254009252c3825092c23a33624ec4323804224cf4424a93d24893523602a247250244f44242c3824064323e62923c62023a314238049218008236042234c3823293723092d22e92c22d25022af44226c3822d250224c3822b250222c3822092c21c626228f44227250224f44222c3821e92c21a626216336220c3821e92c21cc3821a92c218336216620214f44212c43210c3820c9432069371fa92d1f492c1dc620214f4420ec382049371f292c1e86371e662b1da6201cc3411ba32b21325020a6351fe6291f06201d8314210f4420ec382089371f892d1ee92c1ea6371e462b1e26271de6211d66201ca3411b832b1b631f20d25020a93520892c1fc62a1d43141c804d207250204f44202c3d200c381fe9421fc6421f66201d23141c604d1fb2501f8c381f69361d06201c434d1f4f441f2c381f09371ee92c1ce6201c23411be3371bc32b1ec01b1ea92c1e8f441e6f441e4c381e2c381e03361dec381dcf441dac381d89371d692c1d46371d262b1d06211ce6201c03411ccc381ca92c1c86371c662b1c46211c26201c03141be6201bc6201baf441b8c381b6c381b4f441b2c431a8c381a494319a93718692d17692c16064315463714662b13a6271266211106200de3430cc3370ba32b0b032709e31f08c31b06c3150543141b4f441a6c3819893718492d17492c15263714462b13862712462110e6200f833d0ca3370b832b0ae32709c31f08a31b06a3150523141b32501b0f441ae63d1a26351926291726201ac33d14231f12231510c3140f60491aa03d08800f0500081a8f441a6c381a093718292d17092c15e63714062b13662712062110a6200f433d0dc3370b632b0ac32709a31f08631b06831504e3141a52501a29351a092c19062a19e33d15032b11e3151083140f204919c03d0c802b09801308400f06600904c00819b250198f44196c3d194c3819294219064218062015a34318e33318c33113431b11c3151063140f00490d804318a0331880310aa01b09601308200f06400904a008187250184f44182c3818093614c63713e62913262511a6211046200ee3490c433709431f08031b06231504831417e04217c03617a01a17800e176f44174c3817293717092c15863714a62b1186211026200ec33d0d63370c232b09231f07e31b06031504631416e03716c02b16a01f16801b16601316400f16200916125015e92c15c63d15a62b1586200ea04915603d044008155250152f4415064314e63114c62114a6200e80490d2043148031042008147250144f44142c43140c3813e6200e60490d00430be03713c02504000813b250138f44136c3813493713292c11662013034d12e34212c33712a3361283140e40490a802503e008127250124f44122c43120c3811e94311c93711a92d11892c1166260e234907c31903c31411403611202a110f4410ec3810c93710a92c10863710662b1046211026200e033d0ce3370bc32b0b231f0a631b05e31503a3141000370fe02b0fc01f0fa0130f8f440f6c430f4c380f29430f09370ee92d0ec92c0ea6430e86370e662b0e46270e26210e06200a432707a31b0df2500dc92c0da63d0d862b0d66200d433d0d232b0d031f0ce3140cd2500caf440c86430c66310c46210c26200c03310be31f0bc3140bb2500b8f440b6c380b43250b23140b12500aef440acc380aa9370a86250a66200a43490a20420a003609f25009cf4409ac3809894309693709492d09292c09062608e62408d25008af44088c43086c3808494308293708092d07e92c07c62007a34905c31407804207603707403607202b07002a06e00806d25006af44068c3806694306493706292d06092c05e62005c31a05a04205803605602a054f44052c3805093704e92c04c63704a62b04862104662004433704232b04031f03e31b03c31503a31403804103603703402b03201f03001302ef4402cc3802a93702892c02663702462b02262102062001e33701c32b01a31f01831b01631501431401203d01003700e02b00c01f00a01b00801300600f00400900200800003f 16 5 13 10 1 6
def s105Data : (Nat → Nat × Nat) := fun i => decodeNode 9 22 0x1281ff7a4791e89db61c74d281b77a26a0c699f7a265de899561c655e89810145f1e897961c5e1e89717a25b58716d61c5ad8716531051d281357a44ccc79334a64992612562448526b1d7a2420c68ff7a23e9e88f861c3e1e88ee7a23b1870ec7a23a1870e84963a1870e2496389258e1310385e88d461c34066cd061c33c06ccf31a324628c87a4318c7ac6004319e88c57a2308c62c1198b05e88bb31eae867aba7a22e5870b93132d0c6caf4962b5870ac49bab1258ac01b2b1890a91a42a64a0a67a2299e88a54a1a9525aa5496295e88a17a227d8869f61c27d2589f01b27de889c1ac25e4a0967a22598709631025806696928249292927a2245882907a4a3de888f62723d29c8f0272380848e928235e888d61c23404a8d61c230c6c8c31022de888892821de888731ea1de888661c21a4a08549aa1525885928211e888461ea11870844a1210c848492820de888361c20d26c8302120c06c837a22098708249ba092588201ba080568200fa0803682004a092588131ea04c4081318a00c408061c1fcc407f61c1f92587e7a21ec6907a19e1e5e88776219dd870770159dd870764961da4a07549e9d5258757a21ccc847300e1cde88726219c98727261c1c9e88716219c5870714a19c526e714969c52587131b1b98906d4961b18706b49b9ad2586b19b1ad8906a4a41a52586831e9a0c406892819989065928189e88624969852586149e180c625f31017d8705b61c169e88577a21518705418a14809252928145e885161c1446665118a14409251324135e884c31f130c784c928129e884a61c12926c4931b125e884861c12125848315920c404892811a4a0447a2111882437a4909e884262710929c4231f10867c4201f10809c4102110402441928101e884061c1000124061c0fd2583f6218f9e883c49e8f126a3c9280ede883b61c0ecc863b3148ecc403b18a0ec0923b0210e98703849b8e125a384960e24a0369280d5e88339280c5e883161c0c5870304960c18702f4960bc66c2f3100b5e882a9280a5e882861c0a24a02749a89d25827928099e882661e899870264a1098c84269280958702549b095e882461c09126e244960900362449608de88227a20858702161c08066c2061c07de881e61c07926e1e496078c6e1e315878c421e3100798701d496074c6e1d315874c421d3100746281d310070c401b7a20698701a61c065e8817928059e881631e85867a1601e859e881561c0564a01449a8512581419e85007a1492804de881361e84d870134a104cc841319984c6621301984c06213928049e881261c04926c1202104806c1200d04801c127a20458701149b8452581101b8440561100f8440361100984401e110048464a010496040c7a10315840c401001e8424a00f7a203cc860f31883cc420f31003c0620f928039e880e6218398700e31003804a0e928035e880d61c03526e0d49603469a0d1a103466e0d19b0346280d928031e880c6218318700c4a183126e0c4968312580c31303006c0c015031e880b61c02d26e0b49602cc6e0b31582cc420b31002c06e0b01582c03e0b00982de880a6218298700a4a182926e0a4968292580a321828c6e0a315828c4e0a310828c400a9280252580931e824c560931002467a0919582463e0918a0264a0087a2020c8608318820c42083100206620818f8206280892801de880761c01c64a0718a01e4a0067a20198700649b818c4a063100186920602101806c06928015e880561c0152860549b81525a05496014c4c053120164a0047a20118860461c0112860449b81125a04496010c40041a48100840401b81006c04015810054040040124a0037a200d870034a180d26e0349680d2580331000c6340302100c06c0301500de880261c00926e02496008c6e02315808c420231000866e0219580863e0218d80862a0218a0080820201b8080560200f808026027a20058700149b8052580131b804c5601310804c400119b8046560118f8046360118a8046280101e80406e0101580403e0100d804026010078040120100400407e00 i
def s105Tags := dagTraceTags s105Mask 72 (dagTagBases s105StockWords 0x3fffffff80000000003fff80007fffc00ff03f807fc07fe03f8ffff07c783c601ffffc0fee73f623df1e3c73ffd18f8fffb8f1e3f 0x2083fff7dbb00000001043def800076dd8003c23b006f406da03b0b2930585834600b56e48e8632b6229b162c5096408582cd9870e1b 72) 10 s105Data
def s105States := dagTrace s105Mask s105StockWords 10 s105Data
def s105Check := dagCheckNode s105Mask s105Goal none (dagKnownCloses s105Goal s105Cuts) 535 s105States emptyMoves s105Links s105Sample s105Tags
def s105RootAt (token : Nat) : Bool := let s := rootState s105StockWords 10 token; !dagAllowedRoot s105Witnesses s.2.1 || dagLocal s105Mask s105Goal none (dagKnownCloses s105Goal s105Cuts) s || dagRef 535 s105States emptyMoves s105Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootBlock0 : treeBlock 0 64 s105RootAt = true := by decide +kernel
theorem s105Roots : dagCheckRoots s105Mask s105Goal none (dagKnownCloses s105Goal s105Cuts) s105Witnesses (dagRef 535 s105States emptyMoves s105Links 0) s105StockWords 10 = true := s105RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105B0 : treeBlock 0 64 s105Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105B64 : treeBlock 64 64 s105Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105B128 : treeBlock 128 64 s105Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105B192 : treeBlock 192 64 s105Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105B256 : treeBlock 256 64 s105Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105B320 : treeBlock 320 64 s105Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105B384 : treeBlock 384 64 s105Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105B448 : treeBlock 448 64 s105Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105B512 : treeBlock 512 23 s105Check = true := by decide +kernel
theorem s105Blocks : treeBlock 0 535 s105Check = true := (@treeBlock_merge 0 256 279 s105Check (@treeBlock_merge 0 128 128 s105Check (@treeBlock_merge 0 64 64 s105Check s105B0 s105B64) (@treeBlock_merge 128 64 64 s105Check s105B128 s105B192)) (@treeBlock_merge 256 128 151 s105Check (@treeBlock_merge 256 64 64 s105Check s105B256 s105B320) (@treeBlock_merge 384 64 87 s105Check s105B384 (@treeBlock_merge 448 64 23 s105Check s105B448 s105B512))))
theorem s105Known : Known s105Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s31Stock) s23Stock) s11Stock) s8Stock) s7Stock) s6Stock) s5Stock) s4Stock) s3Stock) s1Stock) s0Stock) s82Stock) s79Stock) s78Stock) s74Stock) s73Stock) s72Stock) s71Stock) s58Stock) s42Stock) s36Stock) s30Stock) s29Stock) s28Stock) s26Stock) s25Stock) s24Stock) s20Stock) s18Stock) s14Stock) s12Stock) s10Stock) s90Stock) s87Stock) s85Stock) s83Stock) s81Stock) s80Stock) s64Stock) s59Stock) s57Stock) s48Stock) s46Stock) s39Stock) s38Stock) s37Stock) s102Stock) s96Stock) s95Stock) s94Stock) s93Stock) s86Stock) s84Stock) s104Stock) s103Stock) s101Stock) s100Stock) s99Stock) s98Stock) s97Stock) s92Stock) s91Stock) s89Stock) s88Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105Stock : Lower s105Mask s105StockWords s105Goal 11 := by
  apply lowerDag _ _ _ _ (emptyAutos s105Mask s105Goal) _ _ _ s105Known _ s105Roots s105Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s105StockWords; decide +kernel
  · decide +kernel
  · simp only [s105Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241832 * 2 ^ 32 + 4007714944) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) t → 11 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0xeee8eaa8eee0e080
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 11 := hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s105Stock
  exact hcsLower (n := 6) raw goal 11 _ (by decide +kernel) (by decide +kernel) root t h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [7, 15]⟩], 16⟩
theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = Nat.testBit (4008241832 * 2 ^ 32 + 4007714944) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0xeee8eaa8eee0e080
  exact hcsWitnessEval (n := 6) raw goal witness (fun x : Fin 6 → Bool => Nat.testBit (4008241832 * 2 ^ 32 + 4007714944) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) (by simp [witness, PEqualNP.MetaComplexity.FanInTwo]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.L_meta_85999_aux

open PEqualNP.Outside.L_meta_85999_aux in
theorem PEqualNP.Outside.L_meta_85999 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241832 * 2 ^ 32 + 4007714944) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241832 * 2 ^ 32 + 4007714944) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s hs
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.Monotone2], by simpa [witness, PEqualNP.CircuitLowerBounds.Circuit.size] using lower s hs, witness_eval⟩
