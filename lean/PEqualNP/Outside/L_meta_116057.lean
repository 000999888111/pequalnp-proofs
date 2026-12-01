import PEqualNP.Defs

-- The definitions and lemmas up to the certificate are those of the merged L_meta_116057 of this repository
-- (Apache-2.0), unchanged. The certificate below (one live-set search tree on the full mask) is new.

namespace PEqualNP.Outside.L_meta_116057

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

theorem twolitLower {n rows budget : Nat} (pair : Fin rows → Fin n × Fin n)
    (raw : List (BitVec rows)) (goal : BitVec rows) (mask : Nat)
    (hraw : ∀ r, raw.map (fun w => w.getLsbD r.val) =
      List.ofFn (fun k : Fin n => decide (k = (pair r).1 ∨ k = (pair r).2)))
    (hgoal : ∀ r, goal.getLsbD r.val =
      mask.testBit (n * min (pair r).1.val (pair r).2.val + max (pair r).1.val (pair r).2.val))
    (claim : Lower (fullMask rows) (raw.map BitVec.toNat) goal.toNat (budget + 1))
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (fan : PEqualNP.MetaComplexity.FanInTwo C) (size : C.size ≤ budget)
    (eval : ∀ i j : Fin n, C.eval (List.ofFn (fun k : Fin n => decide (k = i ∨ k = j))) =
      mask.testBit (n * min i.val j.val + max i.val j.val)) : False := by
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates fan
  let bank := C.gates.foldl hcsStep raw
  have same : bank.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let r : Fin rows := ⟨i, hi⟩
    have he := eval (pair r).1 (pair r).2
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (List.ofFn (fun k : Fin n => decide (k = (pair r).1 ∨ k = (pair r).2)))).getD C.output false =
      _ at he
    rw [← hraw r, ← hcsFoldBits raw r C.gates fan] at he
    rw [hgoal r, ← he, ← hcsGetDBit]
  have hit : AvailableWord (fullMask rows) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : bank[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have h := claim vs built hit
  have hs : C.gates.length ≤ budget := size
  omega


-- One stage of the certificate: lowerDag with no chart, no sample, no symmetry move (new, ours).
theorem stageDag {mask goal width fuel count : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    {links : Nat → Nat → Option (Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask) (goalMask : Masked mask goal) (proper : properWord mask goal)
    (stockOK : stock.all (fun w => w &&& mask == w) = true) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (sub : bounds.all (fun b => mask &&& b.1 == b.1) = true)
    (rootCheck : dagCheckRoots mask goal none (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) #[] links 0) stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal none (dagKnownCloses goal bounds)
      count (dagTrace mask stock fuel forest) #[] links (0, 0) (fun _ => [])) = true) :
    Lower mask stock goal (fuel + 1) :=
  lowerDag (width := width) (sample := (0, 0)) (tags := fun _ => []) maskBounds goalMask proper
    (by intro _ h; cases h) (fun _ _ h => by simp at h) (stockMaskedOfCheck stockOK) stockNd essential known
    (fun b hb => by simpa using List.all_eq_true.mp sub b hb) rootCheck nodeCheck

def sBase : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000]
def sGoal : Nat := 0x1041063
def s0Mask : Nat := 0x1405
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0Stk : List Nat := projectDAGStock s0Mask sBase [0, 4, 6, 2]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0Stk, 3, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Wit := unpackWitnesses s0Stk []
def s0Links := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s0States := dagTrace s0Mask s0Stk 2 s0Data
def s0Check := dagCheckNode s0Mask s0Goal none (dagKnownCloses s0Goal s0Cuts) 4 s0States #[] s0Links (0, 0) (fun _ => [])
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0Stk 2 token
  !dagAllowedRoot s0Wit s.2.1 || dagLocal s0Mask s0Goal none (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 4 s0States #[] s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RBlock0 : treeBlock 0 16 s0RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NBlock0 : treeBlock 0 4 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0Stk s0Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s0Stk; decide +kernel) (by decide +kernel)
    (show Known s0Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s0RBlock0 s0NBlock0
def s1Mask : Nat := 0x1806
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1Stk : List Nat := projectDAGStock s1Mask sBase [0, 5, 6, 2]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1Stk, 3, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Wit := unpackWitnesses s1Stk []
def s1Links := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def s1Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s1States := dagTrace s1Mask s1Stk 2 s1Data
def s1Check := dagCheckNode s1Mask s1Goal none (dagKnownCloses s1Goal s1Cuts) 4 s1States #[] s1Links (0, 0) (fun _ => [])
def s1RootAt (token : Nat) : Bool :=
  let s := rootState s1Stk 2 token
  !dagAllowedRoot s1Wit s.2.1 || dagLocal s1Mask s1Goal none (dagKnownCloses s1Goal s1Cuts) s ||
  dagRef 4 s1States #[] s1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RBlock0 : treeBlock 0 16 s1RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1NBlock0 : treeBlock 0 4 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1Stk s1Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s1Stk; decide +kernel) (by decide +kernel)
    (show Known s1Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s1RBlock0 s1NBlock0
def s2Mask : Nat := 0x48009
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2Stk : List Nat := projectDAGStock s2Mask sBase [0, 4, 7, 3]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2Stk, 3, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Wit := unpackWitnesses s2Stk []
def s2Links := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def s2Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s2States := dagTrace s2Mask s2Stk 2 s2Data
def s2Check := dagCheckNode s2Mask s2Goal none (dagKnownCloses s2Goal s2Cuts) 4 s2States #[] s2Links (0, 0) (fun _ => [])
def s2RootAt (token : Nat) : Bool :=
  let s := rootState s2Stk 2 token
  !dagAllowedRoot s2Wit s.2.1 || dagLocal s2Mask s2Goal none (dagKnownCloses s2Goal s2Cuts) s ||
  dagRef 4 s2States #[] s2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RBlock0 : treeBlock 0 16 s2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2NBlock0 : treeBlock 0 4 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2Stk s2Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s2Stk; decide +kernel) (by decide +kernel)
    (show Known s2Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s2RBlock0 s2NBlock0
def s3Mask : Nat := 0x5000a
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3Stk : List Nat := projectDAGStock s3Mask sBase [0, 5, 7, 3]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3Stk, 3, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := []
def s3Wit := unpackWitnesses s3Stk []
def s3Links := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def s3Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s3States := dagTrace s3Mask s3Stk 2 s3Data
def s3Check := dagCheckNode s3Mask s3Goal none (dagKnownCloses s3Goal s3Cuts) 4 s3States #[] s3Links (0, 0) (fun _ => [])
def s3RootAt (token : Nat) : Bool :=
  let s := rootState s3Stk 2 token
  !dagAllowedRoot s3Wit s.2.1 || dagLocal s3Mask s3Goal none (dagKnownCloses s3Goal s3Cuts) s ||
  dagRef 4 s3States #[] s3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RBlock0 : treeBlock 0 16 s3RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NBlock0 : treeBlock 0 4 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3Stk s3Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s3Stk; decide +kernel) (by decide +kernel)
    (show Known s3Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s3RBlock0 s3NBlock0
def s4Mask : Nat := 0x1100011
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4Stk : List Nat := projectDAGStock s4Mask sBase [0, 4, 8, 9]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4Stk, 3, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Wit := unpackWitnesses s4Stk []
def s4Links := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def s4Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s4States := dagTrace s4Mask s4Stk 2 s4Data
def s4Check := dagCheckNode s4Mask s4Goal none (dagKnownCloses s4Goal s4Cuts) 4 s4States #[] s4Links (0, 0) (fun _ => [])
def s4RootAt (token : Nat) : Bool :=
  let s := rootState s4Stk 2 token
  !dagAllowedRoot s4Wit s.2.1 || dagLocal s4Mask s4Goal none (dagKnownCloses s4Goal s4Cuts) s ||
  dagRef 4 s4States #[] s4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RBlock0 : treeBlock 0 16 s4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4NBlock0 : treeBlock 0 4 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4Stk s4Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s4Stk; decide +kernel) (by decide +kernel)
    (show Known s4Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s4RBlock0 s4NBlock0
def s5Mask : Nat := 0x1200012
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5Stk : List Nat := projectDAGStock s5Mask sBase [0, 5, 8, 9]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5Stk, 3, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Wit := unpackWitnesses s5Stk []
def s5Links := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def s5Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s5States := dagTrace s5Mask s5Stk 2 s5Data
def s5Check := dagCheckNode s5Mask s5Goal none (dagKnownCloses s5Goal s5Cuts) 4 s5States #[] s5Links (0, 0) (fun _ => [])
def s5RootAt (token : Nat) : Bool :=
  let s := rootState s5Stk 2 token
  !dagAllowedRoot s5Wit s.2.1 || dagLocal s5Mask s5Goal none (dagKnownCloses s5Goal s5Cuts) s ||
  dagRef 4 s5States #[] s5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5RBlock0 : treeBlock 0 16 s5RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NBlock0 : treeBlock 0 4 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5Stk s5Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s5Stk; decide +kernel) (by decide +kernel)
    (show Known s5Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s5RBlock0 s5NBlock0
def s6Mask : Nat := 0x14a0
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6Stk : List Nat := projectDAGStock s6Mask sBase [1, 4, 6, 2]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6Stk, 3, s6Goal)
def s6Cuts : List (Nat × List Nat × Nat × Nat) := []
def s6Wit := unpackWitnesses s6Stk []
def s6Links := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def s6Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s6States := dagTrace s6Mask s6Stk 2 s6Data
def s6Check := dagCheckNode s6Mask s6Goal none (dagKnownCloses s6Goal s6Cuts) 4 s6States #[] s6Links (0, 0) (fun _ => [])
def s6RootAt (token : Nat) : Bool :=
  let s := rootState s6Stk 2 token
  !dagAllowedRoot s6Wit s.2.1 || dagLocal s6Mask s6Goal none (dagKnownCloses s6Goal s6Cuts) s ||
  dagRef 4 s6States #[] s6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RBlock0 : treeBlock 0 16 s6RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6NBlock0 : treeBlock 0 4 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6Stk s6Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s6Stk; decide +kernel) (by decide +kernel)
    (show Known s6Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s6RBlock0 s6NBlock0
def s7Mask : Nat := 0x18c0
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7Stk : List Nat := projectDAGStock s7Mask sBase [1, 5, 6, 2]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7Stk, 3, s7Goal)
def s7Cuts : List (Nat × List Nat × Nat × Nat) := []
def s7Wit := unpackWitnesses s7Stk []
def s7Links := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def s7Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s7States := dagTrace s7Mask s7Stk 2 s7Data
def s7Check := dagCheckNode s7Mask s7Goal none (dagKnownCloses s7Goal s7Cuts) 4 s7States #[] s7Links (0, 0) (fun _ => [])
def s7RootAt (token : Nat) : Bool :=
  let s := rootState s7Stk 2 token
  !dagAllowedRoot s7Wit s.2.1 || dagLocal s7Mask s7Goal none (dagKnownCloses s7Goal s7Cuts) s ||
  dagRef 4 s7States #[] s7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7RBlock0 : treeBlock 0 16 s7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7NBlock0 : treeBlock 0 4 s7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7Stk s7Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s7Stk; decide +kernel) (by decide +kernel)
    (show Known s7Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s7RBlock0 s7NBlock0
def s8Mask : Nat := 0x48120
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8Stk : List Nat := projectDAGStock s8Mask sBase [1, 4, 7, 3]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8Stk, 3, s8Goal)
def s8Cuts : List (Nat × List Nat × Nat × Nat) := []
def s8Wit := unpackWitnesses s8Stk []
def s8Links := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def s8Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s8States := dagTrace s8Mask s8Stk 2 s8Data
def s8Check := dagCheckNode s8Mask s8Goal none (dagKnownCloses s8Goal s8Cuts) 4 s8States #[] s8Links (0, 0) (fun _ => [])
def s8RootAt (token : Nat) : Bool :=
  let s := rootState s8Stk 2 token
  !dagAllowedRoot s8Wit s.2.1 || dagLocal s8Mask s8Goal none (dagKnownCloses s8Goal s8Cuts) s ||
  dagRef 4 s8States #[] s8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8RBlock0 : treeBlock 0 16 s8RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NBlock0 : treeBlock 0 4 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8Stk s8Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s8Stk; decide +kernel) (by decide +kernel)
    (show Known s8Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s8RBlock0 s8NBlock0
def s9Mask : Nat := 0x50140
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9Stk : List Nat := projectDAGStock s9Mask sBase [1, 5, 7, 3]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9Stk, 3, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := []
def s9Wit := unpackWitnesses s9Stk []
def s9Links := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def s9Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s9States := dagTrace s9Mask s9Stk 2 s9Data
def s9Check := dagCheckNode s9Mask s9Goal none (dagKnownCloses s9Goal s9Cuts) 4 s9States #[] s9Links (0, 0) (fun _ => [])
def s9RootAt (token : Nat) : Bool :=
  let s := rootState s9Stk 2 token
  !dagAllowedRoot s9Wit s.2.1 || dagLocal s9Mask s9Goal none (dagKnownCloses s9Goal s9Cuts) s ||
  dagRef 4 s9States #[] s9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RBlock0 : treeBlock 0 16 s9RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9NBlock0 : treeBlock 0 4 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9Stk s9Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s9Stk; decide +kernel) (by decide +kernel)
    (show Known s9Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s9RBlock0 s9NBlock0
def s10Mask : Nat := 0x1100220
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10Stk : List Nat := projectDAGStock s10Mask sBase [1, 4, 8, 9]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10Stk, 3, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := []
def s10Wit := unpackWitnesses s10Stk []
def s10Links := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def s10Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s10States := dagTrace s10Mask s10Stk 2 s10Data
def s10Check := dagCheckNode s10Mask s10Goal none (dagKnownCloses s10Goal s10Cuts) 4 s10States #[] s10Links (0, 0) (fun _ => [])
def s10RootAt (token : Nat) : Bool :=
  let s := rootState s10Stk 2 token
  !dagAllowedRoot s10Wit s.2.1 || dagLocal s10Mask s10Goal none (dagKnownCloses s10Goal s10Cuts) s ||
  dagRef 4 s10States #[] s10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10RBlock0 : treeBlock 0 16 s10RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NBlock0 : treeBlock 0 4 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10Stk s10Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s10Stk; decide +kernel) (by decide +kernel)
    (show Known s10Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s10RBlock0 s10NBlock0
def s11Mask : Nat := 0x1200240
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11Stk : List Nat := projectDAGStock s11Mask sBase [1, 5, 8, 9]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11Stk, 3, s11Goal)
def s11Cuts : List (Nat × List Nat × Nat × Nat) := []
def s11Wit := unpackWitnesses s11Stk []
def s11Links := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def s11Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s11States := dagTrace s11Mask s11Stk 2 s11Data
def s11Check := dagCheckNode s11Mask s11Goal none (dagKnownCloses s11Goal s11Cuts) 4 s11States #[] s11Links (0, 0) (fun _ => [])
def s11RootAt (token : Nat) : Bool :=
  let s := rootState s11Stk 2 token
  !dagAllowedRoot s11Wit s.2.1 || dagLocal s11Mask s11Goal none (dagKnownCloses s11Goal s11Cuts) s ||
  dagRef 4 s11States #[] s11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11RBlock0 : treeBlock 0 16 s11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NBlock0 : treeBlock 0 4 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11Stk s11Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s11Stk; decide +kernel) (by decide +kernel)
    (show Known s11Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s11RBlock0 s11NBlock0
def s12Mask : Nat := 0x63000
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12Stk : List Nat := projectDAGStock s12Mask sBase [2, 6, 7, 3]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12Stk, 3, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := []
def s12Wit := unpackWitnesses s12Stk []
def s12Links := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def s12Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s12States := dagTrace s12Mask s12Stk 2 s12Data
def s12Check := dagCheckNode s12Mask s12Goal none (dagKnownCloses s12Goal s12Cuts) 4 s12States #[] s12Links (0, 0) (fun _ => [])
def s12RootAt (token : Nat) : Bool :=
  let s := rootState s12Stk 2 token
  !dagAllowedRoot s12Wit s.2.1 || dagLocal s12Mask s12Goal none (dagKnownCloses s12Goal s12Cuts) s ||
  dagRef 4 s12States #[] s12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RBlock0 : treeBlock 0 16 s12RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NBlock0 : treeBlock 0 4 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12Stk s12Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s12Stk; decide +kernel) (by decide +kernel)
    (show Known s12Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s12RBlock0 s12NBlock0
def s13Mask : Nat := 0x1405000
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13Stk : List Nat := projectDAGStock s13Mask sBase [2, 6, 8, 9]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13Stk, 3, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := []
def s13Wit := unpackWitnesses s13Stk []
def s13Links := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def s13Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s13States := dagTrace s13Mask s13Stk 2 s13Data
def s13Check := dagCheckNode s13Mask s13Goal none (dagKnownCloses s13Goal s13Cuts) 4 s13States #[] s13Links (0, 0) (fun _ => [])
def s13RootAt (token : Nat) : Bool :=
  let s := rootState s13Stk 2 token
  !dagAllowedRoot s13Wit s.2.1 || dagLocal s13Mask s13Goal none (dagKnownCloses s13Goal s13Cuts) s ||
  dagRef 4 s13States #[] s13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RBlock0 : treeBlock 0 16 s13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NBlock0 : treeBlock 0 4 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13Stk s13Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s13Stk; decide +kernel) (by decide +kernel)
    (show Known s13Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s13RBlock0 s13NBlock0
def s14Mask : Nat := 0x18c0000
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14Stk : List Nat := projectDAGStock s14Mask sBase [3, 7, 8, 9]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14Stk, 3, s14Goal)
def s14Cuts : List (Nat × List Nat × Nat × Nat) := []
def s14Wit := unpackWitnesses s14Stk []
def s14Links := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def s14Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s14States := dagTrace s14Mask s14Stk 2 s14Data
def s14Check := dagCheckNode s14Mask s14Goal none (dagKnownCloses s14Goal s14Cuts) 4 s14States #[] s14Links (0, 0) (fun _ => [])
def s14RootAt (token : Nat) : Bool :=
  let s := rootState s14Stk 2 token
  !dagAllowedRoot s14Wit s.2.1 || dagLocal s14Mask s14Goal none (dagKnownCloses s14Goal s14Cuts) s ||
  dagRef 4 s14States #[] s14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14RBlock0 : treeBlock 0 16 s14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NBlock0 : treeBlock 0 4 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14Stk s14Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s14Stk; decide +kernel) (by decide +kernel)
    (show Known s14Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s14RBlock0 s14NBlock0
def s15Mask : Nat := 0x1c07
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15Stk : List Nat := projectDAGStock s15Mask sBase [0, 4, 5, 6, 2]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15Stk, 4, s15Goal)
def s15Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s1Fact]
def s15Wit := unpackWitnesses s15Stk []
def s15Links := dagLookupLinks 0xccc3 0x593809 4 2 5 2 1 4
def s15Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x193024 i
def s15States := dagTrace s15Mask s15Stk 3 s15Data
def s15Check := dagCheckNode s15Mask s15Goal none (dagKnownCloses s15Goal s15Cuts) 3 s15States #[] s15Links (0, 0) (fun _ => [])
def s15RootAt (token : Nat) : Bool :=
  let s := rootState s15Stk 3 token
  !dagAllowedRoot s15Wit s.2.1 || dagLocal s15Mask s15Goal none (dagKnownCloses s15Goal s15Cuts) s ||
  dagRef 3 s15States #[] s15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15RBlock0 : treeBlock 0 32 s15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NBlock0 : treeBlock 0 3 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15Stk s15Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s15Stk; decide +kernel) (by decide +kernel)
    (show Known s15Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s0Stock) (by decide +kernel) s15RBlock0 s15NBlock0
def s16Mask : Nat := 0x5800b
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16Stk : List Nat := projectDAGStock s16Mask sBase [0, 4, 5, 7, 3]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16Stk, 4, s16Goal)
def s16Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s3Fact]
def s16Wit := unpackWitnesses s16Stk []
def s16Links := dagLookupLinks 0xccc3 0x593809 4 2 5 2 1 4
def s16Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x193024 i
def s16States := dagTrace s16Mask s16Stk 3 s16Data
def s16Check := dagCheckNode s16Mask s16Goal none (dagKnownCloses s16Goal s16Cuts) 3 s16States #[] s16Links (0, 0) (fun _ => [])
def s16RootAt (token : Nat) : Bool :=
  let s := rootState s16Stk 3 token
  !dagAllowedRoot s16Wit s.2.1 || dagLocal s16Mask s16Goal none (dagKnownCloses s16Goal s16Cuts) s ||
  dagRef 3 s16States #[] s16Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16RBlock0 : treeBlock 0 32 s16RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16NBlock0 : treeBlock 0 3 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16Stk s16Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s16Stk; decide +kernel) (by decide +kernel)
    (show Known s16Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s2Stock) (by decide +kernel) s16RBlock0 s16NBlock0
def s17Mask : Nat := 0x1300013
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17Stk : List Nat := projectDAGStock s17Mask sBase [0, 4, 5, 8, 9]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17Stk, 4, s17Goal)
def s17Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s5Fact]
def s17Wit := unpackWitnesses s17Stk []
def s17Links := dagLookupLinks 0xccc3 0x593809 4 2 5 2 1 4
def s17Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x193024 i
def s17States := dagTrace s17Mask s17Stk 3 s17Data
def s17Check := dagCheckNode s17Mask s17Goal none (dagKnownCloses s17Goal s17Cuts) 3 s17States #[] s17Links (0, 0) (fun _ => [])
def s17RootAt (token : Nat) : Bool :=
  let s := rootState s17Stk 3 token
  !dagAllowedRoot s17Wit s.2.1 || dagLocal s17Mask s17Goal none (dagKnownCloses s17Goal s17Cuts) s ||
  dagRef 3 s17States #[] s17Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17RBlock0 : treeBlock 0 32 s17RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NBlock0 : treeBlock 0 3 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17Stk s17Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s17Stk; decide +kernel) (by decide +kernel)
    (show Known s17Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s4Stock) (by decide +kernel) s17RBlock0 s17NBlock0
def s18Mask : Nat := 0x1ce0
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18Stk : List Nat := projectDAGStock s18Mask sBase [1, 4, 5, 6, 2]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18Stk, 4, s18Goal)
def s18Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s7Fact]
def s18Wit := unpackWitnesses s18Stk []
def s18Links := dagLookupLinks 0xccc3 0x593809 4 2 5 2 1 4
def s18Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x193024 i
def s18States := dagTrace s18Mask s18Stk 3 s18Data
def s18Check := dagCheckNode s18Mask s18Goal none (dagKnownCloses s18Goal s18Cuts) 3 s18States #[] s18Links (0, 0) (fun _ => [])
def s18RootAt (token : Nat) : Bool :=
  let s := rootState s18Stk 3 token
  !dagAllowedRoot s18Wit s.2.1 || dagLocal s18Mask s18Goal none (dagKnownCloses s18Goal s18Cuts) s ||
  dagRef 3 s18States #[] s18Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RBlock0 : treeBlock 0 32 s18RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18NBlock0 : treeBlock 0 3 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18Stk s18Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s18Stk; decide +kernel) (by decide +kernel)
    (show Known s18Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s6Stock) (by decide +kernel) s18RBlock0 s18NBlock0
def s19Mask : Nat := 0x58160
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19Stk : List Nat := projectDAGStock s19Mask sBase [1, 4, 5, 7, 3]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19Stk, 4, s19Goal)
def s19Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact, s9Fact]
def s19Wit := unpackWitnesses s19Stk []
def s19Links := dagLookupLinks 0xccc3 0x593809 4 2 5 2 1 4
def s19Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x193024 i
def s19States := dagTrace s19Mask s19Stk 3 s19Data
def s19Check := dagCheckNode s19Mask s19Goal none (dagKnownCloses s19Goal s19Cuts) 3 s19States #[] s19Links (0, 0) (fun _ => [])
def s19RootAt (token : Nat) : Bool :=
  let s := rootState s19Stk 3 token
  !dagAllowedRoot s19Wit s.2.1 || dagLocal s19Mask s19Goal none (dagKnownCloses s19Goal s19Cuts) s ||
  dagRef 3 s19States #[] s19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RBlock0 : treeBlock 0 32 s19RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19NBlock0 : treeBlock 0 3 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19Stk s19Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s19Stk; decide +kernel) (by decide +kernel)
    (show Known s19Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s9Stock) s8Stock) (by decide +kernel) s19RBlock0 s19NBlock0
def s20Mask : Nat := 0x1300260
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20Stk : List Nat := projectDAGStock s20Mask sBase [1, 4, 5, 8, 9]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20Stk, 4, s20Goal)
def s20Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact, s11Fact]
def s20Wit := unpackWitnesses s20Stk []
def s20Links := dagLookupLinks 0xccc3 0x593809 4 2 5 2 1 4
def s20Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x193024 i
def s20States := dagTrace s20Mask s20Stk 3 s20Data
def s20Check := dagCheckNode s20Mask s20Goal none (dagKnownCloses s20Goal s20Cuts) 3 s20States #[] s20Links (0, 0) (fun _ => [])
def s20RootAt (token : Nat) : Bool :=
  let s := rootState s20Stk 3 token
  !dagAllowedRoot s20Wit s.2.1 || dagLocal s20Mask s20Goal none (dagKnownCloses s20Goal s20Cuts) s ||
  dagRef 3 s20States #[] s20Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20RBlock0 : treeBlock 0 32 s20RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NBlock0 : treeBlock 0 3 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20Stk s20Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s20Stk; decide +kernel) (by decide +kernel)
    (show Known s20Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s10Stock) (by decide +kernel) s20RBlock0 s20NBlock0
def s21Mask : Nat := 0x14a5
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21Stk : List Nat := projectDAGStock s21Mask sBase [0, 1, 4, 6, 2]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21Stk, 4, s21Goal)
def s21Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s6Fact]
def s21Wit := unpackWitnesses s21Stk []
def s21Links := dagLookupLinks 0xccc3 0x5c3814 4 2 5 2 1 4
def s21Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x1c3050 i
def s21States := dagTrace s21Mask s21Stk 3 s21Data
def s21Check := dagCheckNode s21Mask s21Goal none (dagKnownCloses s21Goal s21Cuts) 3 s21States #[] s21Links (0, 0) (fun _ => [])
def s21RootAt (token : Nat) : Bool :=
  let s := rootState s21Stk 3 token
  !dagAllowedRoot s21Wit s.2.1 || dagLocal s21Mask s21Goal none (dagKnownCloses s21Goal s21Cuts) s ||
  dagRef 3 s21States #[] s21Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RBlock0 : treeBlock 0 32 s21RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NBlock0 : treeBlock 0 3 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21Stk s21Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s21Stk; decide +kernel) (by decide +kernel)
    (show Known s21Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s6Stock) s0Stock) (by decide +kernel) s21RBlock0 s21NBlock0
def s22Mask : Nat := 0x18c6
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22Stk : List Nat := projectDAGStock s22Mask sBase [0, 1, 5, 6, 2]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22Stk, 4, s22Goal)
def s22Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s7Fact]
def s22Wit := unpackWitnesses s22Stk []
def s22Links := dagLookupLinks 0xccc3 0x5c3814 4 2 5 2 1 4
def s22Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x1c3050 i
def s22States := dagTrace s22Mask s22Stk 3 s22Data
def s22Check := dagCheckNode s22Mask s22Goal none (dagKnownCloses s22Goal s22Cuts) 3 s22States #[] s22Links (0, 0) (fun _ => [])
def s22RootAt (token : Nat) : Bool :=
  let s := rootState s22Stk 3 token
  !dagAllowedRoot s22Wit s.2.1 || dagLocal s22Mask s22Goal none (dagKnownCloses s22Goal s22Cuts) s ||
  dagRef 3 s22States #[] s22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22RBlock0 : treeBlock 0 32 s22RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22NBlock0 : treeBlock 0 3 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22Stk s22Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s22Stk; decide +kernel) (by decide +kernel)
    (show Known s22Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s1Stock) (by decide +kernel) s22RBlock0 s22NBlock0
def s23Mask : Nat := 0x48129
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23Stk : List Nat := projectDAGStock s23Mask sBase [0, 1, 4, 7, 3]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23Stk, 4, s23Goal)
def s23Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s8Fact]
def s23Wit := unpackWitnesses s23Stk []
def s23Links := dagLookupLinks 0xccc3 0x5c3814 4 2 5 2 1 4
def s23Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x1c3050 i
def s23States := dagTrace s23Mask s23Stk 3 s23Data
def s23Check := dagCheckNode s23Mask s23Goal none (dagKnownCloses s23Goal s23Cuts) 3 s23States #[] s23Links (0, 0) (fun _ => [])
def s23RootAt (token : Nat) : Bool :=
  let s := rootState s23Stk 3 token
  !dagAllowedRoot s23Wit s.2.1 || dagLocal s23Mask s23Goal none (dagKnownCloses s23Goal s23Cuts) s ||
  dagRef 3 s23States #[] s23Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23RBlock0 : treeBlock 0 32 s23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NBlock0 : treeBlock 0 3 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23Stk s23Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s23Stk; decide +kernel) (by decide +kernel)
    (show Known s23Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s2Stock) (by decide +kernel) s23RBlock0 s23NBlock0
def s24Mask : Nat := 0x5014a
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24Stk : List Nat := projectDAGStock s24Mask sBase [0, 1, 5, 7, 3]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24Stk, 4, s24Goal)
def s24Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s9Fact]
def s24Wit := unpackWitnesses s24Stk []
def s24Links := dagLookupLinks 0xccc3 0x5c3814 4 2 5 2 1 4
def s24Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x1c3050 i
def s24States := dagTrace s24Mask s24Stk 3 s24Data
def s24Check := dagCheckNode s24Mask s24Goal none (dagKnownCloses s24Goal s24Cuts) 3 s24States #[] s24Links (0, 0) (fun _ => [])
def s24RootAt (token : Nat) : Bool :=
  let s := rootState s24Stk 3 token
  !dagAllowedRoot s24Wit s.2.1 || dagLocal s24Mask s24Goal none (dagKnownCloses s24Goal s24Cuts) s ||
  dagRef 3 s24States #[] s24Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RBlock0 : treeBlock 0 32 s24RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NBlock0 : treeBlock 0 3 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24Stk s24Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s24Stk; decide +kernel) (by decide +kernel)
    (show Known s24Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s9Stock) s3Stock) (by decide +kernel) s24RBlock0 s24NBlock0
def s25Mask : Nat := 0x1100231
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25Stk : List Nat := projectDAGStock s25Mask sBase [0, 1, 4, 8, 9]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25Stk, 4, s25Goal)
def s25Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s10Fact]
def s25Wit := unpackWitnesses s25Stk []
def s25Links := dagLookupLinks 0xccc3 0x5c3814 4 2 5 2 1 4
def s25Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x1c3050 i
def s25States := dagTrace s25Mask s25Stk 3 s25Data
def s25Check := dagCheckNode s25Mask s25Goal none (dagKnownCloses s25Goal s25Cuts) 3 s25States #[] s25Links (0, 0) (fun _ => [])
def s25RootAt (token : Nat) : Bool :=
  let s := rootState s25Stk 3 token
  !dagAllowedRoot s25Wit s.2.1 || dagLocal s25Mask s25Goal none (dagKnownCloses s25Goal s25Cuts) s ||
  dagRef 3 s25States #[] s25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RBlock0 : treeBlock 0 32 s25RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25NBlock0 : treeBlock 0 3 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25Stk s25Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s25Stk; decide +kernel) (by decide +kernel)
    (show Known s25Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s10Stock) s4Stock) (by decide +kernel) s25RBlock0 s25NBlock0
def s26Mask : Nat := 0x1200252
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26Stk : List Nat := projectDAGStock s26Mask sBase [0, 1, 5, 8, 9]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26Stk, 4, s26Goal)
def s26Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s11Fact]
def s26Wit := unpackWitnesses s26Stk []
def s26Links := dagLookupLinks 0xccc3 0x5c3814 4 2 5 2 1 4
def s26Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x1c3050 i
def s26States := dagTrace s26Mask s26Stk 3 s26Data
def s26Check := dagCheckNode s26Mask s26Goal none (dagKnownCloses s26Goal s26Cuts) 3 s26States #[] s26Links (0, 0) (fun _ => [])
def s26RootAt (token : Nat) : Bool :=
  let s := rootState s26Stk 3 token
  !dagAllowedRoot s26Wit s.2.1 || dagLocal s26Mask s26Goal none (dagKnownCloses s26Goal s26Cuts) s ||
  dagRef 3 s26States #[] s26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RBlock0 : treeBlock 0 32 s26RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26NBlock0 : treeBlock 0 3 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26Stk s26Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s26Stk; decide +kernel) (by decide +kernel)
    (show Known s26Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s5Stock) (by decide +kernel) s26RBlock0 s26NBlock0
def s27Mask : Nat := 0x3c0f
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27Stk : List Nat := projectDAGStock s27Mask sBase [0, 4, 5, 6, 7, 2]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27Stk, 4, s27Goal)
def s27Cuts : List (Nat × List Nat × Nat × Nat) := [s15Fact]
def s27Wit := unpackWitnesses s27Stk []
def s27Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s27Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s27States := dagTrace s27Mask s27Stk 3 s27Data
def s27Check := dagCheckNode s27Mask s27Goal none (dagKnownCloses s27Goal s27Cuts) 0 s27States #[] s27Links (0, 0) (fun _ => [])
def s27RootAt (token : Nat) : Bool :=
  let s := rootState s27Stk 3 token
  !dagAllowedRoot s27Wit s.2.1 || dagLocal s27Mask s27Goal none (dagKnownCloses s27Goal s27Cuts) s ||
  dagRef 0 s27States #[] s27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RBlock0 : treeBlock 0 64 s27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27Stk s27Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s27Stk; decide +kernel) (by decide +kernel)
    (show Known s27Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s15Stock) (by decide +kernel) s27RBlock0 rfl
def s28Mask : Nat := 0x5c17
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28Stk : List Nat := projectDAGStock s28Mask sBase [0, 4, 5, 6, 8, 2]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28Stk, 4, s28Goal)
def s28Cuts : List (Nat × List Nat × Nat × Nat) := [s15Fact]
def s28Wit := unpackWitnesses s28Stk []
def s28Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s28Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s28States := dagTrace s28Mask s28Stk 3 s28Data
def s28Check := dagCheckNode s28Mask s28Goal none (dagKnownCloses s28Goal s28Cuts) 0 s28States #[] s28Links (0, 0) (fun _ => [])
def s28RootAt (token : Nat) : Bool :=
  let s := rootState s28Stk 3 token
  !dagAllowedRoot s28Wit s.2.1 || dagLocal s28Mask s28Goal none (dagKnownCloses s28Goal s28Cuts) s ||
  dagRef 0 s28States #[] s28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28RBlock0 : treeBlock 0 64 s28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28Stk s28Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s28Stk; decide +kernel) (by decide +kernel)
    (show Known s28Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s15Stock) (by decide +kernel) s28RBlock0 rfl
def s29Mask : Nat := 0x7800f
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29Stk : List Nat := projectDAGStock s29Mask sBase [0, 4, 5, 6, 7, 3]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29Stk, 4, s29Goal)
def s29Cuts : List (Nat × List Nat × Nat × Nat) := [s16Fact]
def s29Wit := unpackWitnesses s29Stk []
def s29Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s29Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s29States := dagTrace s29Mask s29Stk 3 s29Data
def s29Check := dagCheckNode s29Mask s29Goal none (dagKnownCloses s29Goal s29Cuts) 0 s29States #[] s29Links (0, 0) (fun _ => [])
def s29RootAt (token : Nat) : Bool :=
  let s := rootState s29Stk 3 token
  !dagAllowedRoot s29Wit s.2.1 || dagLocal s29Mask s29Goal none (dagKnownCloses s29Goal s29Cuts) s ||
  dagRef 0 s29States #[] s29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29RBlock0 : treeBlock 0 64 s29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29Stk s29Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s29Stk; decide +kernel) (by decide +kernel)
    (show Known s29Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s16Stock) (by decide +kernel) s29RBlock0 rfl
def s30Mask : Nat := 0xd801b
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30Stk : List Nat := projectDAGStock s30Mask sBase [0, 4, 5, 7, 8, 3]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30Stk, 4, s30Goal)
def s30Cuts : List (Nat × List Nat × Nat × Nat) := [s16Fact]
def s30Wit := unpackWitnesses s30Stk []
def s30Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s30Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s30States := dagTrace s30Mask s30Stk 3 s30Data
def s30Check := dagCheckNode s30Mask s30Goal none (dagKnownCloses s30Goal s30Cuts) 0 s30States #[] s30Links (0, 0) (fun _ => [])
def s30RootAt (token : Nat) : Bool :=
  let s := rootState s30Stk 3 token
  !dagAllowedRoot s30Wit s.2.1 || dagLocal s30Mask s30Goal none (dagKnownCloses s30Goal s30Cuts) s ||
  dagRef 0 s30States #[] s30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30RBlock0 : treeBlock 0 64 s30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30Stk s30Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s30Stk; decide +kernel) (by decide +kernel)
    (show Known s30Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s16Stock) (by decide +kernel) s30RBlock0 rfl
def s31Mask : Nat := 0x1700017
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31Stk : List Nat := projectDAGStock s31Mask sBase [0, 4, 5, 6, 8, 9]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31Stk, 4, s31Goal)
def s31Cuts : List (Nat × List Nat × Nat × Nat) := [s17Fact]
def s31Wit := unpackWitnesses s31Stk []
def s31Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s31Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s31States := dagTrace s31Mask s31Stk 3 s31Data
def s31Check := dagCheckNode s31Mask s31Goal none (dagKnownCloses s31Goal s31Cuts) 0 s31States #[] s31Links (0, 0) (fun _ => [])
def s31RootAt (token : Nat) : Bool :=
  let s := rootState s31Stk 3 token
  !dagAllowedRoot s31Wit s.2.1 || dagLocal s31Mask s31Goal none (dagKnownCloses s31Goal s31Cuts) s ||
  dagRef 0 s31States #[] s31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RBlock0 : treeBlock 0 64 s31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31Stk s31Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s31Stk; decide +kernel) (by decide +kernel)
    (show Known s31Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s17Stock) (by decide +kernel) s31RBlock0 rfl
def s32Mask : Nat := 0x1b0001b
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32Stk : List Nat := projectDAGStock s32Mask sBase [0, 4, 5, 7, 8, 9]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32Stk, 4, s32Goal)
def s32Cuts : List (Nat × List Nat × Nat × Nat) := [s17Fact]
def s32Wit := unpackWitnesses s32Stk []
def s32Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s32Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s32States := dagTrace s32Mask s32Stk 3 s32Data
def s32Check := dagCheckNode s32Mask s32Goal none (dagKnownCloses s32Goal s32Cuts) 0 s32States #[] s32Links (0, 0) (fun _ => [])
def s32RootAt (token : Nat) : Bool :=
  let s := rootState s32Stk 3 token
  !dagAllowedRoot s32Wit s.2.1 || dagLocal s32Mask s32Goal none (dagKnownCloses s32Goal s32Cuts) s ||
  dagRef 0 s32States #[] s32Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32RBlock0 : treeBlock 0 64 s32RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32Stk s32Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s32Stk; decide +kernel) (by decide +kernel)
    (show Known s32Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s17Stock) (by decide +kernel) s32RBlock0 rfl
def s33Mask : Nat := 0x3de0
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33Stk : List Nat := projectDAGStock s33Mask sBase [1, 4, 5, 6, 7, 2]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33Stk, 4, s33Goal)
def s33Cuts : List (Nat × List Nat × Nat × Nat) := [s18Fact]
def s33Wit := unpackWitnesses s33Stk []
def s33Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s33Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s33States := dagTrace s33Mask s33Stk 3 s33Data
def s33Check := dagCheckNode s33Mask s33Goal none (dagKnownCloses s33Goal s33Cuts) 0 s33States #[] s33Links (0, 0) (fun _ => [])
def s33RootAt (token : Nat) : Bool :=
  let s := rootState s33Stk 3 token
  !dagAllowedRoot s33Wit s.2.1 || dagLocal s33Mask s33Goal none (dagKnownCloses s33Goal s33Cuts) s ||
  dagRef 0 s33States #[] s33Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RBlock0 : treeBlock 0 64 s33RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33Stk s33Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s33Stk; decide +kernel) (by decide +kernel)
    (show Known s33Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s18Stock) (by decide +kernel) s33RBlock0 rfl
def s34Mask : Nat := 0x5ee0
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34Stk : List Nat := projectDAGStock s34Mask sBase [1, 4, 5, 6, 8, 2]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34Stk, 4, s34Goal)
def s34Cuts : List (Nat × List Nat × Nat × Nat) := [s18Fact]
def s34Wit := unpackWitnesses s34Stk []
def s34Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s34Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s34States := dagTrace s34Mask s34Stk 3 s34Data
def s34Check := dagCheckNode s34Mask s34Goal none (dagKnownCloses s34Goal s34Cuts) 0 s34States #[] s34Links (0, 0) (fun _ => [])
def s34RootAt (token : Nat) : Bool :=
  let s := rootState s34Stk 3 token
  !dagAllowedRoot s34Wit s.2.1 || dagLocal s34Mask s34Goal none (dagKnownCloses s34Goal s34Cuts) s ||
  dagRef 0 s34States #[] s34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34RBlock0 : treeBlock 0 64 s34RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34Stk s34Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s34Stk; decide +kernel) (by decide +kernel)
    (show Known s34Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s18Stock) (by decide +kernel) s34RBlock0 rfl
def s35Mask : Nat := 0x781e0
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35Stk : List Nat := projectDAGStock s35Mask sBase [1, 4, 5, 6, 7, 3]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35Stk, 4, s35Goal)
def s35Cuts : List (Nat × List Nat × Nat × Nat) := [s19Fact]
def s35Wit := unpackWitnesses s35Stk []
def s35Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s35Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s35States := dagTrace s35Mask s35Stk 3 s35Data
def s35Check := dagCheckNode s35Mask s35Goal none (dagKnownCloses s35Goal s35Cuts) 0 s35States #[] s35Links (0, 0) (fun _ => [])
def s35RootAt (token : Nat) : Bool :=
  let s := rootState s35Stk 3 token
  !dagAllowedRoot s35Wit s.2.1 || dagLocal s35Mask s35Goal none (dagKnownCloses s35Goal s35Cuts) s ||
  dagRef 0 s35States #[] s35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35RBlock0 : treeBlock 0 64 s35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35Stk s35Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s35Stk; decide +kernel) (by decide +kernel)
    (show Known s35Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s19Stock) (by decide +kernel) s35RBlock0 rfl
def s36Mask : Nat := 0xd8360
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36Stk : List Nat := projectDAGStock s36Mask sBase [1, 4, 5, 7, 8, 3]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36Stk, 4, s36Goal)
def s36Cuts : List (Nat × List Nat × Nat × Nat) := [s19Fact]
def s36Wit := unpackWitnesses s36Stk []
def s36Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s36Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s36States := dagTrace s36Mask s36Stk 3 s36Data
def s36Check := dagCheckNode s36Mask s36Goal none (dagKnownCloses s36Goal s36Cuts) 0 s36States #[] s36Links (0, 0) (fun _ => [])
def s36RootAt (token : Nat) : Bool :=
  let s := rootState s36Stk 3 token
  !dagAllowedRoot s36Wit s.2.1 || dagLocal s36Mask s36Goal none (dagKnownCloses s36Goal s36Cuts) s ||
  dagRef 0 s36States #[] s36Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36RBlock0 : treeBlock 0 64 s36RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36Stk s36Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s36Stk; decide +kernel) (by decide +kernel)
    (show Known s36Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s19Stock) (by decide +kernel) s36RBlock0 rfl
def s37Mask : Nat := 0x17002e0
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37Stk : List Nat := projectDAGStock s37Mask sBase [1, 4, 5, 6, 8, 9]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37Stk, 4, s37Goal)
def s37Cuts : List (Nat × List Nat × Nat × Nat) := [s20Fact]
def s37Wit := unpackWitnesses s37Stk []
def s37Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s37Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s37States := dagTrace s37Mask s37Stk 3 s37Data
def s37Check := dagCheckNode s37Mask s37Goal none (dagKnownCloses s37Goal s37Cuts) 0 s37States #[] s37Links (0, 0) (fun _ => [])
def s37RootAt (token : Nat) : Bool :=
  let s := rootState s37Stk 3 token
  !dagAllowedRoot s37Wit s.2.1 || dagLocal s37Mask s37Goal none (dagKnownCloses s37Goal s37Cuts) s ||
  dagRef 0 s37States #[] s37Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37RBlock0 : treeBlock 0 64 s37RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37Stk s37Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s37Stk; decide +kernel) (by decide +kernel)
    (show Known s37Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s20Stock) (by decide +kernel) s37RBlock0 rfl
def s38Mask : Nat := 0x1b00360
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38Stk : List Nat := projectDAGStock s38Mask sBase [1, 4, 5, 7, 8, 9]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38Stk, 4, s38Goal)
def s38Cuts : List (Nat × List Nat × Nat × Nat) := [s20Fact]
def s38Wit := unpackWitnesses s38Stk []
def s38Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s38Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s38States := dagTrace s38Mask s38Stk 3 s38Data
def s38Check := dagCheckNode s38Mask s38Goal none (dagKnownCloses s38Goal s38Cuts) 0 s38States #[] s38Links (0, 0) (fun _ => [])
def s38RootAt (token : Nat) : Bool :=
  let s := rootState s38Stk 3 token
  !dagAllowedRoot s38Wit s.2.1 || dagLocal s38Mask s38Goal none (dagKnownCloses s38Goal s38Cuts) s ||
  dagRef 0 s38States #[] s38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38RBlock0 : treeBlock 0 64 s38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38Stk s38Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s38Stk; decide +kernel) (by decide +kernel)
    (show Known s38Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s20Stock) (by decide +kernel) s38RBlock0 rfl
def s39Mask : Nat := 0x294a5
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39Stk : List Nat := projectDAGStock s39Mask sBase [0, 1, 2, 4, 6, 3]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39Stk, 4, s39Goal)
def s39Cuts : List (Nat × List Nat × Nat × Nat) := [s21Fact]
def s39Wit := unpackWitnesses s39Stk []
def s39Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s39Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s39States := dagTrace s39Mask s39Stk 3 s39Data
def s39Check := dagCheckNode s39Mask s39Goal none (dagKnownCloses s39Goal s39Cuts) 0 s39States #[] s39Links (0, 0) (fun _ => [])
def s39RootAt (token : Nat) : Bool :=
  let s := rootState s39Stk 3 token
  !dagAllowedRoot s39Wit s.2.1 || dagLocal s39Mask s39Goal none (dagKnownCloses s39Goal s39Cuts) s ||
  dagRef 0 s39States #[] s39Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RBlock0 : treeBlock 0 64 s39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39Stk s39Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s39Stk; decide +kernel) (by decide +kernel)
    (show Known s39Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s21Stock) (by decide +kernel) s39RBlock0 rfl
def s40Mask : Nat := 0x4a529
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40Stk : List Nat := projectDAGStock s40Mask sBase [0, 1, 2, 4, 7, 3]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40Stk, 4, s40Goal)
def s40Cuts : List (Nat × List Nat × Nat × Nat) := [s23Fact]
def s40Wit := unpackWitnesses s40Stk []
def s40Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s40Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s40States := dagTrace s40Mask s40Stk 3 s40Data
def s40Check := dagCheckNode s40Mask s40Goal none (dagKnownCloses s40Goal s40Cuts) 0 s40States #[] s40Links (0, 0) (fun _ => [])
def s40RootAt (token : Nat) : Bool :=
  let s := rootState s40Stk 3 token
  !dagAllowedRoot s40Wit s.2.1 || dagLocal s40Mask s40Goal none (dagKnownCloses s40Goal s40Cuts) s ||
  dagRef 0 s40States #[] s40Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40RBlock0 : treeBlock 0 64 s40RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40Stk s40Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s40Stk; decide +kernel) (by decide +kernel)
    (show Known s40Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s23Stock) (by decide +kernel) s40RBlock0 rfl
def s41Mask : Nat := 0x318c6
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41Stk : List Nat := projectDAGStock s41Mask sBase [0, 1, 2, 5, 6, 3]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41Stk, 4, s41Goal)
def s41Cuts : List (Nat × List Nat × Nat × Nat) := [s22Fact]
def s41Wit := unpackWitnesses s41Stk []
def s41Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s41Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s41States := dagTrace s41Mask s41Stk 3 s41Data
def s41Check := dagCheckNode s41Mask s41Goal none (dagKnownCloses s41Goal s41Cuts) 0 s41States #[] s41Links (0, 0) (fun _ => [])
def s41RootAt (token : Nat) : Bool :=
  let s := rootState s41Stk 3 token
  !dagAllowedRoot s41Wit s.2.1 || dagLocal s41Mask s41Goal none (dagKnownCloses s41Goal s41Cuts) s ||
  dagRef 0 s41States #[] s41Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41RBlock0 : treeBlock 0 64 s41RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41Stk s41Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s41Stk; decide +kernel) (by decide +kernel)
    (show Known s41Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s22Stock) (by decide +kernel) s41RBlock0 rfl
def s42Mask : Nat := 0x5294a
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42Stk : List Nat := projectDAGStock s42Mask sBase [0, 1, 2, 5, 7, 3]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42Stk, 4, s42Goal)
def s42Cuts : List (Nat × List Nat × Nat × Nat) := [s24Fact]
def s42Wit := unpackWitnesses s42Stk []
def s42Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s42Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s42States := dagTrace s42Mask s42Stk 3 s42Data
def s42Check := dagCheckNode s42Mask s42Goal none (dagKnownCloses s42Goal s42Cuts) 0 s42States #[] s42Links (0, 0) (fun _ => [])
def s42RootAt (token : Nat) : Bool :=
  let s := rootState s42Stk 3 token
  !dagAllowedRoot s42Wit s.2.1 || dagLocal s42Mask s42Goal none (dagKnownCloses s42Goal s42Cuts) s ||
  dagRef 0 s42States #[] s42Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42RBlock0 : treeBlock 0 64 s42RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42Stk s42Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s42Stk; decide +kernel) (by decide +kernel)
    (show Known s42Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s24Stock) (by decide +kernel) s42RBlock0 rfl
def s43Mask : Nat := 0x5014a5
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43Stk : List Nat := projectDAGStock s43Mask sBase [0, 1, 2, 4, 6, 9]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43Stk, 4, s43Goal)
def s43Cuts : List (Nat × List Nat × Nat × Nat) := [s21Fact]
def s43Wit := unpackWitnesses s43Stk []
def s43Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s43Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s43States := dagTrace s43Mask s43Stk 3 s43Data
def s43Check := dagCheckNode s43Mask s43Goal none (dagKnownCloses s43Goal s43Cuts) 0 s43States #[] s43Links (0, 0) (fun _ => [])
def s43RootAt (token : Nat) : Bool :=
  let s := rootState s43Stk 3 token
  !dagAllowedRoot s43Wit s.2.1 || dagLocal s43Mask s43Goal none (dagKnownCloses s43Goal s43Cuts) s ||
  dagRef 0 s43States #[] s43Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43RBlock0 : treeBlock 0 64 s43RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43Stk s43Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s43Stk; decide +kernel) (by decide +kernel)
    (show Known s43Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s21Stock) (by decide +kernel) s43RBlock0 rfl
def s44Mask : Nat := 0x1104631
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44Stk : List Nat := projectDAGStock s44Mask sBase [0, 1, 2, 4, 8, 9]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44Stk, 4, s44Goal)
def s44Cuts : List (Nat × List Nat × Nat × Nat) := [s25Fact]
def s44Wit := unpackWitnesses s44Stk []
def s44Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s44Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s44States := dagTrace s44Mask s44Stk 3 s44Data
def s44Check := dagCheckNode s44Mask s44Goal none (dagKnownCloses s44Goal s44Cuts) 0 s44States #[] s44Links (0, 0) (fun _ => [])
def s44RootAt (token : Nat) : Bool :=
  let s := rootState s44Stk 3 token
  !dagAllowedRoot s44Wit s.2.1 || dagLocal s44Mask s44Goal none (dagKnownCloses s44Goal s44Cuts) s ||
  dagRef 0 s44States #[] s44Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44RBlock0 : treeBlock 0 64 s44RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44Stk s44Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s44Stk; decide +kernel) (by decide +kernel)
    (show Known s44Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s25Stock) (by decide +kernel) s44RBlock0 rfl
def s45Mask : Nat := 0x6018c6
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45Stk : List Nat := projectDAGStock s45Mask sBase [0, 1, 2, 5, 6, 9]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45Stk, 4, s45Goal)
def s45Cuts : List (Nat × List Nat × Nat × Nat) := [s22Fact]
def s45Wit := unpackWitnesses s45Stk []
def s45Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s45Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s45States := dagTrace s45Mask s45Stk 3 s45Data
def s45Check := dagCheckNode s45Mask s45Goal none (dagKnownCloses s45Goal s45Cuts) 0 s45States #[] s45Links (0, 0) (fun _ => [])
def s45RootAt (token : Nat) : Bool :=
  let s := rootState s45Stk 3 token
  !dagAllowedRoot s45Wit s.2.1 || dagLocal s45Mask s45Goal none (dagKnownCloses s45Goal s45Cuts) s ||
  dagRef 0 s45States #[] s45Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45RBlock0 : treeBlock 0 64 s45RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45Stk s45Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s45Stk; decide +kernel) (by decide +kernel)
    (show Known s45Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s22Stock) (by decide +kernel) s45RBlock0 rfl
def s46Mask : Nat := 0x1204a52
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46Stk : List Nat := projectDAGStock s46Mask sBase [0, 1, 2, 5, 8, 9]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46Stk, 4, s46Goal)
def s46Cuts : List (Nat × List Nat × Nat × Nat) := [s26Fact]
def s46Wit := unpackWitnesses s46Stk []
def s46Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s46Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s46States := dagTrace s46Mask s46Stk 3 s46Data
def s46Check := dagCheckNode s46Mask s46Goal none (dagKnownCloses s46Goal s46Cuts) 0 s46States #[] s46Links (0, 0) (fun _ => [])
def s46RootAt (token : Nat) : Bool :=
  let s := rootState s46Stk 3 token
  !dagAllowedRoot s46Wit s.2.1 || dagLocal s46Mask s46Goal none (dagKnownCloses s46Goal s46Cuts) s ||
  dagRef 0 s46States #[] s46Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46RBlock0 : treeBlock 0 64 s46RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46Stk s46Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s46Stk; decide +kernel) (by decide +kernel)
    (show Known s46Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s26Stock) (by decide +kernel) s46RBlock0 rfl
def s47Mask : Nat := 0x948129
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47Stk : List Nat := projectDAGStock s47Mask sBase [0, 1, 3, 4, 7, 9]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47Stk, 4, s47Goal)
def s47Cuts : List (Nat × List Nat × Nat × Nat) := [s23Fact]
def s47Wit := unpackWitnesses s47Stk []
def s47Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s47Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s47States := dagTrace s47Mask s47Stk 3 s47Data
def s47Check := dagCheckNode s47Mask s47Goal none (dagKnownCloses s47Goal s47Cuts) 0 s47States #[] s47Links (0, 0) (fun _ => [])
def s47RootAt (token : Nat) : Bool :=
  let s := rootState s47Stk 3 token
  !dagAllowedRoot s47Wit s.2.1 || dagLocal s47Mask s47Goal none (dagKnownCloses s47Goal s47Cuts) s ||
  dagRef 0 s47States #[] s47Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47RBlock0 : treeBlock 0 64 s47RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47Stk s47Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s47Stk; decide +kernel) (by decide +kernel)
    (show Known s47Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s23Stock) (by decide +kernel) s47RBlock0 rfl
def s48Mask : Nat := 0x1188231
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48Stk : List Nat := projectDAGStock s48Mask sBase [0, 1, 3, 4, 8, 9]
def s48Fact : (Nat × List Nat × Nat × Nat) := (s48Mask, s48Stk, 4, s48Goal)
def s48Cuts : List (Nat × List Nat × Nat × Nat) := [s25Fact]
def s48Wit := unpackWitnesses s48Stk []
def s48Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s48Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s48States := dagTrace s48Mask s48Stk 3 s48Data
def s48Check := dagCheckNode s48Mask s48Goal none (dagKnownCloses s48Goal s48Cuts) 0 s48States #[] s48Links (0, 0) (fun _ => [])
def s48RootAt (token : Nat) : Bool :=
  let s := rootState s48Stk 3 token
  !dagAllowedRoot s48Wit s.2.1 || dagLocal s48Mask s48Goal none (dagKnownCloses s48Goal s48Cuts) s ||
  dagRef 0 s48States #[] s48Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RBlock0 : treeBlock 0 64 s48RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : Lower s48Mask s48Stk s48Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s48Stk; decide +kernel) (by decide +kernel)
    (show Known s48Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s25Stock) (by decide +kernel) s48RBlock0 rfl
def s49Mask : Nat := 0xa5014a
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49Stk : List Nat := projectDAGStock s49Mask sBase [0, 1, 3, 5, 7, 9]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49Stk, 4, s49Goal)
def s49Cuts : List (Nat × List Nat × Nat × Nat) := [s24Fact]
def s49Wit := unpackWitnesses s49Stk []
def s49Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s49Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s49States := dagTrace s49Mask s49Stk 3 s49Data
def s49Check := dagCheckNode s49Mask s49Goal none (dagKnownCloses s49Goal s49Cuts) 0 s49States #[] s49Links (0, 0) (fun _ => [])
def s49RootAt (token : Nat) : Bool :=
  let s := rootState s49Stk 3 token
  !dagAllowedRoot s49Wit s.2.1 || dagLocal s49Mask s49Goal none (dagKnownCloses s49Goal s49Cuts) s ||
  dagRef 0 s49States #[] s49Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49RBlock0 : treeBlock 0 64 s49RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : Lower s49Mask s49Stk s49Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s49Stk; decide +kernel) (by decide +kernel)
    (show Known s49Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s24Stock) (by decide +kernel) s49RBlock0 rfl
def s50Mask : Nat := 0x1290252
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50Stk : List Nat := projectDAGStock s50Mask sBase [0, 1, 3, 5, 8, 9]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50Stk, 4, s50Goal)
def s50Cuts : List (Nat × List Nat × Nat × Nat) := [s26Fact]
def s50Wit := unpackWitnesses s50Stk []
def s50Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s50Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s50States := dagTrace s50Mask s50Stk 3 s50Data
def s50Check := dagCheckNode s50Mask s50Goal none (dagKnownCloses s50Goal s50Cuts) 0 s50States #[] s50Links (0, 0) (fun _ => [])
def s50RootAt (token : Nat) : Bool :=
  let s := rootState s50Stk 3 token
  !dagAllowedRoot s50Wit s.2.1 || dagLocal s50Mask s50Goal none (dagKnownCloses s50Goal s50Cuts) s ||
  dagRef 0 s50States #[] s50Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50RBlock0 : treeBlock 0 64 s50RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : Lower s50Mask s50Stk s50Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s50Stk; decide +kernel) (by decide +kernel)
    (show Known s50Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s26Stock) (by decide +kernel) s50RBlock0 rfl
def s51Mask : Nat := 0x1ce7
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51Stk : List Nat := projectDAGStock s51Mask sBase [0, 1, 4, 5, 6, 2]
def s51Fact : (Nat × List Nat × Nat × Nat) := (s51Mask, s51Stk, 4, s51Goal)
def s51Cuts : List (Nat × List Nat × Nat × Nat) := [s15Fact]
def s51Wit := unpackWitnesses s51Stk []
def s51Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s51Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s51States := dagTrace s51Mask s51Stk 3 s51Data
def s51Check := dagCheckNode s51Mask s51Goal none (dagKnownCloses s51Goal s51Cuts) 0 s51States #[] s51Links (0, 0) (fun _ => [])
def s51RootAt (token : Nat) : Bool :=
  let s := rootState s51Stk 3 token
  !dagAllowedRoot s51Wit s.2.1 || dagLocal s51Mask s51Goal none (dagKnownCloses s51Goal s51Cuts) s ||
  dagRef 0 s51States #[] s51Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RBlock0 : treeBlock 0 64 s51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : Lower s51Mask s51Stk s51Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s51Stk; decide +kernel) (by decide +kernel)
    (show Known s51Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s15Stock) (by decide +kernel) s51RBlock0 rfl
def s52Mask : Nat := 0x35ad
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52Stk : List Nat := projectDAGStock s52Mask sBase [0, 1, 4, 6, 7, 2]
def s52Fact : (Nat × List Nat × Nat × Nat) := (s52Mask, s52Stk, 4, s52Goal)
def s52Cuts : List (Nat × List Nat × Nat × Nat) := [s21Fact]
def s52Wit := unpackWitnesses s52Stk []
def s52Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s52Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s52States := dagTrace s52Mask s52Stk 3 s52Data
def s52Check := dagCheckNode s52Mask s52Goal none (dagKnownCloses s52Goal s52Cuts) 0 s52States #[] s52Links (0, 0) (fun _ => [])
def s52RootAt (token : Nat) : Bool :=
  let s := rootState s52Stk 3 token
  !dagAllowedRoot s52Wit s.2.1 || dagLocal s52Mask s52Goal none (dagKnownCloses s52Goal s52Cuts) s ||
  dagRef 0 s52States #[] s52Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52RBlock0 : treeBlock 0 64 s52RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : Lower s52Mask s52Stk s52Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s52Stk; decide +kernel) (by decide +kernel)
    (show Known s52Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s21Stock) (by decide +kernel) s52RBlock0 rfl
def s53Mask : Nat := 0x56b5
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53Stk : List Nat := projectDAGStock s53Mask sBase [0, 1, 4, 6, 8, 2]
def s53Fact : (Nat × List Nat × Nat × Nat) := (s53Mask, s53Stk, 4, s53Goal)
def s53Cuts : List (Nat × List Nat × Nat × Nat) := [s21Fact]
def s53Wit := unpackWitnesses s53Stk []
def s53Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s53Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s53States := dagTrace s53Mask s53Stk 3 s53Data
def s53Check := dagCheckNode s53Mask s53Goal none (dagKnownCloses s53Goal s53Cuts) 0 s53States #[] s53Links (0, 0) (fun _ => [])
def s53RootAt (token : Nat) : Bool :=
  let s := rootState s53Stk 3 token
  !dagAllowedRoot s53Wit s.2.1 || dagLocal s53Mask s53Goal none (dagKnownCloses s53Goal s53Cuts) s ||
  dagRef 0 s53States #[] s53Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RBlock0 : treeBlock 0 64 s53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : Lower s53Mask s53Stk s53Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s53Stk; decide +kernel) (by decide +kernel)
    (show Known s53Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s21Stock) (by decide +kernel) s53RBlock0 rfl
def s54Mask : Nat := 0x39ce
abbrev s54Goal : Nat := sGoal &&& s54Mask
abbrev s54Stk : List Nat := projectDAGStock s54Mask sBase [0, 1, 5, 6, 7, 2]
def s54Fact : (Nat × List Nat × Nat × Nat) := (s54Mask, s54Stk, 4, s54Goal)
def s54Cuts : List (Nat × List Nat × Nat × Nat) := [s22Fact]
def s54Wit := unpackWitnesses s54Stk []
def s54Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s54Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s54States := dagTrace s54Mask s54Stk 3 s54Data
def s54Check := dagCheckNode s54Mask s54Goal none (dagKnownCloses s54Goal s54Cuts) 0 s54States #[] s54Links (0, 0) (fun _ => [])
def s54RootAt (token : Nat) : Bool :=
  let s := rootState s54Stk 3 token
  !dagAllowedRoot s54Wit s.2.1 || dagLocal s54Mask s54Goal none (dagKnownCloses s54Goal s54Cuts) s ||
  dagRef 0 s54States #[] s54Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54RBlock0 : treeBlock 0 64 s54RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : Lower s54Mask s54Stk s54Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s54Stk; decide +kernel) (by decide +kernel)
    (show Known s54Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s22Stock) (by decide +kernel) s54RBlock0 rfl
def s55Mask : Nat := 0x5ad6
abbrev s55Goal : Nat := sGoal &&& s55Mask
abbrev s55Stk : List Nat := projectDAGStock s55Mask sBase [0, 1, 5, 6, 8, 2]
def s55Fact : (Nat × List Nat × Nat × Nat) := (s55Mask, s55Stk, 4, s55Goal)
def s55Cuts : List (Nat × List Nat × Nat × Nat) := [s22Fact]
def s55Wit := unpackWitnesses s55Stk []
def s55Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s55Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s55States := dagTrace s55Mask s55Stk 3 s55Data
def s55Check := dagCheckNode s55Mask s55Goal none (dagKnownCloses s55Goal s55Cuts) 0 s55States #[] s55Links (0, 0) (fun _ => [])
def s55RootAt (token : Nat) : Bool :=
  let s := rootState s55Stk 3 token
  !dagAllowedRoot s55Wit s.2.1 || dagLocal s55Mask s55Goal none (dagKnownCloses s55Goal s55Cuts) s ||
  dagRef 0 s55States #[] s55Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RBlock0 : treeBlock 0 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : Lower s55Mask s55Stk s55Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s55Stk; decide +kernel) (by decide +kernel)
    (show Known s55Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s22Stock) (by decide +kernel) s55RBlock0 rfl
def s56Mask : Nat := 0x5816b
abbrev s56Goal : Nat := sGoal &&& s56Mask
abbrev s56Stk : List Nat := projectDAGStock s56Mask sBase [0, 1, 4, 5, 7, 3]
def s56Fact : (Nat × List Nat × Nat × Nat) := (s56Mask, s56Stk, 4, s56Goal)
def s56Cuts : List (Nat × List Nat × Nat × Nat) := [s16Fact]
def s56Wit := unpackWitnesses s56Stk []
def s56Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s56Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s56States := dagTrace s56Mask s56Stk 3 s56Data
def s56Check := dagCheckNode s56Mask s56Goal none (dagKnownCloses s56Goal s56Cuts) 0 s56States #[] s56Links (0, 0) (fun _ => [])
def s56RootAt (token : Nat) : Bool :=
  let s := rootState s56Stk 3 token
  !dagAllowedRoot s56Wit s.2.1 || dagLocal s56Mask s56Goal none (dagKnownCloses s56Goal s56Cuts) s ||
  dagRef 0 s56States #[] s56Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56RBlock0 : treeBlock 0 64 s56RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Stock : Lower s56Mask s56Stk s56Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s56Stk; decide +kernel) (by decide +kernel)
    (show Known s56Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s16Stock) (by decide +kernel) s56RBlock0 rfl
def s57Mask : Nat := 0x681ad
abbrev s57Goal : Nat := sGoal &&& s57Mask
abbrev s57Stk : List Nat := projectDAGStock s57Mask sBase [0, 1, 4, 6, 7, 3]
def s57Fact : (Nat × List Nat × Nat × Nat) := (s57Mask, s57Stk, 4, s57Goal)
def s57Cuts : List (Nat × List Nat × Nat × Nat) := [s23Fact]
def s57Wit := unpackWitnesses s57Stk []
def s57Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s57Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s57States := dagTrace s57Mask s57Stk 3 s57Data
def s57Check := dagCheckNode s57Mask s57Goal none (dagKnownCloses s57Goal s57Cuts) 0 s57States #[] s57Links (0, 0) (fun _ => [])
def s57RootAt (token : Nat) : Bool :=
  let s := rootState s57Stk 3 token
  !dagAllowedRoot s57Wit s.2.1 || dagLocal s57Mask s57Goal none (dagKnownCloses s57Goal s57Cuts) s ||
  dagRef 0 s57States #[] s57Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RBlock0 : treeBlock 0 64 s57RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Stock : Lower s57Mask s57Stk s57Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s57Stk; decide +kernel) (by decide +kernel)
    (show Known s57Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s23Stock) (by decide +kernel) s57RBlock0 rfl
def s58Mask : Nat := 0xc8339
abbrev s58Goal : Nat := sGoal &&& s58Mask
abbrev s58Stk : List Nat := projectDAGStock s58Mask sBase [0, 1, 4, 7, 8, 3]
def s58Fact : (Nat × List Nat × Nat × Nat) := (s58Mask, s58Stk, 4, s58Goal)
def s58Cuts : List (Nat × List Nat × Nat × Nat) := [s23Fact]
def s58Wit := unpackWitnesses s58Stk []
def s58Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s58Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s58States := dagTrace s58Mask s58Stk 3 s58Data
def s58Check := dagCheckNode s58Mask s58Goal none (dagKnownCloses s58Goal s58Cuts) 0 s58States #[] s58Links (0, 0) (fun _ => [])
def s58RootAt (token : Nat) : Bool :=
  let s := rootState s58Stk 3 token
  !dagAllowedRoot s58Wit s.2.1 || dagLocal s58Mask s58Goal none (dagKnownCloses s58Goal s58Cuts) s ||
  dagRef 0 s58States #[] s58Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58RBlock0 : treeBlock 0 64 s58RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Stock : Lower s58Mask s58Stk s58Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s58Stk; decide +kernel) (by decide +kernel)
    (show Known s58Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s23Stock) (by decide +kernel) s58RBlock0 rfl
def s59Mask : Nat := 0x701ce
abbrev s59Goal : Nat := sGoal &&& s59Mask
abbrev s59Stk : List Nat := projectDAGStock s59Mask sBase [0, 1, 5, 6, 7, 3]
def s59Fact : (Nat × List Nat × Nat × Nat) := (s59Mask, s59Stk, 4, s59Goal)
def s59Cuts : List (Nat × List Nat × Nat × Nat) := [s24Fact]
def s59Wit := unpackWitnesses s59Stk []
def s59Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s59Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s59States := dagTrace s59Mask s59Stk 3 s59Data
def s59Check := dagCheckNode s59Mask s59Goal none (dagKnownCloses s59Goal s59Cuts) 0 s59States #[] s59Links (0, 0) (fun _ => [])
def s59RootAt (token : Nat) : Bool :=
  let s := rootState s59Stk 3 token
  !dagAllowedRoot s59Wit s.2.1 || dagLocal s59Mask s59Goal none (dagKnownCloses s59Goal s59Cuts) s ||
  dagRef 0 s59States #[] s59Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59RBlock0 : treeBlock 0 64 s59RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59Stock : Lower s59Mask s59Stk s59Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s59Stk; decide +kernel) (by decide +kernel)
    (show Known s59Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s24Stock) (by decide +kernel) s59RBlock0 rfl
def s60Mask : Nat := 0xd035a
abbrev s60Goal : Nat := sGoal &&& s60Mask
abbrev s60Stk : List Nat := projectDAGStock s60Mask sBase [0, 1, 5, 7, 8, 3]
def s60Fact : (Nat × List Nat × Nat × Nat) := (s60Mask, s60Stk, 4, s60Goal)
def s60Cuts : List (Nat × List Nat × Nat × Nat) := [s24Fact]
def s60Wit := unpackWitnesses s60Stk []
def s60Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s60Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s60States := dagTrace s60Mask s60Stk 3 s60Data
def s60Check := dagCheckNode s60Mask s60Goal none (dagKnownCloses s60Goal s60Cuts) 0 s60States #[] s60Links (0, 0) (fun _ => [])
def s60RootAt (token : Nat) : Bool :=
  let s := rootState s60Stk 3 token
  !dagAllowedRoot s60Wit s.2.1 || dagLocal s60Mask s60Goal none (dagKnownCloses s60Goal s60Cuts) s ||
  dagRef 0 s60States #[] s60Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RBlock0 : treeBlock 0 64 s60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Stock : Lower s60Mask s60Stk s60Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s60Stk; decide +kernel) (by decide +kernel)
    (show Known s60Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s24Stock) (by decide +kernel) s60RBlock0 rfl
def s61Mask : Nat := 0x1300273
abbrev s61Goal : Nat := sGoal &&& s61Mask
abbrev s61Stk : List Nat := projectDAGStock s61Mask sBase [0, 1, 4, 5, 8, 9]
def s61Fact : (Nat × List Nat × Nat × Nat) := (s61Mask, s61Stk, 4, s61Goal)
def s61Cuts : List (Nat × List Nat × Nat × Nat) := [s17Fact]
def s61Wit := unpackWitnesses s61Stk []
def s61Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s61Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s61States := dagTrace s61Mask s61Stk 3 s61Data
def s61Check := dagCheckNode s61Mask s61Goal none (dagKnownCloses s61Goal s61Cuts) 0 s61States #[] s61Links (0, 0) (fun _ => [])
def s61RootAt (token : Nat) : Bool :=
  let s := rootState s61Stk 3 token
  !dagAllowedRoot s61Wit s.2.1 || dagLocal s61Mask s61Goal none (dagKnownCloses s61Goal s61Cuts) s ||
  dagRef 0 s61States #[] s61Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61RBlock0 : treeBlock 0 64 s61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Stock : Lower s61Mask s61Stk s61Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s61Stk; decide +kernel) (by decide +kernel)
    (show Known s61Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s17Stock) (by decide +kernel) s61RBlock0 rfl
def s62Mask : Nat := 0x15002b5
abbrev s62Goal : Nat := sGoal &&& s62Mask
abbrev s62Stk : List Nat := projectDAGStock s62Mask sBase [0, 1, 4, 6, 8, 9]
def s62Fact : (Nat × List Nat × Nat × Nat) := (s62Mask, s62Stk, 4, s62Goal)
def s62Cuts : List (Nat × List Nat × Nat × Nat) := [s25Fact]
def s62Wit := unpackWitnesses s62Stk []
def s62Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s62Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s62States := dagTrace s62Mask s62Stk 3 s62Data
def s62Check := dagCheckNode s62Mask s62Goal none (dagKnownCloses s62Goal s62Cuts) 0 s62States #[] s62Links (0, 0) (fun _ => [])
def s62RootAt (token : Nat) : Bool :=
  let s := rootState s62Stk 3 token
  !dagAllowedRoot s62Wit s.2.1 || dagLocal s62Mask s62Goal none (dagKnownCloses s62Goal s62Cuts) s ||
  dagRef 0 s62States #[] s62Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62RBlock0 : treeBlock 0 64 s62RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Stock : Lower s62Mask s62Stk s62Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s62Stk; decide +kernel) (by decide +kernel)
    (show Known s62Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s25Stock) (by decide +kernel) s62RBlock0 rfl
def s63Mask : Nat := 0x1900339
abbrev s63Goal : Nat := sGoal &&& s63Mask
abbrev s63Stk : List Nat := projectDAGStock s63Mask sBase [0, 1, 4, 7, 8, 9]
def s63Fact : (Nat × List Nat × Nat × Nat) := (s63Mask, s63Stk, 4, s63Goal)
def s63Cuts : List (Nat × List Nat × Nat × Nat) := [s25Fact]
def s63Wit := unpackWitnesses s63Stk []
def s63Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s63Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s63States := dagTrace s63Mask s63Stk 3 s63Data
def s63Check := dagCheckNode s63Mask s63Goal none (dagKnownCloses s63Goal s63Cuts) 0 s63States #[] s63Links (0, 0) (fun _ => [])
def s63RootAt (token : Nat) : Bool :=
  let s := rootState s63Stk 3 token
  !dagAllowedRoot s63Wit s.2.1 || dagLocal s63Mask s63Goal none (dagKnownCloses s63Goal s63Cuts) s ||
  dagRef 0 s63States #[] s63Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63RBlock0 : treeBlock 0 64 s63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Stock : Lower s63Mask s63Stk s63Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s63Stk; decide +kernel) (by decide +kernel)
    (show Known s63Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s25Stock) (by decide +kernel) s63RBlock0 rfl
def s64Mask : Nat := 0x16002d6
abbrev s64Goal : Nat := sGoal &&& s64Mask
abbrev s64Stk : List Nat := projectDAGStock s64Mask sBase [0, 1, 5, 6, 8, 9]
def s64Fact : (Nat × List Nat × Nat × Nat) := (s64Mask, s64Stk, 4, s64Goal)
def s64Cuts : List (Nat × List Nat × Nat × Nat) := [s26Fact]
def s64Wit := unpackWitnesses s64Stk []
def s64Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s64Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s64States := dagTrace s64Mask s64Stk 3 s64Data
def s64Check := dagCheckNode s64Mask s64Goal none (dagKnownCloses s64Goal s64Cuts) 0 s64States #[] s64Links (0, 0) (fun _ => [])
def s64RootAt (token : Nat) : Bool :=
  let s := rootState s64Stk 3 token
  !dagAllowedRoot s64Wit s.2.1 || dagLocal s64Mask s64Goal none (dagKnownCloses s64Goal s64Cuts) s ||
  dagRef 0 s64States #[] s64Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64RBlock0 : treeBlock 0 64 s64RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Stock : Lower s64Mask s64Stk s64Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s64Stk; decide +kernel) (by decide +kernel)
    (show Known s64Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s26Stock) (by decide +kernel) s64RBlock0 rfl
def s65Mask : Nat := 0x1a0035a
abbrev s65Goal : Nat := sGoal &&& s65Mask
abbrev s65Stk : List Nat := projectDAGStock s65Mask sBase [0, 1, 5, 7, 8, 9]
def s65Fact : (Nat × List Nat × Nat × Nat) := (s65Mask, s65Stk, 4, s65Goal)
def s65Cuts : List (Nat × List Nat × Nat × Nat) := [s26Fact]
def s65Wit := unpackWitnesses s65Stk []
def s65Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s65Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s65States := dagTrace s65Mask s65Stk 3 s65Data
def s65Check := dagCheckNode s65Mask s65Goal none (dagKnownCloses s65Goal s65Cuts) 0 s65States #[] s65Links (0, 0) (fun _ => [])
def s65RootAt (token : Nat) : Bool :=
  let s := rootState s65Stk 3 token
  !dagAllowedRoot s65Wit s.2.1 || dagLocal s65Mask s65Goal none (dagKnownCloses s65Goal s65Cuts) s ||
  dagRef 0 s65States #[] s65Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65RBlock0 : treeBlock 0 64 s65RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Stock : Lower s65Mask s65Stk s65Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s65Stk; decide +kernel) (by decide +kernel)
    (show Known s65Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s26Stock) (by decide +kernel) s65RBlock0 rfl
def s66Mask : Nat := 0x39c07
abbrev s66Goal : Nat := sGoal &&& s66Mask
abbrev s66Stk : List Nat := projectDAGStock s66Mask sBase [0, 2, 4, 5, 6, 3]
def s66Fact : (Nat × List Nat × Nat × Nat) := (s66Mask, s66Stk, 4, s66Goal)
def s66Cuts : List (Nat × List Nat × Nat × Nat) := [s15Fact]
def s66Wit := unpackWitnesses s66Stk []
def s66Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s66Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s66States := dagTrace s66Mask s66Stk 3 s66Data
def s66Check := dagCheckNode s66Mask s66Goal none (dagKnownCloses s66Goal s66Cuts) 0 s66States #[] s66Links (0, 0) (fun _ => [])
def s66RootAt (token : Nat) : Bool :=
  let s := rootState s66Stk 3 token
  !dagAllowedRoot s66Wit s.2.1 || dagLocal s66Mask s66Goal none (dagKnownCloses s66Goal s66Cuts) s ||
  dagRef 0 s66States #[] s66Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RBlock0 : treeBlock 0 64 s66RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Stock : Lower s66Mask s66Stk s66Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s66Stk; decide +kernel) (by decide +kernel)
    (show Known s66Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s15Stock) (by decide +kernel) s66RBlock0 rfl
def s67Mask : Nat := 0x5ac0b
abbrev s67Goal : Nat := sGoal &&& s67Mask
abbrev s67Stk : List Nat := projectDAGStock s67Mask sBase [0, 2, 4, 5, 7, 3]
def s67Fact : (Nat × List Nat × Nat × Nat) := (s67Mask, s67Stk, 4, s67Goal)
def s67Cuts : List (Nat × List Nat × Nat × Nat) := [s16Fact]
def s67Wit := unpackWitnesses s67Stk []
def s67Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s67Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s67States := dagTrace s67Mask s67Stk 3 s67Data
def s67Check := dagCheckNode s67Mask s67Goal none (dagKnownCloses s67Goal s67Cuts) 0 s67States #[] s67Links (0, 0) (fun _ => [])
def s67RootAt (token : Nat) : Bool :=
  let s := rootState s67Stk 3 token
  !dagAllowedRoot s67Wit s.2.1 || dagLocal s67Mask s67Goal none (dagKnownCloses s67Goal s67Cuts) s ||
  dagRef 0 s67States #[] s67Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67RBlock0 : treeBlock 0 64 s67RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Stock : Lower s67Mask s67Stk s67Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s67Stk; decide +kernel) (by decide +kernel)
    (show Known s67Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s16Stock) (by decide +kernel) s67RBlock0 rfl
def s68Mask : Nat := 0x6b40d
abbrev s68Goal : Nat := sGoal &&& s68Mask
abbrev s68Stk : List Nat := projectDAGStock s68Mask sBase [0, 2, 4, 6, 7, 3]
def s68Fact : (Nat × List Nat × Nat × Nat) := (s68Mask, s68Stk, 5, s68Goal)
def s68Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s2Fact, s12Fact]
def s68Wit := unpackWitnesses s68Stk []
def s68Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s68Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s68States := dagTrace s68Mask s68Stk 4 s68Data
def s68Check := dagCheckNode s68Mask s68Goal none (dagKnownCloses s68Goal s68Cuts) 0 s68States #[] s68Links (0, 0) (fun _ => [])
def s68RootAt (token : Nat) : Bool :=
  let s := rootState s68Stk 4 token
  !dagAllowedRoot s68Wit s.2.1 || dagLocal s68Mask s68Goal none (dagKnownCloses s68Goal s68Cuts) s ||
  dagRef 0 s68States #[] s68Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68RBlock0 : treeBlock 0 64 s68RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68Stock : Lower s68Mask s68Stk s68Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s68Stk; decide +kernel) (by decide +kernel)
    (show Known s68Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s12Stock) s2Stock) s0Stock) (by decide +kernel) s68RBlock0 rfl
def s69Mask : Nat := 0x7380e
abbrev s69Goal : Nat := sGoal &&& s69Mask
abbrev s69Stk : List Nat := projectDAGStock s69Mask sBase [0, 2, 5, 6, 7, 3]
def s69Fact : (Nat × List Nat × Nat × Nat) := (s69Mask, s69Stk, 5, s69Goal)
def s69Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s3Fact, s12Fact]
def s69Wit := unpackWitnesses s69Stk []
def s69Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s69Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s69States := dagTrace s69Mask s69Stk 4 s69Data
def s69Check := dagCheckNode s69Mask s69Goal none (dagKnownCloses s69Goal s69Cuts) 0 s69States #[] s69Links (0, 0) (fun _ => [])
def s69RootAt (token : Nat) : Bool :=
  let s := rootState s69Stk 4 token
  !dagAllowedRoot s69Wit s.2.1 || dagLocal s69Mask s69Goal none (dagKnownCloses s69Goal s69Cuts) s ||
  dagRef 0 s69States #[] s69Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69RBlock0 : treeBlock 0 64 s69RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Stock : Lower s69Mask s69Stk s69Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s69Stk; decide +kernel) (by decide +kernel)
    (show Known s69Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s12Stock) s3Stock) s1Stock) (by decide +kernel) s69RBlock0 rfl
def s70Mask : Nat := 0x701c07
abbrev s70Goal : Nat := sGoal &&& s70Mask
abbrev s70Stk : List Nat := projectDAGStock s70Mask sBase [0, 2, 4, 5, 6, 9]
def s70Fact : (Nat × List Nat × Nat × Nat) := (s70Mask, s70Stk, 4, s70Goal)
def s70Cuts : List (Nat × List Nat × Nat × Nat) := [s15Fact]
def s70Wit := unpackWitnesses s70Stk []
def s70Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s70Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s70States := dagTrace s70Mask s70Stk 3 s70Data
def s70Check := dagCheckNode s70Mask s70Goal none (dagKnownCloses s70Goal s70Cuts) 0 s70States #[] s70Links (0, 0) (fun _ => [])
def s70RootAt (token : Nat) : Bool :=
  let s := rootState s70Stk 3 token
  !dagAllowedRoot s70Wit s.2.1 || dagLocal s70Mask s70Goal none (dagKnownCloses s70Goal s70Cuts) s ||
  dagRef 0 s70States #[] s70Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70RBlock0 : treeBlock 0 64 s70RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70Stock : Lower s70Mask s70Stk s70Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s70Stk; decide +kernel) (by decide +kernel)
    (show Known s70Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s15Stock) (by decide +kernel) s70RBlock0 rfl
def s71Mask : Nat := 0x1304c13
abbrev s71Goal : Nat := sGoal &&& s71Mask
abbrev s71Stk : List Nat := projectDAGStock s71Mask sBase [0, 2, 4, 5, 8, 9]
def s71Fact : (Nat × List Nat × Nat × Nat) := (s71Mask, s71Stk, 4, s71Goal)
def s71Cuts : List (Nat × List Nat × Nat × Nat) := [s17Fact]
def s71Wit := unpackWitnesses s71Stk []
def s71Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s71Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s71States := dagTrace s71Mask s71Stk 3 s71Data
def s71Check := dagCheckNode s71Mask s71Goal none (dagKnownCloses s71Goal s71Cuts) 0 s71States #[] s71Links (0, 0) (fun _ => [])
def s71RootAt (token : Nat) : Bool :=
  let s := rootState s71Stk 3 token
  !dagAllowedRoot s71Wit s.2.1 || dagLocal s71Mask s71Goal none (dagKnownCloses s71Goal s71Cuts) s ||
  dagRef 0 s71States #[] s71Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71RBlock0 : treeBlock 0 64 s71RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71Stock : Lower s71Mask s71Stk s71Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s71Stk; decide +kernel) (by decide +kernel)
    (show Known s71Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s17Stock) (by decide +kernel) s71RBlock0 rfl
def s72Mask : Nat := 0x1505415
abbrev s72Goal : Nat := sGoal &&& s72Mask
abbrev s72Stk : List Nat := projectDAGStock s72Mask sBase [0, 2, 4, 6, 8, 9]
def s72Fact : (Nat × List Nat × Nat × Nat) := (s72Mask, s72Stk, 5, s72Goal)
def s72Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s4Fact, s13Fact]
def s72Wit := unpackWitnesses s72Stk []
def s72Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s72Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s72States := dagTrace s72Mask s72Stk 4 s72Data
def s72Check := dagCheckNode s72Mask s72Goal none (dagKnownCloses s72Goal s72Cuts) 0 s72States #[] s72Links (0, 0) (fun _ => [])
def s72RootAt (token : Nat) : Bool :=
  let s := rootState s72Stk 4 token
  !dagAllowedRoot s72Wit s.2.1 || dagLocal s72Mask s72Goal none (dagKnownCloses s72Goal s72Cuts) s ||
  dagRef 0 s72States #[] s72Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72RBlock0 : treeBlock 0 64 s72RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72Stock : Lower s72Mask s72Stk s72Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s72Stk; decide +kernel) (by decide +kernel)
    (show Known s72Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s13Stock) s4Stock) s0Stock) (by decide +kernel) s72RBlock0 rfl
def s73Mask : Nat := 0x1605816
abbrev s73Goal : Nat := sGoal &&& s73Mask
abbrev s73Stk : List Nat := projectDAGStock s73Mask sBase [0, 2, 5, 6, 8, 9]
def s73Fact : (Nat × List Nat × Nat × Nat) := (s73Mask, s73Stk, 5, s73Goal)
def s73Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s5Fact, s13Fact]
def s73Wit := unpackWitnesses s73Stk []
def s73Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s73Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s73States := dagTrace s73Mask s73Stk 4 s73Data
def s73Check := dagCheckNode s73Mask s73Goal none (dagKnownCloses s73Goal s73Cuts) 0 s73States #[] s73Links (0, 0) (fun _ => [])
def s73RootAt (token : Nat) : Bool :=
  let s := rootState s73Stk 4 token
  !dagAllowedRoot s73Wit s.2.1 || dagLocal s73Mask s73Goal none (dagKnownCloses s73Goal s73Cuts) s ||
  dagRef 0 s73States #[] s73Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73RBlock0 : treeBlock 0 64 s73RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73Stock : Lower s73Mask s73Stk s73Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s73Stk; decide +kernel) (by decide +kernel)
    (show Known s73Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s13Stock) s5Stock) s1Stock) (by decide +kernel) s73RBlock0 rfl
def s74Mask : Nat := 0xb5800b
abbrev s74Goal : Nat := sGoal &&& s74Mask
abbrev s74Stk : List Nat := projectDAGStock s74Mask sBase [0, 3, 4, 5, 7, 9]
def s74Fact : (Nat × List Nat × Nat × Nat) := (s74Mask, s74Stk, 4, s74Goal)
def s74Cuts : List (Nat × List Nat × Nat × Nat) := [s16Fact]
def s74Wit := unpackWitnesses s74Stk []
def s74Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s74Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s74States := dagTrace s74Mask s74Stk 3 s74Data
def s74Check := dagCheckNode s74Mask s74Goal none (dagKnownCloses s74Goal s74Cuts) 0 s74States #[] s74Links (0, 0) (fun _ => [])
def s74RootAt (token : Nat) : Bool :=
  let s := rootState s74Stk 3 token
  !dagAllowedRoot s74Wit s.2.1 || dagLocal s74Mask s74Goal none (dagKnownCloses s74Goal s74Cuts) s ||
  dagRef 0 s74States #[] s74Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74RBlock0 : treeBlock 0 64 s74RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Stock : Lower s74Mask s74Stk s74Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s74Stk; decide +kernel) (by decide +kernel)
    (show Known s74Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s16Stock) (by decide +kernel) s74RBlock0 rfl
def s75Mask : Nat := 0x1398013
abbrev s75Goal : Nat := sGoal &&& s75Mask
abbrev s75Stk : List Nat := projectDAGStock s75Mask sBase [0, 3, 4, 5, 8, 9]
def s75Fact : (Nat × List Nat × Nat × Nat) := (s75Mask, s75Stk, 4, s75Goal)
def s75Cuts : List (Nat × List Nat × Nat × Nat) := [s17Fact]
def s75Wit := unpackWitnesses s75Stk []
def s75Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s75Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s75States := dagTrace s75Mask s75Stk 3 s75Data
def s75Check := dagCheckNode s75Mask s75Goal none (dagKnownCloses s75Goal s75Cuts) 0 s75States #[] s75Links (0, 0) (fun _ => [])
def s75RootAt (token : Nat) : Bool :=
  let s := rootState s75Stk 3 token
  !dagAllowedRoot s75Wit s.2.1 || dagLocal s75Mask s75Goal none (dagKnownCloses s75Goal s75Cuts) s ||
  dagRef 0 s75States #[] s75Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75RBlock0 : treeBlock 0 64 s75RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75Stock : Lower s75Mask s75Stk s75Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s75Stk; decide +kernel) (by decide +kernel)
    (show Known s75Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s17Stock) (by decide +kernel) s75RBlock0 rfl
def s76Mask : Nat := 0x19c8019
abbrev s76Goal : Nat := sGoal &&& s76Mask
abbrev s76Stk : List Nat := projectDAGStock s76Mask sBase [0, 3, 4, 7, 8, 9]
def s76Fact : (Nat × List Nat × Nat × Nat) := (s76Mask, s76Stk, 5, s76Goal)
def s76Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s4Fact, s14Fact]
def s76Wit := unpackWitnesses s76Stk []
def s76Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s76Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s76States := dagTrace s76Mask s76Stk 4 s76Data
def s76Check := dagCheckNode s76Mask s76Goal none (dagKnownCloses s76Goal s76Cuts) 0 s76States #[] s76Links (0, 0) (fun _ => [])
def s76RootAt (token : Nat) : Bool :=
  let s := rootState s76Stk 4 token
  !dagAllowedRoot s76Wit s.2.1 || dagLocal s76Mask s76Goal none (dagKnownCloses s76Goal s76Cuts) s ||
  dagRef 0 s76States #[] s76Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76RBlock0 : treeBlock 0 64 s76RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76Stock : Lower s76Mask s76Stk s76Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s76Stk; decide +kernel) (by decide +kernel)
    (show Known s76Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s14Stock) s4Stock) s2Stock) (by decide +kernel) s76RBlock0 rfl
def s77Mask : Nat := 0x1ad001a
abbrev s77Goal : Nat := sGoal &&& s77Mask
abbrev s77Stk : List Nat := projectDAGStock s77Mask sBase [0, 3, 5, 7, 8, 9]
def s77Fact : (Nat × List Nat × Nat × Nat) := (s77Mask, s77Stk, 5, s77Goal)
def s77Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s5Fact, s14Fact]
def s77Wit := unpackWitnesses s77Stk []
def s77Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s77Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s77States := dagTrace s77Mask s77Stk 4 s77Data
def s77Check := dagCheckNode s77Mask s77Goal none (dagKnownCloses s77Goal s77Cuts) 0 s77States #[] s77Links (0, 0) (fun _ => [])
def s77RootAt (token : Nat) : Bool :=
  let s := rootState s77Stk 4 token
  !dagAllowedRoot s77Wit s.2.1 || dagLocal s77Mask s77Goal none (dagKnownCloses s77Goal s77Cuts) s ||
  dagRef 0 s77States #[] s77Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RBlock0 : treeBlock 0 64 s77RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Stock : Lower s77Mask s77Stk s77Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s77Stk; decide +kernel) (by decide +kernel)
    (show Known s77Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s14Stock) s5Stock) s3Stock) (by decide +kernel) s77RBlock0 rfl
def s78Mask : Nat := 0x39ce0
abbrev s78Goal : Nat := sGoal &&& s78Mask
abbrev s78Stk : List Nat := projectDAGStock s78Mask sBase [1, 2, 4, 5, 6, 3]
def s78Fact : (Nat × List Nat × Nat × Nat) := (s78Mask, s78Stk, 4, s78Goal)
def s78Cuts : List (Nat × List Nat × Nat × Nat) := [s18Fact]
def s78Wit := unpackWitnesses s78Stk []
def s78Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s78Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s78States := dagTrace s78Mask s78Stk 3 s78Data
def s78Check := dagCheckNode s78Mask s78Goal none (dagKnownCloses s78Goal s78Cuts) 0 s78States #[] s78Links (0, 0) (fun _ => [])
def s78RootAt (token : Nat) : Bool :=
  let s := rootState s78Stk 3 token
  !dagAllowedRoot s78Wit s.2.1 || dagLocal s78Mask s78Goal none (dagKnownCloses s78Goal s78Cuts) s ||
  dagRef 0 s78States #[] s78Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78RBlock0 : treeBlock 0 64 s78RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78Stock : Lower s78Mask s78Stk s78Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s78Stk; decide +kernel) (by decide +kernel)
    (show Known s78Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s18Stock) (by decide +kernel) s78RBlock0 rfl
def s79Mask : Nat := 0x5ad60
abbrev s79Goal : Nat := sGoal &&& s79Mask
abbrev s79Stk : List Nat := projectDAGStock s79Mask sBase [1, 2, 4, 5, 7, 3]
def s79Fact : (Nat × List Nat × Nat × Nat) := (s79Mask, s79Stk, 4, s79Goal)
def s79Cuts : List (Nat × List Nat × Nat × Nat) := [s19Fact]
def s79Wit := unpackWitnesses s79Stk []
def s79Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s79Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s79States := dagTrace s79Mask s79Stk 3 s79Data
def s79Check := dagCheckNode s79Mask s79Goal none (dagKnownCloses s79Goal s79Cuts) 0 s79States #[] s79Links (0, 0) (fun _ => [])
def s79RootAt (token : Nat) : Bool :=
  let s := rootState s79Stk 3 token
  !dagAllowedRoot s79Wit s.2.1 || dagLocal s79Mask s79Goal none (dagKnownCloses s79Goal s79Cuts) s ||
  dagRef 0 s79States #[] s79Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79RBlock0 : treeBlock 0 64 s79RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79Stock : Lower s79Mask s79Stk s79Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s79Stk; decide +kernel) (by decide +kernel)
    (show Known s79Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s19Stock) (by decide +kernel) s79RBlock0 rfl
def s80Mask : Nat := 0x6b5a0
abbrev s80Goal : Nat := sGoal &&& s80Mask
abbrev s80Stk : List Nat := projectDAGStock s80Mask sBase [1, 2, 4, 6, 7, 3]
def s80Fact : (Nat × List Nat × Nat × Nat) := (s80Mask, s80Stk, 5, s80Goal)
def s80Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s8Fact, s12Fact]
def s80Wit := unpackWitnesses s80Stk []
def s80Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s80Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s80States := dagTrace s80Mask s80Stk 4 s80Data
def s80Check := dagCheckNode s80Mask s80Goal none (dagKnownCloses s80Goal s80Cuts) 0 s80States #[] s80Links (0, 0) (fun _ => [])
def s80RootAt (token : Nat) : Bool :=
  let s := rootState s80Stk 4 token
  !dagAllowedRoot s80Wit s.2.1 || dagLocal s80Mask s80Goal none (dagKnownCloses s80Goal s80Cuts) s ||
  dagRef 0 s80States #[] s80Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80RBlock0 : treeBlock 0 64 s80RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80Stock : Lower s80Mask s80Stk s80Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s80Stk; decide +kernel) (by decide +kernel)
    (show Known s80Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s12Stock) s8Stock) s6Stock) (by decide +kernel) s80RBlock0 rfl
def s81Mask : Nat := 0x739c0
abbrev s81Goal : Nat := sGoal &&& s81Mask
abbrev s81Stk : List Nat := projectDAGStock s81Mask sBase [1, 2, 5, 6, 7, 3]
def s81Fact : (Nat × List Nat × Nat × Nat) := (s81Mask, s81Stk, 5, s81Goal)
def s81Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact, s9Fact, s12Fact]
def s81Wit := unpackWitnesses s81Stk []
def s81Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s81Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s81States := dagTrace s81Mask s81Stk 4 s81Data
def s81Check := dagCheckNode s81Mask s81Goal none (dagKnownCloses s81Goal s81Cuts) 0 s81States #[] s81Links (0, 0) (fun _ => [])
def s81RootAt (token : Nat) : Bool :=
  let s := rootState s81Stk 4 token
  !dagAllowedRoot s81Wit s.2.1 || dagLocal s81Mask s81Goal none (dagKnownCloses s81Goal s81Cuts) s ||
  dagRef 0 s81States #[] s81Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81RBlock0 : treeBlock 0 64 s81RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81Stock : Lower s81Mask s81Stk s81Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s81Stk; decide +kernel) (by decide +kernel)
    (show Known s81Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s12Stock) s9Stock) s7Stock) (by decide +kernel) s81RBlock0 rfl
def s82Mask : Nat := 0x701ce0
abbrev s82Goal : Nat := sGoal &&& s82Mask
abbrev s82Stk : List Nat := projectDAGStock s82Mask sBase [1, 2, 4, 5, 6, 9]
def s82Fact : (Nat × List Nat × Nat × Nat) := (s82Mask, s82Stk, 4, s82Goal)
def s82Cuts : List (Nat × List Nat × Nat × Nat) := [s18Fact]
def s82Wit := unpackWitnesses s82Stk []
def s82Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s82Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s82States := dagTrace s82Mask s82Stk 3 s82Data
def s82Check := dagCheckNode s82Mask s82Goal none (dagKnownCloses s82Goal s82Cuts) 0 s82States #[] s82Links (0, 0) (fun _ => [])
def s82RootAt (token : Nat) : Bool :=
  let s := rootState s82Stk 3 token
  !dagAllowedRoot s82Wit s.2.1 || dagLocal s82Mask s82Goal none (dagKnownCloses s82Goal s82Cuts) s ||
  dagRef 0 s82States #[] s82Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82RBlock0 : treeBlock 0 64 s82RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Stock : Lower s82Mask s82Stk s82Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s82Stk; decide +kernel) (by decide +kernel)
    (show Known s82Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s18Stock) (by decide +kernel) s82RBlock0 rfl
def s83Mask : Nat := 0x1304e60
abbrev s83Goal : Nat := sGoal &&& s83Mask
abbrev s83Stk : List Nat := projectDAGStock s83Mask sBase [1, 2, 4, 5, 8, 9]
def s83Fact : (Nat × List Nat × Nat × Nat) := (s83Mask, s83Stk, 4, s83Goal)
def s83Cuts : List (Nat × List Nat × Nat × Nat) := [s20Fact]
def s83Wit := unpackWitnesses s83Stk []
def s83Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s83Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s83States := dagTrace s83Mask s83Stk 3 s83Data
def s83Check := dagCheckNode s83Mask s83Goal none (dagKnownCloses s83Goal s83Cuts) 0 s83States #[] s83Links (0, 0) (fun _ => [])
def s83RootAt (token : Nat) : Bool :=
  let s := rootState s83Stk 3 token
  !dagAllowedRoot s83Wit s.2.1 || dagLocal s83Mask s83Goal none (dagKnownCloses s83Goal s83Cuts) s ||
  dagRef 0 s83States #[] s83Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83RBlock0 : treeBlock 0 64 s83RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Stock : Lower s83Mask s83Stk s83Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s83Stk; decide +kernel) (by decide +kernel)
    (show Known s83Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s20Stock) (by decide +kernel) s83RBlock0 rfl
def s84Mask : Nat := 0x15056a0
abbrev s84Goal : Nat := sGoal &&& s84Mask
abbrev s84Stk : List Nat := projectDAGStock s84Mask sBase [1, 2, 4, 6, 8, 9]
def s84Fact : (Nat × List Nat × Nat × Nat) := (s84Mask, s84Stk, 5, s84Goal)
def s84Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s10Fact, s13Fact]
def s84Wit := unpackWitnesses s84Stk []
def s84Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s84Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s84States := dagTrace s84Mask s84Stk 4 s84Data
def s84Check := dagCheckNode s84Mask s84Goal none (dagKnownCloses s84Goal s84Cuts) 0 s84States #[] s84Links (0, 0) (fun _ => [])
def s84RootAt (token : Nat) : Bool :=
  let s := rootState s84Stk 4 token
  !dagAllowedRoot s84Wit s.2.1 || dagLocal s84Mask s84Goal none (dagKnownCloses s84Goal s84Cuts) s ||
  dagRef 0 s84States #[] s84Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84RBlock0 : treeBlock 0 64 s84RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Stock : Lower s84Mask s84Stk s84Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s84Stk; decide +kernel) (by decide +kernel)
    (show Known s84Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s13Stock) s10Stock) s6Stock) (by decide +kernel) s84RBlock0 rfl
def s85Mask : Nat := 0x1605ac0
abbrev s85Goal : Nat := sGoal &&& s85Mask
abbrev s85Stk : List Nat := projectDAGStock s85Mask sBase [1, 2, 5, 6, 8, 9]
def s85Fact : (Nat × List Nat × Nat × Nat) := (s85Mask, s85Stk, 5, s85Goal)
def s85Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact, s11Fact, s13Fact]
def s85Wit := unpackWitnesses s85Stk []
def s85Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s85Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s85States := dagTrace s85Mask s85Stk 4 s85Data
def s85Check := dagCheckNode s85Mask s85Goal none (dagKnownCloses s85Goal s85Cuts) 0 s85States #[] s85Links (0, 0) (fun _ => [])
def s85RootAt (token : Nat) : Bool :=
  let s := rootState s85Stk 4 token
  !dagAllowedRoot s85Wit s.2.1 || dagLocal s85Mask s85Goal none (dagKnownCloses s85Goal s85Cuts) s ||
  dagRef 0 s85States #[] s85Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RBlock0 : treeBlock 0 64 s85RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85Stock : Lower s85Mask s85Stk s85Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s85Stk; decide +kernel) (by decide +kernel)
    (show Known s85Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s13Stock) s11Stock) s7Stock) (by decide +kernel) s85RBlock0 rfl
def s86Mask : Nat := 0xb58160
abbrev s86Goal : Nat := sGoal &&& s86Mask
abbrev s86Stk : List Nat := projectDAGStock s86Mask sBase [1, 3, 4, 5, 7, 9]
def s86Fact : (Nat × List Nat × Nat × Nat) := (s86Mask, s86Stk, 4, s86Goal)
def s86Cuts : List (Nat × List Nat × Nat × Nat) := [s19Fact]
def s86Wit := unpackWitnesses s86Stk []
def s86Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s86Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s86States := dagTrace s86Mask s86Stk 3 s86Data
def s86Check := dagCheckNode s86Mask s86Goal none (dagKnownCloses s86Goal s86Cuts) 0 s86States #[] s86Links (0, 0) (fun _ => [])
def s86RootAt (token : Nat) : Bool :=
  let s := rootState s86Stk 3 token
  !dagAllowedRoot s86Wit s.2.1 || dagLocal s86Mask s86Goal none (dagKnownCloses s86Goal s86Cuts) s ||
  dagRef 0 s86States #[] s86Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86RBlock0 : treeBlock 0 64 s86RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86Stock : Lower s86Mask s86Stk s86Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s86Stk; decide +kernel) (by decide +kernel)
    (show Known s86Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s19Stock) (by decide +kernel) s86RBlock0 rfl
def s87Mask : Nat := 0x1398260
abbrev s87Goal : Nat := sGoal &&& s87Mask
abbrev s87Stk : List Nat := projectDAGStock s87Mask sBase [1, 3, 4, 5, 8, 9]
def s87Fact : (Nat × List Nat × Nat × Nat) := (s87Mask, s87Stk, 4, s87Goal)
def s87Cuts : List (Nat × List Nat × Nat × Nat) := [s20Fact]
def s87Wit := unpackWitnesses s87Stk []
def s87Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s87Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s87States := dagTrace s87Mask s87Stk 3 s87Data
def s87Check := dagCheckNode s87Mask s87Goal none (dagKnownCloses s87Goal s87Cuts) 0 s87States #[] s87Links (0, 0) (fun _ => [])
def s87RootAt (token : Nat) : Bool :=
  let s := rootState s87Stk 3 token
  !dagAllowedRoot s87Wit s.2.1 || dagLocal s87Mask s87Goal none (dagKnownCloses s87Goal s87Cuts) s ||
  dagRef 0 s87States #[] s87Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87RBlock0 : treeBlock 0 64 s87RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87Stock : Lower s87Mask s87Stk s87Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s87Stk; decide +kernel) (by decide +kernel)
    (show Known s87Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s20Stock) (by decide +kernel) s87RBlock0 rfl
def s88Mask : Nat := 0x19c8320
abbrev s88Goal : Nat := sGoal &&& s88Mask
abbrev s88Stk : List Nat := projectDAGStock s88Mask sBase [1, 3, 4, 7, 8, 9]
def s88Fact : (Nat × List Nat × Nat × Nat) := (s88Mask, s88Stk, 5, s88Goal)
def s88Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact, s10Fact, s14Fact]
def s88Wit := unpackWitnesses s88Stk []
def s88Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s88Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s88States := dagTrace s88Mask s88Stk 4 s88Data
def s88Check := dagCheckNode s88Mask s88Goal none (dagKnownCloses s88Goal s88Cuts) 0 s88States #[] s88Links (0, 0) (fun _ => [])
def s88RootAt (token : Nat) : Bool :=
  let s := rootState s88Stk 4 token
  !dagAllowedRoot s88Wit s.2.1 || dagLocal s88Mask s88Goal none (dagKnownCloses s88Goal s88Cuts) s ||
  dagRef 0 s88States #[] s88Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88RBlock0 : treeBlock 0 64 s88RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88Stock : Lower s88Mask s88Stk s88Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s88Stk; decide +kernel) (by decide +kernel)
    (show Known s88Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s14Stock) s10Stock) s8Stock) (by decide +kernel) s88RBlock0 rfl
def s89Mask : Nat := 0x1ad0340
abbrev s89Goal : Nat := sGoal &&& s89Mask
abbrev s89Stk : List Nat := projectDAGStock s89Mask sBase [1, 3, 5, 7, 8, 9]
def s89Fact : (Nat × List Nat × Nat × Nat) := (s89Mask, s89Stk, 5, s89Goal)
def s89Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s11Fact, s14Fact]
def s89Wit := unpackWitnesses s89Stk []
def s89Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s89Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s89States := dagTrace s89Mask s89Stk 4 s89Data
def s89Check := dagCheckNode s89Mask s89Goal none (dagKnownCloses s89Goal s89Cuts) 0 s89States #[] s89Links (0, 0) (fun _ => [])
def s89RootAt (token : Nat) : Bool :=
  let s := rootState s89Stk 4 token
  !dagAllowedRoot s89Wit s.2.1 || dagLocal s89Mask s89Goal none (dagKnownCloses s89Goal s89Cuts) s ||
  dagRef 0 s89States #[] s89Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s89RBlock0 : treeBlock 0 64 s89RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s89Stock : Lower s89Mask s89Stk s89Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s89Stk; decide +kernel) (by decide +kernel)
    (show Known s89Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s14Stock) s11Stock) s9Stock) (by decide +kernel) s89RBlock0 rfl
def s90Mask : Nat := 0x1ce7000
abbrev s90Goal : Nat := sGoal &&& s90Mask
abbrev s90Stk : List Nat := projectDAGStock s90Mask sBase [2, 3, 6, 7, 8, 9]
def s90Fact : (Nat × List Nat × Nat × Nat) := (s90Mask, s90Stk, 5, s90Goal)
def s90Cuts : List (Nat × List Nat × Nat × Nat) := [s12Fact, s13Fact, s14Fact]
def s90Wit := unpackWitnesses s90Stk []
def s90Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s90Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s90States := dagTrace s90Mask s90Stk 4 s90Data
def s90Check := dagCheckNode s90Mask s90Goal none (dagKnownCloses s90Goal s90Cuts) 0 s90States #[] s90Links (0, 0) (fun _ => [])
def s90RootAt (token : Nat) : Bool :=
  let s := rootState s90Stk 4 token
  !dagAllowedRoot s90Wit s.2.1 || dagLocal s90Mask s90Goal none (dagKnownCloses s90Goal s90Cuts) s ||
  dagRef 0 s90States #[] s90Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90RBlock0 : treeBlock 0 64 s90RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90Stock : Lower s90Mask s90Stk s90Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s90Stk; decide +kernel) (by decide +kernel)
    (show Known s90Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s14Stock) s13Stock) s12Stock) (by decide +kernel) s90RBlock0 rfl
def s91Mask : Nat := 0x3def
abbrev s91Goal : Nat := sGoal &&& s91Mask
abbrev s91Stk : List Nat := projectDAGStock s91Mask sBase [0, 1, 4, 5, 6, 7, 2]
def s91Fact : (Nat × List Nat × Nat × Nat) := (s91Mask, s91Stk, 5, s91Goal)
def s91Cuts : List (Nat × List Nat × Nat × Nat) := [s51Fact, s52Fact, s54Fact, s27Fact, s33Fact]
def s91Wit := unpackWitnesses s91Stk []
def s91Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s91Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s91States := dagTrace s91Mask s91Stk 4 s91Data
def s91Check := dagCheckNode s91Mask s91Goal none (dagKnownCloses s91Goal s91Cuts) 0 s91States #[] s91Links (0, 0) (fun _ => [])
def s91RootAt (token : Nat) : Bool :=
  let s := rootState s91Stk 4 token
  !dagAllowedRoot s91Wit s.2.1 || dagLocal s91Mask s91Goal none (dagKnownCloses s91Goal s91Cuts) s ||
  dagRef 0 s91States #[] s91Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91RBlock0 : treeBlock 0 128 s91RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91Stock : Lower s91Mask s91Stk s91Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s91Stk; decide +kernel) (by decide +kernel)
    (show Known s91Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s33Stock) s27Stock) s54Stock) s52Stock) s51Stock) (by decide +kernel) s91RBlock0 rfl
def s92Mask : Nat := 0x5ef7
abbrev s92Goal : Nat := sGoal &&& s92Mask
abbrev s92Stk : List Nat := projectDAGStock s92Mask sBase [0, 1, 4, 5, 6, 8, 2]
def s92Fact : (Nat × List Nat × Nat × Nat) := (s92Mask, s92Stk, 5, s92Goal)
def s92Cuts : List (Nat × List Nat × Nat × Nat) := [s51Fact, s53Fact, s55Fact, s28Fact, s34Fact]
def s92Wit := unpackWitnesses s92Stk []
def s92Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s92Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s92States := dagTrace s92Mask s92Stk 4 s92Data
def s92Check := dagCheckNode s92Mask s92Goal none (dagKnownCloses s92Goal s92Cuts) 0 s92States #[] s92Links (0, 0) (fun _ => [])
def s92RootAt (token : Nat) : Bool :=
  let s := rootState s92Stk 4 token
  !dagAllowedRoot s92Wit s.2.1 || dagLocal s92Mask s92Goal none (dagKnownCloses s92Goal s92Cuts) s ||
  dagRef 0 s92States #[] s92Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92RBlock0 : treeBlock 0 128 s92RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92Stock : Lower s92Mask s92Stk s92Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s92Stk; decide +kernel) (by decide +kernel)
    (show Known s92Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s34Stock) s28Stock) s55Stock) s53Stock) s51Stock) (by decide +kernel) s92RBlock0 rfl
def s93Mask : Nat := 0x781ef
abbrev s93Goal : Nat := sGoal &&& s93Mask
abbrev s93Stk : List Nat := projectDAGStock s93Mask sBase [0, 1, 4, 5, 6, 7, 3]
def s93Fact : (Nat × List Nat × Nat × Nat) := (s93Mask, s93Stk, 5, s93Goal)
def s93Cuts : List (Nat × List Nat × Nat × Nat) := [s56Fact, s57Fact, s59Fact, s29Fact, s35Fact]
def s93Wit := unpackWitnesses s93Stk []
def s93Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s93Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s93States := dagTrace s93Mask s93Stk 4 s93Data
def s93Check := dagCheckNode s93Mask s93Goal none (dagKnownCloses s93Goal s93Cuts) 0 s93States #[] s93Links (0, 0) (fun _ => [])
def s93RootAt (token : Nat) : Bool :=
  let s := rootState s93Stk 4 token
  !dagAllowedRoot s93Wit s.2.1 || dagLocal s93Mask s93Goal none (dagKnownCloses s93Goal s93Cuts) s ||
  dagRef 0 s93States #[] s93Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s93RBlock0 : treeBlock 0 128 s93RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s93Stock : Lower s93Mask s93Stk s93Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s93Stk; decide +kernel) (by decide +kernel)
    (show Known s93Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s35Stock) s29Stock) s59Stock) s57Stock) s56Stock) (by decide +kernel) s93RBlock0 rfl
def s94Mask : Nat := 0xd837b
abbrev s94Goal : Nat := sGoal &&& s94Mask
abbrev s94Stk : List Nat := projectDAGStock s94Mask sBase [0, 1, 4, 5, 7, 8, 3]
def s94Fact : (Nat × List Nat × Nat × Nat) := (s94Mask, s94Stk, 5, s94Goal)
def s94Cuts : List (Nat × List Nat × Nat × Nat) := [s56Fact, s58Fact, s60Fact, s30Fact, s36Fact]
def s94Wit := unpackWitnesses s94Stk []
def s94Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s94Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s94States := dagTrace s94Mask s94Stk 4 s94Data
def s94Check := dagCheckNode s94Mask s94Goal none (dagKnownCloses s94Goal s94Cuts) 0 s94States #[] s94Links (0, 0) (fun _ => [])
def s94RootAt (token : Nat) : Bool :=
  let s := rootState s94Stk 4 token
  !dagAllowedRoot s94Wit s.2.1 || dagLocal s94Mask s94Goal none (dagKnownCloses s94Goal s94Cuts) s ||
  dagRef 0 s94States #[] s94Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s94RBlock0 : treeBlock 0 128 s94RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s94Stock : Lower s94Mask s94Stk s94Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s94Stk; decide +kernel) (by decide +kernel)
    (show Known s94Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s36Stock) s30Stock) s60Stock) s58Stock) s56Stock) (by decide +kernel) s94RBlock0 rfl
def s95Mask : Nat := 0x17002f7
abbrev s95Goal : Nat := sGoal &&& s95Mask
abbrev s95Stk : List Nat := projectDAGStock s95Mask sBase [0, 1, 4, 5, 6, 8, 9]
def s95Fact : (Nat × List Nat × Nat × Nat) := (s95Mask, s95Stk, 5, s95Goal)
def s95Cuts : List (Nat × List Nat × Nat × Nat) := [s61Fact, s62Fact, s64Fact, s31Fact, s37Fact]
def s95Wit := unpackWitnesses s95Stk []
def s95Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s95Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s95States := dagTrace s95Mask s95Stk 4 s95Data
def s95Check := dagCheckNode s95Mask s95Goal none (dagKnownCloses s95Goal s95Cuts) 0 s95States #[] s95Links (0, 0) (fun _ => [])
def s95RootAt (token : Nat) : Bool :=
  let s := rootState s95Stk 4 token
  !dagAllowedRoot s95Wit s.2.1 || dagLocal s95Mask s95Goal none (dagKnownCloses s95Goal s95Cuts) s ||
  dagRef 0 s95States #[] s95Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95RBlock0 : treeBlock 0 128 s95RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95Stock : Lower s95Mask s95Stk s95Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s95Stk; decide +kernel) (by decide +kernel)
    (show Known s95Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s37Stock) s31Stock) s64Stock) s62Stock) s61Stock) (by decide +kernel) s95RBlock0 rfl
def s96Mask : Nat := 0x1b0037b
abbrev s96Goal : Nat := sGoal &&& s96Mask
abbrev s96Stk : List Nat := projectDAGStock s96Mask sBase [0, 1, 4, 5, 7, 8, 9]
def s96Fact : (Nat × List Nat × Nat × Nat) := (s96Mask, s96Stk, 5, s96Goal)
def s96Cuts : List (Nat × List Nat × Nat × Nat) := [s61Fact, s63Fact, s65Fact, s32Fact, s38Fact]
def s96Wit := unpackWitnesses s96Stk []
def s96Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s96Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s96States := dagTrace s96Mask s96Stk 4 s96Data
def s96Check := dagCheckNode s96Mask s96Goal none (dagKnownCloses s96Goal s96Cuts) 0 s96States #[] s96Links (0, 0) (fun _ => [])
def s96RootAt (token : Nat) : Bool :=
  let s := rootState s96Stk 4 token
  !dagAllowedRoot s96Wit s.2.1 || dagLocal s96Mask s96Goal none (dagKnownCloses s96Goal s96Cuts) s ||
  dagRef 0 s96States #[] s96Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RBlock0 : treeBlock 0 128 s96RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96Stock : Lower s96Mask s96Stk s96Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s96Stk; decide +kernel) (by decide +kernel)
    (show Known s96Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s38Stock) s32Stock) s65Stock) s63Stock) s61Stock) (by decide +kernel) s96RBlock0 rfl
def s97Mask : Nat := 0x7bc0f
abbrev s97Goal : Nat := sGoal &&& s97Mask
abbrev s97Stk : List Nat := projectDAGStock s97Mask sBase [0, 2, 4, 5, 6, 7, 3]
def s97Fact : (Nat × List Nat × Nat × Nat) := (s97Mask, s97Stk, 6, s97Goal)
def s97Cuts : List (Nat × List Nat × Nat × Nat) := [s68Fact, s69Fact, s15Fact, s16Fact]
def s97Wit := unpackWitnesses s97Stk []
def s97Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s97Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s97States := dagTrace s97Mask s97Stk 5 s97Data
def s97Check := dagCheckNode s97Mask s97Goal none (dagKnownCloses s97Goal s97Cuts) 0 s97States #[] s97Links (0, 0) (fun _ => [])
def s97RootAt (token : Nat) : Bool :=
  let s := rootState s97Stk 5 token
  !dagAllowedRoot s97Wit s.2.1 || dagLocal s97Mask s97Goal none (dagKnownCloses s97Goal s97Cuts) s ||
  dagRef 0 s97States #[] s97Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97RBlock0 : treeBlock 0 128 s97RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97Stock : Lower s97Mask s97Stk s97Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s97Stk; decide +kernel) (by decide +kernel)
    (show Known s97Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s16Stock) s15Stock) s69Stock) s68Stock) (by decide +kernel) s97RBlock0 rfl
def s98Mask : Nat := 0x1705c17
abbrev s98Goal : Nat := sGoal &&& s98Mask
abbrev s98Stk : List Nat := projectDAGStock s98Mask sBase [0, 2, 4, 5, 6, 8, 9]
def s98Fact : (Nat × List Nat × Nat × Nat) := (s98Mask, s98Stk, 6, s98Goal)
def s98Cuts : List (Nat × List Nat × Nat × Nat) := [s72Fact, s73Fact, s15Fact, s17Fact]
def s98Wit := unpackWitnesses s98Stk []
def s98Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s98Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s98States := dagTrace s98Mask s98Stk 5 s98Data
def s98Check := dagCheckNode s98Mask s98Goal none (dagKnownCloses s98Goal s98Cuts) 0 s98States #[] s98Links (0, 0) (fun _ => [])
def s98RootAt (token : Nat) : Bool :=
  let s := rootState s98Stk 5 token
  !dagAllowedRoot s98Wit s.2.1 || dagLocal s98Mask s98Goal none (dagKnownCloses s98Goal s98Cuts) s ||
  dagRef 0 s98States #[] s98Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s98RBlock0 : treeBlock 0 128 s98RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s98Stock : Lower s98Mask s98Stk s98Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s98Stk; decide +kernel) (by decide +kernel)
    (show Known s98Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s17Stock) s15Stock) s73Stock) s72Stock) (by decide +kernel) s98RBlock0 rfl
def s99Mask : Nat := 0x1bd801b
abbrev s99Goal : Nat := sGoal &&& s99Mask
abbrev s99Stk : List Nat := projectDAGStock s99Mask sBase [0, 3, 4, 5, 7, 8, 9]
def s99Fact : (Nat × List Nat × Nat × Nat) := (s99Mask, s99Stk, 6, s99Goal)
def s99Cuts : List (Nat × List Nat × Nat × Nat) := [s76Fact, s77Fact, s16Fact, s17Fact]
def s99Wit := unpackWitnesses s99Stk []
def s99Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s99Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s99States := dagTrace s99Mask s99Stk 5 s99Data
def s99Check := dagCheckNode s99Mask s99Goal none (dagKnownCloses s99Goal s99Cuts) 0 s99States #[] s99Links (0, 0) (fun _ => [])
def s99RootAt (token : Nat) : Bool :=
  let s := rootState s99Stk 5 token
  !dagAllowedRoot s99Wit s.2.1 || dagLocal s99Mask s99Goal none (dagKnownCloses s99Goal s99Cuts) s ||
  dagRef 0 s99States #[] s99Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s99RBlock0 : treeBlock 0 128 s99RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s99Stock : Lower s99Mask s99Stk s99Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s99Stk; decide +kernel) (by decide +kernel)
    (show Known s99Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s17Stock) s16Stock) s77Stock) s76Stock) (by decide +kernel) s99RBlock0 rfl
def s100Mask : Nat := 0x7bde0
abbrev s100Goal : Nat := sGoal &&& s100Mask
abbrev s100Stk : List Nat := projectDAGStock s100Mask sBase [1, 2, 4, 5, 6, 7, 3]
def s100Fact : (Nat × List Nat × Nat × Nat) := (s100Mask, s100Stk, 6, s100Goal)
def s100Cuts : List (Nat × List Nat × Nat × Nat) := [s80Fact, s81Fact, s18Fact, s19Fact]
def s100Wit := unpackWitnesses s100Stk []
def s100Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s100Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s100States := dagTrace s100Mask s100Stk 5 s100Data
def s100Check := dagCheckNode s100Mask s100Goal none (dagKnownCloses s100Goal s100Cuts) 0 s100States #[] s100Links (0, 0) (fun _ => [])
def s100RootAt (token : Nat) : Bool :=
  let s := rootState s100Stk 5 token
  !dagAllowedRoot s100Wit s.2.1 || dagLocal s100Mask s100Goal none (dagKnownCloses s100Goal s100Cuts) s ||
  dagRef 0 s100States #[] s100Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s100RBlock0 : treeBlock 0 128 s100RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s100Stock : Lower s100Mask s100Stk s100Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s100Stk; decide +kernel) (by decide +kernel)
    (show Known s100Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s19Stock) s18Stock) s81Stock) s80Stock) (by decide +kernel) s100RBlock0 rfl
def s101Mask : Nat := 0x1705ee0
abbrev s101Goal : Nat := sGoal &&& s101Mask
abbrev s101Stk : List Nat := projectDAGStock s101Mask sBase [1, 2, 4, 5, 6, 8, 9]
def s101Fact : (Nat × List Nat × Nat × Nat) := (s101Mask, s101Stk, 6, s101Goal)
def s101Cuts : List (Nat × List Nat × Nat × Nat) := [s84Fact, s85Fact, s18Fact, s20Fact]
def s101Wit := unpackWitnesses s101Stk []
def s101Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s101Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s101States := dagTrace s101Mask s101Stk 5 s101Data
def s101Check := dagCheckNode s101Mask s101Goal none (dagKnownCloses s101Goal s101Cuts) 0 s101States #[] s101Links (0, 0) (fun _ => [])
def s101RootAt (token : Nat) : Bool :=
  let s := rootState s101Stk 5 token
  !dagAllowedRoot s101Wit s.2.1 || dagLocal s101Mask s101Goal none (dagKnownCloses s101Goal s101Cuts) s ||
  dagRef 0 s101States #[] s101Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s101RBlock0 : treeBlock 0 128 s101RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s101Stock : Lower s101Mask s101Stk s101Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s101Stk; decide +kernel) (by decide +kernel)
    (show Known s101Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s20Stock) s18Stock) s85Stock) s84Stock) (by decide +kernel) s101RBlock0 rfl
def s102Mask : Nat := 0x1bd8360
abbrev s102Goal : Nat := sGoal &&& s102Mask
abbrev s102Stk : List Nat := projectDAGStock s102Mask sBase [1, 3, 4, 5, 7, 8, 9]
def s102Fact : (Nat × List Nat × Nat × Nat) := (s102Mask, s102Stk, 6, s102Goal)
def s102Cuts : List (Nat × List Nat × Nat × Nat) := [s88Fact, s89Fact, s19Fact, s20Fact]
def s102Wit := unpackWitnesses s102Stk []
def s102Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s102Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s102States := dagTrace s102Mask s102Stk 5 s102Data
def s102Check := dagCheckNode s102Mask s102Goal none (dagKnownCloses s102Goal s102Cuts) 0 s102States #[] s102Links (0, 0) (fun _ => [])
def s102RootAt (token : Nat) : Bool :=
  let s := rootState s102Stk 5 token
  !dagAllowedRoot s102Wit s.2.1 || dagLocal s102Mask s102Goal none (dagKnownCloses s102Goal s102Cuts) s ||
  dagRef 0 s102States #[] s102Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s102RBlock0 : treeBlock 0 128 s102RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s102Stock : Lower s102Mask s102Stk s102Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s102Stk; decide +kernel) (by decide +kernel)
    (show Known s102Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s20Stock) s19Stock) s89Stock) s88Stock) (by decide +kernel) s102RBlock0 rfl
def s103Mask : Nat := 0x39ce7
abbrev s103Goal : Nat := sGoal &&& s103Mask
abbrev s103Stk : List Nat := projectDAGStock s103Mask sBase [0, 1, 2, 4, 5, 6, 3]
def s103Fact : (Nat × List Nat × Nat × Nat) := (s103Mask, s103Stk, 5, s103Goal)
def s103Cuts : List (Nat × List Nat × Nat × Nat) := [s51Fact, s66Fact, s78Fact, s39Fact, s41Fact]
def s103Wit := unpackWitnesses s103Stk []
def s103Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s103Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s103States := dagTrace s103Mask s103Stk 4 s103Data
def s103Check := dagCheckNode s103Mask s103Goal none (dagKnownCloses s103Goal s103Cuts) 0 s103States #[] s103Links (0, 0) (fun _ => [])
def s103RootAt (token : Nat) : Bool :=
  let s := rootState s103Stk 4 token
  !dagAllowedRoot s103Wit s.2.1 || dagLocal s103Mask s103Goal none (dagKnownCloses s103Goal s103Cuts) s ||
  dagRef 0 s103States #[] s103Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103RBlock0 : treeBlock 0 128 s103RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103Stock : Lower s103Mask s103Stk s103Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s103Stk; decide +kernel) (by decide +kernel)
    (show Known s103Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s41Stock) s39Stock) s78Stock) s66Stock) s51Stock) (by decide +kernel) s103RBlock0 rfl
def s104Mask : Nat := 0x5ad6b
abbrev s104Goal : Nat := sGoal &&& s104Mask
abbrev s104Stk : List Nat := projectDAGStock s104Mask sBase [0, 1, 2, 4, 5, 7, 3]
def s104Fact : (Nat × List Nat × Nat × Nat) := (s104Mask, s104Stk, 5, s104Goal)
def s104Cuts : List (Nat × List Nat × Nat × Nat) := [s56Fact, s67Fact, s79Fact, s40Fact, s42Fact]
def s104Wit := unpackWitnesses s104Stk []
def s104Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s104Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s104States := dagTrace s104Mask s104Stk 4 s104Data
def s104Check := dagCheckNode s104Mask s104Goal none (dagKnownCloses s104Goal s104Cuts) 0 s104States #[] s104Links (0, 0) (fun _ => [])
def s104RootAt (token : Nat) : Bool :=
  let s := rootState s104Stk 4 token
  !dagAllowedRoot s104Wit s.2.1 || dagLocal s104Mask s104Goal none (dagKnownCloses s104Goal s104Cuts) s ||
  dagRef 0 s104States #[] s104Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s104RBlock0 : treeBlock 0 128 s104RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s104Stock : Lower s104Mask s104Stk s104Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s104Stk; decide +kernel) (by decide +kernel)
    (show Known s104Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s42Stock) s40Stock) s79Stock) s67Stock) s56Stock) (by decide +kernel) s104RBlock0 rfl
def s105Mask : Nat := 0x6b5ad
abbrev s105Goal : Nat := sGoal &&& s105Mask
abbrev s105Stk : List Nat := projectDAGStock s105Mask sBase [0, 1, 2, 4, 6, 7, 3]
def s105Fact : (Nat × List Nat × Nat × Nat) := (s105Mask, s105Stk, 6, s105Goal)
def s105Cuts : List (Nat × List Nat × Nat × Nat) := [s68Fact, s80Fact, s21Fact, s23Fact]
def s105Wit := unpackWitnesses s105Stk []
def s105Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s105Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s105States := dagTrace s105Mask s105Stk 5 s105Data
def s105Check := dagCheckNode s105Mask s105Goal none (dagKnownCloses s105Goal s105Cuts) 0 s105States #[] s105Links (0, 0) (fun _ => [])
def s105RootAt (token : Nat) : Bool :=
  let s := rootState s105Stk 5 token
  !dagAllowedRoot s105Wit s.2.1 || dagLocal s105Mask s105Goal none (dagKnownCloses s105Goal s105Cuts) s ||
  dagRef 0 s105States #[] s105Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RBlock0 : treeBlock 0 128 s105RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105Stock : Lower s105Mask s105Stk s105Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s105Stk; decide +kernel) (by decide +kernel)
    (show Known s105Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s23Stock) s21Stock) s80Stock) s68Stock) (by decide +kernel) s105RBlock0 rfl
def s106Mask : Nat := 0x739ce
abbrev s106Goal : Nat := sGoal &&& s106Mask
abbrev s106Stk : List Nat := projectDAGStock s106Mask sBase [0, 1, 2, 5, 6, 7, 3]
def s106Fact : (Nat × List Nat × Nat × Nat) := (s106Mask, s106Stk, 6, s106Goal)
def s106Cuts : List (Nat × List Nat × Nat × Nat) := [s69Fact, s81Fact, s22Fact, s24Fact]
def s106Wit := unpackWitnesses s106Stk []
def s106Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s106Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s106States := dagTrace s106Mask s106Stk 5 s106Data
def s106Check := dagCheckNode s106Mask s106Goal none (dagKnownCloses s106Goal s106Cuts) 0 s106States #[] s106Links (0, 0) (fun _ => [])
def s106RootAt (token : Nat) : Bool :=
  let s := rootState s106Stk 5 token
  !dagAllowedRoot s106Wit s.2.1 || dagLocal s106Mask s106Goal none (dagKnownCloses s106Goal s106Cuts) s ||
  dagRef 0 s106States #[] s106Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s106RBlock0 : treeBlock 0 128 s106RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s106Stock : Lower s106Mask s106Stk s106Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s106Stk; decide +kernel) (by decide +kernel)
    (show Known s106Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s24Stock) s22Stock) s81Stock) s69Stock) (by decide +kernel) s106RBlock0 rfl
def s107Mask : Nat := 0x701ce7
abbrev s107Goal : Nat := sGoal &&& s107Mask
abbrev s107Stk : List Nat := projectDAGStock s107Mask sBase [0, 1, 2, 4, 5, 6, 9]
def s107Fact : (Nat × List Nat × Nat × Nat) := (s107Mask, s107Stk, 5, s107Goal)
def s107Cuts : List (Nat × List Nat × Nat × Nat) := [s51Fact, s70Fact, s82Fact, s43Fact, s45Fact]
def s107Wit := unpackWitnesses s107Stk []
def s107Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s107Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s107States := dagTrace s107Mask s107Stk 4 s107Data
def s107Check := dagCheckNode s107Mask s107Goal none (dagKnownCloses s107Goal s107Cuts) 0 s107States #[] s107Links (0, 0) (fun _ => [])
def s107RootAt (token : Nat) : Bool :=
  let s := rootState s107Stk 4 token
  !dagAllowedRoot s107Wit s.2.1 || dagLocal s107Mask s107Goal none (dagKnownCloses s107Goal s107Cuts) s ||
  dagRef 0 s107States #[] s107Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107RBlock0 : treeBlock 0 128 s107RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107Stock : Lower s107Mask s107Stk s107Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s107Stk; decide +kernel) (by decide +kernel)
    (show Known s107Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s45Stock) s43Stock) s82Stock) s70Stock) s51Stock) (by decide +kernel) s107RBlock0 rfl
def s108Mask : Nat := 0x1304e73
abbrev s108Goal : Nat := sGoal &&& s108Mask
abbrev s108Stk : List Nat := projectDAGStock s108Mask sBase [0, 1, 2, 4, 5, 8, 9]
def s108Fact : (Nat × List Nat × Nat × Nat) := (s108Mask, s108Stk, 5, s108Goal)
def s108Cuts : List (Nat × List Nat × Nat × Nat) := [s61Fact, s71Fact, s83Fact, s44Fact, s46Fact]
def s108Wit := unpackWitnesses s108Stk []
def s108Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s108Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s108States := dagTrace s108Mask s108Stk 4 s108Data
def s108Check := dagCheckNode s108Mask s108Goal none (dagKnownCloses s108Goal s108Cuts) 0 s108States #[] s108Links (0, 0) (fun _ => [])
def s108RootAt (token : Nat) : Bool :=
  let s := rootState s108Stk 4 token
  !dagAllowedRoot s108Wit s.2.1 || dagLocal s108Mask s108Goal none (dagKnownCloses s108Goal s108Cuts) s ||
  dagRef 0 s108States #[] s108Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RBlock0 : treeBlock 0 128 s108RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108Stock : Lower s108Mask s108Stk s108Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s108Stk; decide +kernel) (by decide +kernel)
    (show Known s108Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s46Stock) s44Stock) s83Stock) s71Stock) s61Stock) (by decide +kernel) s108RBlock0 rfl
def s109Mask : Nat := 0x15056b5
abbrev s109Goal : Nat := sGoal &&& s109Mask
abbrev s109Stk : List Nat := projectDAGStock s109Mask sBase [0, 1, 2, 4, 6, 8, 9]
def s109Fact : (Nat × List Nat × Nat × Nat) := (s109Mask, s109Stk, 6, s109Goal)
def s109Cuts : List (Nat × List Nat × Nat × Nat) := [s72Fact, s84Fact, s21Fact, s25Fact]
def s109Wit := unpackWitnesses s109Stk []
def s109Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s109Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s109States := dagTrace s109Mask s109Stk 5 s109Data
def s109Check := dagCheckNode s109Mask s109Goal none (dagKnownCloses s109Goal s109Cuts) 0 s109States #[] s109Links (0, 0) (fun _ => [])
def s109RootAt (token : Nat) : Bool :=
  let s := rootState s109Stk 5 token
  !dagAllowedRoot s109Wit s.2.1 || dagLocal s109Mask s109Goal none (dagKnownCloses s109Goal s109Cuts) s ||
  dagRef 0 s109States #[] s109Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s109RBlock0 : treeBlock 0 128 s109RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s109Stock : Lower s109Mask s109Stk s109Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s109Stk; decide +kernel) (by decide +kernel)
    (show Known s109Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s25Stock) s21Stock) s84Stock) s72Stock) (by decide +kernel) s109RBlock0 rfl
def s110Mask : Nat := 0x1605ad6
abbrev s110Goal : Nat := sGoal &&& s110Mask
abbrev s110Stk : List Nat := projectDAGStock s110Mask sBase [0, 1, 2, 5, 6, 8, 9]
def s110Fact : (Nat × List Nat × Nat × Nat) := (s110Mask, s110Stk, 6, s110Goal)
def s110Cuts : List (Nat × List Nat × Nat × Nat) := [s73Fact, s85Fact, s22Fact, s26Fact]
def s110Wit := unpackWitnesses s110Stk []
def s110Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s110Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s110States := dagTrace s110Mask s110Stk 5 s110Data
def s110Check := dagCheckNode s110Mask s110Goal none (dagKnownCloses s110Goal s110Cuts) 0 s110States #[] s110Links (0, 0) (fun _ => [])
def s110RootAt (token : Nat) : Bool :=
  let s := rootState s110Stk 5 token
  !dagAllowedRoot s110Wit s.2.1 || dagLocal s110Mask s110Goal none (dagKnownCloses s110Goal s110Cuts) s ||
  dagRef 0 s110States #[] s110Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s110RBlock0 : treeBlock 0 128 s110RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s110Stock : Lower s110Mask s110Stk s110Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s110Stk; decide +kernel) (by decide +kernel)
    (show Known s110Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s26Stock) s22Stock) s85Stock) s73Stock) (by decide +kernel) s110RBlock0 rfl
def s111Mask : Nat := 0xb5816b
abbrev s111Goal : Nat := sGoal &&& s111Mask
abbrev s111Stk : List Nat := projectDAGStock s111Mask sBase [0, 1, 3, 4, 5, 7, 9]
def s111Fact : (Nat × List Nat × Nat × Nat) := (s111Mask, s111Stk, 5, s111Goal)
def s111Cuts : List (Nat × List Nat × Nat × Nat) := [s56Fact, s74Fact, s86Fact, s47Fact, s49Fact]
def s111Wit := unpackWitnesses s111Stk []
def s111Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s111Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s111States := dagTrace s111Mask s111Stk 4 s111Data
def s111Check := dagCheckNode s111Mask s111Goal none (dagKnownCloses s111Goal s111Cuts) 0 s111States #[] s111Links (0, 0) (fun _ => [])
def s111RootAt (token : Nat) : Bool :=
  let s := rootState s111Stk 4 token
  !dagAllowedRoot s111Wit s.2.1 || dagLocal s111Mask s111Goal none (dagKnownCloses s111Goal s111Cuts) s ||
  dagRef 0 s111States #[] s111Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s111RBlock0 : treeBlock 0 128 s111RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s111Stock : Lower s111Mask s111Stk s111Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s111Stk; decide +kernel) (by decide +kernel)
    (show Known s111Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s49Stock) s47Stock) s86Stock) s74Stock) s56Stock) (by decide +kernel) s111RBlock0 rfl
def s112Mask : Nat := 0x1398273
abbrev s112Goal : Nat := sGoal &&& s112Mask
abbrev s112Stk : List Nat := projectDAGStock s112Mask sBase [0, 1, 3, 4, 5, 8, 9]
def s112Fact : (Nat × List Nat × Nat × Nat) := (s112Mask, s112Stk, 5, s112Goal)
def s112Cuts : List (Nat × List Nat × Nat × Nat) := [s61Fact, s75Fact, s87Fact, s48Fact, s50Fact]
def s112Wit := unpackWitnesses s112Stk []
def s112Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s112Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s112States := dagTrace s112Mask s112Stk 4 s112Data
def s112Check := dagCheckNode s112Mask s112Goal none (dagKnownCloses s112Goal s112Cuts) 0 s112States #[] s112Links (0, 0) (fun _ => [])
def s112RootAt (token : Nat) : Bool :=
  let s := rootState s112Stk 4 token
  !dagAllowedRoot s112Wit s.2.1 || dagLocal s112Mask s112Goal none (dagKnownCloses s112Goal s112Cuts) s ||
  dagRef 0 s112States #[] s112Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s112RBlock0 : treeBlock 0 128 s112RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s112Stock : Lower s112Mask s112Stk s112Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s112Stk; decide +kernel) (by decide +kernel)
    (show Known s112Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s50Stock) s48Stock) s87Stock) s75Stock) s61Stock) (by decide +kernel) s112RBlock0 rfl
def s113Mask : Nat := 0x19c8339
abbrev s113Goal : Nat := sGoal &&& s113Mask
abbrev s113Stk : List Nat := projectDAGStock s113Mask sBase [0, 1, 3, 4, 7, 8, 9]
def s113Fact : (Nat × List Nat × Nat × Nat) := (s113Mask, s113Stk, 6, s113Goal)
def s113Cuts : List (Nat × List Nat × Nat × Nat) := [s76Fact, s88Fact, s23Fact, s25Fact]
def s113Wit := unpackWitnesses s113Stk []
def s113Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s113Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s113States := dagTrace s113Mask s113Stk 5 s113Data
def s113Check := dagCheckNode s113Mask s113Goal none (dagKnownCloses s113Goal s113Cuts) 0 s113States #[] s113Links (0, 0) (fun _ => [])
def s113RootAt (token : Nat) : Bool :=
  let s := rootState s113Stk 5 token
  !dagAllowedRoot s113Wit s.2.1 || dagLocal s113Mask s113Goal none (dagKnownCloses s113Goal s113Cuts) s ||
  dagRef 0 s113States #[] s113Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s113RBlock0 : treeBlock 0 128 s113RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s113Stock : Lower s113Mask s113Stk s113Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s113Stk; decide +kernel) (by decide +kernel)
    (show Known s113Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s25Stock) s23Stock) s88Stock) s76Stock) (by decide +kernel) s113RBlock0 rfl
def s114Mask : Nat := 0x1ad035a
abbrev s114Goal : Nat := sGoal &&& s114Mask
abbrev s114Stk : List Nat := projectDAGStock s114Mask sBase [0, 1, 3, 5, 7, 8, 9]
def s114Fact : (Nat × List Nat × Nat × Nat) := (s114Mask, s114Stk, 6, s114Goal)
def s114Cuts : List (Nat × List Nat × Nat × Nat) := [s77Fact, s89Fact, s24Fact, s26Fact]
def s114Wit := unpackWitnesses s114Stk []
def s114Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s114Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s114States := dagTrace s114Mask s114Stk 5 s114Data
def s114Check := dagCheckNode s114Mask s114Goal none (dagKnownCloses s114Goal s114Cuts) 0 s114States #[] s114Links (0, 0) (fun _ => [])
def s114RootAt (token : Nat) : Bool :=
  let s := rootState s114Stk 5 token
  !dagAllowedRoot s114Wit s.2.1 || dagLocal s114Mask s114Goal none (dagKnownCloses s114Goal s114Cuts) s ||
  dagRef 0 s114States #[] s114Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s114RBlock0 : treeBlock 0 128 s114RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s114Stock : Lower s114Mask s114Stk s114Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s114Stk; decide +kernel) (by decide +kernel)
    (show Known s114Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s26Stock) s24Stock) s89Stock) s77Stock) (by decide +kernel) s114RBlock0 rfl
def s115Mask : Nat := 0xffc1f
abbrev s115Goal : Nat := sGoal &&& s115Mask
abbrev s115Stk : List Nat := projectDAGStock s115Mask sBase [0, 2, 4, 5, 6, 7, 8, 3]
def s115Fact : (Nat × List Nat × Nat × Nat) := (s115Mask, s115Stk, 6, s115Goal)
def s115Cuts : List (Nat × List Nat × Nat × Nat) := [s97Fact]
def s115Wit := unpackWitnesses s115Stk []
def s115Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s115Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s115States := dagTrace s115Mask s115Stk 5 s115Data
def s115Check := dagCheckNode s115Mask s115Goal none (dagKnownCloses s115Goal s115Cuts) 0 s115States #[] s115Links (0, 0) (fun _ => [])
def s115RootAt (token : Nat) : Bool :=
  let s := rootState s115Stk 5 token
  !dagAllowedRoot s115Wit s.2.1 || dagLocal s115Mask s115Goal none (dagKnownCloses s115Goal s115Cuts) s ||
  dagRef 0 s115States #[] s115Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s115RBlock0 : treeBlock 0 256 s115RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s115Stock : Lower s115Mask s115Stk s115Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s115Stk; decide +kernel) (by decide +kernel)
    (show Known s115Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s97Stock) (by decide +kernel) s115RBlock0 rfl
def s116Mask : Nat := 0x1f07c1f
abbrev s116Goal : Nat := sGoal &&& s116Mask
abbrev s116Stk : List Nat := projectDAGStock s116Mask sBase [0, 2, 4, 5, 6, 7, 8, 9]
def s116Fact : (Nat × List Nat × Nat × Nat) := (s116Mask, s116Stk, 6, s116Goal)
def s116Cuts : List (Nat × List Nat × Nat × Nat) := [s98Fact]
def s116Wit := unpackWitnesses s116Stk []
def s116Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s116Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s116States := dagTrace s116Mask s116Stk 5 s116Data
def s116Check := dagCheckNode s116Mask s116Goal none (dagKnownCloses s116Goal s116Cuts) 0 s116States #[] s116Links (0, 0) (fun _ => [])
def s116RootAt (token : Nat) : Bool :=
  let s := rootState s116Stk 5 token
  !dagAllowedRoot s116Wit s.2.1 || dagLocal s116Mask s116Goal none (dagKnownCloses s116Goal s116Cuts) s ||
  dagRef 0 s116States #[] s116Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116RBlock0 : treeBlock 0 256 s116RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116Stock : Lower s116Mask s116Stk s116Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s116Stk; decide +kernel) (by decide +kernel)
    (show Known s116Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s98Stock) (by decide +kernel) s116RBlock0 rfl
def s117Mask : Nat := 0x1ff801f
abbrev s117Goal : Nat := sGoal &&& s117Mask
abbrev s117Stk : List Nat := projectDAGStock s117Mask sBase [0, 3, 4, 5, 6, 7, 8, 9]
def s117Fact : (Nat × List Nat × Nat × Nat) := (s117Mask, s117Stk, 6, s117Goal)
def s117Cuts : List (Nat × List Nat × Nat × Nat) := [s99Fact]
def s117Wit := unpackWitnesses s117Stk []
def s117Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s117Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s117States := dagTrace s117Mask s117Stk 5 s117Data
def s117Check := dagCheckNode s117Mask s117Goal none (dagKnownCloses s117Goal s117Cuts) 0 s117States #[] s117Links (0, 0) (fun _ => [])
def s117RootAt (token : Nat) : Bool :=
  let s := rootState s117Stk 5 token
  !dagAllowedRoot s117Wit s.2.1 || dagLocal s117Mask s117Goal none (dagKnownCloses s117Goal s117Cuts) s ||
  dagRef 0 s117States #[] s117Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s117RBlock0 : treeBlock 0 256 s117RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s117Stock : Lower s117Mask s117Stk s117Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s117Stk; decide +kernel) (by decide +kernel)
    (show Known s117Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s99Stock) (by decide +kernel) s117RBlock0 rfl
def s118Mask : Nat := 0xfffe0
abbrev s118Goal : Nat := sGoal &&& s118Mask
abbrev s118Stk : List Nat := projectDAGStock s118Mask sBase [1, 2, 4, 5, 6, 7, 8, 3]
def s118Fact : (Nat × List Nat × Nat × Nat) := (s118Mask, s118Stk, 6, s118Goal)
def s118Cuts : List (Nat × List Nat × Nat × Nat) := [s100Fact]
def s118Wit := unpackWitnesses s118Stk []
def s118Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s118Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s118States := dagTrace s118Mask s118Stk 5 s118Data
def s118Check := dagCheckNode s118Mask s118Goal none (dagKnownCloses s118Goal s118Cuts) 0 s118States #[] s118Links (0, 0) (fun _ => [])
def s118RootAt (token : Nat) : Bool :=
  let s := rootState s118Stk 5 token
  !dagAllowedRoot s118Wit s.2.1 || dagLocal s118Mask s118Goal none (dagKnownCloses s118Goal s118Cuts) s ||
  dagRef 0 s118States #[] s118Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118RBlock0 : treeBlock 0 256 s118RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118Stock : Lower s118Mask s118Stk s118Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s118Stk; decide +kernel) (by decide +kernel)
    (show Known s118Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s100Stock) (by decide +kernel) s118RBlock0 rfl
def s119Mask : Nat := 0x1f07fe0
abbrev s119Goal : Nat := sGoal &&& s119Mask
abbrev s119Stk : List Nat := projectDAGStock s119Mask sBase [1, 2, 4, 5, 6, 7, 8, 9]
def s119Fact : (Nat × List Nat × Nat × Nat) := (s119Mask, s119Stk, 6, s119Goal)
def s119Cuts : List (Nat × List Nat × Nat × Nat) := [s101Fact]
def s119Wit := unpackWitnesses s119Stk []
def s119Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s119Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s119States := dagTrace s119Mask s119Stk 5 s119Data
def s119Check := dagCheckNode s119Mask s119Goal none (dagKnownCloses s119Goal s119Cuts) 0 s119States #[] s119Links (0, 0) (fun _ => [])
def s119RootAt (token : Nat) : Bool :=
  let s := rootState s119Stk 5 token
  !dagAllowedRoot s119Wit s.2.1 || dagLocal s119Mask s119Goal none (dagKnownCloses s119Goal s119Cuts) s ||
  dagRef 0 s119States #[] s119Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RBlock0 : treeBlock 0 256 s119RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119Stock : Lower s119Mask s119Stk s119Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s119Stk; decide +kernel) (by decide +kernel)
    (show Known s119Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s101Stock) (by decide +kernel) s119RBlock0 rfl
def s120Mask : Nat := 0x1ff83e0
abbrev s120Goal : Nat := sGoal &&& s120Mask
abbrev s120Stk : List Nat := projectDAGStock s120Mask sBase [1, 3, 4, 5, 6, 7, 8, 9]
def s120Fact : (Nat × List Nat × Nat × Nat) := (s120Mask, s120Stk, 6, s120Goal)
def s120Cuts : List (Nat × List Nat × Nat × Nat) := [s102Fact]
def s120Wit := unpackWitnesses s120Stk []
def s120Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s120Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s120States := dagTrace s120Mask s120Stk 5 s120Data
def s120Check := dagCheckNode s120Mask s120Goal none (dagKnownCloses s120Goal s120Cuts) 0 s120States #[] s120Links (0, 0) (fun _ => [])
def s120RootAt (token : Nat) : Bool :=
  let s := rootState s120Stk 5 token
  !dagAllowedRoot s120Wit s.2.1 || dagLocal s120Mask s120Goal none (dagKnownCloses s120Goal s120Cuts) s ||
  dagRef 0 s120States #[] s120Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s120RBlock0 : treeBlock 0 256 s120RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s120Stock : Lower s120Mask s120Stk s120Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s120Stk; decide +kernel) (by decide +kernel)
    (show Known s120Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s102Stock) (by decide +kernel) s120RBlock0 rfl
def s121Mask : Nat := 0xd6b5ad
abbrev s121Goal : Nat := sGoal &&& s121Mask
abbrev s121Stk : List Nat := projectDAGStock s121Mask sBase [0, 1, 2, 3, 4, 6, 7, 9]
def s121Fact : (Nat × List Nat × Nat × Nat) := (s121Mask, s121Stk, 6, s121Goal)
def s121Cuts : List (Nat × List Nat × Nat × Nat) := [s105Fact]
def s121Wit := unpackWitnesses s121Stk []
def s121Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s121Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s121States := dagTrace s121Mask s121Stk 5 s121Data
def s121Check := dagCheckNode s121Mask s121Goal none (dagKnownCloses s121Goal s121Cuts) 0 s121States #[] s121Links (0, 0) (fun _ => [])
def s121RootAt (token : Nat) : Bool :=
  let s := rootState s121Stk 5 token
  !dagAllowedRoot s121Wit s.2.1 || dagLocal s121Mask s121Goal none (dagKnownCloses s121Goal s121Cuts) s ||
  dagRef 0 s121States #[] s121Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s121RBlock0 : treeBlock 0 256 s121RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s121Stock : Lower s121Mask s121Stk s121Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s121Stk; decide +kernel) (by decide +kernel)
    (show Known s121Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s105Stock) (by decide +kernel) s121RBlock0 rfl
def s122Mask : Nat := 0x15ad6b5
abbrev s122Goal : Nat := sGoal &&& s122Mask
abbrev s122Stk : List Nat := projectDAGStock s122Mask sBase [0, 1, 2, 3, 4, 6, 8, 9]
def s122Fact : (Nat × List Nat × Nat × Nat) := (s122Mask, s122Stk, 6, s122Goal)
def s122Cuts : List (Nat × List Nat × Nat × Nat) := [s109Fact]
def s122Wit := unpackWitnesses s122Stk []
def s122Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s122Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s122States := dagTrace s122Mask s122Stk 5 s122Data
def s122Check := dagCheckNode s122Mask s122Goal none (dagKnownCloses s122Goal s122Cuts) 0 s122States #[] s122Links (0, 0) (fun _ => [])
def s122RootAt (token : Nat) : Bool :=
  let s := rootState s122Stk 5 token
  !dagAllowedRoot s122Wit s.2.1 || dagLocal s122Mask s122Goal none (dagKnownCloses s122Goal s122Cuts) s ||
  dagRef 0 s122States #[] s122Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s122RBlock0 : treeBlock 0 256 s122RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s122Stock : Lower s122Mask s122Stk s122Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s122Stk; decide +kernel) (by decide +kernel)
    (show Known s122Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s109Stock) (by decide +kernel) s122RBlock0 rfl
def s123Mask : Nat := 0x19ce739
abbrev s123Goal : Nat := sGoal &&& s123Mask
abbrev s123Stk : List Nat := projectDAGStock s123Mask sBase [0, 1, 2, 3, 4, 7, 8, 9]
def s123Fact : (Nat × List Nat × Nat × Nat) := (s123Mask, s123Stk, 6, s123Goal)
def s123Cuts : List (Nat × List Nat × Nat × Nat) := [s113Fact]
def s123Wit := unpackWitnesses s123Stk []
def s123Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s123Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s123States := dagTrace s123Mask s123Stk 5 s123Data
def s123Check := dagCheckNode s123Mask s123Goal none (dagKnownCloses s123Goal s123Cuts) 0 s123States #[] s123Links (0, 0) (fun _ => [])
def s123RootAt (token : Nat) : Bool :=
  let s := rootState s123Stk 5 token
  !dagAllowedRoot s123Wit s.2.1 || dagLocal s123Mask s123Goal none (dagKnownCloses s123Goal s123Cuts) s ||
  dagRef 0 s123States #[] s123Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s123RBlock0 : treeBlock 0 256 s123RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s123Stock : Lower s123Mask s123Stk s123Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s123Stk; decide +kernel) (by decide +kernel)
    (show Known s123Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s113Stock) (by decide +kernel) s123RBlock0 rfl
def s124Mask : Nat := 0xe739ce
abbrev s124Goal : Nat := sGoal &&& s124Mask
abbrev s124Stk : List Nat := projectDAGStock s124Mask sBase [0, 1, 2, 3, 5, 6, 7, 9]
def s124Fact : (Nat × List Nat × Nat × Nat) := (s124Mask, s124Stk, 6, s124Goal)
def s124Cuts : List (Nat × List Nat × Nat × Nat) := [s106Fact]
def s124Wit := unpackWitnesses s124Stk []
def s124Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s124Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s124States := dagTrace s124Mask s124Stk 5 s124Data
def s124Check := dagCheckNode s124Mask s124Goal none (dagKnownCloses s124Goal s124Cuts) 0 s124States #[] s124Links (0, 0) (fun _ => [])
def s124RootAt (token : Nat) : Bool :=
  let s := rootState s124Stk 5 token
  !dagAllowedRoot s124Wit s.2.1 || dagLocal s124Mask s124Goal none (dagKnownCloses s124Goal s124Cuts) s ||
  dagRef 0 s124States #[] s124Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s124RBlock0 : treeBlock 0 256 s124RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s124Stock : Lower s124Mask s124Stk s124Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s124Stk; decide +kernel) (by decide +kernel)
    (show Known s124Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s106Stock) (by decide +kernel) s124RBlock0 rfl
def s125Mask : Nat := 0x16b5ad6
abbrev s125Goal : Nat := sGoal &&& s125Mask
abbrev s125Stk : List Nat := projectDAGStock s125Mask sBase [0, 1, 2, 3, 5, 6, 8, 9]
def s125Fact : (Nat × List Nat × Nat × Nat) := (s125Mask, s125Stk, 6, s125Goal)
def s125Cuts : List (Nat × List Nat × Nat × Nat) := [s110Fact]
def s125Wit := unpackWitnesses s125Stk []
def s125Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s125Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s125States := dagTrace s125Mask s125Stk 5 s125Data
def s125Check := dagCheckNode s125Mask s125Goal none (dagKnownCloses s125Goal s125Cuts) 0 s125States #[] s125Links (0, 0) (fun _ => [])
def s125RootAt (token : Nat) : Bool :=
  let s := rootState s125Stk 5 token
  !dagAllowedRoot s125Wit s.2.1 || dagLocal s125Mask s125Goal none (dagKnownCloses s125Goal s125Cuts) s ||
  dagRef 0 s125States #[] s125Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s125RBlock0 : treeBlock 0 256 s125RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s125Stock : Lower s125Mask s125Stk s125Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s125Stk; decide +kernel) (by decide +kernel)
    (show Known s125Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s110Stock) (by decide +kernel) s125RBlock0 rfl
def s126Mask : Nat := 0x1ad6b5a
abbrev s126Goal : Nat := sGoal &&& s126Mask
abbrev s126Stk : List Nat := projectDAGStock s126Mask sBase [0, 1, 2, 3, 5, 7, 8, 9]
def s126Fact : (Nat × List Nat × Nat × Nat) := (s126Mask, s126Stk, 6, s126Goal)
def s126Cuts : List (Nat × List Nat × Nat × Nat) := [s114Fact]
def s126Wit := unpackWitnesses s126Stk []
def s126Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s126Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s126States := dagTrace s126Mask s126Stk 5 s126Data
def s126Check := dagCheckNode s126Mask s126Goal none (dagKnownCloses s126Goal s126Cuts) 0 s126States #[] s126Links (0, 0) (fun _ => [])
def s126RootAt (token : Nat) : Bool :=
  let s := rootState s126Stk 5 token
  !dagAllowedRoot s126Wit s.2.1 || dagLocal s126Mask s126Goal none (dagKnownCloses s126Goal s126Cuts) s ||
  dagRef 0 s126States #[] s126Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s126RBlock0 : treeBlock 0 256 s126RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s126Stock : Lower s126Mask s126Stk s126Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s126Stk; decide +kernel) (by decide +kernel)
    (show Known s126Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s114Stock) (by decide +kernel) s126RBlock0 rfl
def s127Mask : Nat := 0x7bdef
abbrev s127Goal : Nat := sGoal &&& s127Mask
abbrev s127Stk : List Nat := projectDAGStock s127Mask sBase [0, 1, 2, 4, 5, 6, 7, 3]
def s127Fact : (Nat × List Nat × Nat × Nat) := (s127Mask, s127Stk, 6, s127Goal)
def s127Cuts : List (Nat × List Nat × Nat × Nat) := [s97Fact]
def s127Wit := unpackWitnesses s127Stk []
def s127Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s127Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s127States := dagTrace s127Mask s127Stk 5 s127Data
def s127Check := dagCheckNode s127Mask s127Goal none (dagKnownCloses s127Goal s127Cuts) 0 s127States #[] s127Links (0, 0) (fun _ => [])
def s127RootAt (token : Nat) : Bool :=
  let s := rootState s127Stk 5 token
  !dagAllowedRoot s127Wit s.2.1 || dagLocal s127Mask s127Goal none (dagKnownCloses s127Goal s127Cuts) s ||
  dagRef 0 s127States #[] s127Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RBlock0 : treeBlock 0 256 s127RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127Stock : Lower s127Mask s127Stk s127Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s127Stk; decide +kernel) (by decide +kernel)
    (show Known s127Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s97Stock) (by decide +kernel) s127RBlock0 rfl
def s128Mask : Nat := 0xef7bd
abbrev s128Goal : Nat := sGoal &&& s128Mask
abbrev s128Stk : List Nat := projectDAGStock s128Mask sBase [0, 1, 2, 4, 6, 7, 8, 3]
def s128Fact : (Nat × List Nat × Nat × Nat) := (s128Mask, s128Stk, 6, s128Goal)
def s128Cuts : List (Nat × List Nat × Nat × Nat) := [s105Fact]
def s128Wit := unpackWitnesses s128Stk []
def s128Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s128Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s128States := dagTrace s128Mask s128Stk 5 s128Data
def s128Check := dagCheckNode s128Mask s128Goal none (dagKnownCloses s128Goal s128Cuts) 0 s128States #[] s128Links (0, 0) (fun _ => [])
def s128RootAt (token : Nat) : Bool :=
  let s := rootState s128Stk 5 token
  !dagAllowedRoot s128Wit s.2.1 || dagLocal s128Mask s128Goal none (dagKnownCloses s128Goal s128Cuts) s ||
  dagRef 0 s128States #[] s128Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s128RBlock0 : treeBlock 0 256 s128RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s128Stock : Lower s128Mask s128Stk s128Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s128Stk; decide +kernel) (by decide +kernel)
    (show Known s128Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s105Stock) (by decide +kernel) s128RBlock0 rfl
def s129Mask : Nat := 0xf7bde
abbrev s129Goal : Nat := sGoal &&& s129Mask
abbrev s129Stk : List Nat := projectDAGStock s129Mask sBase [0, 1, 2, 5, 6, 7, 8, 3]
def s129Fact : (Nat × List Nat × Nat × Nat) := (s129Mask, s129Stk, 6, s129Goal)
def s129Cuts : List (Nat × List Nat × Nat × Nat) := [s106Fact]
def s129Wit := unpackWitnesses s129Stk []
def s129Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s129Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s129States := dagTrace s129Mask s129Stk 5 s129Data
def s129Check := dagCheckNode s129Mask s129Goal none (dagKnownCloses s129Goal s129Cuts) 0 s129States #[] s129Links (0, 0) (fun _ => [])
def s129RootAt (token : Nat) : Bool :=
  let s := rootState s129Stk 5 token
  !dagAllowedRoot s129Wit s.2.1 || dagLocal s129Mask s129Goal none (dagKnownCloses s129Goal s129Cuts) s ||
  dagRef 0 s129States #[] s129Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RBlock0 : treeBlock 0 256 s129RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129Stock : Lower s129Mask s129Stk s129Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s129Stk; decide +kernel) (by decide +kernel)
    (show Known s129Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s106Stock) (by decide +kernel) s129RBlock0 rfl
def s130Mask : Nat := 0x1705ef7
abbrev s130Goal : Nat := sGoal &&& s130Mask
abbrev s130Stk : List Nat := projectDAGStock s130Mask sBase [0, 1, 2, 4, 5, 6, 8, 9]
def s130Fact : (Nat × List Nat × Nat × Nat) := (s130Mask, s130Stk, 6, s130Goal)
def s130Cuts : List (Nat × List Nat × Nat × Nat) := [s98Fact]
def s130Wit := unpackWitnesses s130Stk []
def s130Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s130Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s130States := dagTrace s130Mask s130Stk 5 s130Data
def s130Check := dagCheckNode s130Mask s130Goal none (dagKnownCloses s130Goal s130Cuts) 0 s130States #[] s130Links (0, 0) (fun _ => [])
def s130RootAt (token : Nat) : Bool :=
  let s := rootState s130Stk 5 token
  !dagAllowedRoot s130Wit s.2.1 || dagLocal s130Mask s130Goal none (dagKnownCloses s130Goal s130Cuts) s ||
  dagRef 0 s130States #[] s130Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s130RBlock0 : treeBlock 0 256 s130RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s130Stock : Lower s130Mask s130Stk s130Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s130Stk; decide +kernel) (by decide +kernel)
    (show Known s130Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s98Stock) (by decide +kernel) s130RBlock0 rfl
def s131Mask : Nat := 0x1d077bd
abbrev s131Goal : Nat := sGoal &&& s131Mask
abbrev s131Stk : List Nat := projectDAGStock s131Mask sBase [0, 1, 2, 4, 6, 7, 8, 9]
def s131Fact : (Nat × List Nat × Nat × Nat) := (s131Mask, s131Stk, 6, s131Goal)
def s131Cuts : List (Nat × List Nat × Nat × Nat) := [s109Fact]
def s131Wit := unpackWitnesses s131Stk []
def s131Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s131Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s131States := dagTrace s131Mask s131Stk 5 s131Data
def s131Check := dagCheckNode s131Mask s131Goal none (dagKnownCloses s131Goal s131Cuts) 0 s131States #[] s131Links (0, 0) (fun _ => [])
def s131RootAt (token : Nat) : Bool :=
  let s := rootState s131Stk 5 token
  !dagAllowedRoot s131Wit s.2.1 || dagLocal s131Mask s131Goal none (dagKnownCloses s131Goal s131Cuts) s ||
  dagRef 0 s131States #[] s131Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s131RBlock0 : treeBlock 0 256 s131RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s131Stock : Lower s131Mask s131Stk s131Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s131Stk; decide +kernel) (by decide +kernel)
    (show Known s131Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s109Stock) (by decide +kernel) s131RBlock0 rfl
def s132Mask : Nat := 0x1e07bde
abbrev s132Goal : Nat := sGoal &&& s132Mask
abbrev s132Stk : List Nat := projectDAGStock s132Mask sBase [0, 1, 2, 5, 6, 7, 8, 9]
def s132Fact : (Nat × List Nat × Nat × Nat) := (s132Mask, s132Stk, 6, s132Goal)
def s132Cuts : List (Nat × List Nat × Nat × Nat) := [s110Fact]
def s132Wit := unpackWitnesses s132Stk []
def s132Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s132Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s132States := dagTrace s132Mask s132Stk 5 s132Data
def s132Check := dagCheckNode s132Mask s132Goal none (dagKnownCloses s132Goal s132Cuts) 0 s132States #[] s132Links (0, 0) (fun _ => [])
def s132RootAt (token : Nat) : Bool :=
  let s := rootState s132Stk 5 token
  !dagAllowedRoot s132Wit s.2.1 || dagLocal s132Mask s132Goal none (dagKnownCloses s132Goal s132Cuts) s ||
  dagRef 0 s132States #[] s132Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s132RBlock0 : treeBlock 0 256 s132RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s132Stock : Lower s132Mask s132Stk s132Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s132Stk; decide +kernel) (by decide +kernel)
    (show Known s132Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s110Stock) (by decide +kernel) s132RBlock0 rfl
def s133Mask : Nat := 0x1bd837b
abbrev s133Goal : Nat := sGoal &&& s133Mask
abbrev s133Stk : List Nat := projectDAGStock s133Mask sBase [0, 1, 3, 4, 5, 7, 8, 9]
def s133Fact : (Nat × List Nat × Nat × Nat) := (s133Mask, s133Stk, 6, s133Goal)
def s133Cuts : List (Nat × List Nat × Nat × Nat) := [s99Fact]
def s133Wit := unpackWitnesses s133Stk []
def s133Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s133Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s133States := dagTrace s133Mask s133Stk 5 s133Data
def s133Check := dagCheckNode s133Mask s133Goal none (dagKnownCloses s133Goal s133Cuts) 0 s133States #[] s133Links (0, 0) (fun _ => [])
def s133RootAt (token : Nat) : Bool :=
  let s := rootState s133Stk 5 token
  !dagAllowedRoot s133Wit s.2.1 || dagLocal s133Mask s133Goal none (dagKnownCloses s133Goal s133Cuts) s ||
  dagRef 0 s133States #[] s133Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RBlock0 : treeBlock 0 256 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Stock : Lower s133Mask s133Stk s133Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s133Stk; decide +kernel) (by decide +kernel)
    (show Known s133Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s99Stock) (by decide +kernel) s133RBlock0 rfl
def s134Mask : Nat := 0x1de83bd
abbrev s134Goal : Nat := sGoal &&& s134Mask
abbrev s134Stk : List Nat := projectDAGStock s134Mask sBase [0, 1, 3, 4, 6, 7, 8, 9]
def s134Fact : (Nat × List Nat × Nat × Nat) := (s134Mask, s134Stk, 6, s134Goal)
def s134Cuts : List (Nat × List Nat × Nat × Nat) := [s113Fact]
def s134Wit := unpackWitnesses s134Stk []
def s134Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s134Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s134States := dagTrace s134Mask s134Stk 5 s134Data
def s134Check := dagCheckNode s134Mask s134Goal none (dagKnownCloses s134Goal s134Cuts) 0 s134States #[] s134Links (0, 0) (fun _ => [])
def s134RootAt (token : Nat) : Bool :=
  let s := rootState s134Stk 5 token
  !dagAllowedRoot s134Wit s.2.1 || dagLocal s134Mask s134Goal none (dagKnownCloses s134Goal s134Cuts) s ||
  dagRef 0 s134States #[] s134Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s134RBlock0 : treeBlock 0 256 s134RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s134Stock : Lower s134Mask s134Stk s134Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s134Stk; decide +kernel) (by decide +kernel)
    (show Known s134Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s113Stock) (by decide +kernel) s134RBlock0 rfl
def s135Mask : Nat := 0x1ef03de
abbrev s135Goal : Nat := sGoal &&& s135Mask
abbrev s135Stk : List Nat := projectDAGStock s135Mask sBase [0, 1, 3, 5, 6, 7, 8, 9]
def s135Fact : (Nat × List Nat × Nat × Nat) := (s135Mask, s135Stk, 6, s135Goal)
def s135Cuts : List (Nat × List Nat × Nat × Nat) := [s114Fact]
def s135Wit := unpackWitnesses s135Stk []
def s135Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s135Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s135States := dagTrace s135Mask s135Stk 5 s135Data
def s135Check := dagCheckNode s135Mask s135Goal none (dagKnownCloses s135Goal s135Cuts) 0 s135States #[] s135Links (0, 0) (fun _ => [])
def s135RootAt (token : Nat) : Bool :=
  let s := rootState s135Stk 5 token
  !dagAllowedRoot s135Wit s.2.1 || dagLocal s135Mask s135Goal none (dagKnownCloses s135Goal s135Cuts) s ||
  dagRef 0 s135States #[] s135Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s135RBlock0 : treeBlock 0 256 s135RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s135Stock : Lower s135Mask s135Stk s135Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s135Stk; decide +kernel) (by decide +kernel)
    (show Known s135Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s114Stock) (by decide +kernel) s135RBlock0 rfl
def s136Mask : Nat := 0xf7bc0f
abbrev s136Goal : Nat := sGoal &&& s136Mask
abbrev s136Stk : List Nat := projectDAGStock s136Mask sBase [0, 2, 3, 4, 5, 6, 7, 9]
def s136Fact : (Nat × List Nat × Nat × Nat) := (s136Mask, s136Stk, 6, s136Goal)
def s136Cuts : List (Nat × List Nat × Nat × Nat) := [s97Fact]
def s136Wit := unpackWitnesses s136Stk []
def s136Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s136Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s136States := dagTrace s136Mask s136Stk 5 s136Data
def s136Check := dagCheckNode s136Mask s136Goal none (dagKnownCloses s136Goal s136Cuts) 0 s136States #[] s136Links (0, 0) (fun _ => [])
def s136RootAt (token : Nat) : Bool :=
  let s := rootState s136Stk 5 token
  !dagAllowedRoot s136Wit s.2.1 || dagLocal s136Mask s136Goal none (dagKnownCloses s136Goal s136Cuts) s ||
  dagRef 0 s136States #[] s136Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s136RBlock0 : treeBlock 0 256 s136RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s136Stock : Lower s136Mask s136Stk s136Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s136Stk; decide +kernel) (by decide +kernel)
    (show Known s136Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s97Stock) (by decide +kernel) s136RBlock0 rfl
def s137Mask : Nat := 0x17bdc17
abbrev s137Goal : Nat := sGoal &&& s137Mask
abbrev s137Stk : List Nat := projectDAGStock s137Mask sBase [0, 2, 3, 4, 5, 6, 8, 9]
def s137Fact : (Nat × List Nat × Nat × Nat) := (s137Mask, s137Stk, 6, s137Goal)
def s137Cuts : List (Nat × List Nat × Nat × Nat) := [s98Fact]
def s137Wit := unpackWitnesses s137Stk []
def s137Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s137Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s137States := dagTrace s137Mask s137Stk 5 s137Data
def s137Check := dagCheckNode s137Mask s137Goal none (dagKnownCloses s137Goal s137Cuts) 0 s137States #[] s137Links (0, 0) (fun _ => [])
def s137RootAt (token : Nat) : Bool :=
  let s := rootState s137Stk 5 token
  !dagAllowedRoot s137Wit s.2.1 || dagLocal s137Mask s137Goal none (dagKnownCloses s137Goal s137Cuts) s ||
  dagRef 0 s137States #[] s137Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s137RBlock0 : treeBlock 0 256 s137RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s137Stock : Lower s137Mask s137Stk s137Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s137Stk; decide +kernel) (by decide +kernel)
    (show Known s137Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s98Stock) (by decide +kernel) s137RBlock0 rfl
def s138Mask : Nat := 0x1bdec1b
abbrev s138Goal : Nat := sGoal &&& s138Mask
abbrev s138Stk : List Nat := projectDAGStock s138Mask sBase [0, 2, 3, 4, 5, 7, 8, 9]
def s138Fact : (Nat × List Nat × Nat × Nat) := (s138Mask, s138Stk, 6, s138Goal)
def s138Cuts : List (Nat × List Nat × Nat × Nat) := [s99Fact]
def s138Wit := unpackWitnesses s138Stk []
def s138Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s138Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s138States := dagTrace s138Mask s138Stk 5 s138Data
def s138Check := dagCheckNode s138Mask s138Goal none (dagKnownCloses s138Goal s138Cuts) 0 s138States #[] s138Links (0, 0) (fun _ => [])
def s138RootAt (token : Nat) : Bool :=
  let s := rootState s138Stk 5 token
  !dagAllowedRoot s138Wit s.2.1 || dagLocal s138Mask s138Goal none (dagKnownCloses s138Goal s138Cuts) s ||
  dagRef 0 s138States #[] s138Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RBlock0 : treeBlock 0 256 s138RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Stock : Lower s138Mask s138Stk s138Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s138Stk; decide +kernel) (by decide +kernel)
    (show Known s138Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s99Stock) (by decide +kernel) s138RBlock0 rfl
def s139Mask : Nat := 0x1def41d
abbrev s139Goal : Nat := sGoal &&& s139Mask
abbrev s139Stk : List Nat := projectDAGStock s139Mask sBase [0, 2, 3, 4, 6, 7, 8, 9]
def s139Fact : (Nat × List Nat × Nat × Nat) := (s139Mask, s139Stk, 7, s139Goal)
def s139Cuts : List (Nat × List Nat × Nat × Nat) := [s68Fact, s72Fact, s76Fact, s90Fact]
def s139Wit := unpackWitnesses s139Stk []
def s139Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s139Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s139States := dagTrace s139Mask s139Stk 6 s139Data
def s139Check := dagCheckNode s139Mask s139Goal none (dagKnownCloses s139Goal s139Cuts) 0 s139States #[] s139Links (0, 0) (fun _ => [])
def s139RootAt (token : Nat) : Bool :=
  let s := rootState s139Stk 6 token
  !dagAllowedRoot s139Wit s.2.1 || dagLocal s139Mask s139Goal none (dagKnownCloses s139Goal s139Cuts) s ||
  dagRef 0 s139States #[] s139Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s139RBlock0 : treeBlock 0 256 s139RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s139Stock : Lower s139Mask s139Stk s139Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s139Stk; decide +kernel) (by decide +kernel)
    (show Known s139Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s90Stock) s76Stock) s72Stock) s68Stock) (by decide +kernel) s139RBlock0 rfl
def s140Mask : Nat := 0x1ef781e
abbrev s140Goal : Nat := sGoal &&& s140Mask
abbrev s140Stk : List Nat := projectDAGStock s140Mask sBase [0, 2, 3, 5, 6, 7, 8, 9]
def s140Fact : (Nat × List Nat × Nat × Nat) := (s140Mask, s140Stk, 7, s140Goal)
def s140Cuts : List (Nat × List Nat × Nat × Nat) := [s69Fact, s73Fact, s77Fact, s90Fact]
def s140Wit := unpackWitnesses s140Stk []
def s140Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s140Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s140States := dagTrace s140Mask s140Stk 6 s140Data
def s140Check := dagCheckNode s140Mask s140Goal none (dagKnownCloses s140Goal s140Cuts) 0 s140States #[] s140Links (0, 0) (fun _ => [])
def s140RootAt (token : Nat) : Bool :=
  let s := rootState s140Stk 6 token
  !dagAllowedRoot s140Wit s.2.1 || dagLocal s140Mask s140Goal none (dagKnownCloses s140Goal s140Cuts) s ||
  dagRef 0 s140States #[] s140Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s140RBlock0 : treeBlock 0 256 s140RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s140Stock : Lower s140Mask s140Stk s140Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s140Stk; decide +kernel) (by decide +kernel)
    (show Known s140Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s90Stock) s77Stock) s73Stock) s69Stock) (by decide +kernel) s140RBlock0 rfl
def s141Mask : Nat := 0xf7bde0
abbrev s141Goal : Nat := sGoal &&& s141Mask
abbrev s141Stk : List Nat := projectDAGStock s141Mask sBase [1, 2, 3, 4, 5, 6, 7, 9]
def s141Fact : (Nat × List Nat × Nat × Nat) := (s141Mask, s141Stk, 6, s141Goal)
def s141Cuts : List (Nat × List Nat × Nat × Nat) := [s100Fact]
def s141Wit := unpackWitnesses s141Stk []
def s141Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s141Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s141States := dagTrace s141Mask s141Stk 5 s141Data
def s141Check := dagCheckNode s141Mask s141Goal none (dagKnownCloses s141Goal s141Cuts) 0 s141States #[] s141Links (0, 0) (fun _ => [])
def s141RootAt (token : Nat) : Bool :=
  let s := rootState s141Stk 5 token
  !dagAllowedRoot s141Wit s.2.1 || dagLocal s141Mask s141Goal none (dagKnownCloses s141Goal s141Cuts) s ||
  dagRef 0 s141States #[] s141Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s141RBlock0 : treeBlock 0 256 s141RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s141Stock : Lower s141Mask s141Stk s141Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s141Stk; decide +kernel) (by decide +kernel)
    (show Known s141Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s100Stock) (by decide +kernel) s141RBlock0 rfl
def s142Mask : Nat := 0x17bdee0
abbrev s142Goal : Nat := sGoal &&& s142Mask
abbrev s142Stk : List Nat := projectDAGStock s142Mask sBase [1, 2, 3, 4, 5, 6, 8, 9]
def s142Fact : (Nat × List Nat × Nat × Nat) := (s142Mask, s142Stk, 6, s142Goal)
def s142Cuts : List (Nat × List Nat × Nat × Nat) := [s101Fact]
def s142Wit := unpackWitnesses s142Stk []
def s142Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s142Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s142States := dagTrace s142Mask s142Stk 5 s142Data
def s142Check := dagCheckNode s142Mask s142Goal none (dagKnownCloses s142Goal s142Cuts) 0 s142States #[] s142Links (0, 0) (fun _ => [])
def s142RootAt (token : Nat) : Bool :=
  let s := rootState s142Stk 5 token
  !dagAllowedRoot s142Wit s.2.1 || dagLocal s142Mask s142Goal none (dagKnownCloses s142Goal s142Cuts) s ||
  dagRef 0 s142States #[] s142Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s142RBlock0 : treeBlock 0 256 s142RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s142Stock : Lower s142Mask s142Stk s142Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s142Stk; decide +kernel) (by decide +kernel)
    (show Known s142Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s101Stock) (by decide +kernel) s142RBlock0 rfl
def s143Mask : Nat := 0x1bdef60
abbrev s143Goal : Nat := sGoal &&& s143Mask
abbrev s143Stk : List Nat := projectDAGStock s143Mask sBase [1, 2, 3, 4, 5, 7, 8, 9]
def s143Fact : (Nat × List Nat × Nat × Nat) := (s143Mask, s143Stk, 6, s143Goal)
def s143Cuts : List (Nat × List Nat × Nat × Nat) := [s102Fact]
def s143Wit := unpackWitnesses s143Stk []
def s143Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s143Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s143States := dagTrace s143Mask s143Stk 5 s143Data
def s143Check := dagCheckNode s143Mask s143Goal none (dagKnownCloses s143Goal s143Cuts) 0 s143States #[] s143Links (0, 0) (fun _ => [])
def s143RootAt (token : Nat) : Bool :=
  let s := rootState s143Stk 5 token
  !dagAllowedRoot s143Wit s.2.1 || dagLocal s143Mask s143Goal none (dagKnownCloses s143Goal s143Cuts) s ||
  dagRef 0 s143States #[] s143Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s143RBlock0 : treeBlock 0 256 s143RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s143Stock : Lower s143Mask s143Stk s143Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s143Stk; decide +kernel) (by decide +kernel)
    (show Known s143Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s102Stock) (by decide +kernel) s143RBlock0 rfl
def s144Mask : Nat := 0x1def7a0
abbrev s144Goal : Nat := sGoal &&& s144Mask
abbrev s144Stk : List Nat := projectDAGStock s144Mask sBase [1, 2, 3, 4, 6, 7, 8, 9]
def s144Fact : (Nat × List Nat × Nat × Nat) := (s144Mask, s144Stk, 7, s144Goal)
def s144Cuts : List (Nat × List Nat × Nat × Nat) := [s80Fact, s84Fact, s88Fact, s90Fact]
def s144Wit := unpackWitnesses s144Stk []
def s144Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s144Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s144States := dagTrace s144Mask s144Stk 6 s144Data
def s144Check := dagCheckNode s144Mask s144Goal none (dagKnownCloses s144Goal s144Cuts) 0 s144States #[] s144Links (0, 0) (fun _ => [])
def s144RootAt (token : Nat) : Bool :=
  let s := rootState s144Stk 6 token
  !dagAllowedRoot s144Wit s.2.1 || dagLocal s144Mask s144Goal none (dagKnownCloses s144Goal s144Cuts) s ||
  dagRef 0 s144States #[] s144Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s144RBlock0 : treeBlock 0 256 s144RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s144Stock : Lower s144Mask s144Stk s144Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s144Stk; decide +kernel) (by decide +kernel)
    (show Known s144Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s90Stock) s88Stock) s84Stock) s80Stock) (by decide +kernel) s144RBlock0 rfl
def s145Mask : Nat := 0x1ef7bc0
abbrev s145Goal : Nat := sGoal &&& s145Mask
abbrev s145Stk : List Nat := projectDAGStock s145Mask sBase [1, 2, 3, 5, 6, 7, 8, 9]
def s145Fact : (Nat × List Nat × Nat × Nat) := (s145Mask, s145Stk, 7, s145Goal)
def s145Cuts : List (Nat × List Nat × Nat × Nat) := [s81Fact, s85Fact, s89Fact, s90Fact]
def s145Wit := unpackWitnesses s145Stk []
def s145Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s145Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s145States := dagTrace s145Mask s145Stk 6 s145Data
def s145Check := dagCheckNode s145Mask s145Goal none (dagKnownCloses s145Goal s145Cuts) 0 s145States #[] s145Links (0, 0) (fun _ => [])
def s145RootAt (token : Nat) : Bool :=
  let s := rootState s145Stk 6 token
  !dagAllowedRoot s145Wit s.2.1 || dagLocal s145Mask s145Goal none (dagKnownCloses s145Goal s145Cuts) s ||
  dagRef 0 s145States #[] s145Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s145RBlock0 : treeBlock 0 256 s145RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s145Stock : Lower s145Mask s145Stk s145Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s145Stk; decide +kernel) (by decide +kernel)
    (show Known s145Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s90Stock) s89Stock) s85Stock) s81Stock) (by decide +kernel) s145RBlock0 rfl
def s146Mask : Nat := 0xfffff
abbrev s146Goal : Nat := sGoal &&& s146Mask
abbrev s146Stk : List Nat := projectDAGStock s146Mask sBase [0, 1, 2, 4, 5, 6, 7, 8, 3]
def s146Fact : (Nat × List Nat × Nat × Nat) := (s146Mask, s146Stk, 7, s146Goal)
def s146Cuts : List (Nat × List Nat × Nat × Nat) := [s127Fact, s128Fact, s129Fact, s115Fact, s118Fact, s92Fact, s94Fact]
def s146Wit := unpackWitnesses s146Stk []
def s146Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s146Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s146States := dagTrace s146Mask s146Stk 6 s146Data
def s146Check := dagCheckNode s146Mask s146Goal none (dagKnownCloses s146Goal s146Cuts) 0 s146States #[] s146Links (0, 0) (fun _ => [])
def s146RootAt (token : Nat) : Bool :=
  let s := rootState s146Stk 6 token
  !dagAllowedRoot s146Wit s.2.1 || dagLocal s146Mask s146Goal none (dagKnownCloses s146Goal s146Cuts) s ||
  dagRef 0 s146States #[] s146Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s146RBlock0 : treeBlock 0 512 s146RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s146Stock : Lower s146Mask s146Stk s146Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s146Stk; decide +kernel) (by decide +kernel)
    (show Known s146Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s94Stock) s92Stock) s118Stock) s115Stock) s129Stock) s128Stock) s127Stock) (by decide +kernel) s146RBlock0 rfl
def s147Mask : Nat := 0x1f07fff
abbrev s147Goal : Nat := sGoal &&& s147Mask
abbrev s147Stk : List Nat := projectDAGStock s147Mask sBase [0, 1, 2, 4, 5, 6, 7, 8, 9]
def s147Fact : (Nat × List Nat × Nat × Nat) := (s147Mask, s147Stk, 7, s147Goal)
def s147Cuts : List (Nat × List Nat × Nat × Nat) := [s130Fact, s131Fact, s132Fact, s116Fact, s119Fact, s91Fact, s96Fact]
def s147Wit := unpackWitnesses s147Stk []
def s147Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s147Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s147States := dagTrace s147Mask s147Stk 6 s147Data
def s147Check := dagCheckNode s147Mask s147Goal none (dagKnownCloses s147Goal s147Cuts) 0 s147States #[] s147Links (0, 0) (fun _ => [])
def s147RootAt (token : Nat) : Bool :=
  let s := rootState s147Stk 6 token
  !dagAllowedRoot s147Wit s.2.1 || dagLocal s147Mask s147Goal none (dagKnownCloses s147Goal s147Cuts) s ||
  dagRef 0 s147States #[] s147Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s147RBlock0 : treeBlock 0 512 s147RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s147Stock : Lower s147Mask s147Stk s147Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s147Stk; decide +kernel) (by decide +kernel)
    (show Known s147Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s96Stock) s91Stock) s119Stock) s116Stock) s132Stock) s131Stock) s130Stock) (by decide +kernel) s147RBlock0 rfl
def s148Mask : Nat := 0x1ff83ff
abbrev s148Goal : Nat := sGoal &&& s148Mask
abbrev s148Stk : List Nat := projectDAGStock s148Mask sBase [0, 1, 3, 4, 5, 6, 7, 8, 9]
def s148Fact : (Nat × List Nat × Nat × Nat) := (s148Mask, s148Stk, 7, s148Goal)
def s148Cuts : List (Nat × List Nat × Nat × Nat) := [s133Fact, s134Fact, s135Fact, s117Fact, s120Fact, s93Fact, s95Fact]
def s148Wit := unpackWitnesses s148Stk []
def s148Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s148Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s148States := dagTrace s148Mask s148Stk 6 s148Data
def s148Check := dagCheckNode s148Mask s148Goal none (dagKnownCloses s148Goal s148Cuts) 0 s148States #[] s148Links (0, 0) (fun _ => [])
def s148RootAt (token : Nat) : Bool :=
  let s := rootState s148Stk 6 token
  !dagAllowedRoot s148Wit s.2.1 || dagLocal s148Mask s148Goal none (dagKnownCloses s148Goal s148Cuts) s ||
  dagRef 0 s148States #[] s148Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s148RBlock0 : treeBlock 0 512 s148RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s148Stock : Lower s148Mask s148Stk s148Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s148Stk; decide +kernel) (by decide +kernel)
    (show Known s148Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s95Stock) s93Stock) s120Stock) s117Stock) s135Stock) s134Stock) s133Stock) (by decide +kernel) s148RBlock0 rfl
def s149Mask : Nat := 0x1fffc1f
abbrev s149Goal : Nat := sGoal &&& s149Mask
abbrev s149Stk : List Nat := projectDAGStock s149Mask sBase [0, 2, 3, 4, 5, 6, 7, 8, 9]
def s149Fact : (Nat × List Nat × Nat × Nat) := (s149Mask, s149Stk, 8, s149Goal)
def s149Cuts : List (Nat × List Nat × Nat × Nat) := [s139Fact, s140Fact, s97Fact, s98Fact, s99Fact]
def s149Wit := unpackWitnesses s149Stk []
def s149Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s149Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s149States := dagTrace s149Mask s149Stk 7 s149Data
def s149Check := dagCheckNode s149Mask s149Goal none (dagKnownCloses s149Goal s149Cuts) 0 s149States #[] s149Links (0, 0) (fun _ => [])
def s149RootAt (token : Nat) : Bool :=
  let s := rootState s149Stk 7 token
  !dagAllowedRoot s149Wit s.2.1 || dagLocal s149Mask s149Goal none (dagKnownCloses s149Goal s149Cuts) s ||
  dagRef 0 s149States #[] s149Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s149RBlock0 : treeBlock 0 512 s149RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s149Stock : Lower s149Mask s149Stk s149Goal 8 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s149Stk; decide +kernel) (by decide +kernel)
    (show Known s149Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s99Stock) s98Stock) s97Stock) s140Stock) s139Stock) (by decide +kernel) s149RBlock0 rfl
def s150Mask : Nat := 0x1ffffe0
abbrev s150Goal : Nat := sGoal &&& s150Mask
abbrev s150Stk : List Nat := projectDAGStock s150Mask sBase [1, 2, 3, 4, 5, 6, 7, 8, 9]
def s150Fact : (Nat × List Nat × Nat × Nat) := (s150Mask, s150Stk, 8, s150Goal)
def s150Cuts : List (Nat × List Nat × Nat × Nat) := [s144Fact, s145Fact, s100Fact, s101Fact, s102Fact]
def s150Wit := unpackWitnesses s150Stk []
def s150Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s150Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s150States := dagTrace s150Mask s150Stk 7 s150Data
def s150Check := dagCheckNode s150Mask s150Goal none (dagKnownCloses s150Goal s150Cuts) 0 s150States #[] s150Links (0, 0) (fun _ => [])
def s150RootAt (token : Nat) : Bool :=
  let s := rootState s150Stk 7 token
  !dagAllowedRoot s150Wit s.2.1 || dagLocal s150Mask s150Goal none (dagKnownCloses s150Goal s150Cuts) s ||
  dagRef 0 s150States #[] s150Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s150RBlock0 : treeBlock 0 512 s150RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s150Stock : Lower s150Mask s150Stk s150Goal 8 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s150Stk; decide +kernel) (by decide +kernel)
    (show Known s150Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s102Stock) s101Stock) s100Stock) s145Stock) s144Stock) (by decide +kernel) s150RBlock0 rfl
def s151Mask : Nat := 0xf7bdef
abbrev s151Goal : Nat := sGoal &&& s151Mask
abbrev s151Stk : List Nat := projectDAGStock s151Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 9]
def s151Fact : (Nat × List Nat × Nat × Nat) := (s151Mask, s151Stk, 7, s151Goal)
def s151Cuts : List (Nat × List Nat × Nat × Nat) := [s127Fact, s136Fact, s141Fact, s121Fact, s124Fact, s107Fact, s111Fact]
def s151Wit := unpackWitnesses s151Stk []
def s151Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s151Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s151States := dagTrace s151Mask s151Stk 6 s151Data
def s151Check := dagCheckNode s151Mask s151Goal none (dagKnownCloses s151Goal s151Cuts) 0 s151States #[] s151Links (0, 0) (fun _ => [])
def s151RootAt (token : Nat) : Bool :=
  let s := rootState s151Stk 6 token
  !dagAllowedRoot s151Wit s.2.1 || dagLocal s151Mask s151Goal none (dagKnownCloses s151Goal s151Cuts) s ||
  dagRef 0 s151States #[] s151Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s151RBlock0 : treeBlock 0 512 s151RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s151Stock : Lower s151Mask s151Stk s151Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s151Stk; decide +kernel) (by decide +kernel)
    (show Known s151Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s111Stock) s107Stock) s124Stock) s121Stock) s141Stock) s136Stock) s127Stock) (by decide +kernel) s151RBlock0 rfl
def s152Mask : Nat := 0x17bdef7
abbrev s152Goal : Nat := sGoal &&& s152Mask
abbrev s152Stk : List Nat := projectDAGStock s152Mask sBase [0, 1, 2, 3, 4, 5, 6, 8, 9]
def s152Fact : (Nat × List Nat × Nat × Nat) := (s152Mask, s152Stk, 7, s152Goal)
def s152Cuts : List (Nat × List Nat × Nat × Nat) := [s130Fact, s137Fact, s142Fact, s122Fact, s125Fact, s103Fact, s112Fact]
def s152Wit := unpackWitnesses s152Stk []
def s152Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s152Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s152States := dagTrace s152Mask s152Stk 6 s152Data
def s152Check := dagCheckNode s152Mask s152Goal none (dagKnownCloses s152Goal s152Cuts) 0 s152States #[] s152Links (0, 0) (fun _ => [])
def s152RootAt (token : Nat) : Bool :=
  let s := rootState s152Stk 6 token
  !dagAllowedRoot s152Wit s.2.1 || dagLocal s152Mask s152Goal none (dagKnownCloses s152Goal s152Cuts) s ||
  dagRef 0 s152States #[] s152Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s152RBlock0 : treeBlock 0 512 s152RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s152Stock : Lower s152Mask s152Stk s152Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s152Stk; decide +kernel) (by decide +kernel)
    (show Known s152Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s112Stock) s103Stock) s125Stock) s122Stock) s142Stock) s137Stock) s130Stock) (by decide +kernel) s152RBlock0 rfl
def s153Mask : Nat := 0x1bdef7b
abbrev s153Goal : Nat := sGoal &&& s153Mask
abbrev s153Stk : List Nat := projectDAGStock s153Mask sBase [0, 1, 2, 3, 4, 5, 7, 8, 9]
def s153Fact : (Nat × List Nat × Nat × Nat) := (s153Mask, s153Stk, 7, s153Goal)
def s153Cuts : List (Nat × List Nat × Nat × Nat) := [s133Fact, s138Fact, s143Fact, s123Fact, s126Fact, s104Fact, s108Fact]
def s153Wit := unpackWitnesses s153Stk []
def s153Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s153Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s153States := dagTrace s153Mask s153Stk 6 s153Data
def s153Check := dagCheckNode s153Mask s153Goal none (dagKnownCloses s153Goal s153Cuts) 0 s153States #[] s153Links (0, 0) (fun _ => [])
def s153RootAt (token : Nat) : Bool :=
  let s := rootState s153Stk 6 token
  !dagAllowedRoot s153Wit s.2.1 || dagLocal s153Mask s153Goal none (dagKnownCloses s153Goal s153Cuts) s ||
  dagRef 0 s153States #[] s153Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s153RBlock0 : treeBlock 0 512 s153RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s153Stock : Lower s153Mask s153Stk s153Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s153Stk; decide +kernel) (by decide +kernel)
    (show Known s153Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s108Stock) s104Stock) s126Stock) s123Stock) s143Stock) s138Stock) s133Stock) (by decide +kernel) s153RBlock0 rfl
def s154Mask : Nat := 0x1def7bd
abbrev s154Goal : Nat := sGoal &&& s154Mask
abbrev s154Stk : List Nat := projectDAGStock s154Mask sBase [0, 1, 2, 3, 4, 6, 7, 8, 9]
def s154Fact : (Nat × List Nat × Nat × Nat) := (s154Mask, s154Stk, 8, s154Goal)
def s154Cuts : List (Nat × List Nat × Nat × Nat) := [s139Fact, s144Fact, s105Fact, s109Fact, s113Fact]
def s154Wit := unpackWitnesses s154Stk []
def s154Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s154Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s154States := dagTrace s154Mask s154Stk 7 s154Data
def s154Check := dagCheckNode s154Mask s154Goal none (dagKnownCloses s154Goal s154Cuts) 0 s154States #[] s154Links (0, 0) (fun _ => [])
def s154RootAt (token : Nat) : Bool :=
  let s := rootState s154Stk 7 token
  !dagAllowedRoot s154Wit s.2.1 || dagLocal s154Mask s154Goal none (dagKnownCloses s154Goal s154Cuts) s ||
  dagRef 0 s154States #[] s154Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s154RBlock0 : treeBlock 0 512 s154RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s154Stock : Lower s154Mask s154Stk s154Goal 8 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s154Stk; decide +kernel) (by decide +kernel)
    (show Known s154Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s113Stock) s109Stock) s105Stock) s144Stock) s139Stock) (by decide +kernel) s154RBlock0 rfl
def s155Mask : Nat := 0x1ef7bde
abbrev s155Goal : Nat := sGoal &&& s155Mask
abbrev s155Stk : List Nat := projectDAGStock s155Mask sBase [0, 1, 2, 3, 5, 6, 7, 8, 9]
def s155Fact : (Nat × List Nat × Nat × Nat) := (s155Mask, s155Stk, 8, s155Goal)
def s155Cuts : List (Nat × List Nat × Nat × Nat) := [s140Fact, s145Fact, s106Fact, s110Fact, s114Fact]
def s155Wit := unpackWitnesses s155Stk []
def s155Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s155Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s155States := dagTrace s155Mask s155Stk 7 s155Data
def s155Check := dagCheckNode s155Mask s155Goal none (dagKnownCloses s155Goal s155Cuts) 0 s155States #[] s155Links (0, 0) (fun _ => [])
def s155RootAt (token : Nat) : Bool :=
  let s := rootState s155Stk 7 token
  !dagAllowedRoot s155Wit s.2.1 || dagLocal s155Mask s155Goal none (dagKnownCloses s155Goal s155Cuts) s ||
  dagRef 0 s155States #[] s155Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s155RBlock0 : treeBlock 0 512 s155RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s155Stock : Lower s155Mask s155Stk s155Goal 8 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s155Stk; decide +kernel) (by decide +kernel)
    (show Known s155Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s114Stock) s110Stock) s106Stock) s145Stock) s140Stock) (by decide +kernel) s155RBlock0 rfl
def s156Mask : Nat := 0x1ffffff
abbrev s156Goal : Nat := sGoal &&& s156Mask
abbrev s156Stk : List Nat := projectDAGStock s156Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def s156Fact : (Nat × List Nat × Nat × Nat) := (s156Mask, s156Stk, 9, s156Goal)
def s156Cuts : List (Nat × List Nat × Nat × Nat) := [s149Fact, s150Fact, s146Fact, s147Fact, s148Fact, s154Fact, s155Fact, s151Fact, s152Fact, s153Fact, s95Fact, s93Fact, s91Fact, s96Fact, s94Fact, s92Fact]
def s156Wit := unpackWitnesses s156Stk []
def s156Links := dagLookupLinks 0x186cd8a32644180e4701 0x732820141d8d0403843341008265010c806334298e0c0d0205003cc 7 3 12 4 1 4
def s156Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x940164016347334131c133440341010202813cc0 i
def s156States := dagTrace s156Mask s156Stk 8 s156Data
def s156Check := dagCheckNode s156Mask s156Goal none (dagKnownCloses s156Goal s156Cuts) 10 s156States #[] s156Links (0, 0) (fun _ => [])
def s156RootAt (token : Nat) : Bool :=
  let s := rootState s156Stk 8 token
  !dagAllowedRoot s156Wit s.2.1 || dagLocal s156Mask s156Goal none (dagKnownCloses s156Goal s156Cuts) s ||
  dagRef 10 s156States #[] s156Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s156RBlock0 : treeBlock 0 1024 s156RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s156NBlock0 : treeBlock 0 10 s156Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s156Stock : Lower s156Mask s156Stk s156Goal 9 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s156Stk; decide +kernel) (by decide +kernel)
    (show Known s156Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s92Stock) s94Stock) s96Stock) s91Stock) s93Stock) s95Stock) s153Stock) s152Stock) s151Stock) s155Stock) s154Stock) s148Stock) s147Stock) s146Stock) s150Stock) s149Stock) (by decide +kernel) s156RBlock0 s156NBlock0

theorem sidenotMain : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (17043555 : ℕ).testBit (5 * u.val + v.val)) C) := by
  let raw : List (BitVec (5 * 5)) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec (5 * 5) := 0x1041063
  let stock : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000]
  have checked : Lower (fullMask (5 * 5)) (stock) target.toNat 9 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s156Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  refine promiseLower raw target _ ?_ ?_ root (by decide +kernel)
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.L_meta_116057

theorem PEqualNP.Outside.L_meta_116057 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17043555 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hf, _, hs, hr⟩
  exact PEqualNP.Outside.L_meta_116057.sidenotMain ⟨C, hf, hs, hr⟩
