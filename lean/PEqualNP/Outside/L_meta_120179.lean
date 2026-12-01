import PEqualNP.Defs

-- The definitions and lemmas up to the certificate are those of the merged L_meta_120179 of this repository
-- (Apache-2.0), unchanged. The certificate below (one live-set search tree on the full mask) is new.

namespace PEqualNP.Outside.L_meta_120179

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
def sGoal : Nat := 0x136a4a1
def s0Mask : Nat := 0x6000c0
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0Stk : List Nat := projectDAGStock s0Mask sBase [1, 5, 6, 9]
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
def s1Mask : Nat := 0x1400280
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1Stk : List Nat := projectDAGStock s1Mask sBase [1, 6, 8, 9]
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
def s2Mask : Nat := 0xa02800
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2Stk : List Nat := projectDAGStock s2Mask sBase [2, 5, 7, 9]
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
def s3Mask : Nat := 0x1806000
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3Stk : List Nat := projectDAGStock s3Mask sBase [2, 7, 8, 9]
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
def s4Mask : Nat := 0x630000
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4Stk : List Nat := projectDAGStock s4Mask sBase [3, 5, 6, 9]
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
def s5Mask : Nat := 0xa50000
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5Stk : List Nat := projectDAGStock s5Mask sBase [3, 5, 7, 9]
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
def s6Mask : Nat := 0x14a0000
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6Stk : List Nat := projectDAGStock s6Mask sBase [3, 6, 8, 9]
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
def s7Mask : Nat := 0x18c0000
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7Stk : List Nat := projectDAGStock s7Mask sBase [3, 7, 8, 9]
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
def s8Mask : Nat := 0x7000e0
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8Stk : List Nat := projectDAGStock s8Mask sBase [1, 4, 5, 6, 9]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8Stk, 4, s8Goal)
def s8Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s8Wit := unpackWitnesses s8Stk []
def s8Links := dagLookupLinks 0x882 0x1e0d 4 2 5 1 1 3
def s8Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x3834 i
def s8States := dagTrace s8Mask s8Stk 3 s8Data
def s8Check := dagCheckNode s8Mask s8Goal none (dagKnownCloses s8Goal s8Cuts) 2 s8States #[] s8Links (0, 0) (fun _ => [])
def s8RootAt (token : Nat) : Bool :=
  let s := rootState s8Stk 3 token
  !dagAllowedRoot s8Wit s.2.1 || dagLocal s8Mask s8Goal none (dagKnownCloses s8Goal s8Cuts) s ||
  dagRef 2 s8States #[] s8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8RBlock0 : treeBlock 0 32 s8RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NBlock0 : treeBlock 0 2 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8Stk s8Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s8Stk; decide +kernel) (by decide +kernel)
    (show Known s8Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s0Stock) (by decide +kernel) s8RBlock0 s8NBlock0
def s9Mask : Nat := 0x15002a0
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9Stk : List Nat := projectDAGStock s9Mask sBase [1, 4, 6, 8, 9]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9Stk, 4, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s9Wit := unpackWitnesses s9Stk []
def s9Links := dagLookupLinks 0x882 0x1e0d 4 2 5 1 1 3
def s9Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x3834 i
def s9States := dagTrace s9Mask s9Stk 3 s9Data
def s9Check := dagCheckNode s9Mask s9Goal none (dagKnownCloses s9Goal s9Cuts) 2 s9States #[] s9Links (0, 0) (fun _ => [])
def s9RootAt (token : Nat) : Bool :=
  let s := rootState s9Stk 3 token
  !dagAllowedRoot s9Wit s.2.1 || dagLocal s9Mask s9Goal none (dagKnownCloses s9Goal s9Cuts) s ||
  dagRef 2 s9States #[] s9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RBlock0 : treeBlock 0 32 s9RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9NBlock0 : treeBlock 0 2 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9Stk s9Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s9Stk; decide +kernel) (by decide +kernel)
    (show Known s9Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s1Stock) (by decide +kernel) s9RBlock0 s9NBlock0
def s10Mask : Nat := 0xe001c0
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10Stk : List Nat := projectDAGStock s10Mask sBase [1, 5, 6, 7, 9]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10Stk, 3, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s10Wit := unpackWitnesses s10Stk []
def s10Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s10Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s10States := dagTrace s10Mask s10Stk 2 s10Data
def s10Check := dagCheckNode s10Mask s10Goal none (dagKnownCloses s10Goal s10Cuts) 0 s10States #[] s10Links (0, 0) (fun _ => [])
def s10RootAt (token : Nat) : Bool :=
  let s := rootState s10Stk 2 token
  !dagAllowedRoot s10Wit s.2.1 || dagLocal s10Mask s10Goal none (dagKnownCloses s10Goal s10Cuts) s ||
  dagRef 0 s10States #[] s10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10RBlock0 : treeBlock 0 32 s10RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10Stk s10Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s10Stk; decide +kernel) (by decide +kernel)
    (show Known s10Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s0Stock) (by decide +kernel) s10RBlock0 rfl
def s11Mask : Nat := 0x16002c0
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11Stk : List Nat := projectDAGStock s11Mask sBase [1, 5, 6, 8, 9]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11Stk, 4, s11Goal)
def s11Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s1Fact]
def s11Wit := unpackWitnesses s11Stk []
def s11Links := dagLookupLinks 0xccc3 0x553405 4 2 5 2 1 4
def s11Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x152814 i
def s11States := dagTrace s11Mask s11Stk 3 s11Data
def s11Check := dagCheckNode s11Mask s11Goal none (dagKnownCloses s11Goal s11Cuts) 3 s11States #[] s11Links (0, 0) (fun _ => [])
def s11RootAt (token : Nat) : Bool :=
  let s := rootState s11Stk 3 token
  !dagAllowedRoot s11Wit s.2.1 || dagLocal s11Mask s11Goal none (dagKnownCloses s11Goal s11Cuts) s ||
  dagRef 3 s11States #[] s11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11RBlock0 : treeBlock 0 32 s11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11NBlock0 : treeBlock 0 3 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11Stk s11Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s11Stk; decide +kernel) (by decide +kernel)
    (show Known s11Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s0Stock) (by decide +kernel) s11RBlock0 s11NBlock0
def s12Mask : Nat := 0x1c00380
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12Stk : List Nat := projectDAGStock s12Mask sBase [1, 6, 7, 8, 9]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12Stk, 3, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s12Wit := unpackWitnesses s12Stk []
def s12Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s12Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s12States := dagTrace s12Mask s12Stk 2 s12Data
def s12Check := dagCheckNode s12Mask s12Goal none (dagKnownCloses s12Goal s12Cuts) 0 s12States #[] s12Links (0, 0) (fun _ => [])
def s12RootAt (token : Nat) : Bool :=
  let s := rootState s12Stk 2 token
  !dagAllowedRoot s12Wit s.2.1 || dagLocal s12Mask s12Goal none (dagKnownCloses s12Goal s12Cuts) s ||
  dagRef 0 s12States #[] s12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RBlock0 : treeBlock 0 32 s12RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12Stk s12Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s12Stk; decide +kernel) (by decide +kernel)
    (show Known s12Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s1Stock) (by decide +kernel) s12RBlock0 rfl
def s13Mask : Nat := 0xb02c00
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13Stk : List Nat := projectDAGStock s13Mask sBase [2, 4, 5, 7, 9]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13Stk, 4, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s13Wit := unpackWitnesses s13Stk []
def s13Links := dagLookupLinks 0x882 0x1e0d 4 2 5 1 1 3
def s13Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x3834 i
def s13States := dagTrace s13Mask s13Stk 3 s13Data
def s13Check := dagCheckNode s13Mask s13Goal none (dagKnownCloses s13Goal s13Cuts) 2 s13States #[] s13Links (0, 0) (fun _ => [])
def s13RootAt (token : Nat) : Bool :=
  let s := rootState s13Stk 3 token
  !dagAllowedRoot s13Wit s.2.1 || dagLocal s13Mask s13Goal none (dagKnownCloses s13Goal s13Cuts) s ||
  dagRef 2 s13States #[] s13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RBlock0 : treeBlock 0 32 s13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NBlock0 : treeBlock 0 2 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13Stk s13Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s13Stk; decide +kernel) (by decide +kernel)
    (show Known s13Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s2Stock) (by decide +kernel) s13RBlock0 s13NBlock0
def s14Mask : Nat := 0x1906400
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14Stk : List Nat := projectDAGStock s14Mask sBase [2, 4, 7, 8, 9]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14Stk, 4, s14Goal)
def s14Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact]
def s14Wit := unpackWitnesses s14Stk []
def s14Links := dagLookupLinks 0x882 0x1e0d 4 2 5 1 1 3
def s14Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x3834 i
def s14States := dagTrace s14Mask s14Stk 3 s14Data
def s14Check := dagCheckNode s14Mask s14Goal none (dagKnownCloses s14Goal s14Cuts) 2 s14States #[] s14Links (0, 0) (fun _ => [])
def s14RootAt (token : Nat) : Bool :=
  let s := rootState s14Stk 3 token
  !dagAllowedRoot s14Wit s.2.1 || dagLocal s14Mask s14Goal none (dagKnownCloses s14Goal s14Cuts) s ||
  dagRef 2 s14States #[] s14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14RBlock0 : treeBlock 0 32 s14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NBlock0 : treeBlock 0 2 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14Stk s14Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s14Stk; decide +kernel) (by decide +kernel)
    (show Known s14Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s3Stock) (by decide +kernel) s14RBlock0 s14NBlock0
def s15Mask : Nat := 0xe03800
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15Stk : List Nat := projectDAGStock s15Mask sBase [2, 5, 6, 7, 9]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15Stk, 3, s15Goal)
def s15Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s15Wit := unpackWitnesses s15Stk []
def s15Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s15Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s15States := dagTrace s15Mask s15Stk 2 s15Data
def s15Check := dagCheckNode s15Mask s15Goal none (dagKnownCloses s15Goal s15Cuts) 0 s15States #[] s15Links (0, 0) (fun _ => [])
def s15RootAt (token : Nat) : Bool :=
  let s := rootState s15Stk 2 token
  !dagAllowedRoot s15Wit s.2.1 || dagLocal s15Mask s15Goal none (dagKnownCloses s15Goal s15Cuts) s ||
  dagRef 0 s15States #[] s15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15RBlock0 : treeBlock 0 32 s15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15Stk s15Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s15Stk; decide +kernel) (by decide +kernel)
    (show Known s15Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s2Stock) (by decide +kernel) s15RBlock0 rfl
def s16Mask : Nat := 0x1a06800
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16Stk : List Nat := projectDAGStock s16Mask sBase [2, 5, 7, 8, 9]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16Stk, 4, s16Goal)
def s16Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s3Fact]
def s16Wit := unpackWitnesses s16Stk []
def s16Links := dagLookupLinks 0xccc3 0x553405 4 2 5 2 1 4
def s16Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x152814 i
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
def s17Mask : Nat := 0x1c07000
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17Stk : List Nat := projectDAGStock s17Mask sBase [2, 6, 7, 8, 9]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17Stk, 3, s17Goal)
def s17Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact]
def s17Wit := unpackWitnesses s17Stk []
def s17Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s17Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s17States := dagTrace s17Mask s17Stk 2 s17Data
def s17Check := dagCheckNode s17Mask s17Goal none (dagKnownCloses s17Goal s17Cuts) 0 s17States #[] s17Links (0, 0) (fun _ => [])
def s17RootAt (token : Nat) : Bool :=
  let s := rootState s17Stk 2 token
  !dagAllowedRoot s17Wit s.2.1 || dagLocal s17Mask s17Goal none (dagKnownCloses s17Goal s17Cuts) s ||
  dagRef 0 s17States #[] s17Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17RBlock0 : treeBlock 0 32 s17RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17Stk s17Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s17Stk; decide +kernel) (by decide +kernel)
    (show Known s17Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s3Stock) (by decide +kernel) s17RBlock0 rfl
def s18Mask : Nat := 0x738000
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18Stk : List Nat := projectDAGStock s18Mask sBase [3, 4, 5, 6, 9]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18Stk, 4, s18Goal)
def s18Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact]
def s18Wit := unpackWitnesses s18Stk []
def s18Links := dagLookupLinks 0x882 0x1e0d 4 2 5 1 1 3
def s18Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x3834 i
def s18States := dagTrace s18Mask s18Stk 3 s18Data
def s18Check := dagCheckNode s18Mask s18Goal none (dagKnownCloses s18Goal s18Cuts) 2 s18States #[] s18Links (0, 0) (fun _ => [])
def s18RootAt (token : Nat) : Bool :=
  let s := rootState s18Stk 3 token
  !dagAllowedRoot s18Wit s.2.1 || dagLocal s18Mask s18Goal none (dagKnownCloses s18Goal s18Cuts) s ||
  dagRef 2 s18States #[] s18Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RBlock0 : treeBlock 0 32 s18RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18NBlock0 : treeBlock 0 2 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18Stk s18Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s18Stk; decide +kernel) (by decide +kernel)
    (show Known s18Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s4Stock) (by decide +kernel) s18RBlock0 s18NBlock0
def s19Mask : Nat := 0xb58000
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19Stk : List Nat := projectDAGStock s19Mask sBase [3, 4, 5, 7, 9]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19Stk, 4, s19Goal)
def s19Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact]
def s19Wit := unpackWitnesses s19Stk []
def s19Links := dagLookupLinks 0x882 0x1e0d 4 2 5 1 1 3
def s19Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x3834 i
def s19States := dagTrace s19Mask s19Stk 3 s19Data
def s19Check := dagCheckNode s19Mask s19Goal none (dagKnownCloses s19Goal s19Cuts) 2 s19States #[] s19Links (0, 0) (fun _ => [])
def s19RootAt (token : Nat) : Bool :=
  let s := rootState s19Stk 3 token
  !dagAllowedRoot s19Wit s.2.1 || dagLocal s19Mask s19Goal none (dagKnownCloses s19Goal s19Cuts) s ||
  dagRef 2 s19States #[] s19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RBlock0 : treeBlock 0 32 s19RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19NBlock0 : treeBlock 0 2 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19Stk s19Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s19Stk; decide +kernel) (by decide +kernel)
    (show Known s19Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s5Stock) (by decide +kernel) s19RBlock0 s19NBlock0
def s20Mask : Nat := 0x15a8000
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20Stk : List Nat := projectDAGStock s20Mask sBase [3, 4, 6, 8, 9]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20Stk, 4, s20Goal)
def s20Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact]
def s20Wit := unpackWitnesses s20Stk []
def s20Links := dagLookupLinks 0x882 0x1e0d 4 2 5 1 1 3
def s20Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x3834 i
def s20States := dagTrace s20Mask s20Stk 3 s20Data
def s20Check := dagCheckNode s20Mask s20Goal none (dagKnownCloses s20Goal s20Cuts) 2 s20States #[] s20Links (0, 0) (fun _ => [])
def s20RootAt (token : Nat) : Bool :=
  let s := rootState s20Stk 3 token
  !dagAllowedRoot s20Wit s.2.1 || dagLocal s20Mask s20Goal none (dagKnownCloses s20Goal s20Cuts) s ||
  dagRef 2 s20States #[] s20Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20RBlock0 : treeBlock 0 32 s20RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NBlock0 : treeBlock 0 2 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20Stk s20Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s20Stk; decide +kernel) (by decide +kernel)
    (show Known s20Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s6Stock) (by decide +kernel) s20RBlock0 s20NBlock0
def s21Mask : Nat := 0x19c8000
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21Stk : List Nat := projectDAGStock s21Mask sBase [3, 4, 7, 8, 9]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21Stk, 4, s21Goal)
def s21Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact]
def s21Wit := unpackWitnesses s21Stk []
def s21Links := dagLookupLinks 0x882 0x1e0d 4 2 5 1 1 3
def s21Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x3834 i
def s21States := dagTrace s21Mask s21Stk 3 s21Data
def s21Check := dagCheckNode s21Mask s21Goal none (dagKnownCloses s21Goal s21Cuts) 2 s21States #[] s21Links (0, 0) (fun _ => [])
def s21RootAt (token : Nat) : Bool :=
  let s := rootState s21Stk 3 token
  !dagAllowedRoot s21Wit s.2.1 || dagLocal s21Mask s21Goal none (dagKnownCloses s21Goal s21Cuts) s ||
  dagRef 2 s21States #[] s21Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RBlock0 : treeBlock 0 32 s21RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NBlock0 : treeBlock 0 2 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21Stk s21Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s21Stk; decide +kernel) (by decide +kernel)
    (show Known s21Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s7Stock) (by decide +kernel) s21RBlock0 s21NBlock0
def s22Mask : Nat := 0xe70000
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22Stk : List Nat := projectDAGStock s22Mask sBase [3, 5, 6, 7, 9]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22Stk, 4, s22Goal)
def s22Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s5Fact]
def s22Wit := unpackWitnesses s22Stk []
def s22Links := dagLookupLinks 0xccc3 0x533203 4 2 5 2 1 4
def s22Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x13240c i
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
    (show Known s22Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s4Stock) (by decide +kernel) s22RBlock0 s22NBlock0
def s23Mask : Nat := 0x16b0000
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23Stk : List Nat := projectDAGStock s23Mask sBase [3, 5, 6, 8, 9]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23Stk, 4, s23Goal)
def s23Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s6Fact]
def s23Wit := unpackWitnesses s23Stk []
def s23Links := dagLookupLinks 0xccc3 0x553405 4 2 5 2 1 4
def s23Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x152814 i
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
    (show Known s23Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s6Stock) s4Stock) (by decide +kernel) s23RBlock0 s23NBlock0
def s24Mask : Nat := 0x1ad0000
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24Stk : List Nat := projectDAGStock s24Mask sBase [3, 5, 7, 8, 9]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24Stk, 4, s24Goal)
def s24Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s7Fact]
def s24Wit := unpackWitnesses s24Stk []
def s24Links := dagLookupLinks 0xccc3 0x553405 4 2 5 2 1 4
def s24Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x152814 i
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
    (show Known s24Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s5Stock) (by decide +kernel) s24RBlock0 s24NBlock0
def s25Mask : Nat := 0x1ce0000
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25Stk : List Nat := projectDAGStock s25Mask sBase [3, 6, 7, 8, 9]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25Stk, 4, s25Goal)
def s25Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s7Fact]
def s25Wit := unpackWitnesses s25Stk []
def s25Links := dagLookupLinks 0xccc3 0x593809 4 2 5 2 1 4
def s25Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x193024 i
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
    (show Known s25Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s6Stock) (by decide +kernel) s25RBlock0 s25NBlock0
def s26Mask : Nat := 0x6300c0
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26Stk : List Nat := projectDAGStock s26Mask sBase [1, 3, 5, 6, 9]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26Stk, 4, s26Goal)
def s26Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s4Fact]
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
    (show Known s26Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s0Stock) (by decide +kernel) s26RBlock0 s26NBlock0
def s27Mask : Nat := 0xa50140
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27Stk : List Nat := projectDAGStock s27Mask sBase [1, 3, 5, 7, 9]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27Stk, 3, s27Goal)
def s27Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact]
def s27Wit := unpackWitnesses s27Stk []
def s27Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s27Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s27States := dagTrace s27Mask s27Stk 2 s27Data
def s27Check := dagCheckNode s27Mask s27Goal none (dagKnownCloses s27Goal s27Cuts) 0 s27States #[] s27Links (0, 0) (fun _ => [])
def s27RootAt (token : Nat) : Bool :=
  let s := rootState s27Stk 2 token
  !dagAllowedRoot s27Wit s.2.1 || dagLocal s27Mask s27Goal none (dagKnownCloses s27Goal s27Cuts) s ||
  dagRef 0 s27States #[] s27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RBlock0 : treeBlock 0 32 s27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27Stk s27Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s27Stk; decide +kernel) (by decide +kernel)
    (show Known s27Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s5Stock) (by decide +kernel) s27RBlock0 rfl
def s28Mask : Nat := 0x14a0280
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28Stk : List Nat := projectDAGStock s28Mask sBase [1, 3, 6, 8, 9]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28Stk, 4, s28Goal)
def s28Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s6Fact]
def s28Wit := unpackWitnesses s28Stk []
def s28Links := dagLookupLinks 0xccc3 0x5c3814 4 2 5 2 1 4
def s28Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x1c3050 i
def s28States := dagTrace s28Mask s28Stk 3 s28Data
def s28Check := dagCheckNode s28Mask s28Goal none (dagKnownCloses s28Goal s28Cuts) 3 s28States #[] s28Links (0, 0) (fun _ => [])
def s28RootAt (token : Nat) : Bool :=
  let s := rootState s28Stk 3 token
  !dagAllowedRoot s28Wit s.2.1 || dagLocal s28Mask s28Goal none (dagKnownCloses s28Goal s28Cuts) s ||
  dagRef 3 s28States #[] s28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28RBlock0 : treeBlock 0 32 s28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28NBlock0 : treeBlock 0 3 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28Stk s28Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s28Stk; decide +kernel) (by decide +kernel)
    (show Known s28Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s6Stock) s1Stock) (by decide +kernel) s28RBlock0 s28NBlock0
def s29Mask : Nat := 0x18c0300
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29Stk : List Nat := projectDAGStock s29Mask sBase [1, 3, 7, 8, 9]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29Stk, 3, s29Goal)
def s29Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact]
def s29Wit := unpackWitnesses s29Stk []
def s29Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s29Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s29States := dagTrace s29Mask s29Stk 2 s29Data
def s29Check := dagCheckNode s29Mask s29Goal none (dagKnownCloses s29Goal s29Cuts) 0 s29States #[] s29Links (0, 0) (fun _ => [])
def s29RootAt (token : Nat) : Bool :=
  let s := rootState s29Stk 2 token
  !dagAllowedRoot s29Wit s.2.1 || dagLocal s29Mask s29Goal none (dagKnownCloses s29Goal s29Cuts) s ||
  dagRef 0 s29States #[] s29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29RBlock0 : treeBlock 0 32 s29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29Stk s29Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s29Stk; decide +kernel) (by decide +kernel)
    (show Known s29Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s7Stock) (by decide +kernel) s29RBlock0 rfl
def s30Mask : Nat := 0x631800
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30Stk : List Nat := projectDAGStock s30Mask sBase [2, 3, 5, 6, 9]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30Stk, 3, s30Goal)
def s30Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact]
def s30Wit := unpackWitnesses s30Stk []
def s30Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s30Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s30States := dagTrace s30Mask s30Stk 2 s30Data
def s30Check := dagCheckNode s30Mask s30Goal none (dagKnownCloses s30Goal s30Cuts) 0 s30States #[] s30Links (0, 0) (fun _ => [])
def s30RootAt (token : Nat) : Bool :=
  let s := rootState s30Stk 2 token
  !dagAllowedRoot s30Wit s.2.1 || dagLocal s30Mask s30Goal none (dagKnownCloses s30Goal s30Cuts) s ||
  dagRef 0 s30States #[] s30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30RBlock0 : treeBlock 0 32 s30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30Stk s30Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s30Stk; decide +kernel) (by decide +kernel)
    (show Known s30Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s4Stock) (by decide +kernel) s30RBlock0 rfl
def s31Mask : Nat := 0xa52800
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31Stk : List Nat := projectDAGStock s31Mask sBase [2, 3, 5, 7, 9]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31Stk, 4, s31Goal)
def s31Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s5Fact]
def s31Wit := unpackWitnesses s31Stk []
def s31Links := dagLookupLinks 0xccc3 0x5c3814 4 2 5 2 1 4
def s31Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x1c3050 i
def s31States := dagTrace s31Mask s31Stk 3 s31Data
def s31Check := dagCheckNode s31Mask s31Goal none (dagKnownCloses s31Goal s31Cuts) 3 s31States #[] s31Links (0, 0) (fun _ => [])
def s31RootAt (token : Nat) : Bool :=
  let s := rootState s31Stk 3 token
  !dagAllowedRoot s31Wit s.2.1 || dagLocal s31Mask s31Goal none (dagKnownCloses s31Goal s31Cuts) s ||
  dagRef 3 s31States #[] s31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RBlock0 : treeBlock 0 32 s31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31NBlock0 : treeBlock 0 3 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31Stk s31Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s31Stk; decide +kernel) (by decide +kernel)
    (show Known s31Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s2Stock) (by decide +kernel) s31RBlock0 s31NBlock0
def s32Mask : Nat := 0x14a5000
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32Stk : List Nat := projectDAGStock s32Mask sBase [2, 3, 6, 8, 9]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32Stk, 3, s32Goal)
def s32Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact]
def s32Wit := unpackWitnesses s32Stk []
def s32Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s32Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s32States := dagTrace s32Mask s32Stk 2 s32Data
def s32Check := dagCheckNode s32Mask s32Goal none (dagKnownCloses s32Goal s32Cuts) 0 s32States #[] s32Links (0, 0) (fun _ => [])
def s32RootAt (token : Nat) : Bool :=
  let s := rootState s32Stk 2 token
  !dagAllowedRoot s32Wit s.2.1 || dagLocal s32Mask s32Goal none (dagKnownCloses s32Goal s32Cuts) s ||
  dagRef 0 s32States #[] s32Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32RBlock0 : treeBlock 0 32 s32RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32Stk s32Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s32Stk; decide +kernel) (by decide +kernel)
    (show Known s32Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s6Stock) (by decide +kernel) s32RBlock0 rfl
def s33Mask : Nat := 0x18c6000
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33Stk : List Nat := projectDAGStock s33Mask sBase [2, 3, 7, 8, 9]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33Stk, 4, s33Goal)
def s33Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s7Fact]
def s33Wit := unpackWitnesses s33Stk []
def s33Links := dagLookupLinks 0xccc3 0x5c3814 4 2 5 2 1 4
def s33Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x1c3050 i
def s33States := dagTrace s33Mask s33Stk 3 s33Data
def s33Check := dagCheckNode s33Mask s33Goal none (dagKnownCloses s33Goal s33Cuts) 3 s33States #[] s33Links (0, 0) (fun _ => [])
def s33RootAt (token : Nat) : Bool :=
  let s := rootState s33Stk 3 token
  !dagAllowedRoot s33Wit s.2.1 || dagLocal s33Mask s33Goal none (dagKnownCloses s33Goal s33Cuts) s ||
  dagRef 3 s33States #[] s33Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RBlock0 : treeBlock 0 32 s33RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33NBlock0 : treeBlock 0 3 s33Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33Stk s33Goal 4 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s33Stk; decide +kernel) (by decide +kernel)
    (show Known s33Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s3Stock) (by decide +kernel) s33RBlock0 s33NBlock0
def s34Mask : Nat := 0x781e0
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34Stk : List Nat := projectDAGStock s34Mask sBase [1, 4, 5, 6, 7, 3]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34Stk, 3, s34Goal)
def s34Cuts : List (Nat × List Nat × Nat × Nat) := []
def s34Wit := unpackWitnesses s34Stk []
def s34Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s34Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s34States := dagTrace s34Mask s34Stk 2 s34Data
def s34Check := dagCheckNode s34Mask s34Goal none (dagKnownCloses s34Goal s34Cuts) 0 s34States #[] s34Links (0, 0) (fun _ => [])
def s34RootAt (token : Nat) : Bool :=
  let s := rootState s34Stk 2 token
  !dagAllowedRoot s34Wit s.2.1 || dagLocal s34Mask s34Goal none (dagKnownCloses s34Goal s34Cuts) s ||
  dagRef 0 s34States #[] s34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34RBlock0 : treeBlock 0 64 s34RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34Stk s34Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s34Stk; decide +kernel) (by decide +kernel)
    (show Known s34Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s34RBlock0 rfl
def s35Mask : Nat := 0xe83a0
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35Stk : List Nat := projectDAGStock s35Mask sBase [1, 4, 6, 7, 8, 3]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35Stk, 3, s35Goal)
def s35Cuts : List (Nat × List Nat × Nat × Nat) := []
def s35Wit := unpackWitnesses s35Stk []
def s35Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s35Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s35States := dagTrace s35Mask s35Stk 2 s35Data
def s35Check := dagCheckNode s35Mask s35Goal none (dagKnownCloses s35Goal s35Cuts) 0 s35States #[] s35Links (0, 0) (fun _ => [])
def s35RootAt (token : Nat) : Bool :=
  let s := rootState s35Stk 2 token
  !dagAllowedRoot s35Wit s.2.1 || dagLocal s35Mask s35Goal none (dagKnownCloses s35Goal s35Cuts) s ||
  dagRef 0 s35States #[] s35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35RBlock0 : treeBlock 0 64 s35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35Stk s35Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s35Stk; decide +kernel) (by decide +kernel)
    (show Known s35Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s35RBlock0 rfl
def s36Mask : Nat := 0xf001e0
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36Stk : List Nat := projectDAGStock s36Mask sBase [1, 4, 5, 6, 7, 9]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36Stk, 4, s36Goal)
def s36Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact]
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
    (show Known s36Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s8Stock) (by decide +kernel) s36RBlock0 rfl
def s37Mask : Nat := 0x1d003a0
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37Stk : List Nat := projectDAGStock s37Mask sBase [1, 4, 6, 7, 8, 9]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37Stk, 4, s37Goal)
def s37Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact]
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
    (show Known s37Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s9Stock) (by decide +kernel) s37RBlock0 rfl
def s38Mask : Nat := 0x1e003c0
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38Stk : List Nat := projectDAGStock s38Mask sBase [1, 5, 6, 7, 8, 9]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38Stk, 4, s38Goal)
def s38Cuts : List (Nat × List Nat × Nat × Nat) := [s11Fact]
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
    (show Known s38Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s11Stock) (by decide +kernel) s38RBlock0 rfl
def s39Mask : Nat := 0x7bc00
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39Stk : List Nat := projectDAGStock s39Mask sBase [2, 4, 5, 6, 7, 3]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39Stk, 3, s39Goal)
def s39Cuts : List (Nat × List Nat × Nat × Nat) := []
def s39Wit := unpackWitnesses s39Stk []
def s39Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s39Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s39States := dagTrace s39Mask s39Stk 2 s39Data
def s39Check := dagCheckNode s39Mask s39Goal none (dagKnownCloses s39Goal s39Cuts) 0 s39States #[] s39Links (0, 0) (fun _ => [])
def s39RootAt (token : Nat) : Bool :=
  let s := rootState s39Stk 2 token
  !dagAllowedRoot s39Wit s.2.1 || dagLocal s39Mask s39Goal none (dagKnownCloses s39Goal s39Cuts) s ||
  dagRef 0 s39States #[] s39Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RBlock0 : treeBlock 0 64 s39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39Stk s39Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s39Stk; decide +kernel) (by decide +kernel)
    (show Known s39Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s39RBlock0 rfl
def s40Mask : Nat := 0xef400
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40Stk : List Nat := projectDAGStock s40Mask sBase [2, 4, 6, 7, 8, 3]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40Stk, 3, s40Goal)
def s40Cuts : List (Nat × List Nat × Nat × Nat) := []
def s40Wit := unpackWitnesses s40Stk []
def s40Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s40Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s40States := dagTrace s40Mask s40Stk 2 s40Data
def s40Check := dagCheckNode s40Mask s40Goal none (dagKnownCloses s40Goal s40Cuts) 0 s40States #[] s40Links (0, 0) (fun _ => [])
def s40RootAt (token : Nat) : Bool :=
  let s := rootState s40Stk 2 token
  !dagAllowedRoot s40Wit s.2.1 || dagLocal s40Mask s40Goal none (dagKnownCloses s40Goal s40Cuts) s ||
  dagRef 0 s40States #[] s40Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40RBlock0 : treeBlock 0 64 s40RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40Stk s40Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s40Stk; decide +kernel) (by decide +kernel)
    (show Known s40Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s40RBlock0 rfl
def s41Mask : Nat := 0xf03c00
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41Stk : List Nat := projectDAGStock s41Mask sBase [2, 4, 5, 6, 7, 9]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41Stk, 4, s41Goal)
def s41Cuts : List (Nat × List Nat × Nat × Nat) := [s13Fact]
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
    (show Known s41Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s13Stock) (by decide +kernel) s41RBlock0 rfl
def s42Mask : Nat := 0x1d07400
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42Stk : List Nat := projectDAGStock s42Mask sBase [2, 4, 6, 7, 8, 9]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42Stk, 4, s42Goal)
def s42Cuts : List (Nat × List Nat × Nat × Nat) := [s14Fact]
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
    (show Known s42Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s14Stock) (by decide +kernel) s42RBlock0 rfl
def s43Mask : Nat := 0x1e07800
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43Stk : List Nat := projectDAGStock s43Mask sBase [2, 5, 6, 7, 8, 9]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43Stk, 4, s43Goal)
def s43Cuts : List (Nat × List Nat × Nat × Nat) := [s16Fact]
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
    (show Known s43Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s16Stock) (by decide +kernel) s43RBlock0 rfl
def s44Mask : Nat := 0xf78000
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44Stk : List Nat := projectDAGStock s44Mask sBase [3, 4, 5, 6, 7, 9]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44Stk, 5, s44Goal)
def s44Cuts : List (Nat × List Nat × Nat × Nat) := [s18Fact, s19Fact, s22Fact]
def s44Wit := unpackWitnesses s44Stk []
def s44Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s44Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s44States := dagTrace s44Mask s44Stk 4 s44Data
def s44Check := dagCheckNode s44Mask s44Goal none (dagKnownCloses s44Goal s44Cuts) 0 s44States #[] s44Links (0, 0) (fun _ => [])
def s44RootAt (token : Nat) : Bool :=
  let s := rootState s44Stk 4 token
  !dagAllowedRoot s44Wit s.2.1 || dagLocal s44Mask s44Goal none (dagKnownCloses s44Goal s44Cuts) s ||
  dagRef 0 s44States #[] s44Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44RBlock0 : treeBlock 0 64 s44RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44Stk s44Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s44Stk; decide +kernel) (by decide +kernel)
    (show Known s44Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s22Stock) s19Stock) s18Stock) (by decide +kernel) s44RBlock0 rfl
def s45Mask : Nat := 0x1de8000
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45Stk : List Nat := projectDAGStock s45Mask sBase [3, 4, 6, 7, 8, 9]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45Stk, 5, s45Goal)
def s45Cuts : List (Nat × List Nat × Nat × Nat) := [s20Fact, s21Fact, s25Fact]
def s45Wit := unpackWitnesses s45Stk []
def s45Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s45Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s45States := dagTrace s45Mask s45Stk 4 s45Data
def s45Check := dagCheckNode s45Mask s45Goal none (dagKnownCloses s45Goal s45Cuts) 0 s45States #[] s45Links (0, 0) (fun _ => [])
def s45RootAt (token : Nat) : Bool :=
  let s := rootState s45Stk 4 token
  !dagAllowedRoot s45Wit s.2.1 || dagLocal s45Mask s45Goal none (dagKnownCloses s45Goal s45Cuts) s ||
  dagRef 0 s45States #[] s45Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45RBlock0 : treeBlock 0 64 s45RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45Stk s45Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s45Stk; decide +kernel) (by decide +kernel)
    (show Known s45Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s25Stock) s21Stock) s20Stock) (by decide +kernel) s45RBlock0 rfl
def s46Mask : Nat := 0x1ef0000
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46Stk : List Nat := projectDAGStock s46Mask sBase [3, 5, 6, 7, 8, 9]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46Stk, 5, s46Goal)
def s46Cuts : List (Nat × List Nat × Nat × Nat) := [s22Fact, s23Fact, s24Fact, s25Fact]
def s46Wit := unpackWitnesses s46Stk []
def s46Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s46Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s46States := dagTrace s46Mask s46Stk 4 s46Data
def s46Check := dagCheckNode s46Mask s46Goal none (dagKnownCloses s46Goal s46Cuts) 0 s46States #[] s46Links (0, 0) (fun _ => [])
def s46RootAt (token : Nat) : Bool :=
  let s := rootState s46Stk 4 token
  !dagAllowedRoot s46Wit s.2.1 || dagLocal s46Mask s46Goal none (dagKnownCloses s46Goal s46Cuts) s ||
  dagRef 0 s46States #[] s46Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46RBlock0 : treeBlock 0 64 s46RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46Stk s46Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s46Stk; decide +kernel) (by decide +kernel)
    (show Known s46Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s25Stock) s24Stock) s23Stock) s22Stock) (by decide +kernel) s46RBlock0 rfl
def s47Mask : Nat := 0x7380e0
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47Stk : List Nat := projectDAGStock s47Mask sBase [1, 3, 4, 5, 6, 9]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47Stk, 5, s47Goal)
def s47Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact, s26Fact, s18Fact]
def s47Wit := unpackWitnesses s47Stk []
def s47Links := dagLookupLinks 0xcc61 0x2c6883c038 4 2 10 2 1 3
def s47Data : (Nat → Nat × Nat) := fun i => decodeNode 2 12 0xc690790e0 i
def s47States := dagTrace s47Mask s47Stk 4 s47Data
def s47Check := dagCheckNode s47Mask s47Goal none (dagKnownCloses s47Goal s47Cuts) 3 s47States #[] s47Links (0, 0) (fun _ => [])
def s47RootAt (token : Nat) : Bool :=
  let s := rootState s47Stk 4 token
  !dagAllowedRoot s47Wit s.2.1 || dagLocal s47Mask s47Goal none (dagKnownCloses s47Goal s47Cuts) s ||
  dagRef 3 s47States #[] s47Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47RBlock0 : treeBlock 0 64 s47RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47NBlock0 : treeBlock 0 3 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47Stk s47Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s47Stk; decide +kernel) (by decide +kernel)
    (show Known s47Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s18Stock) s26Stock) s8Stock) (by decide +kernel) s47RBlock0 s47NBlock0
def s48Mask : Nat := 0xb58160
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48Stk : List Nat := projectDAGStock s48Mask sBase [1, 3, 4, 5, 7, 9]
def s48Fact : (Nat × List Nat × Nat × Nat) := (s48Mask, s48Stk, 4, s48Goal)
def s48Cuts : List (Nat × List Nat × Nat × Nat) := [s19Fact]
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
    (show Known s48Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s19Stock) (by decide +kernel) s48RBlock0 rfl
def s49Mask : Nat := 0xd681a0
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49Stk : List Nat := projectDAGStock s49Mask sBase [1, 3, 4, 6, 7, 9]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49Stk, 3, s49Goal)
def s49Cuts : List (Nat × List Nat × Nat × Nat) := []
def s49Wit := unpackWitnesses s49Stk []
def s49Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s49Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s49States := dagTrace s49Mask s49Stk 2 s49Data
def s49Check := dagCheckNode s49Mask s49Goal none (dagKnownCloses s49Goal s49Cuts) 0 s49States #[] s49Links (0, 0) (fun _ => [])
def s49RootAt (token : Nat) : Bool :=
  let s := rootState s49Stk 2 token
  !dagAllowedRoot s49Wit s.2.1 || dagLocal s49Mask s49Goal none (dagKnownCloses s49Goal s49Cuts) s ||
  dagRef 0 s49States #[] s49Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49RBlock0 : treeBlock 0 64 s49RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : Lower s49Mask s49Stk s49Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s49Stk; decide +kernel) (by decide +kernel)
    (show Known s49Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s49RBlock0 rfl
def s50Mask : Nat := 0x15a82a0
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50Stk : List Nat := projectDAGStock s50Mask sBase [1, 3, 4, 6, 8, 9]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50Stk, 5, s50Goal)
def s50Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s28Fact, s20Fact]
def s50Wit := unpackWitnesses s50Stk []
def s50Links := dagLookupLinks 0xcc61 0x2c78834038 4 2 10 2 1 3
def s50Data : (Nat → Nat × Nat) := fun i => decodeNode 2 12 0xc790690e0 i
def s50States := dagTrace s50Mask s50Stk 4 s50Data
def s50Check := dagCheckNode s50Mask s50Goal none (dagKnownCloses s50Goal s50Cuts) 3 s50States #[] s50Links (0, 0) (fun _ => [])
def s50RootAt (token : Nat) : Bool :=
  let s := rootState s50Stk 4 token
  !dagAllowedRoot s50Wit s.2.1 || dagLocal s50Mask s50Goal none (dagKnownCloses s50Goal s50Cuts) s ||
  dagRef 3 s50States #[] s50Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50RBlock0 : treeBlock 0 64 s50RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50NBlock0 : treeBlock 0 3 s50Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : Lower s50Mask s50Stk s50Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s50Stk; decide +kernel) (by decide +kernel)
    (show Known s50Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s20Stock) s28Stock) s9Stock) (by decide +kernel) s50RBlock0 s50NBlock0
def s51Mask : Nat := 0x19c8320
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51Stk : List Nat := projectDAGStock s51Mask sBase [1, 3, 4, 7, 8, 9]
def s51Fact : (Nat × List Nat × Nat × Nat) := (s51Mask, s51Stk, 4, s51Goal)
def s51Cuts : List (Nat × List Nat × Nat × Nat) := [s21Fact]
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
    (show Known s51Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s21Stock) (by decide +kernel) s51RBlock0 rfl
def s52Mask : Nat := 0xe701c0
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52Stk : List Nat := projectDAGStock s52Mask sBase [1, 3, 5, 6, 7, 9]
def s52Fact : (Nat × List Nat × Nat × Nat) := (s52Mask, s52Stk, 6, s52Goal)
def s52Cuts : List (Nat × List Nat × Nat × Nat) := [s22Fact, s26Fact, s10Fact, s0Fact, s27Fact, s5Fact, s4Fact]
def s52Wit := unpackWitnesses s52Stk []
def s52Links := dagLookupLinks 0xa019c29a19a09a09629609419409218668418408408217c37c07c07827807617417027007007006c26c06a16a06816046006005c25a15a05a05815235205205015005005005004a34a03893613603603603412c42c02a12a0281280261260241202010 0x3d31c3c31c3801c3a0343d9343c6343a3303863440c403f9403e63c3b31c390343701c3301033628359343401c320103001c2f0102d0281201c1631d2b012289342732823012236282562a246281731d220122062a1f0121b01c1b6281d9341c3281a01c120100262013314120080192c1862a17620163141501e1401d1101c100120d0080b0100b31e0e62a0d02a0c0120a0100803406028020100202803329010123603f3103e2e03d2c03b2a03a2903926037210361e0351902f0f02e0902d0701f0501b040170000f 12 5 12 7 1 6
def s52Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x620379406ec78de4d1e31a3c31c6e660e80d1bb1a3801c6e07e024d1900e3262866020c80f8000e2f0105e07a000a1681d8001256074000e4049a273284e06e018a913142262846024880d803151f0123e06a024d0d1941a62836038680bc0315106202062840078800e90314240104807080091002e00c54280a850090a31e16020280b4001a0801f000501806c000b803290205008048080780 i
def s52States := dagTrace s52Mask s52Stk 5 s52Data
def s52Check := dagCheckNode s52Mask s52Goal none (dagKnownCloses s52Goal s52Cuts) 65 s52States #[] s52Links (0, 0) (fun _ => [])
def s52RootAt (token : Nat) : Bool :=
  let s := rootState s52Stk 5 token
  !dagAllowedRoot s52Wit s.2.1 || dagLocal s52Mask s52Goal none (dagKnownCloses s52Goal s52Cuts) s ||
  dagRef 65 s52States #[] s52Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52RBlock0 : treeBlock 0 64 s52RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52NBlock0 : treeBlock 0 64 s52Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52NBlock64 : treeBlock 64 1 s52Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : Lower s52Mask s52Stk s52Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s52Stk; decide +kernel) (by decide +kernel)
    (show Known s52Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s5Stock) s27Stock) s0Stock) s10Stock) s26Stock) s22Stock) (by decide +kernel) s52RBlock0 (@treeBlock_merge 0 64 1 s52Check s52NBlock0 s52NBlock64)
def s53Mask : Nat := 0x16b02c0
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53Stk : List Nat := projectDAGStock s53Mask sBase [1, 3, 5, 6, 8, 9]
def s53Fact : (Nat × List Nat × Nat × Nat) := (s53Mask, s53Stk, 4, s53Goal)
def s53Cuts : List (Nat × List Nat × Nat × Nat) := [s11Fact]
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
    (show Known s53Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s11Stock) (by decide +kernel) s53RBlock0 rfl
def s54Mask : Nat := 0x1ad0340
abbrev s54Goal : Nat := sGoal &&& s54Mask
abbrev s54Stk : List Nat := projectDAGStock s54Mask sBase [1, 3, 5, 7, 8, 9]
def s54Fact : (Nat × List Nat × Nat × Nat) := (s54Mask, s54Stk, 4, s54Goal)
def s54Cuts : List (Nat × List Nat × Nat × Nat) := [s24Fact]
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
    (show Known s54Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s24Stock) (by decide +kernel) s54RBlock0 rfl
def s55Mask : Nat := 0x1ce0380
abbrev s55Goal : Nat := sGoal &&& s55Mask
abbrev s55Stk : List Nat := projectDAGStock s55Mask sBase [1, 3, 6, 7, 8, 9]
def s55Fact : (Nat × List Nat × Nat × Nat) := (s55Mask, s55Stk, 6, s55Goal)
def s55Cuts : List (Nat × List Nat × Nat × Nat) := [s25Fact, s28Fact, s12Fact, s1Fact, s29Fact, s7Fact, s6Fact]
def s55Wit := unpackWitnesses s55Stk []
def s55Links := dagLookupLinks 0xa019e19a29a09a09629609419409218668418408218207c37c07c07827807807427407217207016846806806426216206206015a35a05a05a05a05a05a05434294014004004003e13643603413213203012c22c02c02a12a0281280261222220201010 0x380283d3283c3283a0283d6343c3343a3343893040c3c3f9403e6403b33439034370283401c34328356343302832010300282f0102d6342c31c28012280282a32a293281c31e2701e2532a2401e2001c20328226342131c1f028046200c314180080392c0d6201d32a1c3141b01e1a012190111701014008120101201e1532a1402a1301e1101c0f0280c0100c01c0d31d0b01208028040100401c0531d03012010283603f3103e2e03d2b03b2603a230391e03716036100350e02f0a02e0902d0701f0601b020170000f 12 5 12 7 1 6
def s55Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x61e379406ec80dd8d1e19a3c3346e668e80d1bc98380286e07e018d191943402864020c80f800142f0105e07a018d1618e2c03b006549cca138142801e4e07400ca9200f2403900c687cc70f994200283e06e00ca8b98a1701e2e0245c044b804180102e06c00ca888151101e2203c48070881a800281e05e00c74580e0c0121605c000b400140801f0003600c74180e040120602e000a0080780 i
def s55States := dagTrace s55Mask s55Stk 5 s55Data
def s55Check := dagCheckNode s55Mask s55Goal none (dagKnownCloses s55Goal s55Cuts) 65 s55States #[] s55Links (0, 0) (fun _ => [])
def s55RootAt (token : Nat) : Bool :=
  let s := rootState s55Stk 5 token
  !dagAllowedRoot s55Wit s.2.1 || dagLocal s55Mask s55Goal none (dagKnownCloses s55Goal s55Cuts) s ||
  dagRef 65 s55States #[] s55Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RBlock0 : treeBlock 0 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55NBlock0 : treeBlock 0 64 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55NBlock64 : treeBlock 64 1 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : Lower s55Mask s55Stk s55Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s55Stk; decide +kernel) (by decide +kernel)
    (show Known s55Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s6Stock) s7Stock) s29Stock) s1Stock) s12Stock) s28Stock) s25Stock) (by decide +kernel) s55RBlock0 (@treeBlock_merge 0 64 1 s55Check s55NBlock0 s55NBlock64)
def s56Mask : Nat := 0x739c00
abbrev s56Goal : Nat := sGoal &&& s56Mask
abbrev s56Stk : List Nat := projectDAGStock s56Mask sBase [2, 3, 4, 5, 6, 9]
def s56Fact : (Nat × List Nat × Nat × Nat) := (s56Mask, s56Stk, 4, s56Goal)
def s56Cuts : List (Nat × List Nat × Nat × Nat) := [s18Fact]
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
    (show Known s56Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s18Stock) (by decide +kernel) s56RBlock0 rfl
def s57Mask : Nat := 0xb5ac00
abbrev s57Goal : Nat := sGoal &&& s57Mask
abbrev s57Stk : List Nat := projectDAGStock s57Mask sBase [2, 3, 4, 5, 7, 9]
def s57Fact : (Nat × List Nat × Nat × Nat) := (s57Mask, s57Stk, 5, s57Goal)
def s57Cuts : List (Nat × List Nat × Nat × Nat) := [s13Fact, s31Fact, s19Fact]
def s57Wit := unpackWitnesses s57Stk []
def s57Links := dagLookupLinks 0xcc61 0x2c6883c038 4 2 10 2 1 3
def s57Data : (Nat → Nat × Nat) := fun i => decodeNode 2 12 0xc690790e0 i
def s57States := dagTrace s57Mask s57Stk 4 s57Data
def s57Check := dagCheckNode s57Mask s57Goal none (dagKnownCloses s57Goal s57Cuts) 3 s57States #[] s57Links (0, 0) (fun _ => [])
def s57RootAt (token : Nat) : Bool :=
  let s := rootState s57Stk 4 token
  !dagAllowedRoot s57Wit s.2.1 || dagLocal s57Mask s57Goal none (dagKnownCloses s57Goal s57Cuts) s ||
  dagRef 3 s57States #[] s57Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RBlock0 : treeBlock 0 64 s57RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57NBlock0 : treeBlock 0 3 s57Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Stock : Lower s57Mask s57Stk s57Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s57Stk; decide +kernel) (by decide +kernel)
    (show Known s57Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s19Stock) s31Stock) s13Stock) (by decide +kernel) s57RBlock0 s57NBlock0
def s58Mask : Nat := 0xd6b400
abbrev s58Goal : Nat := sGoal &&& s58Mask
abbrev s58Stk : List Nat := projectDAGStock s58Mask sBase [2, 3, 4, 6, 7, 9]
def s58Fact : (Nat × List Nat × Nat × Nat) := (s58Mask, s58Stk, 3, s58Goal)
def s58Cuts : List (Nat × List Nat × Nat × Nat) := []
def s58Wit := unpackWitnesses s58Stk []
def s58Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s58Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s58States := dagTrace s58Mask s58Stk 2 s58Data
def s58Check := dagCheckNode s58Mask s58Goal none (dagKnownCloses s58Goal s58Cuts) 0 s58States #[] s58Links (0, 0) (fun _ => [])
def s58RootAt (token : Nat) : Bool :=
  let s := rootState s58Stk 2 token
  !dagAllowedRoot s58Wit s.2.1 || dagLocal s58Mask s58Goal none (dagKnownCloses s58Goal s58Cuts) s ||
  dagRef 0 s58States #[] s58Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58RBlock0 : treeBlock 0 64 s58RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Stock : Lower s58Mask s58Stk s58Goal 3 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s58Stk; decide +kernel) (by decide +kernel)
    (show Known s58Cuts from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) s58RBlock0 rfl
def s59Mask : Nat := 0x15ad400
abbrev s59Goal : Nat := sGoal &&& s59Mask
abbrev s59Stk : List Nat := projectDAGStock s59Mask sBase [2, 3, 4, 6, 8, 9]
def s59Fact : (Nat × List Nat × Nat × Nat) := (s59Mask, s59Stk, 4, s59Goal)
def s59Cuts : List (Nat × List Nat × Nat × Nat) := [s20Fact]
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
    (show Known s59Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s20Stock) (by decide +kernel) s59RBlock0 rfl
def s60Mask : Nat := 0x19ce400
abbrev s60Goal : Nat := sGoal &&& s60Mask
abbrev s60Stk : List Nat := projectDAGStock s60Mask sBase [2, 3, 4, 7, 8, 9]
def s60Fact : (Nat × List Nat × Nat × Nat) := (s60Mask, s60Stk, 5, s60Goal)
def s60Cuts : List (Nat × List Nat × Nat × Nat) := [s14Fact, s33Fact, s21Fact]
def s60Wit := unpackWitnesses s60Stk []
def s60Links := dagLookupLinks 0xcc61 0x2c78834038 4 2 10 2 1 3
def s60Data : (Nat → Nat × Nat) := fun i => decodeNode 2 12 0xc790690e0 i
def s60States := dagTrace s60Mask s60Stk 4 s60Data
def s60Check := dagCheckNode s60Mask s60Goal none (dagKnownCloses s60Goal s60Cuts) 3 s60States #[] s60Links (0, 0) (fun _ => [])
def s60RootAt (token : Nat) : Bool :=
  let s := rootState s60Stk 4 token
  !dagAllowedRoot s60Wit s.2.1 || dagLocal s60Mask s60Goal none (dagKnownCloses s60Goal s60Cuts) s ||
  dagRef 3 s60States #[] s60Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RBlock0 : treeBlock 0 64 s60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60NBlock0 : treeBlock 0 3 s60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Stock : Lower s60Mask s60Stk s60Goal 5 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s60Stk; decide +kernel) (by decide +kernel)
    (show Known s60Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s21Stock) s33Stock) s14Stock) (by decide +kernel) s60RBlock0 s60NBlock0
def s61Mask : Nat := 0xe73800
abbrev s61Goal : Nat := sGoal &&& s61Mask
abbrev s61Stk : List Nat := projectDAGStock s61Mask sBase [2, 3, 5, 6, 7, 9]
def s61Fact : (Nat × List Nat × Nat × Nat) := (s61Mask, s61Stk, 6, s61Goal)
def s61Cuts : List (Nat × List Nat × Nat × Nat) := [s22Fact, s31Fact, s15Fact, s2Fact, s30Fact, s4Fact, s5Fact]
def s61Wit := unpackWitnesses s61Stk []
def s61Links := dagLookupLinks 0x9e29c19a19a09a09629609419409218668418408408217c37c07c07827807617417027006e16e06e06c16636606416406406406405e35e04c94a14a04a04a04814044004003c23c03a13a03a03813043003002c22c02a12a0281261260241202200010 0x3d31c3801c3c31c3a0283d9343c6343a3303893440c403f9403e63c3b31c390283701c3301033328356343402832010300282f0102d01c1e0102231e2b01e2601c2662828934273282501c1e010036201f3141e0080292c2362a0f620223142101e2001d1d01c1c01219008170101731e1a62a1902a180121601014934133280e0120e6281162a106280f31d0d0120b62a0a012080280601c030100302804329020123603f3103e2e03d2c03b2a03a29039240371b036150351202f0c02e0902d0701f0501b010170000f 12 5 12 7 1 6
def s61Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x620379406ec78de4d1e31a3c31c6e660e80a1bc9a3801c6e07e018d190143232866020c80f800142f0105e07a00071681d8001e56074000e4049a253284ac5098071281b8062a3862870078e00e9c3143c01078070e0091c03600c54580a8b0091631e2e020580d4049a133282605e018a86b140d31d1ac503804868170062a14024280b400140801f000381806c019482028060240805c000780 i
def s61States := dagTrace s61Mask s61Stk 5 s61Data
def s61Check := dagCheckNode s61Mask s61Goal none (dagKnownCloses s61Goal s61Cuts) 65 s61States #[] s61Links (0, 0) (fun _ => [])
def s61RootAt (token : Nat) : Bool :=
  let s := rootState s61Stk 5 token
  !dagAllowedRoot s61Wit s.2.1 || dagLocal s61Mask s61Goal none (dagKnownCloses s61Goal s61Cuts) s ||
  dagRef 65 s61States #[] s61Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61RBlock0 : treeBlock 0 64 s61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61NBlock0 : treeBlock 0 64 s61Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61NBlock64 : treeBlock 64 1 s61Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Stock : Lower s61Mask s61Stk s61Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s61Stk; decide +kernel) (by decide +kernel)
    (show Known s61Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s4Stock) s30Stock) s2Stock) s15Stock) s31Stock) s22Stock) (by decide +kernel) s61RBlock0 (@treeBlock_merge 0 64 1 s61Check s61NBlock0 s61NBlock64)
def s62Mask : Nat := 0x16b5800
abbrev s62Goal : Nat := sGoal &&& s62Mask
abbrev s62Stk : List Nat := projectDAGStock s62Mask sBase [2, 3, 5, 6, 8, 9]
def s62Fact : (Nat × List Nat × Nat × Nat) := (s62Mask, s62Stk, 4, s62Goal)
def s62Cuts : List (Nat × List Nat × Nat × Nat) := [s23Fact]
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
    (show Known s62Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s23Stock) (by decide +kernel) s62RBlock0 rfl
def s63Mask : Nat := 0x1ad6800
abbrev s63Goal : Nat := sGoal &&& s63Mask
abbrev s63Stk : List Nat := projectDAGStock s63Mask sBase [2, 3, 5, 7, 8, 9]
def s63Fact : (Nat × List Nat × Nat × Nat) := (s63Mask, s63Stk, 4, s63Goal)
def s63Cuts : List (Nat × List Nat × Nat × Nat) := [s16Fact]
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
    (show Known s63Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s16Stock) (by decide +kernel) s63RBlock0 rfl
def s64Mask : Nat := 0x1ce7000
abbrev s64Goal : Nat := sGoal &&& s64Mask
abbrev s64Stk : List Nat := projectDAGStock s64Mask sBase [2, 3, 6, 7, 8, 9]
def s64Fact : (Nat × List Nat × Nat × Nat) := (s64Mask, s64Stk, 6, s64Goal)
def s64Cuts : List (Nat × List Nat × Nat × Nat) := [s25Fact, s33Fact, s17Fact, s3Fact, s32Fact, s6Fact, s7Fact]
def s64Wit := unpackWitnesses s64Stk []
def s64Links := dagLookupLinks 0xa019c29a19a09a09629609419409218668418408218207c37c07c07827617607607416e36e06e06e06e06e06835695415405405405214a44a04a04624604414404404213a43a03a03623603413213203012c22c02c02a1281280261222220220201010 0x3801c3d3283a0283c3283d6343c3343a6343893040c3c3f9403e6403b334390343701c3401c3402835334330283201c300282f01c2b01c2b3282d6342c31c2a028056200c314240080492c0d6202832a163142701e260122501123010200081e0101e01e2132a2002a1f01e1d01c1b6341a31c15012150281832a173281631e1401e1232a1101e0f01c0c0100c0100d31e0b01e0801c050100501c0631d040120101c3603f3103e2e03d2903b2203a1c0391903713036100350e02f0a02e0902d0701f0301b020170000f 12 5 12 7 1 6
def s64Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x61e379406ec80dd8d1e19a3c3346ec68e80d1bc983801c6e07e00cd190143402864038c80f800142f01c5e07a018d1518e2a32856050a80ec01952301e460248c0451804240104607400ca8e8151d01e3a03c78070e81c8063434638680dc0195143282863c500a0a80f140360065444078881a8001c1e05e00c7858080c01e1605c000b4000e0801f0063a1007028090401b0002e00070080780 i
def s64States := dagTrace s64Mask s64Stk 5 s64Data
def s64Check := dagCheckNode s64Mask s64Goal none (dagKnownCloses s64Goal s64Cuts) 65 s64States #[] s64Links (0, 0) (fun _ => [])
def s64RootAt (token : Nat) : Bool :=
  let s := rootState s64Stk 5 token
  !dagAllowedRoot s64Wit s.2.1 || dagLocal s64Mask s64Goal none (dagKnownCloses s64Goal s64Cuts) s ||
  dagRef 65 s64States #[] s64Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64RBlock0 : treeBlock 0 64 s64RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64NBlock0 : treeBlock 0 64 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64NBlock64 : treeBlock 64 1 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Stock : Lower s64Mask s64Stk s64Goal 6 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s64Stk; decide +kernel) (by decide +kernel)
    (show Known s64Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s6Stock) s32Stock) s3Stock) s17Stock) s33Stock) s25Stock) (by decide +kernel) s64RBlock0 (@treeBlock_merge 0 64 1 s64Check s64NBlock0 s64NBlock64)
def s65Mask : Nat := 0xf781e0
abbrev s65Goal : Nat := sGoal &&& s65Mask
abbrev s65Stk : List Nat := projectDAGStock s65Mask sBase [1, 3, 4, 5, 6, 7, 9]
def s65Fact : (Nat × List Nat × Nat × Nat) := (s65Mask, s65Stk, 7, s65Goal)
def s65Cuts : List (Nat × List Nat × Nat × Nat) := [s47Fact, s44Fact, s48Fact, s8Fact, s52Fact, s36Fact, s19Fact, s26Fact, s34Fact, s49Fact, s27Fact, s5Fact, s0Fact, s4Fact]
def s65Wit := unpackWitnesses s65Stk []
def s65Links := dagLookupLinks 0xa4e90a06809c6709862488220809f17c1e1745c1701b16c1b06c1b06c165580d9304b12c0b0248901505010404 0x42ca0fb1c3a0710b343ecd0eb344590103343cca0e028358a0c81c2407070101a070601024ca0831d1ec50702a1a0746008318c8be292d880ab3628ca49b1422078581c1404830100a040302a0a02043360ec50201c060480e20361ec487a041e4003b 10 4 11 6 1 5
def s65Data : (Nat → Nat × Nat) := fun i => decodeNode 6 17 0x640719a42cd1c668fb28719a3a0a1c0f60628640e338c8ac525620299b14ca4a6285328480f14c74c628602a300e98020c0385012283d00cd83628182a14040a070302418790310020ec0 i
def s65States := dagTrace s65Mask s65Stk 6 s65Data
def s65Check := dagCheckNode s65Mask s65Goal none (dagKnownCloses s65Goal s65Cuts) 35 s65States #[] s65Links (0, 0) (fun _ => [])
def s65RootAt (token : Nat) : Bool :=
  let s := rootState s65Stk 6 token
  !dagAllowedRoot s65Wit s.2.1 || dagLocal s65Mask s65Goal none (dagKnownCloses s65Goal s65Cuts) s ||
  dagRef 35 s65States #[] s65Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65RBlock0 : treeBlock 0 128 s65RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65NBlock0 : treeBlock 0 35 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Stock : Lower s65Mask s65Stk s65Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s65Stk; decide +kernel) (by decide +kernel)
    (show Known s65Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s0Stock) s5Stock) s27Stock) s49Stock) s34Stock) s26Stock) s19Stock) s36Stock) s52Stock) s8Stock) s48Stock) s44Stock) s47Stock) (by decide +kernel) s65RBlock0 s65NBlock0
def s66Mask : Nat := 0x1de83a0
abbrev s66Goal : Nat := sGoal &&& s66Mask
abbrev s66Stk : List Nat := projectDAGStock s66Mask sBase [1, 3, 4, 6, 7, 8, 9]
def s66Fact : (Nat × List Nat × Nat × Nat) := (s66Mask, s66Stk, 7, s66Goal)
def s66Cuts : List (Nat × List Nat × Nat × Nat) := [s50Fact, s45Fact, s51Fact, s9Fact, s55Fact, s37Fact, s21Fact, s28Fact, s35Fact, s49Fact, s29Fact, s7Fact, s1Fact, s6Fact]
def s66Wit := unpackWitnesses s66Stk []
def s66Links := dagLookupLinks 0xa4e90a06809c67098624846017c5f07c1d2705c0701c06c5b06c1b06c1b0594d9304b12c0b02c0921505010404 0x426507cc70e80e219343f268764d11620203283c6387007078080e0101a0205cc70b00811010220383d8a873100d31e180222c020d49b1992c30c5454cc8a18e93314240544004850080501008020158a82310089360f258180a8180801c38360f6241e8103c8003b 10 4 12 6 1 5
def s66Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x3101c93484ca1c9347cc71c93474071c07b024d8a92c298a8a31c58041633228c74a314280a8a01c44048a62a2d880b31e2c044b0082c040a07a024d8392c0c0a8362a1188040100c1e40c38040ec0 i
def s66States := dagTrace s66Mask s66Stk 6 s66Data
def s66Check := dagCheckNode s66Mask s66Goal none (dagKnownCloses s66Goal s66Cuts) 35 s66States #[] s66Links (0, 0) (fun _ => [])
def s66RootAt (token : Nat) : Bool :=
  let s := rootState s66Stk 6 token
  !dagAllowedRoot s66Wit s.2.1 || dagLocal s66Mask s66Goal none (dagKnownCloses s66Goal s66Cuts) s ||
  dagRef 35 s66States #[] s66Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RBlock0 : treeBlock 0 128 s66RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66NBlock0 : treeBlock 0 35 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Stock : Lower s66Mask s66Stk s66Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s66Stk; decide +kernel) (by decide +kernel)
    (show Known s66Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s6Stock) s1Stock) s7Stock) s29Stock) s49Stock) s35Stock) s28Stock) s21Stock) s37Stock) s55Stock) s9Stock) s51Stock) s45Stock) s50Stock) (by decide +kernel) s66RBlock0 s66NBlock0
def s67Mask : Nat := 0x1ef03c0
abbrev s67Goal : Nat := sGoal &&& s67Mask
abbrev s67Stk : List Nat := projectDAGStock s67Mask sBase [1, 3, 5, 6, 7, 8, 9]
def s67Fact : (Nat × List Nat × Nat × Nat) := (s67Mask, s67Stk, 7, s67Goal)
def s67Cuts : List (Nat × List Nat × Nat × Nat) := [s11Fact, s46Fact, s54Fact, s52Fact, s53Fact, s24Fact, s55Fact, s38Fact, s23Fact, s26Fact]
def s67Wit := unpackWitnesses s67Stk []
def s67Links := dagLookupLinks 0x80796a685a5858584a2c28282104 0x60509c70c08272a282060a8a0e2b2b463a7c50809042858b6316842c801b 8 3 10 4 1 4
def s67Data : (Nat → Nat × Nat) := fun i => decodeNode 4 14 0x28c16c32b4caa71d4c5102a5071412416805900a041b0 i
def s67States := dagTrace s67Mask s67Stk 6 s67Data
def s67Check := dagCheckNode s67Mask s67Goal none (dagKnownCloses s67Goal s67Cuts) 13 s67States #[] s67Links (0, 0) (fun _ => [])
def s67RootAt (token : Nat) : Bool :=
  let s := rootState s67Stk 6 token
  !dagAllowedRoot s67Wit s.2.1 || dagLocal s67Mask s67Goal none (dagKnownCloses s67Goal s67Cuts) s ||
  dagRef 13 s67States #[] s67Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67RBlock0 : treeBlock 0 128 s67RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67NBlock0 : treeBlock 0 13 s67Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Stock : Lower s67Mask s67Stk s67Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s67Stk; decide +kernel) (by decide +kernel)
    (show Known s67Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s26Stock) s23Stock) s38Stock) s55Stock) s24Stock) s53Stock) s52Stock) s54Stock) s46Stock) s11Stock) (by decide +kernel) s67RBlock0 s67NBlock0
def s68Mask : Nat := 0xf7bc00
abbrev s68Goal : Nat := sGoal &&& s68Mask
abbrev s68Stk : List Nat := projectDAGStock s68Mask sBase [2, 3, 4, 5, 6, 7, 9]
def s68Fact : (Nat × List Nat × Nat × Nat) := (s68Mask, s68Stk, 7, s68Goal)
def s68Cuts : List (Nat × List Nat × Nat × Nat) := [s57Fact, s44Fact, s56Fact, s13Fact, s61Fact, s41Fact, s18Fact, s31Fact, s39Fact, s58Fact, s30Fact, s4Fact, s2Fact, s5Fact]
def s68Wit := unpackWitnesses s68Stk []
def s68Links := dagLookupLinks 0xa4e90a06809c670986248822080a007c5e1745c1701b16c1b06c1b06c165580d9304b12c0b0248901505010404 0x426507cc70e814213343e66874cd11320203343c650700d0d31419028240383807068140c01c2463841880798f0e02a1a02230020c4991792c2cc5454cd8a18e93314220542c0a050090601c0a038180a82804083360e628100a0180901620360f6241e8103c8003b 10 4 12 6 1 5
def s68Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x1901c33484cd1c3347cca1c334740d1c07b018a19028664c8a92c298a8a33628c74a31428c71202a29880c31e300a8c01130020c02828048a07a00cd833140c0a85008140a030120c1e40620040ec0 i
def s68States := dagTrace s68Mask s68Stk 6 s68Data
def s68Check := dagCheckNode s68Mask s68Goal none (dagKnownCloses s68Goal s68Cuts) 35 s68States #[] s68Links (0, 0) (fun _ => [])
def s68RootAt (token : Nat) : Bool :=
  let s := rootState s68Stk 6 token
  !dagAllowedRoot s68Wit s.2.1 || dagLocal s68Mask s68Goal none (dagKnownCloses s68Goal s68Cuts) s ||
  dagRef 35 s68States #[] s68Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68RBlock0 : treeBlock 0 128 s68RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68NBlock0 : treeBlock 0 35 s68Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68Stock : Lower s68Mask s68Stk s68Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s68Stk; decide +kernel) (by decide +kernel)
    (show Known s68Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s2Stock) s4Stock) s30Stock) s58Stock) s39Stock) s31Stock) s18Stock) s41Stock) s61Stock) s13Stock) s56Stock) s44Stock) s57Stock) (by decide +kernel) s68RBlock0 s68NBlock0
def s69Mask : Nat := 0x1def400
abbrev s69Goal : Nat := sGoal &&& s69Mask
abbrev s69Stk : List Nat := projectDAGStock s69Mask sBase [2, 3, 4, 6, 7, 8, 9]
def s69Fact : (Nat × List Nat × Nat × Nat) := (s69Mask, s69Stk, 7, s69Goal)
def s69Cuts : List (Nat × List Nat × Nat × Nat) := [s60Fact, s45Fact, s59Fact, s14Fact, s64Fact, s42Fact, s20Fact, s33Fact, s40Fact, s58Fact, s32Fact, s6Fact, s3Fact, s7Fact]
def s69Wit := unpackWitnesses s69Stk []
def s69Links := dagLookupLinks 0xa4e90a06809c670986248460180200789e0745c1701c06c5b06c1b06c1b0594d9304b12c0b02c0921505010404 0x426507cc70e814219343f268764d11620203283c638700a0780e0e01c306385c070600811010220203d8a873100d3141803c2c048d49b1992c2cc6455880a1951331e2405440078500e0501c08038158a82310089360f258180a8180e01c38360f6241e8103c8003b 10 4 12 6 1 5
def s69Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x3101c93484ca1c9347cc71c934740a1c07b024d8a92c28c71701c5d8c8a62028ca8a31e280a8a01044078a62a2d880b3142c078b0122c070a07a024d8392c0c0a8362a11880401c0c1e40c38040ec0 i
def s69States := dagTrace s69Mask s69Stk 6 s69Data
def s69Check := dagCheckNode s69Mask s69Goal none (dagKnownCloses s69Goal s69Cuts) 35 s69States #[] s69Links (0, 0) (fun _ => [])
def s69RootAt (token : Nat) : Bool :=
  let s := rootState s69Stk 6 token
  !dagAllowedRoot s69Wit s.2.1 || dagLocal s69Mask s69Goal none (dagKnownCloses s69Goal s69Cuts) s ||
  dagRef 35 s69States #[] s69Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69RBlock0 : treeBlock 0 128 s69RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69NBlock0 : treeBlock 0 35 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Stock : Lower s69Mask s69Stk s69Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s69Stk; decide +kernel) (by decide +kernel)
    (show Known s69Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s3Stock) s6Stock) s32Stock) s58Stock) s40Stock) s33Stock) s20Stock) s42Stock) s64Stock) s14Stock) s59Stock) s45Stock) s60Stock) (by decide +kernel) s69RBlock0 s69NBlock0
def s70Mask : Nat := 0x1ef7800
abbrev s70Goal : Nat := sGoal &&& s70Mask
abbrev s70Stk : List Nat := projectDAGStock s70Mask sBase [2, 3, 5, 6, 7, 8, 9]
def s70Fact : (Nat × List Nat × Nat × Nat) := (s70Mask, s70Stk, 7, s70Goal)
def s70Cuts : List (Nat × List Nat × Nat × Nat) := [s16Fact, s46Fact, s62Fact, s61Fact, s63Fact, s23Fact, s64Fact, s43Fact, s24Fact, s31Fact]
def s70Wit := unpackWitnesses s70Stk []
def s70Links := dagLookupLinks 0x80796a68685a58584a2c28282104 0x601c431c301c432a2810332a2810562b4e203b1e201e081c585b185a1059001b 8 3 11 4 1 4
def s70Data : (Nat → Nat × Nat) := fun i => decodeNode 4 15 0x1cc0b618ad310232a863c8ca9408281e40b4016400e081b0 i
def s70States := dagTrace s70Mask s70Stk 6 s70Data
def s70Check := dagCheckNode s70Mask s70Goal none (dagKnownCloses s70Goal s70Cuts) 13 s70States #[] s70Links (0, 0) (fun _ => [])
def s70RootAt (token : Nat) : Bool :=
  let s := rootState s70Stk 6 token
  !dagAllowedRoot s70Wit s.2.1 || dagLocal s70Mask s70Goal none (dagKnownCloses s70Goal s70Cuts) s ||
  dagRef 13 s70States #[] s70Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70RBlock0 : treeBlock 0 128 s70RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70NBlock0 : treeBlock 0 13 s70Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70Stock : Lower s70Mask s70Stk s70Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s70Stk; decide +kernel) (by decide +kernel)
    (show Known s70Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s31Stock) s24Stock) s43Stock) s64Stock) s23Stock) s63Stock) s61Stock) s62Stock) s46Stock) s16Stock) (by decide +kernel) s70RBlock0 s70NBlock0
def s71Mask : Nat := 0xe739c0
abbrev s71Goal : Nat := sGoal &&& s71Mask
abbrev s71Stk : List Nat := projectDAGStock s71Mask sBase [1, 2, 3, 5, 6, 7, 9]
def s71Fact : (Nat × List Nat × Nat × Nat) := (s71Mask, s71Stk, 7, s71Goal)
def s71Cuts : List (Nat × List Nat × Nat × Nat) := [s52Fact, s61Fact]
def s71Wit := unpackWitnesses s71Stk []
def s71Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s71Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s71States := dagTrace s71Mask s71Stk 6 s71Data
def s71Check := dagCheckNode s71Mask s71Goal none (dagKnownCloses s71Goal s71Cuts) 0 s71States #[] s71Links (0, 0) (fun _ => [])
def s71RootAt (token : Nat) : Bool :=
  let s := rootState s71Stk 6 token
  !dagAllowedRoot s71Wit s.2.1 || dagLocal s71Mask s71Goal none (dagKnownCloses s71Goal s71Cuts) s ||
  dagRef 0 s71States #[] s71Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71RBlock0 : treeBlock 0 128 s71RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71Stock : Lower s71Mask s71Stk s71Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s71Stk; decide +kernel) (by decide +kernel)
    (show Known s71Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s61Stock) s52Stock) (by decide +kernel) s71RBlock0 rfl
def s72Mask : Nat := 0x1ce7380
abbrev s72Goal : Nat := sGoal &&& s72Mask
abbrev s72Stk : List Nat := projectDAGStock s72Mask sBase [1, 2, 3, 6, 7, 8, 9]
def s72Fact : (Nat × List Nat × Nat × Nat) := (s72Mask, s72Stk, 7, s72Goal)
def s72Cuts : List (Nat × List Nat × Nat × Nat) := [s55Fact, s64Fact]
def s72Wit := unpackWitnesses s72Stk []
def s72Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s72Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s72States := dagTrace s72Mask s72Stk 6 s72Data
def s72Check := dagCheckNode s72Mask s72Goal none (dagKnownCloses s72Goal s72Cuts) 0 s72States #[] s72Links (0, 0) (fun _ => [])
def s72RootAt (token : Nat) : Bool :=
  let s := rootState s72Stk 6 token
  !dagAllowedRoot s72Wit s.2.1 || dagLocal s72Mask s72Goal none (dagKnownCloses s72Goal s72Cuts) s ||
  dagRef 0 s72States #[] s72Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72RBlock0 : treeBlock 0 128 s72RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72Stock : Lower s72Mask s72Stk s72Goal 7 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s72Stk; decide +kernel) (by decide +kernel)
    (show Known s72Cuts from extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s64Stock) s55Stock) (by decide +kernel) s72RBlock0 rfl
def s73Mask : Nat := 0x1ff83e0
abbrev s73Goal : Nat := sGoal &&& s73Mask
abbrev s73Stk : List Nat := projectDAGStock s73Mask sBase [1, 3, 4, 5, 6, 7, 8, 9]
def s73Fact : (Nat × List Nat × Nat × Nat) := (s73Mask, s73Stk, 8, s73Goal)
def s73Cuts : List (Nat × List Nat × Nat × Nat) := [s65Fact, s66Fact, s67Fact]
def s73Wit := unpackWitnesses s73Stk []
def s73Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s73Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s73States := dagTrace s73Mask s73Stk 7 s73Data
def s73Check := dagCheckNode s73Mask s73Goal none (dagKnownCloses s73Goal s73Cuts) 0 s73States #[] s73Links (0, 0) (fun _ => [])
def s73RootAt (token : Nat) : Bool :=
  let s := rootState s73Stk 7 token
  !dagAllowedRoot s73Wit s.2.1 || dagLocal s73Mask s73Goal none (dagKnownCloses s73Goal s73Cuts) s ||
  dagRef 0 s73States #[] s73Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73RBlock0 : treeBlock 0 256 s73RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73Stock : Lower s73Mask s73Stk s73Goal 8 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s73Stk; decide +kernel) (by decide +kernel)
    (show Known s73Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s67Stock) s66Stock) s65Stock) (by decide +kernel) s73RBlock0 rfl
def s74Mask : Nat := 0x1fffc00
abbrev s74Goal : Nat := sGoal &&& s74Mask
abbrev s74Stk : List Nat := projectDAGStock s74Mask sBase [2, 3, 4, 5, 6, 7, 8, 9]
def s74Fact : (Nat × List Nat × Nat × Nat) := (s74Mask, s74Stk, 8, s74Goal)
def s74Cuts : List (Nat × List Nat × Nat × Nat) := [s68Fact, s69Fact, s70Fact]
def s74Wit := unpackWitnesses s74Stk []
def s74Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s74Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s74States := dagTrace s74Mask s74Stk 7 s74Data
def s74Check := dagCheckNode s74Mask s74Goal none (dagKnownCloses s74Goal s74Cuts) 0 s74States #[] s74Links (0, 0) (fun _ => [])
def s74RootAt (token : Nat) : Bool :=
  let s := rootState s74Stk 7 token
  !dagAllowedRoot s74Wit s.2.1 || dagLocal s74Mask s74Goal none (dagKnownCloses s74Goal s74Cuts) s ||
  dagRef 0 s74States #[] s74Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74RBlock0 : treeBlock 0 256 s74RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Stock : Lower s74Mask s74Stk s74Goal 8 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s74Stk; decide +kernel) (by decide +kernel)
    (show Known s74Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s70Stock) s69Stock) s68Stock) (by decide +kernel) s74RBlock0 rfl
def s75Mask : Nat := 0xf7bde0
abbrev s75Goal : Nat := sGoal &&& s75Mask
abbrev s75Stk : List Nat := projectDAGStock s75Mask sBase [1, 2, 3, 4, 5, 6, 7, 9]
def s75Fact : (Nat × List Nat × Nat × Nat) := (s75Mask, s75Stk, 8, s75Goal)
def s75Cuts : List (Nat × List Nat × Nat × Nat) := [s65Fact, s68Fact, s71Fact]
def s75Wit := unpackWitnesses s75Stk []
def s75Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s75Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s75States := dagTrace s75Mask s75Stk 7 s75Data
def s75Check := dagCheckNode s75Mask s75Goal none (dagKnownCloses s75Goal s75Cuts) 0 s75States #[] s75Links (0, 0) (fun _ => [])
def s75RootAt (token : Nat) : Bool :=
  let s := rootState s75Stk 7 token
  !dagAllowedRoot s75Wit s.2.1 || dagLocal s75Mask s75Goal none (dagKnownCloses s75Goal s75Cuts) s ||
  dagRef 0 s75States #[] s75Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75RBlock0 : treeBlock 0 256 s75RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75Stock : Lower s75Mask s75Stk s75Goal 8 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s75Stk; decide +kernel) (by decide +kernel)
    (show Known s75Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s71Stock) s68Stock) s65Stock) (by decide +kernel) s75RBlock0 rfl
def s76Mask : Nat := 0x1def7a0
abbrev s76Goal : Nat := sGoal &&& s76Mask
abbrev s76Stk : List Nat := projectDAGStock s76Mask sBase [1, 2, 3, 4, 6, 7, 8, 9]
def s76Fact : (Nat × List Nat × Nat × Nat) := (s76Mask, s76Stk, 8, s76Goal)
def s76Cuts : List (Nat × List Nat × Nat × Nat) := [s66Fact, s69Fact, s72Fact]
def s76Wit := unpackWitnesses s76Stk []
def s76Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s76Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s76States := dagTrace s76Mask s76Stk 7 s76Data
def s76Check := dagCheckNode s76Mask s76Goal none (dagKnownCloses s76Goal s76Cuts) 0 s76States #[] s76Links (0, 0) (fun _ => [])
def s76RootAt (token : Nat) : Bool :=
  let s := rootState s76Stk 7 token
  !dagAllowedRoot s76Wit s.2.1 || dagLocal s76Mask s76Goal none (dagKnownCloses s76Goal s76Cuts) s ||
  dagRef 0 s76States #[] s76Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76RBlock0 : treeBlock 0 256 s76RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76Stock : Lower s76Mask s76Stk s76Goal 8 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s76Stk; decide +kernel) (by decide +kernel)
    (show Known s76Cuts from extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s72Stock) s69Stock) s66Stock) (by decide +kernel) s76RBlock0 rfl
def s77Mask : Nat := 0x1ef7bc0
abbrev s77Goal : Nat := sGoal &&& s77Mask
abbrev s77Stk : List Nat := projectDAGStock s77Mask sBase [1, 2, 3, 5, 6, 7, 8, 9]
def s77Fact : (Nat × List Nat × Nat × Nat) := (s77Mask, s77Stk, 8, s77Goal)
def s77Cuts : List (Nat × List Nat × Nat × Nat) := [s67Fact, s70Fact, s71Fact, s72Fact]
def s77Wit := unpackWitnesses s77Stk []
def s77Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s77Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s77States := dagTrace s77Mask s77Stk 7 s77Data
def s77Check := dagCheckNode s77Mask s77Goal none (dagKnownCloses s77Goal s77Cuts) 0 s77States #[] s77Links (0, 0) (fun _ => [])
def s77RootAt (token : Nat) : Bool :=
  let s := rootState s77Stk 7 token
  !dagAllowedRoot s77Wit s.2.1 || dagLocal s77Mask s77Goal none (dagKnownCloses s77Goal s77Cuts) s ||
  dagRef 0 s77States #[] s77Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RBlock0 : treeBlock 0 256 s77RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Stock : Lower s77Mask s77Stk s77Goal 8 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s77Stk; decide +kernel) (by decide +kernel)
    (show Known s77Cuts from extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s72Stock) s71Stock) s70Stock) s67Stock) (by decide +kernel) s77RBlock0 rfl
def s78Mask : Nat := 0x1ffffe0
abbrev s78Goal : Nat := sGoal &&& s78Mask
abbrev s78Stk : List Nat := projectDAGStock s78Mask sBase [1, 2, 3, 4, 5, 6, 7, 8, 9]
def s78Fact : (Nat × List Nat × Nat × Nat) := (s78Mask, s78Stk, 9, s78Goal)
def s78Cuts : List (Nat × List Nat × Nat × Nat) := [s75Fact, s76Fact, s77Fact, s73Fact, s74Fact]
def s78Wit := unpackWitnesses s78Stk []
def s78Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s78Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s78States := dagTrace s78Mask s78Stk 8 s78Data
def s78Check := dagCheckNode s78Mask s78Goal none (dagKnownCloses s78Goal s78Cuts) 0 s78States #[] s78Links (0, 0) (fun _ => [])
def s78RootAt (token : Nat) : Bool :=
  let s := rootState s78Stk 8 token
  !dagAllowedRoot s78Wit s.2.1 || dagLocal s78Mask s78Goal none (dagKnownCloses s78Goal s78Cuts) s ||
  dagRef 0 s78States #[] s78Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78RBlock0 : treeBlock 0 512 s78RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78Stock : Lower s78Mask s78Stk s78Goal 9 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s78Stk; decide +kernel) (by decide +kernel)
    (show Known s78Cuts from extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s74Stock) s73Stock) s77Stock) s76Stock) s75Stock) (by decide +kernel) s78RBlock0 rfl
def s79Mask : Nat := 0x1ffffff
abbrev s79Goal : Nat := sGoal &&& s79Mask
abbrev s79Stk : List Nat := projectDAGStock s79Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def s79Fact : (Nat × List Nat × Nat × Nat) := (s79Mask, s79Stk, 9, s79Goal)
def s79Cuts : List (Nat × List Nat × Nat × Nat) := [s78Fact]
def s79Wit := unpackWitnesses s79Stk []
def s79Links := dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s79Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s79States := dagTrace s79Mask s79Stk 8 s79Data
def s79Check := dagCheckNode s79Mask s79Goal none (dagKnownCloses s79Goal s79Cuts) 0 s79States #[] s79Links (0, 0) (fun _ => [])
def s79RootAt (token : Nat) : Bool :=
  let s := rootState s79Stk 8 token
  !dagAllowedRoot s79Wit s.2.1 || dagLocal s79Mask s79Goal none (dagKnownCloses s79Goal s79Cuts) s ||
  dagRef 0 s79States #[] s79Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79RBlock0 : treeBlock 0 1024 s79RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79Stock : Lower s79Mask s79Stk s79Goal 9 :=
  stageDag (width := 25) (by unfold Masked; decide +kernel) (by unfold Masked; decide +kernel)
    (by unfold properWord; decide +kernel) (by decide +kernel) (by unfold s79Stk; decide +kernel) (by decide +kernel)
    (show Known s79Cuts from extendKnown (fun _ h => False.elim (List.not_mem_nil h)) s78Stock) (by decide +kernel) s79RBlock0 rfl

theorem sidenotMain : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (20358305 : ℕ).testBit (5 * u.val + v.val)) C) := by
  let raw : List (BitVec (5 * 5)) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec (5 * 5) := 0x136a4a1
  let stock : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000]
  have checked : Lower (fullMask (5 * 5)) (stock) target.toNat 9 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s79Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  refine promiseLower raw target _ ?_ ?_ root (by decide +kernel)
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.L_meta_120179

theorem PEqualNP.Outside.L_meta_120179 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358305 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hf, _, hs, hr⟩
  exact PEqualNP.Outside.L_meta_120179.sidenotMain ⟨C, hf, hs, hr⟩
