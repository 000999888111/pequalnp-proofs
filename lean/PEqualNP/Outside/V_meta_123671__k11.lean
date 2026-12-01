import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123671__k11_aux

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

def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[]
def sBase : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
def sGoal : Nat := 0xa498a1
def s0Mask : Nat := 0xc03
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 5, 6, 2]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 3, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s0Sample : (Nat × Nat) := (0x502c0200, 2)
def s0Witnesses := unpackWitnesses s0StockWords []
def s0Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x4 0x78a8a83 6 3 4 2 1 3
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s0Tags := dagTraceTags s0Mask 2 (dagTagBases s0StockWords 0xa5 0x99 2) 2 s0Data
def s0States := dagTrace s0Mask s0StockWords 2 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 25 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 4 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 2 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 4 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 16 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 4 s0States s0Moves s0Links 0) s0StockWords 2 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 4 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 4 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 3 := by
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
def s1Mask : Nat := 0xc60
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [1, 5, 6, 2]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 3, s1Goal)
def s1Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a92839062080c5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 3 := by
  apply lowerRelabelMasked s1Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s2Mask : Nat := 0x1405
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 5, 7, 2]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 3, s2Goal)
def s2Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ab62928398a418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 3 := by
  apply lowerRelabelMasked s2Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s3Mask : Nat := 0x52800
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [2, 6, 8, 3]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 3, s3Goal)
def s3Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c5ee62928940e629062081ab 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 3 := by
  apply lowerRelabelMasked s3Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s4Mask : Nat := 0x6000c0
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [1, 6, 7, 4]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 3, s4Goal)
def s4Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2728c1ee6b16aad92829062080c7 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 3 := by
  apply lowerRelabelMasked s4Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s5Mask : Nat := 0x900120
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [1, 5, 8, 4]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 3, s5Goal)
def s5Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b56728c1ee6b16abd1273106208105 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 3 := by
  apply lowerRelabelMasked s5Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s6Mask : Nat := 0xc63
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 5, 6, 2]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 4, s6Goal)
def s6Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s1Fact]
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s6Sample : (Nat × Nat) := (0x502c0c0b050140c05, 4)
def s6Witnesses := unpackWitnesses s6StockWords []
def s6Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x3 0x5c3814 4 2 5 2 1 2
def s6Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x1c3050 i
def s6Tags := dagTraceTags s6Mask 4 (dagTagBases s6StockWords 0xcc330 0xa5a50 4) 3 s6Data
def s6States := dagTrace s6Mask s6StockWords 3 s6Data
def s6MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s6Moves := dagMoves s6MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Autos : DagMovesOK s6Mask s6Goal 25 s6Moves := dagMovesOfCheck (by decide +kernel)
def s6Check := dagCheckNode s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) 3 s6States s6Moves s6Links s6Sample s6Tags
def s6RootAt (token : Nat) : Bool :=
  let s := rootState s6StockWords 3 token
  !dagAllowedRoot s6Witnesses s.2.1 || dagLocal s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s ||
  dagRef 3 s6States s6Moves s6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootBlock0 : treeBlock 0 32 s6RootAt = true := by decide +kernel
theorem s6Roots : dagCheckRoots s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s6Witnesses (dagRef 3 s6States s6Moves s6Links 0) s6StockWords 3 = true := s6RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block0 : treeBlock 0 3 s6Check = true := by decide +kernel
theorem s6Blocks : treeBlock 0 3 s6Check = true := s6Block0
theorem s6Known : Known s6Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s0Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 4 := by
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
    rcases h with rfl | rfl <;> decide +kernel
def s7Mask : Nat := 0x14a5
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 5, 7, 2]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 4, s7Goal)
def s7Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 7, 12, 0, 0, 0, 0, 0, 0, 0, 0, 2, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s7Sample : (Nat × Nat) := (0x140c010300400, 3)
def s7Witnesses := unpackWitnesses s7StockWords []
def s7Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x2 0x2c95 4 2 5 1 1 2
def s7Data : (Nat → Nat × Nat) := fun i => decodeNode 1 6 0x2a i
def s7Tags := dagTraceTags s7Mask 3 (dagTagBases s7StockWords 0x6c41 0x4703 3) 3 s7Data
def s7States := dagTrace s7Mask s7StockWords 3 s7Data
def s7Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9a058928298e41a82c 5 i.val)
def s7Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9a058928298e41a82c 5 i.val)
def s7MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1ffeb5a, 0), (0x20, 2), (0x4, 8), (0x1, 12)], [(0x80, 2), (0x400, 8), (0x1000, 12)])], s7Move0Map, s7Move0Inverse)]
def s7Moves := dagMoves s7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Autos : DagMovesOK s7Mask s7Goal 25 s7Moves := dagMovesOfCheck (by decide +kernel)
def s7Check := dagCheckNode s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) 1 s7States s7Moves s7Links s7Sample s7Tags
def s7RootAt (token : Nat) : Bool :=
  let s := rootState s7StockWords 3 token
  !dagAllowedRoot s7Witnesses s.2.1 || dagLocal s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s ||
  dagRef 1 s7States s7Moves s7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7RootBlock0 : treeBlock 0 32 s7RootAt = true := by decide +kernel
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s7Witnesses (dagRef 1 s7States s7Moves s7Links 0) s7StockWords 3 = true := s7RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block0 : treeBlock 0 1 s7Check = true := by decide +kernel
theorem s7Blocks : treeBlock 0 1 s7Check = true := s7Block0
theorem s7Known : Known s7Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 4 := by
  apply lowerDag _ _ _ _ s7Autos _ _ _ s7Known _ s7Roots s7Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7StockWords; decide +kernel
  · decide +kernel
  · simp only [s7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s8Mask : Nat := 0x1c07
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 5, 6, 7, 2]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 4, s8Goal)
def s8Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9a9029073098520c2b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 4 := by
  apply lowerRelabelMasked s8Rows s6Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s9Mask : Nat := 0x1ce0
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [1, 5, 6, 7, 2]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 4, s9Goal)
def s9Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ab4990460ce20a805 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 4 := by
  apply lowerRelabelMasked s9Rows s7Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s10Mask : Nat := 0x18c03
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 2, 5, 6, 3]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 4, s10Goal)
def s10Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2e6b1285a8e62c1e418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 4 := by
  apply lowerRelabelMasked s10Rows s6Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s11Mask : Nat := 0x29405
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 2, 5, 7, 3]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 4, s11Goal)
def s11Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca0e6ad28628e62c5e418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 4 := by
  apply lowerRelabelMasked s11Rows s6Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s12Mask : Nat := 0x294a0
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [1, 2, 5, 7, 3]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 4, s12Goal)
def s12Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca0e6ad2f444c428ce20a80c 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 4 := by
  apply lowerRelabelMasked s12Rows s7Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s13Mask : Nat := 0x39c00
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [2, 5, 6, 7, 3]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 4, s13Goal)
def s13Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9cd4a0e67a8a41c5820820b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 4 := by
  apply lowerRelabelMasked s13Rows s6Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s14Mask : Nat := 0x5ac00
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [2, 5, 6, 8, 3]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 4, s14Goal)
def s14Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c5cc4a0e65c0a41b6420814f 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 4 := by
  apply lowerRelabelMasked s14Rows s6Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s15Mask : Nat := 0x6b400
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [2, 5, 7, 8, 3]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 4, s15Goal)
def s15Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c1cb4a0e6644a41b6420814f 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 4 := by
  apply lowerRelabelMasked s15Rows s6Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s16Mask : Nat := 0x73800
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [2, 6, 7, 8, 3]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 4, s16Goal)
def s16Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49bdca4a0e6934a41c5820820b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 4 := by
  apply lowerRelabelMasked s16Rows s6Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s17Mask : Nat := 0x3c0f
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 5, 6, 7, 8, 2]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 4, s17Goal)
def s17Witnesses := unpackWitnesses s17StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 4 := by
  apply essentialLift (witnesses := s17Witnesses) (cut := s8Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s8StockWords) (by decide +kernel)
  · exact s8Stock
  · decide +kernel
def s18Mask : Nat := 0x294a5
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 1, 2, 5, 7, 3]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 5, s18Goal)
def s18Cuts : List (Nat × List Nat × Nat × Nat) := [s11Fact, s12Fact]
def s18Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 7, 12, 15, 0, 0, 0, 0, 0, 0, 0, 10, 2, 17, 10, 10, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def s18Sample : (Nat × Nat) := (0x0, 0)
def s18Witnesses := unpackWitnesses s18StockWords []
def s18Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s18Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s18Tags := dagTraceTags s18Mask 0 (dagTagBases s18StockWords 0x0 0x0 0) 4 s18Data
def s18States := dagTrace s18Mask s18StockWords 4 s18Data
def s18MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s18Moves := dagMoves s18MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Autos : DagMovesOK s18Mask s18Goal 25 s18Moves := dagMovesOfCheck (by decide +kernel)
def s18Check := dagCheckNode s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) 0 s18States s18Moves s18Links s18Sample s18Tags
def s18RootAt (token : Nat) : Bool :=
  let s := rootState s18StockWords 4 token
  !dagAllowedRoot s18Witnesses s.2.1 || dagLocal s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s ||
  dagRef 0 s18States s18Moves s18Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootBlock0 : treeBlock 0 64 s18RootAt = true := by decide +kernel
theorem s18Roots : dagCheckRoots s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s18Witnesses (dagRef 0 s18States s18Moves s18Links 0) s18StockWords 4 = true := s18RootBlock0
theorem s18Blocks : treeBlock 0 0 s18Check = true := rfl
theorem s18Known : Known s18Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s12Stock) s11Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 5 := by
  apply lowerDag _ _ _ _ s18Autos _ _ _ s18Known _ s18Roots s18Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s18StockWords; decide +kernel
  · decide +kernel
  · simp only [s18Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s19Mask : Nat := 0x7bc00
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [2, 5, 6, 7, 8, 3]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 5, s19Goal)
def s19Cuts : List (Nat × List Nat × Nat × Nat) := [s15Fact, s16Fact]
def s19Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 12, 15, 18, 11, 11, 11, 11, 11, 11, 11, 11, 10, 13, 16, 17, 10, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def s19Sample : (Nat × Nat) := (0x0, 0)
def s19Witnesses := unpackWitnesses s19StockWords []
def s19Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s19Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s19Tags := dagTraceTags s19Mask 0 (dagTagBases s19StockWords 0x0 0x0 0) 4 s19Data
def s19States := dagTrace s19Mask s19StockWords 4 s19Data
def s19MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s19Moves := dagMoves s19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Autos : DagMovesOK s19Mask s19Goal 25 s19Moves := dagMovesOfCheck (by decide +kernel)
def s19Check := dagCheckNode s19Mask s19Goal s19Chart (dagKnownCloses s19Goal s19Cuts) 0 s19States s19Moves s19Links s19Sample s19Tags
def s19RootAt (token : Nat) : Bool :=
  let s := rootState s19StockWords 4 token
  !dagAllowedRoot s19Witnesses s.2.1 || dagLocal s19Mask s19Goal s19Chart (dagKnownCloses s19Goal s19Cuts) s ||
  dagRef 0 s19States s19Moves s19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootBlock0 : treeBlock 0 64 s19RootAt = true := by decide +kernel
theorem s19Roots : dagCheckRoots s19Mask s19Goal s19Chart (dagKnownCloses s19Goal s19Cuts) s19Witnesses (dagRef 0 s19States s19Moves s19Links 0) s19StockWords 4 = true := s19RootBlock0
theorem s19Blocks : treeBlock 0 0 s19Check = true := rfl
theorem s19Known : Known s19Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s16Stock) s15Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 5 := by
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
    rcases h with rfl | rfl <;> decide +kernel
def s20Mask : Nat := 0x300c63
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 1, 2, 5, 6, 4]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 5, s20Goal)
def s20Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda728d4c15c285029ee6b12839062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 5 := by
  apply lowerRelabelMasked s20Rows s19Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s21Mask : Nat := 0x318c03
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 2, 3, 5, 6, 4]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 5, s21Goal)
def s21Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda728d6015ba8f029ac4a0e629062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 5 := by
  apply lowerRelabelMasked s21Rows s19Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s22Mask : Nat := 0x318c60
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [1, 2, 3, 5, 6, 4]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 5, s22Goal)
def s22Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda728d6065ba8f2a9ac4a0e418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 5 := by
  apply lowerRelabelMasked s22Rows s19Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s23Mask : Nat := 0x948129
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 1, 3, 5, 8, 4]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 5, s23Goal)
def s23Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b56718390d2b17755127919e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 5 := by
  apply lowerRelabelMasked s23Rows s18Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s24Mask : Nat := 0x1ce7
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 1, 5, 6, 7, 2]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 6, s24Goal)
def s24Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s7Fact, s8Fact, s9Fact, s2Fact]
def s24Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 7, 11, 12, 0, 0, 0, 0, 0, 0, 0, 1, 6, 2, 10, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s24Sample : (Nat × Nat) := (0x140c01030140b0302c020b0301c0407050140c05050000c00010000200, 13)
def s24Witnesses := unpackWitnesses s24StockWords []
def s24Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x848007c9e1001d1001a3644000018154c005040044c00404003c4000000f 0x189345c0a3562a54049231c498a1393444c71002830040c31e398a8d0122c04093149d8a8801c1c04853340cca3603ebc0f6403b840ea0039580dd4036a80d4f02f280b8602d1007c201b0405c000f 10 4 12 5 1 4
def s24Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x12697028b81b8004aa06c0934831448c720051002f03152c049663cc010581700c5120387012381680cd0a03e0328180d8005c001e0 i
def s24Tags := dagTraceTags s24Mask 13 (dagTagBases s24StockWords 0x3e018c038000fc1e000f 0x28508421cad0a0528943 13) 5 s24Data
def s24States := dagTrace s24Mask s24StockWords 5 s24Data
def s24Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9a502928389841982b 5 i.val)
def s24Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9a502928389841982b 5 i.val)
def s24MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1ffe79a, 0), (0x4, 4), (0x20, 7), (0x1, 11)], [(0x40, 4), (0x1000, 7), (0x800, 11)])], s24Move0Map, s24Move0Inverse)]
def s24Moves := dagMoves s24MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Autos : DagMovesOK s24Mask s24Goal 25 s24Moves := dagMovesOfCheck (by decide +kernel)
def s24Check := dagCheckNode s24Mask s24Goal s24Chart (dagKnownCloses s24Goal s24Cuts) 25 s24States s24Moves s24Links s24Sample s24Tags
def s24RootAt (token : Nat) : Bool :=
  let s := rootState s24StockWords 5 token
  !dagAllowedRoot s24Witnesses s.2.1 || dagLocal s24Mask s24Goal s24Chart (dagKnownCloses s24Goal s24Cuts) s ||
  dagRef 25 s24States s24Moves s24Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootBlock0 : treeBlock 0 64 s24RootAt = true := by decide +kernel
theorem s24Roots : dagCheckRoots s24Mask s24Goal s24Chart (dagKnownCloses s24Goal s24Cuts) s24Witnesses (dagRef 25 s24States s24Moves s24Links 0) s24StockWords 5 = true := s24RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block0 : treeBlock 0 16 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block16 : treeBlock 16 9 s24Check = true := by decide +kernel
theorem s24Verified : treeBlock 0 25 s24Check = true := (@treeBlock_merge 0 16 9 s24Check s24Block0 s24Block16)
theorem s24Blocks : treeBlock 0 25 s24Check = true := s24Verified
theorem s24Known : Known s24Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s9Stock) s8Stock) s7Stock) s6Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 6 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s25Mask : Nat := 0x2d6b
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [0, 1, 5, 6, 8, 2]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 4, s25Goal)
def s25Witnesses := unpackWitnesses s25StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 4 := by
  apply essentialLift (witnesses := s25Witnesses) (cut := s6Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact s6Stock
  · decide +kernel
def s26Mask : Nat := 0x35ad
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 1, 5, 7, 8, 2]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 5, s26Goal)
def s26Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact]
def s26Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 7, 12, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 8, 10, 13, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s26Sample : (Nat × Nat) := (0x6830140c04030040c0101c1405050000600, 8)
def s26Witnesses := unpackWitnesses s26StockWords []
def s26Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x3 0xae6d0f 4 2 6 1 1 2
def s26Data : (Nat → Nat × Nat) := fun i => decodeNode 2 8 0xb43c i
def s26Tags := dagTraceTags s26Mask 8 (dagTagBases s26StockWords 0xf000f8070c03 0xc6a118462019 8) 4 s26Data
def s26States := dagTrace s26Mask s26StockWords 4 s26Data
def s26Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b86058928298e46a82c 5 i.val)
def s26Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b86058928298e46a82c 5 i.val)
def s26MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1ffcb52, 0), (0x20, 2), (0x4, 8), (0x8, 10), (0x1, 12)], [(0x80, 2), (0x400, 8), (0x2000, 10), (0x1000, 12)])], s26Move0Map, s26Move0Inverse)]
def s26Moves := dagMoves s26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Autos : DagMovesOK s26Mask s26Goal 25 s26Moves := dagMovesOfCheck (by decide +kernel)
def s26Check := dagCheckNode s26Mask s26Goal s26Chart (dagKnownCloses s26Goal s26Cuts) 2 s26States s26Moves s26Links s26Sample s26Tags
def s26RootAt (token : Nat) : Bool :=
  let s := rootState s26StockWords 4 token
  !dagAllowedRoot s26Witnesses s.2.1 || dagLocal s26Mask s26Goal s26Chart (dagKnownCloses s26Goal s26Cuts) s ||
  dagRef 2 s26States s26Moves s26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootBlock0 : treeBlock 0 64 s26RootAt = true := by decide +kernel
theorem s26Roots : dagCheckRoots s26Mask s26Goal s26Chart (dagKnownCloses s26Goal s26Cuts) s26Witnesses (dagRef 2 s26States s26Moves s26Links 0) s26StockWords 4 = true := s26RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block0 : treeBlock 0 2 s26Check = true := by decide +kernel
theorem s26Blocks : treeBlock 0 2 s26Check = true := s26Block0
theorem s26Known : Known s26Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 5 := by
  apply lowerDag _ _ _ _ s26Autos _ _ _ s26Known _ s26Roots s26Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s26StockWords; decide +kernel
  · decide +kernel
  · simp only [s26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s27Mask : Nat := 0x56b5
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 1, 5, 7, 9, 2]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 5, s27Goal)
def s27Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b5cc5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 5 := by
  apply lowerRelabelMasked s27Rows s26Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s28Mask : Nat := 0x39c07
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [0, 2, 5, 6, 7, 3]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 4, s28Goal)
def s28Witnesses := unpackWitnesses s28StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 4 := by
  apply essentialLift (witnesses := s28Witnesses) (cut := s13Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s13StockWords) (by decide +kernel)
  · exact s13Stock
  · decide +kernel
def s29Mask : Nat := 0x5ac0b
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [0, 2, 5, 6, 8, 3]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 6, s29Goal)
def s29Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact, s14Fact, s0Fact, s3Fact]
def s29Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 15, 18, 0, 0, 0, 0, 0, 0, 0, 0, 10, 1, 3, 13, 16, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def s29Sample : (Nat × Nat) := (0x80481a1201848200f0503c200b0682c140b0082c2000068001400018000200, 14)
def s29Witnesses := unpackWitnesses s29StockWords []
def s29Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xbc400b8400b4400b06930000098c00765c1001b164800001720015200141000004c4003d00f 0x740a1b01c5c0717010658d1831c580a13620b8c50e008064b31629b5883432a50ca5232884c51101134020e01c38070f32a340a8b0282807283292007830280c044531d100a820280404b503ef00f6903b800ea6039700dec036680d5502f400b8c02d2407c701b1805c000f 10 4 12 5 1 4
def s29Data : (Nat → Nat × Nat) := fun i => decodeNode 5 16 0x51d06e0039b06a0c69663960217051605e06531c4136511023105c0654d038e054d05a0050a038a03e003c8036002e063a1054102230501024101e0 i
def s29Tags := dagTraceTags s29Mask 14 (dagTagBases s29StockWords 0xf803800078061f078001f 0x944188a94c42444b30823 14) 5 s29Data
def s29States := dagTrace s29Mask s29StockWords 5 s29Data
def s29Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49822a7b82c5c128398a4189b2 5 i.val)
def s29Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49822a7b82c5c128398a4189b2 5 i.val)
def s29MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1fadbfc, 0), (0x400, 6), (0x2, 12), (0x1, 18)], [(0x10000, 6), (0x2000, 12), (0x40000, 18)])], s29Move0Map, s29Move0Inverse)]
def s29Moves := dagMoves s29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Autos : DagMovesOK s29Mask s29Goal 25 s29Moves := dagMovesOfCheck (by decide +kernel)
def s29Check := dagCheckNode s29Mask s29Goal s29Chart (dagKnownCloses s29Goal s29Cuts) 30 s29States s29Moves s29Links s29Sample s29Tags
def s29RootAt (token : Nat) : Bool :=
  let s := rootState s29StockWords 5 token
  !dagAllowedRoot s29Witnesses s.2.1 || dagLocal s29Mask s29Goal s29Chart (dagKnownCloses s29Goal s29Cuts) s ||
  dagRef 30 s29States s29Moves s29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29RootBlock0 : treeBlock 0 64 s29RootAt = true := by decide +kernel
theorem s29Roots : dagCheckRoots s29Mask s29Goal s29Chart (dagKnownCloses s29Goal s29Cuts) s29Witnesses (dagRef 30 s29States s29Moves s29Links 0) s29StockWords 5 = true := s29RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block0 : treeBlock 0 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block16 : treeBlock 16 14 s29Check = true := by decide +kernel
theorem s29Verified : treeBlock 0 30 s29Check = true := (@treeBlock_merge 0 16 14 s29Check s29Block0 s29Block16)
theorem s29Blocks : treeBlock 0 30 s29Check = true := s29Verified
theorem s29Known : Known s29Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s0Stock) s14Stock) s10Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 6 := by
  apply lowerDag _ _ _ _ s29Autos _ _ _ s29Known _ s29Roots s29Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s29StockWords; decide +kernel
  · decide +kernel
  · simp only [s29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s30Mask : Nat := 0x5ad60
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [1, 2, 5, 6, 8, 3]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 6, s30Goal)
def s30Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a92720c41400c5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 6 := by
  apply lowerRelabelMasked s30Rows s29Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s31Mask : Nat := 0x6b40d
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 2, 5, 7, 8, 3]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 6, s31Goal)
def s31Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca117b9ab62928398a418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 6 := by
  apply lowerRelabelMasked s31Rows s29Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s32Mask : Nat := 0x6b5a0
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [1, 2, 5, 7, 8, 3]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 6, s32Goal)
def s32Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c1cb4988f944622a0e1029ac 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 6 := by
  apply lowerRelabelMasked s32Rows s24Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s33Mask : Nat := 0x7380e
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [0, 2, 6, 7, 8, 3]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 4, s33Goal)
def s33Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49bdca4a067934c22c5840820b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 4 := by
  apply lowerRelabelMasked s33Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s34Mask : Nat := 0x739c0
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [1, 2, 6, 7, 8, 3]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 6, s34Goal)
def s34Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49aded63a0a9452520c4130107 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34StockWords s34Goal 6 := by
  apply lowerRelabelMasked s34Rows s29Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s35Mask : Nat := 0xad415
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 2, 5, 7, 9, 3]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 4, s35Goal)
def s35Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4941ab4a1c7628d32c5e320440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35StockWords s35Goal 4 := by
  apply lowerRelabelMasked s35Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s36Mask : Nat := 0xad6a0
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [1, 2, 5, 7, 9, 3]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 5, s36Goal)
def s36Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4941ab41a6f24469288e17280c 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36StockWords s36Goal 5 := by
  apply lowerRelabelMasked s36Rows s26Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s37Mask : Nat := 0x7000e7
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [0, 1, 5, 6, 7, 4]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 6, s37Goal)
def s37Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bce5181de62bacdad18b5250410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37StockWords s37Goal 6 := by
  apply lowerRelabelMasked s37Rows s29Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s38Mask : Nat := 0x701ce0
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [1, 2, 5, 6, 7, 4]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 6, s38Goal)
def s38Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bce5183dcd4a08ba9862658e102a85 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38StockWords s38Goal 6 := by
  apply lowerRelabelMasked s38Rows s24Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s39Mask : Nat := 0xb02d60
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [1, 2, 5, 6, 8, 4]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 6, s39Goal)
def s39Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b4e5185df4ab90c2992720c416814b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39StockWords s39Goal 6 := by
  apply lowerRelabelMasked s39Rows s29Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s40Mask : Nat := 0xd001ad
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [0, 1, 5, 7, 8, 4]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 6, s40Goal)
def s40Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace5181de82bacdbd18b524c410460 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40StockWords s40Goal 6 := by
  apply lowerRelabelMasked s40Rows s29Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s41Mask : Nat := 0xd035a0
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [1, 2, 5, 7, 8, 4]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 6, s41Goal)
def s41Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace51831f63b9abba12620c4150285 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41StockWords s41Goal 6 := by
  apply lowerRelabelMasked s41Rows s29Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s42Mask : Nat := 0xd681a0
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [1, 3, 5, 7, 8, 4]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 6, s42Goal)
def s42Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace0e6b16a49892ba0627d0a1046c7 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42StockWords s42Goal 6 := by
  apply lowerRelabelMasked s42Rows s24Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s43Mask : Nat := 0xe701c0
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [1, 3, 6, 7, 8, 4]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 6, s43Goal)
def s43Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4dee6d596bacca3a12520c4180232 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43StockWords s43Goal 6 := by
  apply lowerRelabelMasked s43Rows s29Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s44Mask : Nat := 0x19c8019
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [0, 3, 5, 8, 9, 4]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 5, s44Goal)
def s44Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16ac60e6b16a4a3173d0d3915e220c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44StockWords s44Goal 5 := by
  apply lowerRelabelMasked s44Rows s26Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s45Mask : Nat := 0x318c63
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [0, 1, 2, 3, 5, 6, 4]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45StockWords, 5, s45Goal)
def s45Witnesses := unpackWitnesses s45StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45StockWords s45Goal 5 := by
  apply essentialLift (witnesses := s45Witnesses) (cut := s22Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s22StockWords) (by decide +kernel)
  · exact s22Stock
  · decide +kernel
def s46Mask : Nat := 0x5294a5
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [0, 1, 2, 3, 5, 7, 4]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46StockWords, 5, s46Goal)
def s46Witnesses := unpackWitnesses s46StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46StockWords s46Goal 5 := by
  apply essentialLift (witnesses := s46Witnesses) (cut := s18Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s18StockWords) (by decide +kernel)
  · exact s18Stock
  · decide +kernel
def s47Mask : Nat := 0x94a529
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [0, 1, 2, 3, 5, 8, 4]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 5, s47Goal)
def s47Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b36aa9c5102b9975d127919e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47StockWords s47Goal 5 := by
  apply lowerRelabelMasked s47Rows s46Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s48Mask : Nat := 0x3def
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [0, 1, 5, 6, 7, 8, 2]
def s48Cuts : List (Nat × List Nat × Nat × Nat) := [s24Fact, s26Fact, s6Fact, s7Fact, s25Fact]
def s48Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 7, 11, 12, 0, 0, 0, 0, 0, 0, 0, 1, 6, 2, 3, 8, 10, 13, 1, 1, 1, 1, 1], rfl⟩
def s48Sample : (Nat × Nat) := (0x1a0c05030040c0682c140b0302c020b0401c0c070101c0207050141005030140405008141400018000400, 19)
def s48Witnesses := unpackWitnesses s48StockWords []
def s48Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x9660025080092200240c4486200210c1100000000000000f140031b5e4b84002d1582ac4002a1000a44000000000000000044e0000015d0000000000028200098800224000808001e200025804 0x1a98e3302862038d4cd1999a313346cc80d0ca1901a30028520389c04130080592c52c40a0c5138152600809870ba4b16b152c33656628400d8081aaa01d4a03890048e00420628300385c071031a140102602068070d0140392c30c525d880b18e95314280544c020161c22935432587d8a8f19b1d3143806c240d4d8149901d24038440488004050100e0501c0d0180805028060503b0e06c9b0c6201666c28ca4498a080350c052100481008810085e0be8c178782e8001f 11 4 12 6 1 4
def s48Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x19030334d4ca30334cc0d30334c40a3005f024b2462a90cda431490076462098c52602a98022601c9004a405e024d5092c418d2062a40cd90314400d90029400a1a01d418a536204cc7533144c0a930084c071001240021005d030e0193605880133604ca41314040d410341c0a410281404810280c04410080407c0 i
def s48Tags := dagTraceTags s48Mask 19 (dagTagBases s48StockWords 0x1fc000000070f001e000003fc07fc00007 0x1b021244211021106a509021016301131b 19) 6 s48Data
def s48States := dagTrace s48Mask s48StockWords 6 s48Data
def s48MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s48Moves := dagMoves s48MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Autos : DagMovesOK s48Mask s48Goal 25 s48Moves := dagMovesOfCheck (by decide +kernel)
def s48Check := dagCheckNode s48Mask s48Goal s48Chart (dagKnownCloses s48Goal s48Cuts) 55 s48States s48Moves s48Links s48Sample s48Tags
def s48RootAt (token : Nat) : Bool :=
  let s := rootState s48StockWords 6 token
  !dagAllowedRoot s48Witnesses s.2.1 || dagLocal s48Mask s48Goal s48Chart (dagKnownCloses s48Goal s48Cuts) s ||
  dagRef 55 s48States s48Moves s48Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootBlock0 : treeBlock 0 64 s48RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootBlock64 : treeBlock 64 64 s48RootAt = true := by decide +kernel
theorem s48RootVerified : treeBlock 0 128 s48RootAt = true := (@treeBlock_merge 0 64 64 s48RootAt s48RootBlock0 s48RootBlock64)
theorem s48Roots : dagCheckRoots s48Mask s48Goal s48Chart (dagKnownCloses s48Goal s48Cuts) s48Witnesses (dagRef 55 s48States s48Moves s48Links 0) s48StockWords 6 = true := s48RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block0 : treeBlock 0 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block16 : treeBlock 16 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block32 : treeBlock 32 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block48 : treeBlock 48 7 s48Check = true := by decide +kernel
theorem s48Verified : treeBlock 0 55 s48Check = true := (@treeBlock_merge 0 32 23 s48Check (@treeBlock_merge 0 16 16 s48Check s48Block0 s48Block16) (@treeBlock_merge 32 16 7 s48Check s48Block32 s48Block48))
theorem s48Blocks : treeBlock 0 55 s48Check = true := s48Verified
theorem s48Known : Known s48Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s25Stock) s7Stock) s6Stock) s26Stock) s24Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : Lower s48Mask s48StockWords s48Goal 7 := by
  apply lowerDag _ _ _ _ s48Autos _ _ _ s48Known _ s48Roots s48Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s48StockWords; decide +kernel
  · decide +kernel
  · simp only [s48Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s49Mask : Nat := 0x5ef7
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [0, 1, 5, 6, 7, 9, 2]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49StockWords, 7, s49Goal)
def s49Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b5cc5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : Lower s49Mask s49StockWords s49Goal 7 := by
  apply lowerRelabelMasked s49Rows s48Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s50Mask : Nat := 0x5ad6b
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50StockWords : List Nat := projectDAGStock s50Mask sBase [0, 1, 2, 5, 6, 8, 3]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50StockWords, 6, s50Goal)
def s50Witnesses := unpackWitnesses s50StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : Lower s50Mask s50StockWords s50Goal 6 := by
  apply essentialLift (witnesses := s50Witnesses) (cut := s30Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s30StockWords) (by decide +kernel)
  · exact s30Stock
  · decide +kernel
def s51Mask : Nat := 0x6b5ad
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51StockWords : List Nat := projectDAGStock s51Mask sBase [0, 1, 2, 5, 7, 8, 3]
def s51Fact : (Nat × List Nat × Nat × Nat) := (s51Mask, s51StockWords, 7, s51Goal)
def s51Cuts : List (Nat × List Nat × Nat × Nat) := [s31Fact, s32Fact]
def s51Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 7, 12, 15, 18, 0, 0, 0, 0, 0, 0, 10, 2, 3, 8, 13, 17, 10, 10, 10, 10, 10, 10], rfl⟩
def s51Sample : (Nat × Nat) := (0x0, 0)
def s51Witnesses := unpackWitnesses s51StockWords []
def s51Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s51Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s51Tags := dagTraceTags s51Mask 0 (dagTagBases s51StockWords 0x0 0x0 0) 6 s51Data
def s51States := dagTrace s51Mask s51StockWords 6 s51Data
def s51MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s51Moves := dagMoves s51MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Autos : DagMovesOK s51Mask s51Goal 25 s51Moves := dagMovesOfCheck (by decide +kernel)
def s51Check := dagCheckNode s51Mask s51Goal s51Chart (dagKnownCloses s51Goal s51Cuts) 0 s51States s51Moves s51Links s51Sample s51Tags
def s51RootAt (token : Nat) : Bool :=
  let s := rootState s51StockWords 6 token
  !dagAllowedRoot s51Witnesses s.2.1 || dagLocal s51Mask s51Goal s51Chart (dagKnownCloses s51Goal s51Cuts) s ||
  dagRef 0 s51States s51Moves s51Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootBlock0 : treeBlock 0 64 s51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootBlock64 : treeBlock 64 64 s51RootAt = true := by decide +kernel
theorem s51RootVerified : treeBlock 0 128 s51RootAt = true := (@treeBlock_merge 0 64 64 s51RootAt s51RootBlock0 s51RootBlock64)
theorem s51Roots : dagCheckRoots s51Mask s51Goal s51Chart (dagKnownCloses s51Goal s51Cuts) s51Witnesses (dagRef 0 s51States s51Moves s51Links 0) s51StockWords 6 = true := s51RootVerified
theorem s51Blocks : treeBlock 0 0 s51Check = true := rfl
theorem s51Known : Known s51Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s32Stock) s31Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : Lower s51Mask s51StockWords s51Goal 7 := by
  apply lowerDag _ _ _ _ s51Autos _ _ _ s51Known _ s51Roots s51Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s51StockWords; decide +kernel
  · decide +kernel
  · simp only [s51Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s52Mask : Nat := 0x739ce
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52StockWords : List Nat := projectDAGStock s52Mask sBase [0, 1, 2, 6, 7, 8, 3]
def s52Witnesses := unpackWitnesses s52StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : Lower s52Mask s52StockWords s52Goal 6 := by
  apply essentialLift (witnesses := s52Witnesses) (cut := s34Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s34StockWords) (by decide +kernel)
  · exact s34Stock
  · decide +kernel
def s53Mask : Nat := 0x7bc0f
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53StockWords : List Nat := projectDAGStock s53Mask sBase [0, 2, 5, 6, 7, 8, 3]
def s53Fact : (Nat × List Nat × Nat × Nat) := (s53Mask, s53StockWords, 7, s53Goal)
def s53Cuts : List (Nat × List Nat × Nat × Nat) := [s29Fact, s31Fact, s19Fact, s8Fact, s11Fact, s13Fact, s16Fact, s17Fact, s28Fact, s33Fact]
def s53Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 12, 15, 18, 0, 0, 0, 0, 0, 0, 0, 10, 1, 2, 3, 13, 16, 17, 10, 10, 10, 10, 10], rfl⟩
def s53Sample : (Nat × Nat) := (0x22120684806120883c140f06830040c0502c1400018000200, 11)
def s53Witnesses := unpackWitnesses s53StockWords []
def s53Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x796a005a0000004a2c00210004 0x60509c70c08a72828226cd0b942b29463a7c50809881c58ce31982328027 8 3 10 4 1 3
def s53Data : (Nat → Nat × Nat) := fun i => decodeNode 4 14 0x28c19c3294ca271d4c513345ca1413419801c21940270 i
def s53Tags := dagTraceTags s53Mask 11 (dagTagBases s53StockWords 0x1f038003001031c1c007 0x12019149000213136113 11) 6 s53Data
def s53States := dagTrace s53Mask s53StockWords 6 s53Data
def s53MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s53Moves := dagMoves s53MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Autos : DagMovesOK s53Mask s53Goal 25 s53Moves := dagMovesOfCheck (by decide +kernel)
def s53Check := dagCheckNode s53Mask s53Goal s53Chart (dagKnownCloses s53Goal s53Cuts) 13 s53States s53Moves s53Links s53Sample s53Tags
def s53RootAt (token : Nat) : Bool :=
  let s := rootState s53StockWords 6 token
  !dagAllowedRoot s53Witnesses s.2.1 || dagLocal s53Mask s53Goal s53Chart (dagKnownCloses s53Goal s53Cuts) s ||
  dagRef 13 s53States s53Moves s53Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock0 : treeBlock 0 64 s53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock64 : treeBlock 64 64 s53RootAt = true := by decide +kernel
theorem s53RootVerified : treeBlock 0 128 s53RootAt = true := (@treeBlock_merge 0 64 64 s53RootAt s53RootBlock0 s53RootBlock64)
theorem s53Roots : dagCheckRoots s53Mask s53Goal s53Chart (dagKnownCloses s53Goal s53Cuts) s53Witnesses (dagRef 13 s53States s53Moves s53Links 0) s53StockWords 6 = true := s53RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block0 : treeBlock 0 13 s53Check = true := by decide +kernel
theorem s53Blocks : treeBlock 0 13 s53Check = true := s53Block0
theorem s53Known : Known s53Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s33Stock) s28Stock) s17Stock) s16Stock) s13Stock) s11Stock) s8Stock) s19Stock) s31Stock) s29Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : Lower s53Mask s53StockWords s53Goal 7 := by
  apply lowerDag _ _ _ _ s53Autos _ _ _ s53Known _ s53Roots s53Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s53StockWords; decide +kernel
  · decide +kernel
  · simp only [s53Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s54Mask : Nat := 0x7bde0
abbrev s54Goal : Nat := sGoal &&& s54Mask
abbrev s54StockWords : List Nat := projectDAGStock s54Mask sBase [1, 2, 5, 6, 7, 8, 3]
def s54Fact : (Nat × List Nat × Nat × Nat) := (s54Mask, s54StockWords, 7, s54Goal)
def s54Cuts : List (Nat × List Nat × Nat × Nat) := [s32Fact, s34Fact]
def s54Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 11, 7, 12, 15, 18, 5, 5, 5, 5, 5, 5, 10, 6, 8, 13, 16, 17, 10, 10, 10, 10, 10, 10], rfl⟩
def s54Sample : (Nat × Nat) := (0x0, 0)
def s54Witnesses := unpackWitnesses s54StockWords []
def s54Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s54Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s54Tags := dagTraceTags s54Mask 0 (dagTagBases s54StockWords 0x0 0x0 0) 6 s54Data
def s54States := dagTrace s54Mask s54StockWords 6 s54Data
def s54MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s54Moves := dagMoves s54MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Autos : DagMovesOK s54Mask s54Goal 25 s54Moves := dagMovesOfCheck (by decide +kernel)
def s54Check := dagCheckNode s54Mask s54Goal s54Chart (dagKnownCloses s54Goal s54Cuts) 0 s54States s54Moves s54Links s54Sample s54Tags
def s54RootAt (token : Nat) : Bool :=
  let s := rootState s54StockWords 6 token
  !dagAllowedRoot s54Witnesses s.2.1 || dagLocal s54Mask s54Goal s54Chart (dagKnownCloses s54Goal s54Cuts) s ||
  dagRef 0 s54States s54Moves s54Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54RootBlock0 : treeBlock 0 64 s54RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54RootBlock64 : treeBlock 64 64 s54RootAt = true := by decide +kernel
theorem s54RootVerified : treeBlock 0 128 s54RootAt = true := (@treeBlock_merge 0 64 64 s54RootAt s54RootBlock0 s54RootBlock64)
theorem s54Roots : dagCheckRoots s54Mask s54Goal s54Chart (dagKnownCloses s54Goal s54Cuts) s54Witnesses (dagRef 0 s54States s54Moves s54Links 0) s54StockWords 6 = true := s54RootVerified
theorem s54Blocks : treeBlock 0 0 s54Check = true := rfl
theorem s54Known : Known s54Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s34Stock) s32Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : Lower s54Mask s54StockWords s54Goal 7 := by
  apply lowerDag _ _ _ _ s54Autos _ _ _ s54Known _ s54Roots s54Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s54StockWords; decide +kernel
  · decide +kernel
  · simp only [s54Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s55Mask : Nat := 0xad6b5
abbrev s55Goal : Nat := sGoal &&& s55Mask
abbrev s55StockWords : List Nat := projectDAGStock s55Mask sBase [0, 1, 2, 5, 7, 9, 3]
def s55Fact : (Nat × List Nat × Nat × Nat) := (s55Mask, s55StockWords, 5, s55Goal)
def s55Witnesses := unpackWitnesses s55StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : Lower s55Mask s55StockWords s55Goal 5 := by
  apply essentialLift (witnesses := s55Witnesses) (cut := s36Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s36StockWords) (by decide +kernel)
  · exact s36Stock
  · decide +kernel
def s56Mask : Nat := 0xbdee0
abbrev s56Goal : Nat := sGoal &&& s56Mask
abbrev s56StockWords : List Nat := projectDAGStock s56Mask sBase [1, 2, 5, 6, 7, 9, 3]
def s56Fact : (Nat × List Nat × Nat × Nat) := (s56Mask, s56StockWords, 7, s56Goal)
def s56Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab493504189cc5a829398a09c60f 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Stock : Lower s56Mask s56StockWords s56Goal 7 := by
  apply lowerRelabelMasked s56Rows s48Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s57Mask : Nat := 0xdec1b
abbrev s57Goal : Nat := sGoal &&& s57Mask
abbrev s57StockWords : List Nat := projectDAGStock s57Mask sBase [0, 2, 5, 6, 8, 9, 3]
def s57Fact : (Nat × List Nat × Nat × Nat) := (s57Mask, s57StockWords, 6, s57Goal)
def s57Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab48ae016254f020ed90cc574c82 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Stock : Lower s57Mask s57StockWords s57Goal 6 := by
  apply lowerRelabelMasked s57Rows s52Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s58Mask : Nat := 0xdef60
abbrev s58Goal : Nat := sGoal &&& s58Mask
abbrev s58StockWords : List Nat := projectDAGStock s58Mask sBase [1, 2, 5, 6, 8, 9, 3]
def s58Fact : (Nat × List Nat × Nat × Nat) := (s58Mask, s58StockWords, 6, s58Goal)
def s58Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab48ae0661d4f2906d9204174d20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Stock : Lower s58Mask s58StockWords s58Goal 6 := by
  apply lowerRelabelMasked s58Rows s52Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s59Mask : Nat := 0xef7a0
abbrev s59Goal : Nat := sGoal &&& s59Mask
abbrev s59StockWords : List Nat := projectDAGStock s59Mask sBase [1, 2, 5, 7, 8, 9, 3]
def s59Fact : (Nat × List Nat × Nat × Nat) := (s59Mask, s59StockWords, 7, s59Goal)
def s59Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab482cc418a6f944292a0e0729ac 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59Stock : Lower s59Mask s59StockWords s59Goal 7 := by
  apply lowerRelabelMasked s59Rows s48Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s60Mask : Nat := 0xf7bc0
abbrev s60Goal : Nat := sGoal &&& s60Mask
abbrev s60StockWords : List Nat := projectDAGStock s60Mask sBase [1, 2, 6, 7, 8, 9, 3]
def s60Fact : (Nat × List Nat × Nat × Nat) := (s60Mask, s60StockWords, 6, s60Goal)
def s60Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47c9a85162c39070598419b920 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Stock : Lower s60Mask s60StockWords s60Goal 6 := by
  apply lowerRelabelMasked s60Rows s52Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s61Mask : Nat := 0x701ce7
abbrev s61Goal : Nat := sGoal &&& s61Mask
abbrev s61StockWords : List Nat := projectDAGStock s61Mask sBase [0, 1, 2, 5, 6, 7, 4]
def s61Fact : (Nat × List Nat × Nat × Nat) := (s61Mask, s61StockWords, 7, s61Goal)
def s61Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bce51854c15be85029d63898d4a083 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Stock : Lower s61Mask s61StockWords s61Goal 7 := by
  apply lowerRelabelMasked s61Rows s54Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s62Mask : Nat := 0x7380e7
abbrev s62Goal : Nat := sGoal &&& s62Mask
abbrev s62StockWords : List Nat := projectDAGStock s62Mask sBase [0, 1, 3, 5, 6, 7, 4]
def s62Fact : (Nat × List Nat × Nat × Nat) := (s62Mask, s62StockWords, 6, s62Goal)
def s62Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bce4e69d862aecaad131441e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Stock : Lower s62Mask s62StockWords s62Goal 6 := by
  apply lowerRelabelMasked s62Rows s50Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s63Mask : Nat := 0x739c07
abbrev s63Goal : Nat := sGoal &&& s63Mask
abbrev s63StockWords : List Nat := projectDAGStock s63Mask sBase [0, 2, 3, 5, 6, 7, 4]
def s63Fact : (Nat × List Nat × Nat × Nat) := (s63Mask, s63StockWords, 7, s63Goal)
def s63Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bce4e6d6015a68f0290731483b444c 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Stock : Lower s63Mask s63StockWords s63Goal 7 := by
  apply lowerRelabelMasked s63Rows s53Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s64Mask : Nat := 0x739ce0
abbrev s64Goal : Nat := sGoal &&& s64Mask
abbrev s64StockWords : List Nat := projectDAGStock s64Mask sBase [1, 2, 3, 5, 6, 7, 4]
def s64Fact : (Nat × List Nat × Nat × Nat) := (s64Mask, s64StockWords, 7, s64Goal)
def s64Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bce4e6bd542a60ba9911658e418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Stock : Lower s64Mask s64StockWords s64Goal 7 := by
  apply lowerRelabelMasked s64Rows s54Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s65Mask : Nat := 0xb02d6b
abbrev s65Goal : Nat := sGoal &&& s65Mask
abbrev s65StockWords : List Nat := projectDAGStock s65Mask sBase [0, 1, 2, 5, 6, 8, 4]
def s65Fact : (Nat × List Nat × Nat × Nat) := (s65Mask, s65StockWords, 7, s65Goal)
def s65Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b4e5182cc1abd45051cc49c826a077 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Stock : Lower s65Mask s65StockWords s65Goal 7 := by
  apply lowerRelabelMasked s65Rows s53Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s66Mask : Nat := 0xb5ad60
abbrev s66Goal : Nat := sGoal &&& s66Mask
abbrev s66StockWords : List Nat := projectDAGStock s66Mask sBase [1, 2, 3, 5, 6, 8, 4]
def s66Fact : (Nat × List Nat × Nat × Nat) := (s66Mask, s66StockWords, 7, s66Goal)
def s66Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b4e2e62e06aa54f2d0ed922e418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Stock : Lower s66Mask s66StockWords s66Goal 7 := by
  apply lowerRelabelMasked s66Rows s54Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s67Mask : Nat := 0xd035ad
abbrev s67Goal : Nat := sGoal &&& s67Mask
abbrev s67StockWords : List Nat := projectDAGStock s67Mask sBase [0, 1, 2, 5, 7, 8, 4]
def s67Fact : (Nat × List Nat × Nat × Nat) := (s67Mask, s67StockWords, 7, s67Goal)
def s67Cuts : List (Nat × List Nat × Nat × Nat) := [s40Fact, s41Fact]
def s67Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 7, 12, 23, 0, 0, 0, 0, 0, 0, 0, 10, 2, 3, 8, 13, 20, 22, 10, 10, 10, 10, 10], rfl⟩
def s67Sample : (Nat × Nat) := (0x0, 0)
def s67Witnesses := unpackWitnesses s67StockWords []
def s67Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s67Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s67Tags := dagTraceTags s67Mask 0 (dagTagBases s67StockWords 0x0 0x0 0) 6 s67Data
def s67States := dagTrace s67Mask s67StockWords 6 s67Data
def s67MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s67Moves := dagMoves s67MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Autos : DagMovesOK s67Mask s67Goal 25 s67Moves := dagMovesOfCheck (by decide +kernel)
def s67Check := dagCheckNode s67Mask s67Goal s67Chart (dagKnownCloses s67Goal s67Cuts) 0 s67States s67Moves s67Links s67Sample s67Tags
def s67RootAt (token : Nat) : Bool :=
  let s := rootState s67StockWords 6 token
  !dagAllowedRoot s67Witnesses s.2.1 || dagLocal s67Mask s67Goal s67Chart (dagKnownCloses s67Goal s67Cuts) s ||
  dagRef 0 s67States s67Moves s67Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67RootBlock0 : treeBlock 0 64 s67RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67RootBlock64 : treeBlock 64 64 s67RootAt = true := by decide +kernel
theorem s67RootVerified : treeBlock 0 128 s67RootAt = true := (@treeBlock_merge 0 64 64 s67RootAt s67RootBlock0 s67RootBlock64)
theorem s67Roots : dagCheckRoots s67Mask s67Goal s67Chart (dagKnownCloses s67Goal s67Cuts) s67Witnesses (dagRef 0 s67States s67Moves s67Links 0) s67StockWords 6 = true := s67RootVerified
theorem s67Blocks : treeBlock 0 0 s67Check = true := rfl
theorem s67Known : Known s67Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s41Stock) s40Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Stock : Lower s67Mask s67StockWords s67Goal 7 := by
  apply lowerDag _ _ _ _ s67Autos _ _ _ s67Known _ s67Roots s67Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s67StockWords; decide +kernel
  · decide +kernel
  · simp only [s67Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s68Mask : Nat := 0xd681ad
abbrev s68Goal : Nat := sGoal &&& s68Mask
abbrev s68StockWords : List Nat := projectDAGStock s68Mask sBase [0, 1, 3, 5, 7, 8, 4]
def s68Fact : (Nat × List Nat × Nat × Nat) := (s68Mask, s68StockWords, 7, s68Goal)
def s68Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace0e69d0c2aed755131919e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68Stock : Lower s68Mask s68StockWords s68Goal 7 := by
  apply lowerRelabelMasked s68Rows s51Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s69Mask : Nat := 0xd6b40d
abbrev s69Goal : Nat := sGoal &&& s69Mask
abbrev s69StockWords : List Nat := projectDAGStock s69Mask sBase [0, 2, 3, 5, 7, 8, 4]
def s69Fact : (Nat × List Nat × Nat × Nat) := (s69Mask, s69StockWords, 7, s69Goal)
def s69Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18636aa9c1cb4a2d73d0d1915e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Stock : Lower s69Mask s69StockWords s69Goal 7 := by
  apply lowerRelabelMasked s69Rows s67Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s70Mask : Nat := 0xd6b5a0
abbrev s70Goal : Nat := sGoal &&& s70Mask
abbrev s70StockWords : List Nat := projectDAGStock s70Mask sBase [1, 2, 3, 5, 7, 8, 4]
def s70Fact : (Nat × List Nat × Nat × Nat) := (s70Mask, s70StockWords, 7, s70Goal)
def s70Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace0e5b2363a5b2ba0ca7d0a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70Stock : Lower s70Mask s70StockWords s70Goal 7 := by
  apply lowerRelabelMasked s70Rows s54Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s71Mask : Nat := 0xe039ce
abbrev s71Goal : Nat := sGoal &&& s71Mask
abbrev s71StockWords : List Nat := projectDAGStock s71Mask sBase [0, 1, 2, 6, 7, 8, 4]
def s71Fact : (Nat × List Nat × Nat × Nat) := (s71Mask, s71StockWords, 7, s71Goal)
def s71Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4e5183dca4944c3d88159aa01b517 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71Stock : Lower s71Mask s71StockWords s71Goal 7 := by
  apply lowerRelabelMasked s71Rows s48Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s72Mask : Nat := 0xe7380e
abbrev s72Goal : Nat := sGoal &&& s72Mask
abbrev s72StockWords : List Nat := projectDAGStock s72Mask sBase [0, 2, 3, 6, 7, 8, 4]
def s72Fact : (Nat × List Nat × Nat × Nat) := (s72Mask, s72StockWords, 7, s72Goal)
def s72Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4dee525073147793481ac16015a2c 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72Stock : Lower s72Mask s72StockWords s72Goal 7 := by
  apply lowerRelabelMasked s72Rows s48Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s73Mask : Nat := 0xe739c0
abbrev s73Goal : Nat := sGoal &&& s73Mask
abbrev s73StockWords : List Nat := projectDAGStock s73Mask sBase [1, 2, 3, 6, 7, 8, 4]
def s73Fact : (Nat × List Nat × Nat × Nat) := (s73Mask, s73StockWords, 7, s73Goal)
def s73Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4dee549a8ba62c3d8b059aa418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73Stock : Lower s73Mask s73StockWords s73Goal 7 := by
  apply lowerRelabelMasked s73Rows s54Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s74Mask : Nat := 0xf001ef
abbrev s74Goal : Nat := sGoal &&& s74Mask
abbrev s74StockWords : List Nat := projectDAGStock s74Mask sBase [0, 1, 5, 6, 7, 8, 4]
def s74Fact : (Nat × List Nat × Nat × Nat) := (s74Mask, s74StockWords, 7, s74Goal)
def s74Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189ca3079d062bad7ad1ac5a92410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Stock : Lower s74Mask s74StockWords s74Goal 7 := by
  apply lowerRelabelMasked s74Rows s53Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s75Mask : Nat := 0xf03c0f
abbrev s75Goal : Nat := sGoal &&& s75Mask
abbrev s75StockWords : List Nat := projectDAGStock s75Mask sBase [0, 2, 5, 6, 7, 8, 4]
def s75Fact : (Nat × List Nat × Nat × Nat) := (s75Mask, s75StockWords, 7, s75Goal)
def s75Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x180526a9460f72477434e1a99651588c 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75Stock : Lower s75Mask s75StockWords s75Goal 7 := by
  apply lowerRelabelMasked s75Rows s67Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s76Mask : Nat := 0xf03de0
abbrev s76Goal : Nat := sGoal &&& s76Mask
abbrev s76StockWords : List Nat := projectDAGStock s76Mask sBase [1, 2, 5, 6, 7, 8, 4]
def s76Fact : (Nat × List Nat × Nat × Nat) := (s76Mask, s76StockWords, 7, s76Goal)
def s76Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189ca307ded4ab9072992d6296418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76Stock : Lower s76Mask s76StockWords s76Goal 7 := by
  apply lowerRelabelMasked s76Rows s54Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s77Mask : Nat := 0xf781e0
abbrev s77Goal : Nat := sGoal &&& s77Mask
abbrev s77StockWords : List Nat := projectDAGStock s77Mask sBase [1, 3, 5, 6, 7, 8, 4]
def s77Fact : (Nat × List Nat × Nat × Nat) := (s77Mask, s77StockWords, 7, s77Goal)
def s77Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189b9ac5d696ba8c53a1307c64418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Stock : Lower s77Mask s77StockWords s77Goal 7 := by
  apply lowerRelabelMasked s77Rows s54Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s78Mask : Nat := 0xf7bc00
abbrev s78Goal : Nat := sGoal &&& s78Mask
abbrev s78StockWords : List Nat := projectDAGStock s78Mask sBase [2, 3, 5, 6, 7, 8, 4]
def s78Fact : (Nat × List Nat × Nat × Nat) := (s78Mask, s78StockWords, 7, s78Goal)
def s78Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189b9283be119194b634b4adae418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78Stock : Lower s78Mask s78StockWords s78Goal 7 := by
  apply lowerRelabelMasked s78Rows s54Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s79Mask : Nat := 0x1304e73
abbrev s79Goal : Nat := sGoal &&& s79Mask
abbrev s79StockWords : List Nat := projectDAGStock s79Mask sBase [0, 1, 2, 5, 6, 9, 4]
def s79Witnesses := unpackWitnesses s79StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79Stock : Lower s79Mask s79StockWords s79Goal 5 := by
  apply essentialLift (witnesses := s79Witnesses) (cut := s20Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s20StockWords) (by decide +kernel)
  · exact s20Stock
  · decide +kernel
def s80Mask : Nat := 0x139cc13
abbrev s80Goal : Nat := sGoal &&& s80Mask
abbrev s80StockWords : List Nat := projectDAGStock s80Mask sBase [0, 2, 3, 5, 6, 9, 4]
def s80Fact : (Nat × List Nat × Nat × Nat) := (s80Mask, s80StockWords, 5, s80Goal)
def s80Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4945ac4b9075aa662c1e418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80Stock : Lower s80Mask s80StockWords s80Goal 5 := by
  apply lowerRelabelMasked s80Rows s79Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s81Mask : Nat := 0x139ce60
abbrev s81Goal : Nat := sGoal &&& s81Mask
abbrev s81StockWords : List Nat := projectDAGStock s81Mask sBase [1, 2, 3, 5, 6, 9, 4]
def s81Fact : (Nat × List Nat × Nat × Nat) := (s81Mask, s81StockWords, 5, s81Goal)
def s81Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4945ac438e45aa63141e9080c5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81Stock : Lower s81Mask s81StockWords s81Goal 5 := by
  apply lowerRelabelMasked s81Rows s79Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s82Mask : Nat := 0x17002f7
abbrev s82Goal : Nat := sGoal &&& s82Mask
abbrev s82StockWords : List Nat := projectDAGStock s82Mask sBase [0, 1, 5, 6, 7, 9, 4]
def s82Fact : (Nat × List Nat × Nat × Nat) := (s82Mask, s82StockWords, 6, s82Goal)
def s82Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x179ca307d4c1736850317638948c2483 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Stock : Lower s82Mask s82StockWords s82Goal 6 := by
  apply lowerRelabelMasked s82Rows s52Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s83Mask : Nat := 0x1705ee0
abbrev s83Goal : Nat := sGoal &&& s83Mask
abbrev s83StockWords : List Nat := projectDAGStock s83Mask sBase [1, 2, 5, 6, 7, 9, 4]
def s83Fact : (Nat × List Nat × Nat × Nat) := (s83Mask, s83StockWords, 7, s83Goal)
def s83Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x179ca307b504189272982e62960c5a95 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Stock : Lower s83Mask s83StockWords s83Goal 7 := by
  apply lowerRelabelMasked s83Rows s48Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s84Mask : Nat := 0x1b06f60
abbrev s84Goal : Nat := sGoal &&& s84Mask
abbrev s84StockWords : List Nat := projectDAGStock s84Mask sBase [1, 2, 5, 6, 8, 9, 4]
def s84Fact : (Nat × List Nat × Nat × Nat) := (s84Mask, s84StockWords, 6, s84Goal)
def s84Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x169ca307968a61cd559068bb4414e1c0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Stock : Lower s84Mask s84StockWords s84Goal 6 := by
  apply lowerRelabelMasked s84Rows s52Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s85Mask : Nat := 0x1bdec00
abbrev s85Goal : Nat := sGoal &&& s85Mask
abbrev s85StockWords : List Nat := projectDAGStock s85Mask sBase [2, 3, 5, 6, 8, 9, 4]
def s85Fact : (Nat × List Nat × Nat × Nat) := (s85Mask, s85StockWords, 7, s85Goal)
def s85Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x168b128398a418a727c038bd2a07354b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85Stock : Lower s85Mask s85StockWords s85Goal 7 := by
  apply lowerRelabelMasked s85Rows s48Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s86Mask : Nat := 0x1de83a0
abbrev s86Goal : Nat := sGoal &&& s86Mask
abbrev s86StockWords : List Nat := projectDAGStock s86Mask sBase [1, 3, 5, 7, 8, 9, 4]
def s86Fact : (Nat × List Nat × Nat × Nat) := (s86Mask, s86StockWords, 7, s86Goal)
def s86Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x15839ac5a8c4189253a0337c640c52d7 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86Stock : Lower s86Mask s86StockWords s86Goal 7 := by
  apply lowerRelabelMasked s86Rows s48Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s87Mask : Nat := 0x1e07bc0
abbrev s87Goal : Nat := sGoal &&& s87Mask
abbrev s87StockWords : List Nat := projectDAGStock s87Mask sBase [1, 2, 6, 7, 8, 9, 4]
def s87Fact : (Nat × List Nat × Nat × Nat) := (s87Mask, s87StockWords, 7, s87Goal)
def s87Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x149ca307a8a418b15bd82e5b58049907 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87Stock : Lower s87Mask s87StockWords s87Goal 7 := by
  apply lowerRelabelMasked s87Rows s48Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s88Mask : Nat := 0x1ef03c0
abbrev s88Goal : Nat := sGoal &&& s88Mask
abbrev s88StockWords : List Nat := projectDAGStock s88Mask sBase [1, 3, 6, 7, 8, 9, 4]
def s88Fact : (Nat × List Nat × Nat × Nat) := (s88Mask, s88StockWords, 6, s88Goal)
def s88Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x147b9ac59ed15151791066ac0414e260 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88Stock : Lower s88Mask s88StockWords s88Goal 6 := by
  apply lowerRelabelMasked s88Rows s52Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s89Mask : Nat := 0x7fff
abbrev s89Goal : Nat := sGoal &&& s89Mask
abbrev s89StockWords : List Nat := projectDAGStock s89Mask sBase [0, 1, 5, 6, 7, 8, 9, 2]
def s89Fact : (Nat × List Nat × Nat × Nat) := (s89Mask, s89StockWords, 7, s89Goal)
def s89Witnesses := unpackWitnesses s89StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s89Stock : Lower s89Mask s89StockWords s89Goal 7 := by
  apply essentialLift (witnesses := s89Witnesses) (cut := s49Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s49StockWords) (by decide +kernel)
  · exact s49Stock
  · decide +kernel
def s90Mask : Nat := 0xfffe0
abbrev s90Goal : Nat := sGoal &&& s90Mask
abbrev s90StockWords : List Nat := projectDAGStock s90Mask sBase [1, 2, 5, 6, 7, 8, 9, 3]
def s90Fact : (Nat × List Nat × Nat × Nat) := (s90Mask, s90StockWords, 8, s90Goal)
def s90Cuts : List (Nat × List Nat × Nat × Nat) := [s56Fact, s59Fact]
def s90Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 11, 7, 12, 15, 18, 5, 5, 5, 5, 5, 5, 10, 6, 8, 13, 9, 14, 16, 17, 19, 10, 10, 10], rfl⟩
def s90Sample : (Nat × Nat) := (0x0, 0)
def s90Witnesses := unpackWitnesses s90StockWords []
def s90Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s90Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s90Tags := dagTraceTags s90Mask 0 (dagTagBases s90StockWords 0x0 0x0 0) 7 s90Data
def s90States := dagTrace s90Mask s90StockWords 7 s90Data
def s90MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s90Moves := dagMoves s90MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90Autos : DagMovesOK s90Mask s90Goal 25 s90Moves := dagMovesOfCheck (by decide +kernel)
def s90Check := dagCheckNode s90Mask s90Goal s90Chart (dagKnownCloses s90Goal s90Cuts) 0 s90States s90Moves s90Links s90Sample s90Tags
def s90RootAt (token : Nat) : Bool :=
  let s := rootState s90StockWords 7 token
  !dagAllowedRoot s90Witnesses s.2.1 || dagLocal s90Mask s90Goal s90Chart (dagKnownCloses s90Goal s90Cuts) s ||
  dagRef 0 s90States s90Moves s90Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90RootBlock0 : treeBlock 0 64 s90RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90RootBlock64 : treeBlock 64 64 s90RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90RootBlock128 : treeBlock 128 64 s90RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90RootBlock192 : treeBlock 192 64 s90RootAt = true := by decide +kernel
theorem s90RootVerified : treeBlock 0 256 s90RootAt = true := (@treeBlock_merge 0 128 128 s90RootAt (@treeBlock_merge 0 64 64 s90RootAt s90RootBlock0 s90RootBlock64) (@treeBlock_merge 128 64 64 s90RootAt s90RootBlock128 s90RootBlock192))
theorem s90Roots : dagCheckRoots s90Mask s90Goal s90Chart (dagKnownCloses s90Goal s90Cuts) s90Witnesses (dagRef 0 s90States s90Moves s90Links 0) s90StockWords 7 = true := s90RootVerified
theorem s90Blocks : treeBlock 0 0 s90Check = true := rfl
theorem s90Known : Known s90Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s59Stock) s56Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90Stock : Lower s90Mask s90StockWords s90Goal 8 := by
  apply lowerDag _ _ _ _ s90Autos _ _ _ s90Known _ s90Roots s90Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s90StockWords; decide +kernel
  · decide +kernel
  · simp only [s90Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s91Mask : Nat := 0x739ce7
abbrev s91Goal : Nat := sGoal &&& s91Mask
abbrev s91StockWords : List Nat := projectDAGStock s91Mask sBase [0, 1, 2, 3, 5, 6, 7, 4]
def s91Fact : (Nat × List Nat × Nat × Nat) := (s91Mask, s91StockWords, 8, s91Goal)
def s91Cuts : List (Nat × List Nat × Nat × Nat) := [s63Fact, s64Fact]
def s91Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 15, 11, 7, 12, 21, 0, 0, 0, 0, 0, 10, 1, 6, 16, 2, 17, 20, 22, 10, 10, 10, 10], rfl⟩
def s91Sample : (Nat × Nat) := (0x0, 0)
def s91Witnesses := unpackWitnesses s91StockWords []
def s91Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s91Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s91Tags := dagTraceTags s91Mask 0 (dagTagBases s91StockWords 0x0 0x0 0) 7 s91Data
def s91States := dagTrace s91Mask s91StockWords 7 s91Data
def s91MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s91Moves := dagMoves s91MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91Autos : DagMovesOK s91Mask s91Goal 25 s91Moves := dagMovesOfCheck (by decide +kernel)
def s91Check := dagCheckNode s91Mask s91Goal s91Chart (dagKnownCloses s91Goal s91Cuts) 0 s91States s91Moves s91Links s91Sample s91Tags
def s91RootAt (token : Nat) : Bool :=
  let s := rootState s91StockWords 7 token
  !dagAllowedRoot s91Witnesses s.2.1 || dagLocal s91Mask s91Goal s91Chart (dagKnownCloses s91Goal s91Cuts) s ||
  dagRef 0 s91States s91Moves s91Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91RootBlock0 : treeBlock 0 64 s91RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91RootBlock64 : treeBlock 64 64 s91RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91RootBlock128 : treeBlock 128 64 s91RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91RootBlock192 : treeBlock 192 64 s91RootAt = true := by decide +kernel
theorem s91RootVerified : treeBlock 0 256 s91RootAt = true := (@treeBlock_merge 0 128 128 s91RootAt (@treeBlock_merge 0 64 64 s91RootAt s91RootBlock0 s91RootBlock64) (@treeBlock_merge 128 64 64 s91RootAt s91RootBlock128 s91RootBlock192))
theorem s91Roots : dagCheckRoots s91Mask s91Goal s91Chart (dagKnownCloses s91Goal s91Cuts) s91Witnesses (dagRef 0 s91States s91Moves s91Links 0) s91StockWords 7 = true := s91RootVerified
theorem s91Blocks : treeBlock 0 0 s91Check = true := rfl
theorem s91Known : Known s91Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s64Stock) s63Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91Stock : Lower s91Mask s91StockWords s91Goal 8 := by
  apply lowerDag _ _ _ _ s91Autos _ _ _ s91Known _ s91Roots s91Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s91StockWords; decide +kernel
  · decide +kernel
  · simp only [s91Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s92Mask : Nat := 0xb5ad6b
abbrev s92Goal : Nat := sGoal &&& s92Mask
abbrev s92StockWords : List Nat := projectDAGStock s92Mask sBase [0, 1, 2, 3, 5, 6, 8, 4]
def s92Fact : (Nat × List Nat × Nat × Nat) := (s92Mask, s92StockWords, 8, s92Goal)
def s92Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b356a9c5062b997ad127941e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92Stock : Lower s92Mask s92StockWords s92Goal 8 := by
  apply lowerRelabelMasked s92Rows s91Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s93Mask : Nat := 0xd6b5ad
abbrev s93Goal : Nat := sGoal &&& s93Mask
abbrev s93StockWords : List Nat := projectDAGStock s93Mask sBase [0, 1, 2, 3, 5, 7, 8, 4]
def s93Fact : (Nat × List Nat × Nat × Nat) := (s93Mask, s93StockWords, 8, s93Goal)
def s93Cuts : List (Nat × List Nat × Nat × Nat) := [s69Fact, s70Fact]
def s93Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 15, 7, 12, 18, 23, 0, 0, 0, 0, 0, 10, 2, 17, 3, 8, 13, 20, 22, 10, 10, 10, 10], rfl⟩
def s93Sample : (Nat × Nat) := (0x0, 0)
def s93Witnesses := unpackWitnesses s93StockWords []
def s93Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s93Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s93Tags := dagTraceTags s93Mask 0 (dagTagBases s93StockWords 0x0 0x0 0) 7 s93Data
def s93States := dagTrace s93Mask s93StockWords 7 s93Data
def s93MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s93Moves := dagMoves s93MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s93Autos : DagMovesOK s93Mask s93Goal 25 s93Moves := dagMovesOfCheck (by decide +kernel)
def s93Check := dagCheckNode s93Mask s93Goal s93Chart (dagKnownCloses s93Goal s93Cuts) 0 s93States s93Moves s93Links s93Sample s93Tags
def s93RootAt (token : Nat) : Bool :=
  let s := rootState s93StockWords 7 token
  !dagAllowedRoot s93Witnesses s.2.1 || dagLocal s93Mask s93Goal s93Chart (dagKnownCloses s93Goal s93Cuts) s ||
  dagRef 0 s93States s93Moves s93Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s93RootBlock0 : treeBlock 0 64 s93RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s93RootBlock64 : treeBlock 64 64 s93RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s93RootBlock128 : treeBlock 128 64 s93RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s93RootBlock192 : treeBlock 192 64 s93RootAt = true := by decide +kernel
theorem s93RootVerified : treeBlock 0 256 s93RootAt = true := (@treeBlock_merge 0 128 128 s93RootAt (@treeBlock_merge 0 64 64 s93RootAt s93RootBlock0 s93RootBlock64) (@treeBlock_merge 128 64 64 s93RootAt s93RootBlock128 s93RootBlock192))
theorem s93Roots : dagCheckRoots s93Mask s93Goal s93Chart (dagKnownCloses s93Goal s93Cuts) s93Witnesses (dagRef 0 s93States s93Moves s93Links 0) s93StockWords 7 = true := s93RootVerified
theorem s93Blocks : treeBlock 0 0 s93Check = true := rfl
theorem s93Known : Known s93Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s70Stock) s69Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s93Stock : Lower s93Mask s93StockWords s93Goal 8 := by
  apply lowerDag _ _ _ _ s93Autos _ _ _ s93Known _ s93Roots s93Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s93StockWords; decide +kernel
  · decide +kernel
  · simp only [s93Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s94Mask : Nat := 0xe739ce
abbrev s94Goal : Nat := sGoal &&& s94Mask
abbrev s94StockWords : List Nat := projectDAGStock s94Mask sBase [0, 1, 2, 3, 6, 7, 8, 4]
def s94Fact : (Nat × List Nat × Nat × Nat) := (s94Mask, s94StockWords, 8, s94Goal)
def s94Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4dee1c9a8b8a2c3d83059aaa49480 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s94Stock : Lower s94Mask s94StockWords s94Goal 8 := by
  apply lowerRelabelMasked s94Rows s90Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s95Mask : Nat := 0x139ce73
abbrev s95Goal : Nat := sGoal &&& s95Mask
abbrev s95StockWords : List Nat := projectDAGStock s95Mask sBase [0, 1, 2, 3, 5, 6, 9, 4]
def s95Fact : (Nat × List Nat × Nat × Nat) := (s95Mask, s95StockWords, 5, s95Goal)
def s95Witnesses := unpackWitnesses s95StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95Stock : Lower s95Mask s95StockWords s95Goal 5 := by
  apply essentialLift (witnesses := s95Witnesses) (cut := s81Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s81StockWords) (by decide +kernel)
  · exact s81Stock
  · decide +kernel
def s96Mask : Nat := 0x15ad6b5
abbrev s96Goal : Nat := sGoal &&& s96Mask
abbrev s96StockWords : List Nat := projectDAGStock s96Mask sBase [0, 1, 2, 3, 5, 7, 9, 4]
def s96Cuts : List (Nat × List Nat × Nat × Nat) := [s55Fact]
def s96Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 15, 7, 12, 0, 0, 0, 0, 0, 0, 0, 10, 2, 17, 4, 9, 14, 19, 20, 22, 24, 10, 10], rfl⟩
def s96Sample : (Nat × Nat) := (0x0, 0)
def s96Witnesses := unpackWitnesses s96StockWords []
def s96Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s96Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s96Tags := dagTraceTags s96Mask 0 (dagTagBases s96StockWords 0x0 0x0 0) 5 s96Data
def s96States := dagTrace s96Mask s96StockWords 5 s96Data
def s96MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s96Moves := dagMoves s96MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96Autos : DagMovesOK s96Mask s96Goal 25 s96Moves := dagMovesOfCheck (by decide +kernel)
def s96Check := dagCheckNode s96Mask s96Goal s96Chart (dagKnownCloses s96Goal s96Cuts) 0 s96States s96Moves s96Links s96Sample s96Tags
def s96RootAt (token : Nat) : Bool :=
  let s := rootState s96StockWords 5 token
  !dagAllowedRoot s96Witnesses s.2.1 || dagLocal s96Mask s96Goal s96Chart (dagKnownCloses s96Goal s96Cuts) s ||
  dagRef 0 s96States s96Moves s96Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootBlock0 : treeBlock 0 64 s96RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootBlock64 : treeBlock 64 64 s96RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootBlock128 : treeBlock 128 64 s96RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96RootBlock192 : treeBlock 192 64 s96RootAt = true := by decide +kernel
theorem s96RootVerified : treeBlock 0 256 s96RootAt = true := (@treeBlock_merge 0 128 128 s96RootAt (@treeBlock_merge 0 64 64 s96RootAt s96RootBlock0 s96RootBlock64) (@treeBlock_merge 128 64 64 s96RootAt s96RootBlock128 s96RootBlock192))
theorem s96Roots : dagCheckRoots s96Mask s96Goal s96Chart (dagKnownCloses s96Goal s96Cuts) s96Witnesses (dagRef 0 s96States s96Moves s96Links 0) s96StockWords 5 = true := s96RootVerified
theorem s96Blocks : treeBlock 0 0 s96Check = true := rfl
theorem s96Known : Known s96Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s55Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96Stock : Lower s96Mask s96StockWords s96Goal 6 := by
  apply lowerDag _ _ _ _ s96Autos _ _ _ s96Known _ s96Roots s96Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s96StockWords; decide +kernel
  · decide +kernel
  · simp only [s96Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s97Mask : Nat := 0x19ce739
abbrev s97Goal : Nat := sGoal &&& s97Mask
abbrev s97StockWords : List Nat := projectDAGStock s97Mask sBase [0, 1, 2, 3, 5, 8, 9, 4]
def s97Fact : (Nat × List Nat × Nat × Nat) := (s97Mask, s97StockWords, 6, s97Goal)
def s97Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xeb36aa4c5102e1975d267919e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97Stock : Lower s97Mask s97StockWords s97Goal 6 := by
  apply lowerRelabelMasked s97Rows s96Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s98Mask : Nat := 0x1f07fe0
abbrev s98Goal : Nat := sGoal &&& s98Mask
abbrev s98StockWords : List Nat := projectDAGStock s98Mask sBase [1, 2, 5, 6, 7, 8, 9, 4]
def s98Fact : (Nat × List Nat × Nat × Nat) := (s98Mask, s98StockWords, 8, s98Goal)
def s98Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x139460fc5ed4aa507299cd6296418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s98Stock : Lower s98Mask s98StockWords s98Goal 8 := by
  apply lowerRelabelMasked s98Rows s90Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s99Mask : Nat := 0x1ff801f
abbrev s99Goal : Nat := sGoal &&& s99Mask
abbrev s99StockWords : List Nat := projectDAGStock s99Mask sBase [0, 3, 5, 6, 7, 8, 9, 4]
def s99Fact : (Nat × List Nat × Nat × Nat) := (s99Mask, s99StockWords, 7, s99Goal)
def s99Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6b16a4a0e62e2d7ad271941e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s99Stock : Lower s99Mask s99StockWords s99Goal 7 := by
  apply lowerRelabelMasked s99Rows s89Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s100Mask : Nat := 0x1ff83e0
abbrev s100Goal : Nat := sGoal &&& s100Mask
abbrev s100StockWords : List Nat := projectDAGStock s100Mask sBase [1, 3, 5, 6, 7, 8, 9, 4]
def s100Fact : (Nat × List Nat × Nat × Nat) := (s100Mask, s100StockWords, 8, s100Goal)
def s100Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6b16ac5696ba4c53a2707c64418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s100Stock : Lower s100Mask s100StockWords s100Goal 8 := by
  apply lowerRelabelMasked s100Rows s90Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s101Mask : Nat := 0x1fffc00
abbrev s101Goal : Nat := sGoal &&& s101Mask
abbrev s101StockWords : List Nat := projectDAGStock s101Mask sBase [2, 3, 5, 6, 7, 8, 9, 4]
def s101Fact : (Nat × List Nat × Nat × Nat) := (s101Mask, s101StockWords, 8, s101Goal)
def s101Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x941cc59be119394b63714adae418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s101Stock : Lower s101Mask s101StockWords s101Goal 8 := by
  apply lowerRelabelMasked s101Rows s90Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s102Mask : Nat := 0x7bdef
abbrev s102Goal : Nat := sGoal &&& s102Mask
abbrev s102StockWords : List Nat := projectDAGStock s102Mask sBase [0, 1, 2, 5, 6, 7, 8, 3]
def s102Fact : (Nat × List Nat × Nat × Nat) := (s102Mask, s102StockWords, 8, s102Goal)
def s102Cuts : List (Nat × List Nat × Nat × Nat) := [s53Fact, s54Fact]
def s102Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 11, 7, 12, 15, 18, 0, 0, 0, 0, 0, 10, 1, 6, 2, 3, 8, 13, 16, 17, 10, 10, 10], rfl⟩
def s102Sample : (Nat × Nat) := (0x0, 0)
def s102Witnesses := unpackWitnesses s102StockWords []
def s102Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s102Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s102Tags := dagTraceTags s102Mask 0 (dagTagBases s102StockWords 0x0 0x0 0) 7 s102Data
def s102States := dagTrace s102Mask s102StockWords 7 s102Data
def s102MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s102Moves := dagMoves s102MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s102Autos : DagMovesOK s102Mask s102Goal 25 s102Moves := dagMovesOfCheck (by decide +kernel)
def s102Check := dagCheckNode s102Mask s102Goal s102Chart (dagKnownCloses s102Goal s102Cuts) 0 s102States s102Moves s102Links s102Sample s102Tags
def s102RootAt (token : Nat) : Bool :=
  let s := rootState s102StockWords 7 token
  !dagAllowedRoot s102Witnesses s.2.1 || dagLocal s102Mask s102Goal s102Chart (dagKnownCloses s102Goal s102Cuts) s ||
  dagRef 0 s102States s102Moves s102Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s102RootBlock0 : treeBlock 0 64 s102RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s102RootBlock64 : treeBlock 64 64 s102RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s102RootBlock128 : treeBlock 128 64 s102RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s102RootBlock192 : treeBlock 192 64 s102RootAt = true := by decide +kernel
theorem s102RootVerified : treeBlock 0 256 s102RootAt = true := (@treeBlock_merge 0 128 128 s102RootAt (@treeBlock_merge 0 64 64 s102RootAt s102RootBlock0 s102RootBlock64) (@treeBlock_merge 128 64 64 s102RootAt s102RootBlock128 s102RootBlock192))
theorem s102Roots : dagCheckRoots s102Mask s102Goal s102Chart (dagKnownCloses s102Goal s102Cuts) s102Witnesses (dagRef 0 s102States s102Moves s102Links 0) s102StockWords 7 = true := s102RootVerified
theorem s102Blocks : treeBlock 0 0 s102Check = true := rfl
theorem s102Known : Known s102Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s54Stock) s53Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s102Stock : Lower s102Mask s102StockWords s102Goal 8 := by
  apply lowerDag _ _ _ _ s102Autos _ _ _ s102Known _ s102Roots s102Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s102StockWords; decide +kernel
  · decide +kernel
  · simp only [s102Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s103Mask : Nat := 0xdef7b
abbrev s103Goal : Nat := sGoal &&& s103Mask
abbrev s103StockWords : List Nat := projectDAGStock s103Mask sBase [0, 1, 2, 5, 6, 8, 9, 3]
def s103Fact : (Nat × List Nat × Nat × Nat) := (s103Mask, s103StockWords, 6, s103Goal)
def s103Witnesses := unpackWitnesses s103StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103Stock : Lower s103Mask s103StockWords s103Goal 6 := by
  apply essentialLift (witnesses := s103Witnesses) (cut := s58Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s58StockWords) (by decide +kernel)
  · exact s58Stock
  · decide +kernel
def s104Mask : Nat := 0xef7bd
abbrev s104Goal : Nat := sGoal &&& s104Mask
abbrev s104StockWords : List Nat := projectDAGStock s104Mask sBase [0, 1, 2, 5, 7, 8, 9, 3]
def s104Fact : (Nat × List Nat × Nat × Nat) := (s104Mask, s104StockWords, 7, s104Goal)
def s104Witnesses := unpackWitnesses s104StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s104Stock : Lower s104Mask s104StockWords s104Goal 7 := by
  apply essentialLift (witnesses := s104Witnesses) (cut := s59Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s59StockWords) (by decide +kernel)
  · exact s59Stock
  · decide +kernel
def s105Mask : Nat := 0xf03def
abbrev s105Goal : Nat := sGoal &&& s105Mask
abbrev s105StockWords : List Nat := projectDAGStock s105Mask sBase [0, 1, 2, 5, 6, 7, 8, 4]
def s105Fact : (Nat × List Nat × Nat × Nat) := (s105Mask, s105StockWords, 8, s105Goal)
def s105Cuts : List (Nat × List Nat × Nat × Nat) := [s75Fact, s76Fact]
def s105Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 11, 7, 12, 21, 23, 0, 0, 0, 0, 0, 10, 1, 6, 2, 3, 8, 13, 20, 22, 10, 10, 10], rfl⟩
def s105Sample : (Nat × Nat) := (0x0, 0)
def s105Witnesses := unpackWitnesses s105StockWords []
def s105Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s105Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s105Tags := dagTraceTags s105Mask 0 (dagTagBases s105StockWords 0x0 0x0 0) 7 s105Data
def s105States := dagTrace s105Mask s105StockWords 7 s105Data
def s105MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s105Moves := dagMoves s105MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105Autos : DagMovesOK s105Mask s105Goal 25 s105Moves := dagMovesOfCheck (by decide +kernel)
def s105Check := dagCheckNode s105Mask s105Goal s105Chart (dagKnownCloses s105Goal s105Cuts) 0 s105States s105Moves s105Links s105Sample s105Tags
def s105RootAt (token : Nat) : Bool :=
  let s := rootState s105StockWords 7 token
  !dagAllowedRoot s105Witnesses s.2.1 || dagLocal s105Mask s105Goal s105Chart (dagKnownCloses s105Goal s105Cuts) s ||
  dagRef 0 s105States s105Moves s105Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootBlock0 : treeBlock 0 64 s105RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootBlock64 : treeBlock 64 64 s105RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootBlock128 : treeBlock 128 64 s105RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootBlock192 : treeBlock 192 64 s105RootAt = true := by decide +kernel
theorem s105RootVerified : treeBlock 0 256 s105RootAt = true := (@treeBlock_merge 0 128 128 s105RootAt (@treeBlock_merge 0 64 64 s105RootAt s105RootBlock0 s105RootBlock64) (@treeBlock_merge 128 64 64 s105RootAt s105RootBlock128 s105RootBlock192))
theorem s105Roots : dagCheckRoots s105Mask s105Goal s105Chart (dagKnownCloses s105Goal s105Cuts) s105Witnesses (dagRef 0 s105States s105Moves s105Links 0) s105StockWords 7 = true := s105RootVerified
theorem s105Blocks : treeBlock 0 0 s105Check = true := rfl
theorem s105Known : Known s105Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s76Stock) s75Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105Stock : Lower s105Mask s105StockWords s105Goal 8 := by
  apply lowerDag _ _ _ _ s105Autos _ _ _ s105Known _ s105Roots s105Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s105StockWords; decide +kernel
  · decide +kernel
  · simp only [s105Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s106Mask : Nat := 0xf781ef
abbrev s106Goal : Nat := sGoal &&& s106Mask
abbrev s106StockWords : List Nat := projectDAGStock s106Mask sBase [0, 1, 3, 5, 6, 7, 8, 4]
def s106Fact : (Nat × List Nat × Nat × Nat) := (s106Mask, s106StockWords, 8, s106Goal)
def s106Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189b9ac59d062aad7ad131941e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s106Stock : Lower s106Mask s106StockWords s106Goal 8 := by
  apply lowerRelabelMasked s106Rows s102Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s107Mask : Nat := 0xf7bc0f
abbrev s107Goal : Nat := sGoal &&& s107Mask
abbrev s107StockWords : List Nat := projectDAGStock s107Mask sBase [0, 2, 3, 5, 6, 7, 8, 4]
def s107Fact : (Nat × List Nat × Nat × Nat) := (s107Mask, s107StockWords, 8, s107Goal)
def s107Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x186356a9b92839ad7ad0b1941e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107Stock : Lower s107Mask s107StockWords s107Goal 8 := by
  apply lowerRelabelMasked s107Rows s105Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s108Mask : Nat := 0xf7bde0
abbrev s108Goal : Nat := sGoal &&& s108Mask
abbrev s108StockWords : List Nat := projectDAGStock s108Mask sBase [1, 2, 3, 5, 6, 7, 8, 4]
def s108Fact : (Nat × List Nat × Nat × Nat) := (s108Mask, s108StockWords, 9, s108Goal)
def s108Cuts : List (Nat × List Nat × Nat × Nat) := [s64Fact, s66Fact, s70Fact, s73Fact, s76Fact, s77Fact, s78Fact, s38Fact, s39Fact, s42Fact, s43Fact]
def s108Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 15, 11, 7, 12, 18, 21, 23, 5, 5, 5, 5, 10, 6, 16, 17, 8, 13, 20, 22, 10, 10, 10, 10], rfl⟩
def s108Sample : (Nat × Nat) := (0xa05c1a170505c10170b0542815080541a15050541015030542c120884820120684810120b03c280f0883c200f0683c100f0303c2c0c0a030220c080301a0c05030280b0682c100b0302c2c070a01c22070801c14070401c0c070a0142005050141005, 44)
def s108Witnesses := unpackWitnesses s108StockWords []
def s108Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x8620007c57827427210007016c20006254300004010003e1364000341000321019 0xda3344680a1a6c4c0a1930d83404800d02601c878ca01e0348799001a0340700701c3340799001a02875bd302294c080cd0180400580a255258693d6214c58792560d464c391901646345518a12434c450d0094334290ca06404c150100240340500a010340030cd04e64c1299000e334028ca006334008ca0120ffe203f8c80fd2203ee080f7c003d8c40f54003cdc80efb103b8c00ed4103ae480dfd00379400dd21036d880bfa102f9440bd2002ec0807f1101dc4006f01017c0003f 12 5 13 5 4 5
def s108Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0xc99301c981a2a5316668b640699a380a1a080b0285814283fc06808334299a18ca0a0fe0334182f80ca0207e0 i
def s108Tags := dagTraceTags s108Mask 44 (dagTagBases s108StockWords 0xffe00000000f01f0000000000001f87f00fe000078000000fe0000f001ffe00000000001ff800000000007ff 0x8c10c18460851430c130210818a14050002241220894a480408c24a020c30601846182081a04210610601831 44) 8 s108Data
def s108States := dagTrace s108Mask s108StockWords 8 s108Data
def s108Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f69ad4d63a0f945262a0e418820 5 i.val)
def s108Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f69ad4d63a0f945262a0e418820 5 i.val)
def s108Move1Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18945f09ded4ab9072992d6296418820 5 i.val)
def s108Move1Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18945f09ded4ab9072992d6296418820 5 i.val)
def s108Move2Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x185a98d9d696bb8c53a1307c64418820 5 i.val)
def s108Move2Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x187c251994c83ba95bd92a5b58418820 5 i.val)
def s108Move3Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x187c251994c83ba95bd92a5b58418820 5 i.val)
def s108Move3Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x185a98d9d696bb8c53a1307c64418820 5 i.val)
def s108Move4Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x186356a99d062bad7ad131941e418820 5 i.val)
def s108Move4Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x186356a99d062bad7ad131941e418820 5 i.val)
def s108Move5Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18936e89bd542ba0ba9931658e418820 5 i.val)
def s108Move5Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a99709dd0d93ac7645342a9e418820 5 i.val)
def s108Move6Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x185c2a69b2363b9b2ba12a7d0a418820 5 i.val)
def s108Move6Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x185c2a69b2363b9b2ba12a7d0a418820 5 i.val)
def s108Move7Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x187a8b49c9a8bba2c3d93059aa418820 5 i.val)
def s108Move7Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x187a8b49c9a8bba2c3d93059aa418820 5 i.val)
def s108Move8Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18644f69ae06ab94f2d12d922e418820 5 i.val)
def s108Move8Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x182d1ea99ed16391793526ac16418820 5 i.val)
def s108Move9Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ba24d9d4d05ba857a9363c58418820 5 i.val)
def s108Move9Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ba24d9d4d05ba857a9363c58418820 5 i.val)
def s108Move10Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a99709dd0d93ac7645342a9e418820 5 i.val)
def s108Move10Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18936e89bd542ba0ba9931658e418820 5 i.val)
def s108Move11Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x182d1ea99ed16391793526ac16418820 5 i.val)
def s108Move11Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18644f69ae06ab94f2d12d922e418820 5 i.val)
def s108Move12Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x183d9919968a7b8d55c128bb64418820 5 i.val)
def s108Move12Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x183d9919968a7b8d55c128bb64418820 5 i.val)
def s108Move13Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18298e89be119394b63534adae418820 5 i.val)
def s108Move13Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18298e89be119394b63534adae418820 5 i.val)
def s108MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x108421f, 0), (0x300060, 2), (0x3000, 3), (0xc00, 7)], [(0xc00180, 2), (0x18000, 3), (0x60000, 7)])], s108Move0Map, s108Move0Inverse), ([([(0x108421f, 0), (0x10040, 4), (0x60180, 5), (0x8020, 6)], [(0x100400, 4), (0xc03000, 5), (0x200800, 6)])], s108Move1Map, s108Move1Inverse), ([([(0x108421f, 0), (0x100, 2), (0x80, 4), (0x2060, 7), (0x1000, 9), (0xc00, 12)], [(0x300000, 3), (0x400000, 6), (0x818000, 8), (0x20000, 11), (0x40000, 13)])], s108Move2Map, s108Move2Inverse), ([([(0x108421f, 0), (0x60000, 3), (0x10000, 6), (0x8180, 8), (0x40, 11), (0x20, 13)], [(0x400, 2), (0x800, 4), (0x103000, 7), (0x200000, 9), (0xc00000, 12)])], s108Move3Map, s108Move3Inverse), ([([(0x108421f, 0), (0x2100, 9), (0xc60, 10), (0x1080, 11)], [(0x420000, 9), (0x318000, 10), (0x840000, 11)])], s108Move4Map, s108Move4Inverse), ([([(0x108421f, 0), (0x800, 1), (0x8000, 3), (0x40, 4), (0x40000, 5), (0x400, 7), (0x2000, 9), (0x20, 10), (0x100, 12)], [(0x800080, 2), (0x10000, 3), (0x100000, 4), (0x1000, 5), (0x20000, 9), (0x200000, 10), (0x400000, 16)])], s108Move5Map, s108Move5Inverse), ([([(0x12a623f, 0), (0x100, 2), (0x11000, 6), (0x80, 8), (0x800, 12), (0x40, 14)], [(0x400, 2), (0x440000, 6), (0x8000, 8), (0x800000, 12), (0x100000, 14)])], s108Move6Map, s108Move6Inverse), ([([(0x11c525f, 0), (0x2080, 4), (0x8100, 8), (0x400, 12), (0x20, 16)], [(0x20800, 4), (0x810000, 8), (0x400000, 12), (0x200000, 16)])], s108Move7Map, s108Move7Inverse), ([([(0x108421f, 0), (0x10000, 1), (0x400, 3), (0x20000, 5), (0x20, 6), (0x800, 7), (0x40, 10), (0x1000, 11), (0x80, 14)], [(0x400100, 2), (0x8000, 3), (0x2000, 5), (0x200000, 6), (0x100000, 10), (0x40000, 11), (0x800000, 18)])], s108Move8Map, s108Move8Inverse), ([([(0x189469f, 0), (0x40000, 3), (0x800, 4), (0x2020, 7), (0x40, 11), (0x100, 14)], [(0x200000, 3), (0x8000, 4), (0x101000, 7), (0x20000, 11), (0x400000, 14)])], s108Move9Map, s108Move9Inverse), ([([(0x108421f, 0), (0x200020, 2), (0x2000, 3), (0x10000, 4), (0x80, 5), (0x100, 9), (0x800, 10), (0x40, 16)], [(0x1000, 1), (0x40000, 3), (0x400, 4), (0x800000, 5), (0x20000, 7), (0x400000, 9), (0x8000, 10), (0x100000, 12)])], s108Move10Map, s108Move10Inverse), ([([(0x108421f, 0), (0x100040, 2), (0x1000, 3), (0x100, 5), (0x8000, 6), (0x400, 10), (0x80, 11), (0x20, 18)], [(0x20000, 1), (0x2000, 3), (0x400000, 5), (0x800, 6), (0x40000, 7), (0x10000, 10), (0x800000, 11), (0x200000, 14)])], s108Move11Map, s108Move11Inverse), ([([(0x148cb1f, 0), (0x20000, 3), (0x400, 6), (0x40, 7), (0x1000, 9), (0x20, 13), (0x80, 16)], [(0x100000, 3), (0x10000, 6), (0x2000, 7), (0x200000, 9), (0x40000, 13), (0x800000, 16)])], s108Move12Map, s108Move12Inverse), ([([(0x108421f, 0), (0x10800, 1), (0x8400, 3), (0x100, 12), (0x80, 14), (0x40, 16), (0x20, 18)], [(0x21000, 1), (0x42000, 3), (0x100000, 12), (0x200000, 14), (0x400000, 16), (0x800000, 18)])], s108Move13Map, s108Move13Inverse)]
def s108Moves := dagMoves s108MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108Autos : DagMovesOK s108Mask s108Goal 25 s108Moves := dagMovesOfCheck (by decide +kernel)
def s108Check := dagCheckNode s108Mask s108Goal s108Chart (dagKnownCloses s108Goal s108Cuts) 21 s108States s108Moves s108Links s108Sample s108Tags
def s108RootAt (token : Nat) : Bool :=
  let s := rootState s108StockWords 8 token
  !dagAllowedRoot s108Witnesses s.2.1 || dagLocal s108Mask s108Goal s108Chart (dagKnownCloses s108Goal s108Cuts) s ||
  dagRef 21 s108States s108Moves s108Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootBlock0 : treeBlock 0 64 s108RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootBlock64 : treeBlock 64 64 s108RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootBlock128 : treeBlock 128 64 s108RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108RootBlock192 : treeBlock 192 64 s108RootAt = true := by decide +kernel
theorem s108RootVerified : treeBlock 0 256 s108RootAt = true := (@treeBlock_merge 0 128 128 s108RootAt (@treeBlock_merge 0 64 64 s108RootAt s108RootBlock0 s108RootBlock64) (@treeBlock_merge 128 64 64 s108RootAt s108RootBlock128 s108RootBlock192))
theorem s108Roots : dagCheckRoots s108Mask s108Goal s108Chart (dagKnownCloses s108Goal s108Cuts) s108Witnesses (dagRef 21 s108States s108Moves s108Links 0) s108StockWords 8 = true := s108RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108Block0 : treeBlock 0 16 s108Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108Block16 : treeBlock 16 5 s108Check = true := by decide +kernel
theorem s108Verified : treeBlock 0 21 s108Check = true := (@treeBlock_merge 0 16 5 s108Check s108Block0 s108Block16)
theorem s108Blocks : treeBlock 0 21 s108Check = true := s108Verified
theorem s108Known : Known s108Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s43Stock) s42Stock) s39Stock) s38Stock) s78Stock) s77Stock) s76Stock) s73Stock) s70Stock) s66Stock) s64Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108Stock : Lower s108Mask s108StockWords s108Goal 9 := by
  apply lowerDag _ _ _ _ s108Autos _ _ _ s108Known _ s108Roots s108Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s108StockWords; decide +kernel
  · decide +kernel
  · simp only [s108Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s109Mask : Nat := 0x1705ef7
abbrev s109Goal : Nat := sGoal &&& s109Mask
abbrev s109StockWords : List Nat := projectDAGStock s109Mask sBase [0, 1, 2, 5, 6, 7, 9, 4]
def s109Fact : (Nat × List Nat × Nat × Nat) := (s109Mask, s109StockWords, 8, s109Goal)
def s109Cuts : List (Nat × List Nat × Nat × Nat) := [s49Fact, s61Fact, s83Fact]
def s109Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 11, 7, 12, 21, 0, 0, 0, 0, 0, 0, 10, 1, 6, 2, 4, 9, 14, 20, 22, 24, 10, 10], rfl⟩
def s109Sample : (Nat × Nat) := (0x0, 0)
def s109Witnesses := unpackWitnesses s109StockWords []
def s109Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s109Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s109Tags := dagTraceTags s109Mask 0 (dagTagBases s109StockWords 0x0 0x0 0) 7 s109Data
def s109States := dagTrace s109Mask s109StockWords 7 s109Data
def s109MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s109Moves := dagMoves s109MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s109Autos : DagMovesOK s109Mask s109Goal 25 s109Moves := dagMovesOfCheck (by decide +kernel)
def s109Check := dagCheckNode s109Mask s109Goal s109Chart (dagKnownCloses s109Goal s109Cuts) 0 s109States s109Moves s109Links s109Sample s109Tags
def s109RootAt (token : Nat) : Bool :=
  let s := rootState s109StockWords 7 token
  !dagAllowedRoot s109Witnesses s.2.1 || dagLocal s109Mask s109Goal s109Chart (dagKnownCloses s109Goal s109Cuts) s ||
  dagRef 0 s109States s109Moves s109Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s109RootBlock0 : treeBlock 0 64 s109RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s109RootBlock64 : treeBlock 64 64 s109RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s109RootBlock128 : treeBlock 128 64 s109RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s109RootBlock192 : treeBlock 192 64 s109RootAt = true := by decide +kernel
theorem s109RootVerified : treeBlock 0 256 s109RootAt = true := (@treeBlock_merge 0 128 128 s109RootAt (@treeBlock_merge 0 64 64 s109RootAt s109RootBlock0 s109RootBlock64) (@treeBlock_merge 128 64 64 s109RootAt s109RootBlock128 s109RootBlock192))
theorem s109Roots : dagCheckRoots s109Mask s109Goal s109Chart (dagKnownCloses s109Goal s109Cuts) s109Witnesses (dagRef 0 s109States s109Moves s109Links 0) s109StockWords 7 = true := s109RootVerified
theorem s109Blocks : treeBlock 0 0 s109Check = true := rfl
theorem s109Known : Known s109Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s83Stock) s61Stock) s49Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s109Stock : Lower s109Mask s109StockWords s109Goal 8 := by
  apply lowerDag _ _ _ _ s109Autos _ _ _ s109Known _ s109Roots s109Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s109StockWords; decide +kernel
  · decide +kernel
  · simp only [s109Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s110Mask : Nat := 0x17b82f7
abbrev s110Goal : Nat := sGoal &&& s110Mask
abbrev s110StockWords : List Nat := projectDAGStock s110Mask sBase [0, 1, 3, 5, 6, 7, 9, 4]
def s110Fact : (Nat × List Nat × Nat × Nat) := (s110Mask, s110StockWords, 6, s110Goal)
def s110Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17939ac49d662e2caad271441e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s110Stock : Lower s110Mask s110StockWords s110Goal 6 := by
  apply lowerRelabelMasked s110Rows s103Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s111Mask : Nat := 0x17bdc17
abbrev s111Goal : Nat := sGoal &&& s111Mask
abbrev s111StockWords : List Nat := projectDAGStock s111Mask sBase [0, 2, 3, 5, 6, 7, 9, 4]
def s111Fact : (Nat × List Nat × Nat × Nat) := (s111Mask, s111StockWords, 7, s111Goal)
def s111Witnesses := unpackWitnesses s111StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s111Stock : Lower s111Mask s111StockWords s111Goal 7 := by
  apply essentialLift (witnesses := s111Witnesses) (cut := s63Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s63StockWords) (by decide +kernel)
  · exact s63Stock
  · decide +kernel
def s112Mask : Nat := 0x17bdee0
abbrev s112Goal : Nat := sGoal &&& s112Mask
abbrev s112StockWords : List Nat := projectDAGStock s112Mask sBase [1, 2, 3, 5, 6, 7, 9, 4]
def s112Fact : (Nat × List Nat × Nat × Nat) := (s112Mask, s112StockWords, 8, s112Goal)
def s112Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4935041b84c5a921398b30460f 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s112Stock : Lower s112Mask s112StockWords s112Goal 8 := by
  apply lowerRelabelMasked s112Rows s109Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s113Mask : Nat := 0x1b06f7b
abbrev s113Goal : Nat := sGoal &&& s113Mask
abbrev s113StockWords : List Nat := projectDAGStock s113Mask sBase [0, 1, 2, 5, 6, 8, 9, 4]
def s113Fact : (Nat × List Nat × Nat × Nat) := (s113Mask, s113StockWords, 7, s113Goal)
def s113Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xeb356a4cd062e257ad2307b0e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s113Stock : Lower s113Mask s113StockWords s113Goal 7 := by
  apply lowerRelabelMasked s113Rows s111Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s114Mask : Nat := 0x1bdec1b
abbrev s114Goal : Nat := sGoal &&& s114Mask
abbrev s114StockWords : List Nat := projectDAGStock s114Mask sBase [0, 2, 3, 5, 6, 8, 9, 4]
def s114Fact : (Nat × List Nat × Nat × Nat) := (s114Mask, s114StockWords, 8, s114Goal)
def s114Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xeb356a8b1283e0d7ad265941e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s114Stock : Lower s114Mask s114StockWords s114Goal 8 := by
  apply lowerRelabelMasked s114Rows s109Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s115Mask : Nat := 0x1bdef60
abbrev s115Goal : Nat := sGoal &&& s115Mask
abbrev s115StockWords : List Nat := projectDAGStock s115Mask sBase [1, 2, 3, 5, 6, 8, 9, 4]
def s115Fact : (Nat × List Nat × Nat × Nat) := (s115Mask, s115StockWords, 8, s115Goal)
def s115Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xeb356a8b0e41e057ad261941e9020c5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s115Stock : Lower s115Mask s115StockWords s115Goal 8 := by
  apply lowerRelabelMasked s115Rows s109Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s116Mask : Nat := 0x1d077bd
abbrev s116Goal : Nat := sGoal &&& s116Mask
abbrev s116StockWords : List Nat := projectDAGStock s116Mask sBase [0, 1, 2, 5, 7, 8, 9, 4]
def s116Fact : (Nat × List Nat × Nat × Nat) := (s116Mask, s116StockWords, 7, s116Goal)
def s116Witnesses := unpackWitnesses s116StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116Stock : Lower s116Mask s116StockWords s116Goal 7 := by
  apply essentialLift (witnesses := s116Witnesses) (cut := s67Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s67StockWords) (by decide +kernel)
  · exact s67Stock
  · decide +kernel
def s117Mask : Nat := 0x1de83bd
abbrev s117Goal : Nat := sGoal &&& s117Mask
abbrev s117StockWords : List Nat := projectDAGStock s117Mask sBase [0, 1, 3, 5, 7, 8, 9, 4]
def s117Fact : (Nat × List Nat × Nat × Nat) := (s117Mask, s117StockWords, 7, s117Goal)
def s117Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x15839ac49d0b2e2d755271919e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s117Stock : Lower s117Mask s117StockWords s117Goal 7 := by
  apply lowerRelabelMasked s117Rows s104Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s118Mask : Nat := 0x1def41d
abbrev s118Goal : Nat := sGoal &&& s118Mask
abbrev s118StockWords : List Nat := projectDAGStock s118Mask sBase [0, 2, 3, 5, 7, 8, 9, 4]
def s118Fact : (Nat × List Nat × Nat × Nat) := (s118Mask, s118StockWords, 7, s118Goal)
def s118Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe636aa82d283e2d735271915e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118Stock : Lower s118Mask s118StockWords s118Goal 7 := by
  apply lowerRelabelMasked s118Rows s116Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s119Mask : Nat := 0x1def7a0
abbrev s119Goal : Nat := sGoal &&& s119Mask
abbrev s119StockWords : List Nat := projectDAGStock s119Mask sBase [1, 2, 3, 5, 7, 8, 9, 4]
def s119Fact : (Nat × List Nat × Nat × Nat) := (s119Mask, s119StockWords, 8, s119Goal)
def s119Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f682cc41cc4f945212a0ee029ac 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119Stock : Lower s119Mask s119StockWords s119Goal 8 := by
  apply lowerRelabelMasked s119Rows s109Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s120Mask : Nat := 0x1e07bde
abbrev s120Goal : Nat := sGoal &&& s120Mask
abbrev s120StockWords : List Nat := projectDAGStock s120Mask sBase [0, 1, 2, 6, 7, 8, 9, 4]
def s120Fact : (Nat × List Nat × Nat × Nat) := (s120Mask, s120StockWords, 7, s120Goal)
def s120Witnesses := unpackWitnesses s120StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s120Stock : Lower s120Mask s120StockWords s120Goal 7 := by
  apply essentialLift (witnesses := s120Witnesses) (cut := s87Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s87StockWords) (by decide +kernel)
  · exact s87Stock
  · decide +kernel
def s121Mask : Nat := 0x1ef781e
abbrev s121Goal : Nat := sGoal &&& s121Mask
abbrev s121StockWords : List Nat := projectDAGStock s121Mask sBase [0, 2, 3, 6, 7, 8, 9, 4]
def s121Fact : (Nat × List Nat × Nat × Nat) := (s121Mask, s121StockWords, 7, s121Goal)
def s121Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe635747a9283e2d7a9a71940a410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s121Stock : Lower s121Mask s121StockWords s121Goal 7 := by
  apply lowerRelabelMasked s121Rows s120Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s122Mask : Nat := 0x1ef7bc0
abbrev s122Goal : Nat := sGoal &&& s122Mask
abbrev s122StockWords : List Nat := projectDAGStock s122Mask sBase [1, 2, 3, 6, 7, 8, 9, 4]
def s122Fact : (Nat × List Nat × Nat × Nat) := (s122Mask, s122StockWords, 8, s122Goal)
def s122Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x13a42517a8a41e055bd9c15b58901907 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s122Stock : Lower s122Mask s122StockWords s122Goal 8 := by
  apply lowerRelabelMasked s122Rows s109Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s123Mask : Nat := 0xfffff
abbrev s123Goal : Nat := sGoal &&& s123Mask
abbrev s123StockWords : List Nat := projectDAGStock s123Mask sBase [0, 1, 2, 5, 6, 7, 8, 9, 3]
def s123Fact : (Nat × List Nat × Nat × Nat) := (s123Mask, s123StockWords, 9, s123Goal)
def s123Cuts : List (Nat × List Nat × Nat × Nat) := [s90Fact, s102Fact, s49Fact]
def s123Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 11, 7, 12, 15, 18, 0, 0, 0, 0, 0, 10, 1, 6, 2, 3, 8, 13, 4, 9, 14, 16, 17], rfl⟩
def s123Sample : (Nat × Nat) := (0x0, 0)
def s123Witnesses := unpackWitnesses s123StockWords []
def s123Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s123Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s123Tags := dagTraceTags s123Mask 0 (dagTagBases s123StockWords 0x0 0x0 0) 8 s123Data
def s123States := dagTrace s123Mask s123StockWords 8 s123Data
def s123MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s123Moves := dagMoves s123MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s123Autos : DagMovesOK s123Mask s123Goal 25 s123Moves := dagMovesOfCheck (by decide +kernel)
def s123Check := dagCheckNode s123Mask s123Goal s123Chart (dagKnownCloses s123Goal s123Cuts) 0 s123States s123Moves s123Links s123Sample s123Tags
def s123RootAt (token : Nat) : Bool :=
  let s := rootState s123StockWords 8 token
  !dagAllowedRoot s123Witnesses s.2.1 || dagLocal s123Mask s123Goal s123Chart (dagKnownCloses s123Goal s123Cuts) s ||
  dagRef 0 s123States s123Moves s123Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s123RootBlock0 : treeBlock 0 64 s123RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s123RootBlock64 : treeBlock 64 64 s123RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s123RootBlock128 : treeBlock 128 64 s123RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s123RootBlock192 : treeBlock 192 64 s123RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s123RootBlock256 : treeBlock 256 64 s123RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s123RootBlock320 : treeBlock 320 64 s123RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s123RootBlock384 : treeBlock 384 64 s123RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s123RootBlock448 : treeBlock 448 64 s123RootAt = true := by decide +kernel
theorem s123RootVerified : treeBlock 0 512 s123RootAt = true := (@treeBlock_merge 0 256 256 s123RootAt (@treeBlock_merge 0 128 128 s123RootAt (@treeBlock_merge 0 64 64 s123RootAt s123RootBlock0 s123RootBlock64) (@treeBlock_merge 128 64 64 s123RootAt s123RootBlock128 s123RootBlock192)) (@treeBlock_merge 256 128 128 s123RootAt (@treeBlock_merge 256 64 64 s123RootAt s123RootBlock256 s123RootBlock320) (@treeBlock_merge 384 64 64 s123RootAt s123RootBlock384 s123RootBlock448)))
theorem s123Roots : dagCheckRoots s123Mask s123Goal s123Chart (dagKnownCloses s123Goal s123Cuts) s123Witnesses (dagRef 0 s123States s123Moves s123Links 0) s123StockWords 8 = true := s123RootVerified
theorem s123Blocks : treeBlock 0 0 s123Check = true := rfl
theorem s123Known : Known s123Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s49Stock) s102Stock) s90Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s123Stock : Lower s123Mask s123StockWords s123Goal 9 := by
  apply lowerDag _ _ _ _ s123Autos _ _ _ s123Known _ s123Roots s123Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s123StockWords; decide +kernel
  · decide +kernel
  · simp only [s123Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s124Mask : Nat := 0xf7bdef
abbrev s124Goal : Nat := sGoal &&& s124Mask
abbrev s124StockWords : List Nat := projectDAGStock s124Mask sBase [0, 1, 2, 3, 5, 6, 7, 8, 4]
def s124Fact : (Nat × List Nat × Nat × Nat) := (s124Mask, s124StockWords, 10, s124Goal)
def s124Cuts : List (Nat × List Nat × Nat × Nat) := [s108Fact, s91Fact, s92Fact, s93Fact, s94Fact, s102Fact, s105Fact, s106Fact, s107Fact, s63Fact, s65Fact, s69Fact, s71Fact, s72Fact, s74Fact, s75Fact, s29Fact, s37Fact, s50Fact, s62Fact]
def s124Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 15, 11, 7, 12, 18, 21, 23, 0, 0, 0, 10, 1, 6, 16, 2, 17, 3, 8, 13, 20, 22, 10], rfl⟩
def s124Sample : (Nat × Nat) := (0xb05c28170685c10170185c2c150a0542215080540215088482012068481412040480c1201848220f0803c0c0f06830140c010301a0b0502c100b0302c020b0a01c20070401c0c070101c2005040140c050a0001400, 38)
def s124Witnesses := unpackWitnesses s124StockWords []
def s124Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x1e47440068c006458100171548d8000c128800244720000014805 0x531332334bcca0b01cb0c712c4c44cd2d31c3f130c034300a0d3342c1033f58c1902e634a98a1334c40130e034280a089409f130734014ca24634101002628040d091fe187b831de806f8017e 10 4 12 5 1 4
def s124Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x1899434c562644cd22098ac4c781a28cd16050c0405814287f81280834038f700ca0a08041de0314040d022fc0 i
def s124Tags := dagTraceTags s124Mask 38 (dagTagBases s124StockWords 0x3ff0000000f83f8000000000383e007c001f0000001c001f003ff0000000003fc000000000ff0000000003 0x3180000202380a89422214810802000d130355108101220301b06004408030360011003106330210208420 38) 9 s124Data
def s124States := dagTrace s124Mask s124StockWords 9 s124Data
def s124Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x186356a99d062bad7ad131941e410c20 5 i.val)
def s124Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x186356a99d062bad7ad131941e410c20 5 i.val)
def s124MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1084213, 0), (0x4, 1), (0x2100, 9), (0xc60, 10), (0x1080, 11)], [(0x8, 1), (0x420000, 9), (0x318000, 10), (0x840000, 11)])], s124Move0Map, s124Move0Inverse)]
def s124Moves := dagMoves s124MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s124Autos : DagMovesOK s124Mask s124Goal 25 s124Moves := dagMovesOfCheck (by decide +kernel)
def s124Check := dagCheckNode s124Mask s124Goal s124Chart (dagKnownCloses s124Goal s124Cuts) 21 s124States s124Moves s124Links s124Sample s124Tags
def s124RootAt (token : Nat) : Bool :=
  let s := rootState s124StockWords 9 token
  !dagAllowedRoot s124Witnesses s.2.1 || dagLocal s124Mask s124Goal s124Chart (dagKnownCloses s124Goal s124Cuts) s ||
  dagRef 21 s124States s124Moves s124Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s124RootBlock0 : treeBlock 0 64 s124RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s124RootBlock64 : treeBlock 64 64 s124RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s124RootBlock128 : treeBlock 128 64 s124RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s124RootBlock192 : treeBlock 192 64 s124RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s124RootBlock256 : treeBlock 256 64 s124RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s124RootBlock320 : treeBlock 320 64 s124RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s124RootBlock384 : treeBlock 384 64 s124RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s124RootBlock448 : treeBlock 448 64 s124RootAt = true := by decide +kernel
theorem s124RootVerified : treeBlock 0 512 s124RootAt = true := (@treeBlock_merge 0 256 256 s124RootAt (@treeBlock_merge 0 128 128 s124RootAt (@treeBlock_merge 0 64 64 s124RootAt s124RootBlock0 s124RootBlock64) (@treeBlock_merge 128 64 64 s124RootAt s124RootBlock128 s124RootBlock192)) (@treeBlock_merge 256 128 128 s124RootAt (@treeBlock_merge 256 64 64 s124RootAt s124RootBlock256 s124RootBlock320) (@treeBlock_merge 384 64 64 s124RootAt s124RootBlock384 s124RootBlock448)))
theorem s124Roots : dagCheckRoots s124Mask s124Goal s124Chart (dagKnownCloses s124Goal s124Cuts) s124Witnesses (dagRef 21 s124States s124Moves s124Links 0) s124StockWords 9 = true := s124RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s124Block0 : treeBlock 0 16 s124Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s124Block16 : treeBlock 16 5 s124Check = true := by decide +kernel
theorem s124Verified : treeBlock 0 21 s124Check = true := (@treeBlock_merge 0 16 5 s124Check s124Block0 s124Block16)
theorem s124Blocks : treeBlock 0 21 s124Check = true := s124Verified
theorem s124Known : Known s124Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s62Stock) s50Stock) s37Stock) s29Stock) s75Stock) s74Stock) s72Stock) s71Stock) s69Stock) s65Stock) s63Stock) s107Stock) s106Stock) s105Stock) s102Stock) s94Stock) s93Stock) s92Stock) s91Stock) s108Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s124Stock : Lower s124Mask s124StockWords s124Goal 10 := by
  apply lowerDag _ _ _ _ s124Autos _ _ _ s124Known _ s124Roots s124Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s124StockWords; decide +kernel
  · decide +kernel
  · simp only [s124Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s125Mask : Nat := 0x17bdef7
abbrev s125Goal : Nat := sGoal &&& s125Mask
abbrev s125StockWords : List Nat := projectDAGStock s125Mask sBase [0, 1, 2, 3, 5, 6, 7, 9, 4]
def s125Fact : (Nat × List Nat × Nat × Nat) := (s125Mask, s125StockWords, 8, s125Goal)
def s125Witnesses := unpackWitnesses s125StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s125Stock : Lower s125Mask s125StockWords s125Goal 8 := by
  apply essentialLift (witnesses := s125Witnesses) (cut := s112Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s112StockWords) (by decide +kernel)
  · exact s112Stock
  · decide +kernel
def s126Mask : Nat := 0x1bdef7b
abbrev s126Goal : Nat := sGoal &&& s126Mask
abbrev s126StockWords : List Nat := projectDAGStock s126Mask sBase [0, 1, 2, 3, 5, 6, 8, 9, 4]
def s126Fact : (Nat × List Nat × Nat × Nat) := (s126Mask, s126StockWords, 8, s126Goal)
def s126Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xeb356a4c5062e197ad267941e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s126Stock : Lower s126Mask s126StockWords s126Goal 8 := by
  apply lowerRelabelMasked s126Rows s125Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s127Mask : Nat := 0x1def7bd
abbrev s127Goal : Nat := sGoal &&& s127Mask
abbrev s127StockWords : List Nat := projectDAGStock s127Mask sBase [0, 1, 2, 3, 5, 7, 8, 9, 4]
def s127Fact : (Nat × List Nat × Nat × Nat) := (s127Mask, s127StockWords, 9, s127Goal)
def s127Cuts : List (Nat × List Nat × Nat × Nat) := [s93Fact, s119Fact, s104Fact, s116Fact, s117Fact, s118Fact, s97Fact, s18Fact, s23Fact, s27Fact, s44Fact, s46Fact, s47Fact, s35Fact]
def s127Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 15, 7, 12, 18, 23, 0, 0, 0, 0, 0, 10, 2, 17, 3, 8, 13, 4, 9, 14, 19, 20, 22], rfl⟩
def s127Sample : (Nat × Nat) := (0xc05c2c170a05c1a170405c0617098481a120404806120a03c260f0883c1c0c0103012070101c14050481410050a0001400, 22)
def s127Witnesses := unpackWitnesses s127StockWords []
def s127Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x831fa001c7001b2001a25bd5a000000012e0011a000003d400000e22d8a22648a204000007918c4403c01 0x5b94ca2c506ccd0881a1e940ac6517b0e0f4961c620b466d18c78d0150601e38c8148c70d3205401c3f87076500db10533289263c640d8100f15940a06505b0e0ac96126202866d14c786815126401e639424b2631a906201e628300a86b200c01c2f8704e5008b100e3289063c2c0da198e060340a0690e500181a0401008c681a5002814030101389820cd0398e02040b1898824b2531a4162a306802810008150017e 10 3 12 6 1 3
def s127Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x24b01c38664b1e94065901c62065901a03664d001c382f0e1492c50cd949402d90126202d880f3143cca0b64030070c0362c1001c4c08cd0231c0a50030280d8d040100c100202a045f80 i
def s127Tags := dagTraceTags s127Mask 22 (dagTagBases s127StockWords 0x3f0000000003ff00000078000e1f03f800001800001f000003 0x38080282152077004400a808081302180044111088130110a0 22) 8 s127Data
def s127States := dagTrace s127Mask s127StockWords 8 s127Data
def s127Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe636aa49d102e2d75d271919e410c20 5 i.val)
def s127Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe636aa49d102e2d75d271919e410c20 5 i.val)
def s127MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x210853, 0), (0x4, 1), (0x2100, 9), (0x4620, 10), (0x1080, 11)], [(0x8, 1), (0x420000, 9), (0x1188000, 10), (0x840000, 11)])], s127Move0Map, s127Move0Inverse)]
def s127Moves := dagMoves s127MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127Autos : DagMovesOK s127Mask s127Goal 25 s127Moves := dagMovesOfCheck (by decide +kernel)
def s127Check := dagCheckNode s127Mask s127Goal s127Chart (dagKnownCloses s127Goal s127Cuts) 33 s127States s127Moves s127Links s127Sample s127Tags
def s127RootAt (token : Nat) : Bool :=
  let s := rootState s127StockWords 8 token
  !dagAllowedRoot s127Witnesses s.2.1 || dagLocal s127Mask s127Goal s127Chart (dagKnownCloses s127Goal s127Cuts) s ||
  dagRef 33 s127States s127Moves s127Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RootBlock0 : treeBlock 0 64 s127RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RootBlock64 : treeBlock 64 64 s127RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RootBlock128 : treeBlock 128 64 s127RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RootBlock192 : treeBlock 192 64 s127RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RootBlock256 : treeBlock 256 64 s127RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RootBlock320 : treeBlock 320 64 s127RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RootBlock384 : treeBlock 384 64 s127RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RootBlock448 : treeBlock 448 64 s127RootAt = true := by decide +kernel
theorem s127RootVerified : treeBlock 0 512 s127RootAt = true := (@treeBlock_merge 0 256 256 s127RootAt (@treeBlock_merge 0 128 128 s127RootAt (@treeBlock_merge 0 64 64 s127RootAt s127RootBlock0 s127RootBlock64) (@treeBlock_merge 128 64 64 s127RootAt s127RootBlock128 s127RootBlock192)) (@treeBlock_merge 256 128 128 s127RootAt (@treeBlock_merge 256 64 64 s127RootAt s127RootBlock256 s127RootBlock320) (@treeBlock_merge 384 64 64 s127RootAt s127RootBlock384 s127RootBlock448)))
theorem s127Roots : dagCheckRoots s127Mask s127Goal s127Chart (dagKnownCloses s127Goal s127Cuts) s127Witnesses (dagRef 33 s127States s127Moves s127Links 0) s127StockWords 8 = true := s127RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127Block0 : treeBlock 0 16 s127Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127Block16 : treeBlock 16 16 s127Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127Block32 : treeBlock 32 1 s127Check = true := by decide +kernel
theorem s127Verified : treeBlock 0 33 s127Check = true := (@treeBlock_merge 0 16 17 s127Check s127Block0 (@treeBlock_merge 16 16 1 s127Check s127Block16 s127Block32))
theorem s127Blocks : treeBlock 0 33 s127Check = true := s127Verified
theorem s127Known : Known s127Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s35Stock) s47Stock) s46Stock) s44Stock) s27Stock) s23Stock) s18Stock) s97Stock) s118Stock) s117Stock) s116Stock) s104Stock) s119Stock) s93Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127Stock : Lower s127Mask s127StockWords s127Goal 9 := by
  apply lowerDag _ _ _ _ s127Autos _ _ _ s127Known _ s127Roots s127Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s127StockWords; decide +kernel
  · decide +kernel
  · simp only [s127Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s128Mask : Nat := 0x1ef7bde
abbrev s128Goal : Nat := sGoal &&& s128Mask
abbrev s128StockWords : List Nat := projectDAGStock s128Mask sBase [0, 1, 2, 3, 6, 7, 8, 9, 4]
def s128Fact : (Nat × List Nat × Nat × Nat) := (s128Mask, s128StockWords, 8, s128Goal)
def s128Witnesses := unpackWitnesses s128StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s128Stock : Lower s128Mask s128StockWords s128Goal 8 := by
  apply essentialLift (witnesses := s128Witnesses) (cut := s122Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s122StockWords) (by decide +kernel)
  · exact s122Stock
  · decide +kernel
def s129Mask : Nat := 0x1f07fff
abbrev s129Goal : Nat := sGoal &&& s129Mask
abbrev s129StockWords : List Nat := projectDAGStock s129Mask sBase [0, 1, 2, 5, 6, 7, 8, 9, 4]
def s129Fact : (Nat × List Nat × Nat × Nat) := (s129Mask, s129StockWords, 9, s129Goal)
def s129Cuts : List (Nat × List Nat × Nat × Nat) := [s105Fact, s109Fact]
def s129Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 11, 7, 12, 21, 23, 0, 0, 0, 0, 0, 10, 1, 6, 2, 3, 8, 13, 4, 9, 14, 20, 22], rfl⟩
def s129Sample : (Nat × Nat) := (0x0, 0)
def s129Witnesses := unpackWitnesses s129StockWords []
def s129Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s129Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s129Tags := dagTraceTags s129Mask 0 (dagTagBases s129StockWords 0x0 0x0 0) 8 s129Data
def s129States := dagTrace s129Mask s129StockWords 8 s129Data
def s129MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s129Moves := dagMoves s129MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129Autos : DagMovesOK s129Mask s129Goal 25 s129Moves := dagMovesOfCheck (by decide +kernel)
def s129Check := dagCheckNode s129Mask s129Goal s129Chart (dagKnownCloses s129Goal s129Cuts) 0 s129States s129Moves s129Links s129Sample s129Tags
def s129RootAt (token : Nat) : Bool :=
  let s := rootState s129StockWords 8 token
  !dagAllowedRoot s129Witnesses s.2.1 || dagLocal s129Mask s129Goal s129Chart (dagKnownCloses s129Goal s129Cuts) s ||
  dagRef 0 s129States s129Moves s129Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RootBlock0 : treeBlock 0 64 s129RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RootBlock64 : treeBlock 64 64 s129RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RootBlock128 : treeBlock 128 64 s129RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RootBlock192 : treeBlock 192 64 s129RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RootBlock256 : treeBlock 256 64 s129RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RootBlock320 : treeBlock 320 64 s129RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RootBlock384 : treeBlock 384 64 s129RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RootBlock448 : treeBlock 448 64 s129RootAt = true := by decide +kernel
theorem s129RootVerified : treeBlock 0 512 s129RootAt = true := (@treeBlock_merge 0 256 256 s129RootAt (@treeBlock_merge 0 128 128 s129RootAt (@treeBlock_merge 0 64 64 s129RootAt s129RootBlock0 s129RootBlock64) (@treeBlock_merge 128 64 64 s129RootAt s129RootBlock128 s129RootBlock192)) (@treeBlock_merge 256 128 128 s129RootAt (@treeBlock_merge 256 64 64 s129RootAt s129RootBlock256 s129RootBlock320) (@treeBlock_merge 384 64 64 s129RootAt s129RootBlock384 s129RootBlock448)))
theorem s129Roots : dagCheckRoots s129Mask s129Goal s129Chart (dagKnownCloses s129Goal s129Cuts) s129Witnesses (dagRef 0 s129States s129Moves s129Links 0) s129StockWords 8 = true := s129RootVerified
theorem s129Blocks : treeBlock 0 0 s129Check = true := rfl
theorem s129Known : Known s129Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s109Stock) s105Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129Stock : Lower s129Mask s129StockWords s129Goal 9 := by
  apply lowerDag _ _ _ _ s129Autos _ _ _ s129Known _ s129Roots s129Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s129StockWords; decide +kernel
  · decide +kernel
  · simp only [s129Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s130Mask : Nat := 0x1ff83ff
abbrev s130Goal : Nat := sGoal &&& s130Mask
abbrev s130StockWords : List Nat := projectDAGStock s130Mask sBase [0, 1, 3, 5, 6, 7, 8, 9, 4]
def s130Fact : (Nat × List Nat × Nat × Nat) := (s130Mask, s130StockWords, 9, s130Goal)
def s130Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6b16a49d062e2d7ad271941e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s130Stock : Lower s130Mask s130StockWords s130Goal 9 := by
  apply lowerRelabelMasked s130Rows s123Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s131Mask : Nat := 0x1fffc1f
abbrev s131Goal : Nat := sGoal &&& s131Mask
abbrev s131StockWords : List Nat := projectDAGStock s131Mask sBase [0, 2, 3, 5, 6, 7, 8, 9, 4]
def s131Fact : (Nat × List Nat × Nat × Nat) := (s131Mask, s131StockWords, 9, s131Goal)
def s131Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6356a4a0e62e2d7ad271941e410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s131Stock : Lower s131Mask s131StockWords s131Goal 9 := by
  apply lowerRelabelMasked s131Rows s129Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s132Mask : Nat := 0x1ffffe0
abbrev s132Goal : Nat := sGoal &&& s132Mask
abbrev s132StockWords : List Nat := projectDAGStock s132Mask sBase [1, 2, 3, 5, 6, 7, 8, 9, 4]
def s132Fact : (Nat × List Nat × Nat × Nat) := (s132Mask, s132StockWords, 10, s132Goal)
def s132Cuts : List (Nat × List Nat × Nat × Nat) := [s108Fact, s90Fact, s98Fact, s100Fact, s101Fact, s112Fact, s115Fact, s119Fact, s122Fact, s42Fact, s60Fact, s84Fact, s88Fact, s4Fact, s5Fact]
def s132Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 15, 11, 7, 12, 18, 21, 23, 5, 5, 5, 5, 10, 6, 16, 17, 8, 13, 9, 14, 19, 20, 22, 24], rfl⟩
def s132Sample : (Nat × Nat) := (0xc05c2c170a05c1a170405c30150b0542815080540c150984820120684810120a03c260f0883c1c0f0b030280c070301c0b0682c100b0302c2c070881c20070481c2805048141005, 32)
def s132Witnesses := unpackWitnesses s132StockWords []
def s132Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x35600323002f300000a5800002630000000206699284450100000000f12947314805 0xd6f44189351692cd8642d13421132a18c4c1464c4e01c1694c1364c4d01cf3f44f494214635136201031ef004211c4c1034c0c0104e6354d6204c3410e3350d3140c01e19c4c179411592c1264c0f32a0b01ccaf58ea9586a640aa6348a34c4a3282a04c0a0340633403328046202392c2662a063350532b0331408641076200233421640013280917fc017e6017d4017b0007f 10 4 12 5 3 4
def s132Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x3131789989415ca65a4b16c6b36209b262f1320699032a599ab0c51803cc01c581a285fc0c822620119a8ccac6c404314199a08ca020fe0 i
def s132Tags := dagTraceTags s132Mask 32 (dagTagBases s132StockWords 0xffc0000000000000f83c00000000387807c007800003c007003fc00000003f800000007f 0xe702304484214c0a180c03014200a06000d000902102100400b1803010084e000844018b 32) 9 s132Data
def s132States := dagTrace s132Mask s132StockWords 9 s132Data
def s132Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f672d4d64e0f945262a0e418820 5 i.val)
def s132Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f672d4d64e0f945262a0e418820 5 i.val)
def s132Move1Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x13945f0c5ed4aa507299cd6296418820 5 i.val)
def s132Move1Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x13945f0c5ed4aa507299cd6296418820 5 i.val)
def s132Move2Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe5a98dc5696ba4c53a2707c64418820 5 i.val)
def s132Move2Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x137c251494c83e295bd9ca5b58418820 5 i.val)
def s132Move3Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x137c251494c83e295bd9ca5b58418820 5 i.val)
def s132Move3Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe5a98dc5696ba4c53a2707c64418820 5 i.val)
def s132Move4Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6356a49d062e2d7ad271941e418820 5 i.val)
def s132Move4Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6356a49d062e2d7ad271941e418820 5 i.val)
def s132Move5Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x9298e89be119394b63714adae418820 5 i.val)
def s132Move5Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x9298e89be119394b63714adae418820 5 i.val)
def s132Move6Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x93a0a6731aa5ce327c316bd2a418820 5 i.val)
def s132Move6Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x93a0a6731aa5ce327c316bd2a418820 5 i.val)
def s132MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x100021f, 0), (0x300060, 2), (0x3000, 3), (0x4000, 5), (0xc00, 7)], [(0xc00180, 2), (0x18000, 3), (0x80000, 5), (0x60000, 7)])], s132Move0Map, s132Move0Inverse), ([([(0x1f, 0), (0x10040, 4), (0xe0380, 5), (0x8020, 6)], [(0x100400, 4), (0x1c07000, 5), (0x200800, 6)])], s132Move1Map, s132Move1Inverse), ([([(0x1f, 0), (0x100, 2), (0x80, 4), (0x200, 5), (0x2060, 7), (0x1000, 9), (0x4000, 10), (0xc00, 12)], [(0x300000, 3), (0x1000000, 5), (0x400000, 6), (0x818000, 8), (0x80000, 10), (0x20000, 11), (0x40000, 13)])], s132Move2Map, s132Move2Inverse), ([([(0x1f, 0), (0x60000, 3), (0x80000, 5), (0x10000, 6), (0x8180, 8), (0x200, 10), (0x40, 11), (0x20, 13)], [(0x400, 2), (0x800, 4), (0x4000, 5), (0x103000, 7), (0x200000, 9), (0x1000000, 10), (0xc00000, 12)])], s132Move3Map, s132Move3Inverse), ([([(0x1f, 0), (0x2100, 9), (0x4e60, 10), (0x1080, 11)], [(0x420000, 9), (0x1398000, 10), (0x840000, 11)])], s132Move4Map, s132Move4Inverse), ([([(0x8401f, 0), (0x10800, 1), (0x8400, 3), (0x100, 12), (0x80, 14), (0x200, 15), (0x40, 16), (0x20, 18)], [(0x21000, 1), (0x42000, 3), (0x100000, 12), (0x200000, 14), (0x1000000, 15), (0x400000, 16), (0x800000, 18)])], s132Move5Map, s132Move5Inverse), ([([(0x1f, 0), (0x2800, 4), (0x4000, 5), (0x1400, 6), (0x140, 14), (0x200, 15), (0xa0, 16)], [(0x28000, 4), (0x80000, 5), (0x50000, 6), (0x500000, 14), (0x1000000, 15), (0xa00000, 16)])], s132Move6Map, s132Move6Inverse)]
def s132Moves := dagMoves s132MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s132Autos : DagMovesOK s132Mask s132Goal 25 s132Moves := dagMovesOfCheck (by decide +kernel)
def s132Check := dagCheckNode s132Mask s132Goal s132Chart (dagKnownCloses s132Goal s132Cuts) 26 s132States s132Moves s132Links s132Sample s132Tags
def s132RootAt (token : Nat) : Bool :=
  let s := rootState s132StockWords 9 token
  !dagAllowedRoot s132Witnesses s.2.1 || dagLocal s132Mask s132Goal s132Chart (dagKnownCloses s132Goal s132Cuts) s ||
  dagRef 26 s132States s132Moves s132Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s132RootBlock0 : treeBlock 0 64 s132RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s132RootBlock64 : treeBlock 64 64 s132RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s132RootBlock128 : treeBlock 128 64 s132RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s132RootBlock192 : treeBlock 192 64 s132RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s132RootBlock256 : treeBlock 256 64 s132RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s132RootBlock320 : treeBlock 320 64 s132RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s132RootBlock384 : treeBlock 384 64 s132RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s132RootBlock448 : treeBlock 448 64 s132RootAt = true := by decide +kernel
theorem s132RootVerified : treeBlock 0 512 s132RootAt = true := (@treeBlock_merge 0 256 256 s132RootAt (@treeBlock_merge 0 128 128 s132RootAt (@treeBlock_merge 0 64 64 s132RootAt s132RootBlock0 s132RootBlock64) (@treeBlock_merge 128 64 64 s132RootAt s132RootBlock128 s132RootBlock192)) (@treeBlock_merge 256 128 128 s132RootAt (@treeBlock_merge 256 64 64 s132RootAt s132RootBlock256 s132RootBlock320) (@treeBlock_merge 384 64 64 s132RootAt s132RootBlock384 s132RootBlock448)))
theorem s132Roots : dagCheckRoots s132Mask s132Goal s132Chart (dagKnownCloses s132Goal s132Cuts) s132Witnesses (dagRef 26 s132States s132Moves s132Links 0) s132StockWords 9 = true := s132RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s132Block0 : treeBlock 0 16 s132Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s132Block16 : treeBlock 16 10 s132Check = true := by decide +kernel
theorem s132Verified : treeBlock 0 26 s132Check = true := (@treeBlock_merge 0 16 10 s132Check s132Block0 s132Block16)
theorem s132Blocks : treeBlock 0 26 s132Check = true := s132Verified
theorem s132Known : Known s132Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s4Stock) s88Stock) s84Stock) s60Stock) s42Stock) s122Stock) s119Stock) s115Stock) s112Stock) s101Stock) s100Stock) s98Stock) s90Stock) s108Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s132Stock : Lower s132Mask s132StockWords s132Goal 10 := by
  apply lowerDag _ _ _ _ s132Autos _ _ _ s132Known _ s132Roots s132Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s132StockWords; decide +kernel
  · decide +kernel
  · simp only [s132Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s133Mask : Nat := 0x1ffffff
abbrev s133Goal : Nat := sGoal &&& s133Mask
abbrev s133StockWords : List Nat := projectDAGStock s133Mask sBase [0, 1, 2, 3, 5, 6, 7, 8, 9, 4]
def s133Cuts : List (Nat × List Nat × Nat × Nat) := [s124Fact, s132Fact, s123Fact, s127Fact, s129Fact, s130Fact, s131Fact, s91Fact, s92Fact, s93Fact, s94Fact, s100Fact, s109Fact, s114Fact, s125Fact, s126Fact, s128Fact, s51Fact, s68Fact, s71Fact, s72Fact, s83Fact, s85Fact, s86Fact, s89Fact, s99Fact, s111Fact, s113Fact, s118Fact, s120Fact, s121Fact, s57Fact, s82Fact, s103Fact, s110Fact, s18Fact, s20Fact, s21Fact, s23Fact, s45Fact, s46Fact, s47Fact, s80Fact, s95Fact]
def s133Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 15, 11, 7, 12, 18, 21, 23, 0, 0, 0, 10, 1, 6, 16, 2, 17, 3, 8, 13, 4, 9, 14], rfl⟩
def s133Sample : (Nat × Nat) := (0x30170b05c28170685c10170185c30150b0542815088542015030540215098482212080481a120504810120304806120a03c260f0883c200f0303c1c0c05030040c0702c1a0b0502c100b0302c020b0a01c26070881c20070481c0407080141405048141005030142800050000800, 49)
def s133Witnesses := unpackWitnesses s133StockWords []
def s133Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x20b2811e0227f19f667ba1ec20001e577635d7174d00007449ce372cdc6570cc0006fd00006f49b856d4c0006c51ac50001ab100000006a85a37684800000019e300019b3651d88c60d57d65e500005d157315c480005b500005b056a2000163755f00005548000550400054c54c7519944250c53f44e940004e440004e0533500000004c480004b8d2c200000000001275000125248151e200011a400011640001151000000000010f6412c000408800040440004004fa600000003e08f710000f6100000000000f153b14e2a3718da23644d813510d04313000030c400030840003044ba72d5400000000002bd8aa52a440002914a31280c9b526849910000972249490200008e200008c222100000000835000082100008111f5000000007850000762000074200000001c880001c446c518e461218045c416885911604562154453213944d112c84a1120844410883d50f043b1000036500003330c84302000000000002f100000000b8428609c40000984000000000009081f5078400007081a204dc0d60070001 0x29a6282680a1be94c6ea4d2a2634678d312e04c2600d058028650d0126040e4bd63ba94c6ea50324640648d312404ce2b163146349f18a18a3404501007c0286bb131a06356718a590620da8cd2d4328978c783e01ee18d01860346c3d13a66426698a58e620e20d0a3c31e0e807baef446cb10daec38ea990fa46426a98dda46366618a58c620df8d0a3631e5f80d83601e0d0071aac58d88cd2d03280c8071a6f44e10d09a494cd70ca2cc31c6598a2ac3280c0071a0f446518a2a83285f01082e01c66b13196634cb0cd39af4466b0e37a3425e80d996c385e00d99cf4466313194634ca0cd17604263a53320328a28c738ef4463a4b3743425d00a990c386325331a328a18c71720366080d182634623d1186942610d097a31d5d0c51800428e00497831caa80717a94c5e0ca32a0285d19331c01ca200417e94c5f0ca57631d5c8c5352028b280725c0126d3d11acc4c6a190da26426798d59262962988350334b20ca25a31e5c01080401e593131366354898830e334950c7966f4453b1092c9354824b22c62a3e81094c934581901563403e00d166f445799091e620550d0a2831e890c714a6283d80a16093557a4b14862a3d00a95a0285198a0f20285624f9569355524b14462a4a8c751c3143c00a96af445a310d64c3850a4d9626435719093e6374a18a51a620548d0a1e31e3b80d94a634518cd14a6345198d14ef44532509486424f18a518620510d0a2631e50a5313a6354d18a516620c28ca25231e4f24d22031c888c713c94c4c98a308328940c713ec584ea50130634c18cd24e31c4c98d1326344dbd11349424c1909266283b01092cf444a8d0928c4c4998d10433447a53302328483d111e92c4618a91c3423a80a91864cc00c7122c3846a531166363f8ca0e8036b8a530e20344424b30c62a408c50e002a4330e10831d400c50de0364218a30292cb7190502620c00ca90031e3700ab0ec38b6a5051293743a4b30a6364298ab06337418cad0431d3f8c50da0363d8cd0f20343d98d0f26343ebd10f89423d0d08ea3143c010a2a0123a9930dc01c3918a0e4640399904e2629381880de31e370020ee94c3b0ca4e83143680a2560125b3d1150c4c502509386434b98d524629451880fc334930c78d804231b104b6c382b25048a92c1e98da1c62a3124d0ce640858c70c26283398d4c06292d18807831e2f18a4b26202a8ca488314353d10d29432ea4d4b092c34190ccc6422a18d49662b219880ca3421d8caa0e31e3098d0c26342fa4f0c6f44312508c06422518a4846202f0d0a1a31e2eb130a06352498a482620928c78b6f442d1908a6629201880b2342860c78b094c2918d49e6291f98824831e8518a0acf4429a4b0aa3421d0caa1031c848c70a694c2718a24631c2a3130a492c2698d07232a910c70906282718d09c6201c0c78a094127a4b09a6402398a86e32a2525006c328253130906342419006a31c25bd609294c2399006832822bd108462920188088342198c788494c2019308694c2098d47e620190c787af441e0d08743351b0c74663141d3130703341c0d006a31c1b31306a33419a53076c4c1c8d046e3351a0c7464314323130b89412ba4b0a26412618d48c62b1f18806232a908c7a0c6280f01303803417c9405c34e818c7036040110ca02e0400a810028034140ca0260400880d05062808010056c4d1530e052936138cd81e040068100463280600d0120281198801003412a4d44892c110cd00e04081b130060400eb130303340b00d01c0280300420a31c0280403cf440eb0e0343360e0108080100d2530240280580701401c0c30e01001c0880702231c0b30e02a9410a24b02662a0900d82002a0500a01201c0524b0123140730e01a629061880160360400a00a94082b0e00a92c0330e0089400fbd1036c4c0c8d082e3340780d00e0280180405af581619004c340108cd04031c0101336ef58ef2535bc9416e24d5b692cb59902606348098a96e34c358130600340080a8002fe 14 4 13 8 1 4
def s133Data : (Nat → Nat × Nat) := fun i => decodeNode 8 21 0x4a66fa50405281ba9350149600bd12e1887aef44d861c6bb132e18b1aa643b87a269a53348c8570f44d031adc3d13298719ac4cca61c6598d328c5370c38c649663a53318c4170f44c04a1600d0b00c6982042c04a65c8ca6e529978328bc18edc9932e862972042b81a600bd11b1e8952c43a97a259b0e2a4c8752935af49657990aa40515a93eaa49ad524b2a868552c4c6c7a251250a88c694a642a231a518d0a89299429426c62c4ea532792813a6436c7a24c250a60c69326429831ab63d12546852ac4c9331a4998a5b187116f448e496470d0a392991664c8c31b459881b126efe92c884963fb0e218c54fe62884195bf8c75fcc410031e8018a3f8cd1b1e88f09427831a3d8d09e0c68f2042784a6368ca5b4c98ea3146d320b71901c8c52dc6206e18f370021b8050da0426c02600bd1195286ca6436531ab3990994684cac4c317a22f250978c68c26425e49e2f8d0979898ba941317a22c990964684b294c5849618bd1154684aac4c524a629a4b148c82629414d49626988138c809a635317ac23b131292988e640483202398acc5e8888342444a61fa53108c6a7e64c403101f9880c5e88783423c626193130e8682643403819a993130d46686a31d324a6198c50c86546203401928170d38b9eb0046400262693b0e09d26c4e6282819b138d000926a4492c22310118cd0886680431c027a201bd1071870380421c62601a5306868406c381819a01b0e0412822092c103150800d8406382202a1001a01b0e020c52106200801b0424b024628120280801401b0e0112580a9400400801813008054022fe00 i
def s133Tags := dagTraceTags s133Mask 49 (dagTagBases s133StockWords 0x3ffe000000000000000000000fc07f80000000000001c0fc000fe0001f800000000f8000ff0007ffc000000000001ff0000000000007ff0000000000007 0x38e00100040090408044812211c00a802800820a100840240000e443018910410088222046006703800e400800601b801082040c1030470081010104101 49) 10 s133Data
def s133States := dagTrace s133Mask s133StockWords 10 s133Data
def s133Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6356a49d062e2d7ad271941e410c20 5 i.val)
def s133Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6356a49d062e2d7ad271941e410c20 5 i.val)
def s133MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x13, 0), (0x4, 1), (0x2100, 9), (0x4e60, 10), (0x1080, 11)], [(0x8, 1), (0x420000, 9), (0x1398000, 10), (0x840000, 11)])], s133Move0Map, s133Move0Inverse)]
def s133Moves := dagMoves s133MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Autos : DagMovesOK s133Mask s133Goal 25 s133Moves := dagMovesOfCheck (by decide +kernel)
def s133Check := dagCheckNode s133Mask s133Goal s133Chart (dagKnownCloses s133Goal s133Cuts) 224 s133States s133Moves s133Links s133Sample s133Tags
def s133RootAt (token : Nat) : Bool :=
  let s := rootState s133StockWords 10 token
  !dagAllowedRoot s133Witnesses s.2.1 || dagLocal s133Mask s133Goal s133Chart (dagKnownCloses s133Goal s133Cuts) s ||
  dagRef 224 s133States s133Moves s133Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock0 : treeBlock 0 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock64 : treeBlock 64 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock128 : treeBlock 128 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock192 : treeBlock 192 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock256 : treeBlock 256 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock320 : treeBlock 320 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock384 : treeBlock 384 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock448 : treeBlock 448 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock512 : treeBlock 512 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock576 : treeBlock 576 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock640 : treeBlock 640 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock704 : treeBlock 704 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock768 : treeBlock 768 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock832 : treeBlock 832 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock896 : treeBlock 896 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock960 : treeBlock 960 64 s133RootAt = true := by decide +kernel
theorem s133RootVerified : treeBlock 0 1024 s133RootAt = true := (@treeBlock_merge 0 512 512 s133RootAt (@treeBlock_merge 0 256 256 s133RootAt (@treeBlock_merge 0 128 128 s133RootAt (@treeBlock_merge 0 64 64 s133RootAt s133RootBlock0 s133RootBlock64) (@treeBlock_merge 128 64 64 s133RootAt s133RootBlock128 s133RootBlock192)) (@treeBlock_merge 256 128 128 s133RootAt (@treeBlock_merge 256 64 64 s133RootAt s133RootBlock256 s133RootBlock320) (@treeBlock_merge 384 64 64 s133RootAt s133RootBlock384 s133RootBlock448))) (@treeBlock_merge 512 256 256 s133RootAt (@treeBlock_merge 512 128 128 s133RootAt (@treeBlock_merge 512 64 64 s133RootAt s133RootBlock512 s133RootBlock576) (@treeBlock_merge 640 64 64 s133RootAt s133RootBlock640 s133RootBlock704)) (@treeBlock_merge 768 128 128 s133RootAt (@treeBlock_merge 768 64 64 s133RootAt s133RootBlock768 s133RootBlock832) (@treeBlock_merge 896 64 64 s133RootAt s133RootBlock896 s133RootBlock960))))
theorem s133Roots : dagCheckRoots s133Mask s133Goal s133Chart (dagKnownCloses s133Goal s133Cuts) s133Witnesses (dagRef 224 s133States s133Moves s133Links 0) s133StockWords 10 = true := s133RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block0 : treeBlock 0 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block16 : treeBlock 16 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block32 : treeBlock 32 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block48 : treeBlock 48 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block64 : treeBlock 64 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block80 : treeBlock 80 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block96 : treeBlock 96 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block112 : treeBlock 112 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block128 : treeBlock 128 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block144 : treeBlock 144 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block160 : treeBlock 160 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block176 : treeBlock 176 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block192 : treeBlock 192 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block208 : treeBlock 208 16 s133Check = true := by decide +kernel
theorem s133Verified : treeBlock 0 224 s133Check = true := (@treeBlock_merge 0 112 112 s133Check (@treeBlock_merge 0 48 64 s133Check (@treeBlock_merge 0 16 32 s133Check s133Block0 (@treeBlock_merge 16 16 16 s133Check s133Block16 s133Block32)) (@treeBlock_merge 48 32 32 s133Check (@treeBlock_merge 48 16 16 s133Check s133Block48 s133Block64) (@treeBlock_merge 80 16 16 s133Check s133Block80 s133Block96))) (@treeBlock_merge 112 48 64 s133Check (@treeBlock_merge 112 16 32 s133Check s133Block112 (@treeBlock_merge 128 16 16 s133Check s133Block128 s133Block144)) (@treeBlock_merge 160 32 32 s133Check (@treeBlock_merge 160 16 16 s133Check s133Block160 s133Block176) (@treeBlock_merge 192 16 16 s133Check s133Block192 s133Block208))))
theorem s133Blocks : treeBlock 0 224 s133Check = true := s133Verified
theorem s133Known : Known s133Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s95Stock) s80Stock) s47Stock) s46Stock) s45Stock) s23Stock) s21Stock) s20Stock) s18Stock) s110Stock) s103Stock) s82Stock) s57Stock) s121Stock) s120Stock) s118Stock) s113Stock) s111Stock) s99Stock) s89Stock) s86Stock) s85Stock) s83Stock) s72Stock) s71Stock) s68Stock) s51Stock) s128Stock) s126Stock) s125Stock) s114Stock) s109Stock) s100Stock) s94Stock) s93Stock) s92Stock) s91Stock) s131Stock) s130Stock) s129Stock) s127Stock) s123Stock) s132Stock) s124Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Stock : Lower s133Mask s133StockWords s133Goal 11 := by
  apply lowerDag _ _ _ _ s133Autos _ _ _ s133Known _ s133Roots s133Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s133StockWords; decide +kernel
  · decide +kernel
  · simp only [s133Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 8]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [11]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [18, 19]⟩], 20⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witnessFan : PEqualNP.MetaComplexity.FanInTwo witnessCircuit := by
  intro g hg
  simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witnessReadsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witnessCircuit := by
  have h : ∀ j : Fin witnessCircuit.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witnessCircuit j.val).inputs, i < 10 + j.val := by
    decide
  intro j hj
  exact h ⟨j, hj⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786977 (5 * i.val + j.val)) C := by
  refine ⟨witnessCircuit, witnessFan, witnessReadsBack, by decide, ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C →
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786977 (5 * i.val + j.val)) C →
    11 ≤ C.size := by
  intro C hfan _ hrep
  by_contra hlt
  have hle : C.size ≤ 10 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
  let raw : List (BitVec (5 * 5)) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec (5 * 5) := 0xa498a1
  let stock : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000]
  have checked : Lower (fullMask (5 * 5)) stock target.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s133Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  exact promiseLower raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel)
    ⟨C, hfan, hle, hrep⟩

end PEqualNP.Outside.V_meta_123671__k11_aux

open PEqualNP.Outside.V_meta_123671__k11_aux in
theorem PEqualNP.Outside.V_meta_123671__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786977 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786977 (5 * i.val + j.val)) C →
  11 ≤ C.size) := by
  exact ⟨upper, lower⟩
