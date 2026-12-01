import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123885__k11_aux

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
def sGoal : Nat := 0xf524e5
def z4b : Nat := 0x2940
abbrev s0Goal : Nat := sGoal &&& z4b
abbrev s0StockWords : List Nat := projectDAGStock z4b sBase [1, 6, 8, 2]
def z2c8 : (Nat × List Nat × Nat × Nat) := (z4b, s0StockWords, 3, s0Goal)
def z217 : List (Nat × List Nat × Nat × Nat) := []
def z2ab : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 13, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 11, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def z47d : (Nat × Nat) := (0x58341006, 2)
def z1a2 := unpackWitnesses s0StockWords []
def z2cb : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x4 0x78a8a83 6 3 4 2 1 3
def z49f : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def z5b7 := dagTraceTags z4b 2 (dagTagBases s0StockWords 0xa5 0x99 2) 2 z49f
def z23f := dagTrace z4b s0StockWords 2 z49f
def z37c : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z1e3 := dagMoves z37c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z53d : DagMovesOK z4b s0Goal 25 z1e3 := dagMovesOfCheck (by decide +kernel)
def z3b8 := dagCheckNode z4b s0Goal z2ab (dagKnownCloses s0Goal z217) 4 z23f z1e3 z2cb z47d z5b7
def z4c4 (token : Nat) : Bool :=
  let s := rootState s0StockWords 2 token
  !dagAllowedRoot z1a2 s.2.1 || dagLocal z4b s0Goal z2ab (dagKnownCloses s0Goal z217) s ||
  dagRef 4 z23f z1e3 z2cb 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2a9 : treeBlock 0 16 z4c4 = true := by decide +kernel
theorem z5a1 : dagCheckRoots z4b s0Goal z2ab (dagKnownCloses s0Goal z217) z1a2 (dagRef 4 z23f z1e3 z2cb 0) s0StockWords 2 = true := z2a9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4eb : treeBlock 0 4 z3b8 = true := by decide +kernel
theorem z495 : treeBlock 0 4 z3b8 = true := z4eb
theorem z570 : Known z217 := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z49 : Lower z4b s0StockWords s0Goal 3 := by
  apply lowerDag _ _ _ _ z53d _ _ _ z570 _ z5a1 z495
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp only [z217, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def z29c : Nat := 0x300c
abbrev s1Goal : Nat := sGoal &&& z29c
abbrev s1StockWords : List Nat := projectDAGStock z29c sBase [0, 7, 8, 2]
def z38f : (Nat × List Nat × Nat × Nat) := (z29c, s1StockWords, 3, s1Goal)
def z5b3 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ab62923408e629020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2ae : Lower z29c s1StockWords s1Goal 3 := by
  apply lowerRelabelMasked z5b3 z49
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z2ac : Nat := 0x3180
abbrev s2Goal : Nat := sGoal &&& z2ac
abbrev s2StockWords : List Nat := projectDAGStock z2ac sBase [1, 7, 8, 2]
def z51d : (Nat × List Nat × Nat × Nat) := (z2ac, s2StockWords, 3, s2Goal)
def z5b8 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ab6292831ca418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3ad : Lower z2ac s2StockWords s2Goal 3 := by
  apply lowerRelabelMasked z5b8 z49
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z2d0 : Nat := 0x30006
abbrev s3Goal : Nat := sGoal &&& z2d0
abbrev s3StockWords : List Nat := projectDAGStock z2d0 sBase [0, 6, 7, 3]
def z5b6 : (Nat × List Nat × Nat × Nat) := (z2d0, s3StockWords, 3, s3Goal)
def z5bc (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9ee6b20b8a921408e629060 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z596 : Lower z2d0 s3StockWords s3Goal 3 := by
  apply lowerRelabelMasked z5bc z49
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z2c5 : Nat := 0x48120
abbrev s4Goal : Nat := sGoal &&& z2c5
abbrev s4StockWords : List Nat := projectDAGStock z2c5 sBase [1, 5, 8, 3]
def z4f9 : (Nat × List Nat × Nat × Nat) := (z2c5, s4StockWords, 3, s4Goal)
def z5b4 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c60e6b24b7a928394c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3d7 : Lower z2c5 s4StockWords s4Goal 3 := by
  apply lowerRelabelMasked z5b4 z49
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z4a : Nat := 0x2d60
abbrev s5Goal : Nat := sGoal &&& z4a
abbrev s5StockWords : List Nat := projectDAGStock z4a sBase [1, 5, 6, 8, 2]
def z5b9 : (Nat × List Nat × Nat × Nat) := (z4a, s5StockWords, 4, s5Goal)
def z263 : List (Nat × List Nat × Nat × Nat) := [z2c8]
def z2b3 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 6, 10, 13, 5, 5, 5, 5, 5, 5, 5, 5, 8, 11, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def z4d5 : (Nat × Nat) := (0x5834100d058181005, 4)
def z1a3 := unpackWitnesses s5StockWords []
def z2bf : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x2 0x2e0d 4 2 5 1 1 2
def z502 : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1a i
def z5ba := dagTraceTags z4a 4 (dagTagBases s5StockWords 0xcc213 0xa5a05 4) 3 z502
def z237 := dagTrace z4a s5StockWords 3 z502
def z38d (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b8cc4152b3b54418820 5 i.val)
def z268 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b8cc4152b3b54418820 5 i.val)
def z397 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1ffd29f, 0), (0x100, 3), (0x20, 5), (0x40, 7)], [(0x800, 3), (0x400, 5), (0x2000, 7)])], z38d, z268)]
def z1f0 := dagMoves z397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z56d : DagMovesOK z4a s5Goal 25 z1f0 := dagMovesOfCheck (by decide +kernel)
def z3a5 := dagCheckNode z4a s5Goal z2b3 (dagKnownCloses s5Goal z263) 1 z237 z1f0 z2bf z4d5 z5ba
def z4e8 (token : Nat) : Bool :=
  let s := rootState s5StockWords 3 token
  !dagAllowedRoot z1a3 s.2.1 || dagLocal z4a s5Goal z2b3 (dagKnownCloses s5Goal z263) s ||
  dagRef 1 z237 z1f0 z2bf 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2ba : treeBlock 0 32 z4e8 = true := by decide +kernel
theorem z56e : dagCheckRoots z4a s5Goal z2b3 (dagKnownCloses s5Goal z263) z1a3 (dagRef 1 z237 z1f0 z2bf 0) s5StockWords 3 = true := z2ba
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z499 : treeBlock 0 1 z3a5 = true := by decide +kernel
theorem z504 : treeBlock 0 1 z3a5 = true := z499
theorem z56a : Known z263 := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zb : Lower z4a s5StockWords s5Goal 4 := by
  apply lowerDag _ _ _ _ z56d _ _ _ z56a _ z56e z504
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5StockWords; decide +kernel
  · decide +kernel
  · simp only [z263, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def z47 : Nat := 0x318c
abbrev s6Goal : Nat := sGoal &&& z47
abbrev s6StockWords : List Nat := projectDAGStock z47 sBase [0, 1, 7, 8, 2]
def z2cc : (Nat × List Nat × Nat × Nat) := (z47, s6StockWords, 4, s6Goal)
def z230 : List (Nat × List Nat × Nat × Nat) := [z38f, z51d]
def z2d4 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 7, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 8, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def z477 : (Nat × Nat) := (0x6034100d0601c1007, 4)
def z1a1 := unpackWitnesses s6StockWords []
def z2c6 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x3 0x5c3814 4 2 5 2 1 2
def z501 : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x1c3050 i
def z5bd := dagTraceTags z47 4 (dagTagBases s6StockWords 0xcc330 0xa5a50 4) 3 z501
def z246 := dagTrace z47 s6StockWords 3 z501
def z37d : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z202 := dagMoves z37d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z575 : DagMovesOK z47 s6Goal 25 z202 := dagMovesOfCheck (by decide +kernel)
def z3bd := dagCheckNode z47 s6Goal z2d4 (dagKnownCloses s6Goal z230) 3 z246 z202 z2c6 z477 z5bd
def z4d2 (token : Nat) : Bool :=
  let s := rootState s6StockWords 3 token
  !dagAllowedRoot z1a1 s.2.1 || dagLocal z47 s6Goal z2d4 (dagKnownCloses s6Goal z230) s ||
  dagRef 3 z246 z202 z2c6 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2b7 : treeBlock 0 32 z4d2 = true := by decide +kernel
theorem z530 : dagCheckRoots z47 s6Goal z2d4 (dagKnownCloses s6Goal z230) z1a1 (dagRef 3 z246 z202 z2c6 0) s6StockWords 3 = true := z2b7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4ae : treeBlock 0 3 z3bd = true := by decide +kernel
theorem z4bc : treeBlock 0 3 z3bd = true := z4ae
theorem z584 : Known z230 := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z3ad) z2ae
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1b : Lower z47 s6StockWords s6Goal 4 := by
  apply lowerDag _ _ _ _ z575 _ _ _ z584 _ z530 z4bc
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6StockWords; decide +kernel
  · decide +kernel
  · simp only [z230, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z2d9 : Nat := 0x340d
abbrev s7Goal : Nat := sGoal &&& z2d9
abbrev s7StockWords : List Nat := projectDAGStock z2d9 sBase [0, 5, 7, 8, 2]
def z399 : (Nat × List Nat × Nat × Nat) := (z2d9, s7StockWords, 4, s7Goal)
def z5bb (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ab629234080731481 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2b5 : Lower z2d9 s7StockWords s7Goal 4 := by
  apply lowerRelabelMasked z5bb zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z2a5 : Nat := 0x35a0
abbrev s8Goal : Nat := sGoal &&& z2a5
abbrev s8StockWords : List Nat := projectDAGStock z2a5 sBase [1, 5, 7, 8, 2]
def z4f6 : (Nat × List Nat × Nat × Nat) := (z2a5, s8StockWords, 4, s8Goal)
def z5be (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ab6292831ca418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3a3 : Lower z2a5 s8StockWords s8Goal 4 := by
  apply lowerRelabelMasked z5be zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z2bb : Nat := 0x39c0
abbrev s9Goal : Nat := sGoal &&& z2bb
abbrev s9StockWords : List Nat := projectDAGStock z2bb sBase [1, 6, 7, 8, 2]
def z375 : (Nat × List Nat × Nat × Nat) := (z2bb, s9StockWords, 4, s9Goal)
def z5b5 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9a8524ac3906259820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2cd : Lower z2bb s9StockWords s9Goal 4 := by
  apply lowerRelabelMasked z5b5 z1b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z210 : Nat := 0x18063
abbrev s10Goal : Nat := sGoal &&& z210
abbrev s10StockWords : List Nat := projectDAGStock z210 sBase [0, 1, 5, 6, 3]
def z2c2 : (Nat × List Nat × Nat × Nat) := (z210, s10StockWords, 4, s10Goal)
def z52e (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2e6b20b0994f480a839062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z21f : Lower z210 s10StockWords s10Goal 4 := by
  apply lowerRelabelMasked z52e zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1de : Nat := 0x18c60
abbrev s11Goal : Nat := sGoal &&& z1de
abbrev s11StockWords : List Nat := projectDAGStock z1de sBase [1, 2, 5, 6, 3]
def z592 : (Nat × List Nat × Nat × Nat) := (z1de, s11StockWords, 4, s11Goal)
def z59c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2e6b2095990f3a8a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z47a : Lower z1de s11StockWords s11Goal 4 := by
  apply lowerRelabelMasked z59c zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1da : Nat := 0x300c6
abbrev s12Goal : Nat := sGoal &&& z1da
abbrev s12StockWords : List Nat := projectDAGStock z1da sBase [0, 1, 6, 7, 3]
def z3ba : (Nat × List Nat × Nat × Nat) := (z1da, s12StockWords, 4, s12Goal)
def z58f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9ee6b20b09951488e829060 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z340 : Lower z1da s12StockWords s12Goal 4 := by
  apply lowerRelabelMasked z58f zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1dd : Nat := 0x48129
abbrev s13Goal : Nat := sGoal &&& z1dd
abbrev s13StockWords : List Nat := projectDAGStock z1dd sBase [0, 1, 5, 8, 3]
def z2a2 : (Nat × List Nat × Nat × Nat) := (z1dd, s13StockWords, 4, s13Goal)
def z554 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c60e6b24f5a92829cc418041 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z25e : Lower z1dd s13StockWords s13Goal 4 := by
  apply lowerRelabelMasked z554 z1b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1e5 : Nat := 0x4a520
abbrev s14Goal : Nat := sGoal &&& z1e5
abbrev s14StockWords : List Nat := projectDAGStock z1e5 sBase [1, 2, 5, 8, 3]
def z597 : (Nat × List Nat × Nat × Nat) := (z1e5, s14StockWords, 4, s14Goal)
def z573 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c60e62e49434ef3154418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4fd : Lower z1e5 s14StockWords s14Goal 4 := by
  apply lowerRelabelMasked z573 zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z206 : Nat := 0x52940
abbrev s15Goal : Nat := sGoal &&& z206
abbrev s15StockWords : List Nat := projectDAGStock z206 sBase [1, 2, 6, 8, 3]
def z3cc : (Nat × List Nat × Nat × Nat) := (z206, s15StockWords, 4, s15Goal)
def z5a6 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c5ee629a9448eb29a0418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z331 : Lower z206 s15StockWords s15Goal 4 := by
  apply lowerRelabelMasked z5a6 zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1fb : Nat := 0x5800b
abbrev s16Goal : Nat := sGoal &&& z1fb
abbrev s16StockWords : List Nat := projectDAGStock z1fb sBase [0, 5, 6, 8, 3]
def z3d6 : (Nat × List Nat × Nat × Nat) := (z1fb, s16StockWords, 4, s16Goal)
def z531 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c5cd62c0f5250391cc50c082 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2e0 : Lower z1fb s16StockWords s16Goal 4 := by
  apply lowerRelabelMasked z531 z1b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1f9 : Nat := 0x58160
abbrev s17Goal : Nat := sGoal &&& z1f9
abbrev s17StockWords : List Nat := projectDAGStock z1f9 sBase [1, 5, 6, 8, 3]
def z2a6 : (Nat × List Nat × Nat × Nat) := (z1f9, s17StockWords, 4, s17Goal)
def z54b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c5cd62e4a7c128394c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z23e : Lower z1f9 s17StockWords s17Goal 4 := by
  apply lowerRelabelMasked z54b zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1fd : Nat := 0x5ac00
abbrev s18Goal : Nat := sGoal &&& z1fd
abbrev s18StockWords : List Nat := projectDAGStock z1fd sBase [2, 5, 6, 8, 3]
def z3a7 : (Nat × List Nat × Nat × Nat) := (z1fd, s18StockWords, 4, s18Goal)
def z574 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c5cc4a2077c8cb2a9a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z322 : Lower z1fd s18StockWords s18Goal 4 := by
  apply lowerRelabelMasked z574 zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z211 : Nat := 0x6018c
abbrev s19Goal : Nat := sGoal &&& z211
abbrev s19StockWords : List Nat := projectDAGStock z211 sBase [0, 1, 7, 8, 3]
def z1eb : (Nat × List Nat × Nat × Nat) := (z211, s19StockWords, 4, s19Goal)
def z58d (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c1ee6b2515a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z101 : Lower z211 s19StockWords s19Goal 4 := by
  apply lowerRelabelMasked z58d z1b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1f5 : Nat := 0x6300c
abbrev s20Goal : Nat := sGoal &&& z1f5
abbrev s20StockWords : List Nat := projectDAGStock z1f5 sBase [0, 2, 7, 8, 3]
def z3b7 : (Nat × List Nat × Nat × Nat) := (z1f5, s20StockWords, 4, s20Goal)
def z594 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c1ee5a8434a0f1918a463420 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2ea : Lower z1f5 s20StockWords s20Goal 4 := by
  apply lowerRelabelMasked z594 z1b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1df : Nat := 0x63180
abbrev s21Goal : Nat := sGoal &&& z1df
abbrev s21StockWords : List Nat := projectDAGStock z1df sBase [1, 2, 7, 8, 3]
def z3b0 : (Nat × List Nat × Nat × Nat) := (z1df, s21StockWords, 4, s21Goal)
def z53e (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c1ee5a8e8498b19106263420 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z302 : Lower z1df s21StockWords s21Goal 4 := by
  apply lowerRelabelMasked z53e z1b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zdc : Nat := 0x681a0
abbrev s22Goal : Nat := sGoal &&& zdc
abbrev s22StockWords : List Nat := projectDAGStock zdc sBase [1, 5, 7, 8, 3]
def z5c0 : (Nat × List Nat × Nat × Nat) := (zdc, s22StockWords, 4, s22Goal)
def z532 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c1cd62e48524d13906279420 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z487 : Lower zdc s22StockWords s22Goal 4 := by
  apply lowerRelabelMasked z532 z1b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1ec : Nat := 0x7000e
abbrev s23Goal : Nat := sGoal &&& z1ec
abbrev s23StockWords : List Nat := projectDAGStock z1ec sBase [0, 6, 7, 8, 3]
def z3ca : (Nat × List Nat × Nat × Nat) := (z1ec, s23StockWords, 4, s23Goal)
def z5a4 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49bdcd62c515250391cc50c080 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z31d : Lower z1ec s23StockWords s23Goal 4 := by
  apply lowerRelabelMasked z5a4 z1b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1e8 : Nat := 0x701c0
abbrev s24Goal : Nat := sGoal &&& z1e8
abbrev s24StockWords : List Nat := projectDAGStock z1e8 sBase [1, 6, 7, 8, 3]
def z3a1 : (Nat × List Nat × Nat × Nat) := (z1e8, s24StockWords, 4, s24Goal)
def z566 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49bdcd62e4a8c12829cc418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2fa : Lower z1e8 s24StockWords s24Goal 4 := by
  apply lowerRelabelMasked z566 zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zcb : Nat := 0x318003
abbrev s25Goal : Nat := sGoal &&& zcb
abbrev s25StockWords : List Nat := projectDAGStock zcb sBase [0, 3, 5, 6, 4]
def z3af : (Nat × List Nat × Nat × Nat) := (zcb, s25StockWords, 4, s25Goal)
def z543 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda728b9ac5aa090d50f3828629062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z214 : Lower zcb s25StockWords s25Goal 4 := by
  apply lowerRelabelMasked z543 zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z200 : Nat := 0x630006
abbrev s26Goal : Nat := sGoal &&& z200
abbrev s26StockWords : List Nat := projectDAGStock z200 sBase [0, 3, 6, 7, 4]
def z541 : (Nat × List Nat × Nat × Nat) := (z200, s26StockWords, 4, s26Goal)
def z5b0 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2727b9ac5aa090d51138ac629060 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4be : Lower z200 s26StockWords s26Goal 4 := by
  apply lowerRelabelMasked z5b0 zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z208 : Nat := 0x948009
abbrev s27Goal : Nat := sGoal &&& z208
abbrev s27StockWords : List Nat := projectDAGStock z208 sBase [0, 3, 5, 8, 4]
def z587 : (Nat × List Nat × Nat × Nat) := (z208, s27StockWords, 4, s27Goal)
def z59b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5671839ac5aa491dd0f3828629041 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4a8 : Lower z208 s27StockWords s27Goal 4 := by
  apply lowerRelabelMasked z59b zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1fa : Nat := 0x948120
abbrev s28Goal : Nat := sGoal &&& z1fa
abbrev s28StockWords : List Nat := projectDAGStock z1fa sBase [1, 3, 5, 8, 4]
def z3cf : (Nat × List Nat × Nat × Nat) := (z1fa, s28StockWords, 4, s28Goal)
def z550 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5671839ac5aa4945cef3168418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2de : Lower z1fa s28StockWords s28Goal 4 := by
  apply lowerRelabelMasked z550 zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z20e : Nat := 0xa02940
abbrev s29Goal : Nat := sGoal &&& z20e
abbrev s29StockWords : List Nat := projectDAGStock z20e sBase [1, 2, 6, 8, 4]
def z3c2 : (Nat × List Nat × Nat × Nat) := (z20e, s29StockWords, 4, s29Goal)
def z588 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b52728c1ee629a945ceb29aa418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2fe : Lower z20e s29StockWords s29Goal 4 := by
  apply lowerRelabelMasked z588 zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z212 : Nat := 0xc0300c
abbrev s30Goal : Nat := sGoal &&& z212
abbrev s30StockWords : List Nat := projectDAGStock z212 sBase [0, 2, 7, 8, 4]
def z568 : (Nat × List Nat × Nat × Nat) := (z212, s30StockWords, 4, s30Goal)
def z5a9 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2728c1ee5a9a91dd0c38ac629020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4e1 : Lower z212 s30StockWords s30Goal 4 := by
  apply lowerRelabelMasked z5a9 zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z207 : Nat := 0xc60180
abbrev s31Goal : Nat := sGoal &&& z207
abbrev s31StockWords : List Nat := projectDAGStock z207 sBase [1, 3, 7, 8, 4]
def z5ae : (Nat × List Nat × Nat × Nat) := (z207, s31StockWords, 4, s31Goal)
def z555 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2707b9ac5aa4945cd129ec418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4d7 : Lower z207 s31StockWords s31Goal 4 := by
  apply lowerRelabelMasked z555 zb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z36 : Nat := 0x3de0
abbrev s32Goal : Nat := sGoal &&& z36
abbrev s32StockWords : List Nat := projectDAGStock z36 sBase [1, 5, 6, 7, 8, 2]
def z3bf : (Nat × List Nat × Nat × Nat) := (z36, s32StockWords, 5, s32Goal)
def zf0 : List (Nat × List Nat × Nat × Nat) := [z4f6, z375]
def z228 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 6, 7, 10, 13, 5, 5, 5, 5, 5, 5, 5, 8, 11, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def z45e : (Nat × Nat) := (0x0, 0)
def zbc := unpackWitnesses s32StockWords []
def z24e : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z3d4 : (Nat → Nat × Nat) := fun _ => (0,0)
def z5a7 := dagTraceTags z36 0 (dagTagBases s32StockWords 0x0 0x0 0) 4 z3d4
def z181 := dagTrace z36 s32StockWords 4 z3d4
def z330 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def zef := dagMoves z330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4ef : DagMovesOK z36 s32Goal 25 zef := dagMovesOfCheck (by decide +kernel)
def z4c1 := dagCheckNode z36 s32Goal z228 (dagKnownCloses s32Goal zf0) 0 z181 zef z24e z45e z5a7
def z3fa (token : Nat) : Bool :=
  let s := rootState s32StockWords 4 token
  !dagAllowedRoot zbc s.2.1 || dagLocal z36 s32Goal z228 (dagKnownCloses s32Goal zf0) s ||
  dagRef 0 z181 zef z24e 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z273 : treeBlock 0 64 z3fa = true := by decide +kernel
theorem z4e6 : dagCheckRoots z36 s32Goal z228 (dagKnownCloses s32Goal zf0) zbc (dagRef 0 z181 zef z24e 0) s32StockWords 4 = true := z273
theorem z45a : treeBlock 0 0 z4c1 = true := rfl
theorem z4a1 : Known zf0 := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z2cd) z3a3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2b : Lower z36 s32StockWords s32Goal 5 := by
  apply lowerDag _ _ _ _ z4ef _ _ _ z4a1 _ z4e6 z45a
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s32StockWords; decide +kernel
  · decide +kernel
  · simp only [zf0, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z1ed : Nat := 0x18c63
abbrev s33Goal : Nat := sGoal &&& z1ed
abbrev s33StockWords : List Nat := projectDAGStock z1ed sBase [0, 1, 2, 5, 6, 3]
def z535 : (Nat × List Nat × Nat × Nat) := (z1ed, s33StockWords, 5, s33Goal)
def z53c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2e6b20b0992f500a839062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4f4 : Lower z1ed s33StockWords s33Goal 5 := by
  apply lowerRelabelMasked z53c z2b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1fe : Nat := 0x4a529
abbrev s34Goal : Nat := sGoal &&& z1fe
abbrev s34StockWords : List Nat := projectDAGStock z1fe sBase [0, 1, 2, 5, 8, 3]
def z3ae : (Nat × List Nat × Nat × Nat) := (z1fe, s34StockWords, 5, s34Goal)
def z586 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c60e62e481b52f2814731041 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z33b : Lower z1fe s34StockWords s34Goal 5 := by
  apply lowerRelabelMasked z586 z2b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z30 : Nat := 0x6318c
abbrev s35Goal : Nat := sGoal &&& z30
abbrev s35StockWords : List Nat := projectDAGStock z30 sBase [0, 1, 2, 7, 8, 3]
def z2bd : (Nat × List Nat × Nat × Nat) := (z30, s35StockWords, 5, s35Goal)
def zf7 : List (Nat × List Nat × Nat × Nat) := [z1eb, z3b7, z3b0]
def z257 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 7, 13, 18, 2, 2, 2, 2, 2, 2, 2, 2, 12, 3, 8, 17, 12, 12, 12, 12, 12, 12, 12, 12], rfl⟩
def z425 : (Nat × Nat) := (0x0, 0)
def zb4 := unpackWitnesses s35StockWords []
def z22a : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z3cd : (Nat → Nat × Nat) := fun _ => (0,0)
def z52d := dagTraceTags z30 0 (dagTagBases s35StockWords 0x0 0x0 0) 4 z3cd
def z13e := dagTrace z30 s35StockWords 4 z3cd
def z312 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def zd8 := dagMoves z312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z50c : DagMovesOK z30 s35Goal 25 zd8 := dagMovesOfCheck (by decide +kernel)
def z525 := dagCheckNode z30 s35Goal z257 (dagKnownCloses s35Goal zf7) 0 z13e zd8 z22a z425 z52d
def z418 (token : Nat) : Bool :=
  let s := rootState s35StockWords 4 token
  !dagAllowedRoot zb4 s.2.1 || dagLocal z30 s35Goal z257 (dagKnownCloses s35Goal zf7) s ||
  dagRef 0 z13e zd8 z22a 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z271 : treeBlock 0 64 z418 = true := by decide +kernel
theorem z4c3 : dagCheckRoots z30 s35Goal z257 (dagKnownCloses s35Goal zf7) zb4 (dagRef 0 z13e zd8 z22a 0) s35StockWords 4 = true := z271
theorem z405 : treeBlock 0 0 z525 = true := rfl
theorem z512 : Known zf7 := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z302) z2ea) z101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5c : Lower z30 s35StockWords s35Goal 5 := by
  apply lowerDag _ _ _ _ z50c _ _ _ z512 _ z4c3 z405
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s35StockWords; decide +kernel
  · decide +kernel
  · simp only [zf7, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def z205 : Nat := 0x7800f
abbrev s36Goal : Nat := sGoal &&& z205
abbrev s36StockWords : List Nat := projectDAGStock z205 sBase [0, 5, 6, 7, 8, 3]
def z52b : (Nat × List Nat × Nat × Nat) := (z205, s36StockWords, 5, s36Goal)
def z564 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c86e6b2015a931120e6780a4 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z485 : Lower z205 s36StockWords s36Goal 5 := by
  apply lowerRelabelMasked z564 z5c
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1d6 : Nat := 0x781e0
abbrev s37Goal : Nat := sGoal &&& z1d6
abbrev s37StockWords : List Nat := projectDAGStock z1d6 sBase [1, 5, 6, 7, 8, 3]
def z552 : (Nat × List Nat × Nat × Nat) := (z1d6, s37StockWords, 5, s37Goal)
def z599 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49b9ac5aa517c128394c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z49c : Lower z1d6 s37StockWords s37Goal 5 := by
  apply lowerRelabelMasked z599 z2b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1f8 : Nat := 0x318063
abbrev s38Goal : Nat := sGoal &&& z1f8
abbrev s38StockWords : List Nat := projectDAGStock z1f8 sBase [0, 1, 3, 5, 6, 4]
def z578 : (Nat × List Nat × Nat × Nat) := (z1f8, s38StockWords, 4, s38Goal)
def z2ad := unpackWitnesses s38StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2ef : Lower z1f8 s38StockWords s38Goal 4 := by
  apply essentialLift (witnesses := z2ad) (cut := zcb)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s25StockWords) (by decide +kernel)
  · exact z214
  · decide +kernel
def z1f6 : Nat := 0x6300c6
abbrev s39Goal : Nat := sGoal &&& z1f6
abbrev s39StockWords : List Nat := projectDAGStock z1f6 sBase [0, 1, 3, 6, 7, 4]
def z563 : (Nat × List Nat × Nat × Nat) := (z1f6, s39StockWords, 4, s39Goal)
def z553 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2b69c9f08b9ac5a928298e418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z488 : Lower z1f6 s39StockWords s39Goal 4 := by
  apply lowerRelabelMasked z553 z2ef
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1e4 : Nat := 0x948129
abbrev s40Goal : Nat := sGoal &&& z1e4
abbrev s40StockWords : List Nat := projectDAGStock z1e4 sBase [0, 1, 3, 5, 8, 4]
def z3be : (Nat × List Nat × Nat × Nat) := (z1e4, s40StockWords, 5, s40Goal)
def z59f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5671839ac5aa481dd2f2828731041 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z34a : Lower z1e4 s40StockWords s40Goal 5 := by
  apply lowerRelabelMasked z59f z2b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1ea : Nat := 0xc0318c
abbrev s41Goal : Nat := sGoal &&& z1ea
abbrev s41StockWords : List Nat := projectDAGStock z1ea sBase [0, 1, 2, 7, 8, 4]
def z3aa : (Nat × List Nat × Nat × Nat) := (z1ea, s41StockWords, 5, s41Goal)
def z52f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2728c1ee5a9a81dd2c38ac629020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f3 : Lower z1ea s41StockWords s41Goal 5 := by
  apply lowerRelabelMasked z52f z2b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1db : Nat := 0xc6018c
abbrev s42Goal : Nat := sGoal &&& z1db
abbrev s42StockWords : List Nat := projectDAGStock z1db sBase [0, 1, 3, 7, 8, 4]
def z58c : (Nat × List Nat × Nat × Nat) := (z1db, s42StockWords, 5, s42Goal)
def z59d (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2707b9ac5aa481dd3138ac629020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4b3 : Lower z1db s42StockWords s42Goal 5 := by
  apply lowerRelabelMasked z59d z2b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1d0 : Nat := 0xc6300c
abbrev s43Goal : Nat := sGoal &&& z1d0
abbrev s43StockWords : List Nat := projectDAGStock z1d0 sBase [0, 2, 3, 7, 8, 4]
def z3c4 : (Nat × List Nat × Nat × Nat) := (z1d0, s43StockWords, 5, s43Goal)
def z57b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2707b96a4a051658e3936e629020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z300 : Lower z1d0 s43StockWords s43Goal 5 := by
  apply lowerRelabelMasked z57b z2b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1f2 : Nat := 0xc63180
abbrev s44Goal : Nat := sGoal &&& z1f2
abbrev s44StockWords : List Nat := projectDAGStock z1f2 sBase [1, 2, 3, 7, 8, 4]
def z55e : (Nat × List Nat × Nat × Nat) := (z1f2, s44StockWords, 5, s44Goal)
def z580 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2707b96a498f1658a8936e418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4f8 : Lower z1f2 s44StockWords s44Goal 5 := by
  apply lowerRelabelMasked z580 z2b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z2e : Nat := 0x35ad
abbrev s45Goal : Nat := sGoal &&& z2e
abbrev s45StockWords : List Nat := projectDAGStock z2e sBase [0, 1, 5, 7, 8, 2]
def z3ce : (Nat × List Nat × Nat × Nat) := (z2e, s45StockWords, 5, s45Goal)
def ze9 : List (Nat × List Nat × Nat × Nat) := [z2cc, z399, z4f6]
def z215 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 2, 7, 10, 13, 0, 0, 0, 0, 0, 0, 3, 8, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def z3ec : (Nat × Nat) := (0x180d04034180a0601c1005, 5)
def zf4 := unpackWitnesses s45StockWords []
def z21b : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x61 0x2c78834038 4 2 10 2 1 2
def z3c5 : (Nat → Nat × Nat) := fun i => decodeNode 2 12 0xc790690e0 i
def z561 := dagTraceTags z2e 5 (dagTagBases s45StockWords 0x39811460 0x2c9b0120 5) 4 z3c5
def z138 := dagTrace z2e s45StockWords 4 z3c5
def z337 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def zb1 := dagMoves z337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z509 : DagMovesOK z2e s45Goal 25 zb1 := dagMovesOfCheck (by decide +kernel)
def z2dd := dagCheckNode z2e s45Goal z215 (dagKnownCloses s45Goal ze9) 3 z138 zb1 z21b z3ec z561
def z417 (token : Nat) : Bool :=
  let s := rootState s45StockWords 4 token
  !dagAllowedRoot zf4 s.2.1 || dagLocal z2e s45Goal z215 (dagKnownCloses s45Goal ze9) s ||
  dagRef 3 z138 zb1 z21b 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z285 : treeBlock 0 64 z417 = true := by decide +kernel
theorem z4ad : dagCheckRoots z2e s45Goal z215 (dagKnownCloses s45Goal ze9) zf4 (dagRef 3 z138 zb1 z21b 0) s45StockWords 4 = true := z285
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z469 : treeBlock 0 3 z2dd = true := by decide +kernel
theorem z40a : treeBlock 0 3 z2dd = true := z469
theorem z4d6 : Known ze9 := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z3a3) z2b5) z1b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z16 : Lower z2e s45StockWords s45Goal 5 := by
  apply lowerDag _ _ _ _ z509 _ _ _ z4d6 _ z4ad z40a
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s45StockWords; decide +kernel
  · decide +kernel
  · simp only [ze9, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def z31 : Nat := 0x39ce
abbrev s46Goal : Nat := sGoal &&& z31
abbrev s46StockWords : List Nat := projectDAGStock z31 sBase [0, 1, 6, 7, 8, 2]
def z3c1 : (Nat × List Nat × Nat × Nat) := (z31, s46StockWords, 6, s46Goal)
def zd2 : List (Nat × List Nat × Nat × Nat) := [z2cc, z375, z2c8, z38f, z51d]
def z22d : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 2, 7, 13, 6, 6, 6, 6, 6, 6, 6, 6, 1, 3, 8, 11, 12, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def z3dc : (Nat × Nat) := (0x180d05834100d0183418070401c1606040180206060081002018080202, 13)
def zcf := unpackWitnesses s46StockWords []
def z25d : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x2f100000b86b300000002837e400001d2001c1000006c57400152001414c40048502000003c40f 0x6c071b328758d1c31c680a0562094c516008124b24620e0ca8e3146007b70125c0455010b8021363448c70d012340a1032a3cca0e31e3007aa32a28078801c14040501c18c74401204073903ec40f5903b500eab039440dcb036240d6702f8c0ba202d1c07c301b0805c000f 10 4 12 5 1 4
def z3b3 : (Nat → Nat × Nat) := fun i => decodeNode 5 16 0xc69a639a651b051a076003d50235011602150740c692639206e0654c650c63cc050d03cc06c003ca06a0038803e063a403850244036002e0038101e0 i
def z55f := dagTraceTags z31 13 (dagTagBases s46StockWords 0x3c01e000c781c03e000f 0x32906a68842144948213 13) 5 z3b3
def z199 := dagTrace z31 s46StockWords 5 z3b3
def z2f2 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9a81a92c388a459820 5 i.val)
def z1c7 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9a81a92c388a459820 5 i.val)
def z31e : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1ffe6b3, 0), (0x104, 4), (0x8, 8)], [(0x1040, 4), (0x800, 8)])], z2f2, z1c7)]
def zfa := dagMoves z31e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4d9 : DagMovesOK z31 s46Goal 25 zfa := dagMovesOfCheck (by decide +kernel)
def z50 := dagCheckNode z31 s46Goal z22d (dagKnownCloses s46Goal zd2) 30 z199 zfa z25d z3dc z55f
def z45f (token : Nat) : Bool :=
  let s := rootState s46StockWords 5 token
  !dagAllowedRoot zcf s.2.1 || dagLocal z31 s46Goal z22d (dagKnownCloses s46Goal zd2) s ||
  dagRef 30 z199 zfa z25d 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z282 : treeBlock 0 64 z45f = true := by decide +kernel
theorem z528 : dagCheckRoots z31 s46Goal z22d (dagKnownCloses s46Goal zd2) zcf (dagRef 30 z199 zfa z25d 0) s46StockWords 5 = true := z282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z451 : treeBlock 0 16 z50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z391 : treeBlock 16 14 z50 = true := by decide +kernel
theorem z34d : treeBlock 0 30 z50 = true := (@treeBlock_merge 0 16 14 z50 z451 z391)
theorem z433 : treeBlock 0 30 z50 = true := z34d
theorem z4ea : Known zd2 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z3ad) z2ae) z49) z2cd) z1b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5a : Lower z31 s46StockWords s46Goal 6 := by
  apply lowerDag _ _ _ _ z4d9 _ _ _ z4ea _ z528 z433
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s46StockWords; decide +kernel
  · decide +kernel
  · simp only [zd2, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z1d5 : Nat := 0x739c
abbrev s47Goal : Nat := sGoal &&& z1d5
abbrev s47StockWords : List Nat := projectDAGStock z1d5 sBase [0, 1, 7, 8, 9, 2]
def z549 : (Nat × List Nat × Nat × Nat) := (z1d5, s47StockWords, 4, s47Goal)
def z29d := unpackWitnesses s47StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z223 : Lower z1d5 s47StockWords s47Goal 4 := by
  apply essentialLift (witnesses := z29d) (cut := z47)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact z1b
  · decide +kernel
def z1f1 : Nat := 0x380e7
abbrev s48Goal : Nat := sGoal &&& z1f1
abbrev s48StockWords : List Nat := projectDAGStock z1f1 sBase [0, 1, 5, 6, 7, 3]
def z565 : (Nat × List Nat × Nat × Nat) := (z1f1, s48StockWords, 5, s48Goal)
def z590 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9cd62e0151931120e478065 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z518 : Lower z1f1 s48StockWords s48Goal 5 := by
  apply lowerRelabelMasked z590 z16
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1d2 : Nat := 0x39c07
abbrev s49Goal : Nat := sGoal &&& z1d2
abbrev s49StockWords : List Nat := projectDAGStock z1d2 sBase [0, 2, 5, 6, 7, 3]
def z545 : (Nat × List Nat × Nat × Nat) := (z1d2, s49StockWords, 6, s49Goal)
def z585 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9cd4a20f89cc1008a45a983 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4c7 : Lower z1d2 s49StockWords s49Goal 6 := by
  apply lowerRelabelMasked z585 z5a
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z3b : Nat := 0x5816b
abbrev s50Goal : Nat := sGoal &&& z3b
abbrev s50StockWords : List Nat := projectDAGStock z3b sBase [0, 1, 5, 6, 8, 3]
def z2b2 : (Nat × List Nat × Nat × Nat) := (z3b, s50StockWords, 6, s50Goal)
def zb0 : List (Nat × List Nat × Nat × Nat) := [z2c2, z2a2, z3d6, z2a6, z4f9]
def z249 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 16, 18, 0, 0, 0, 0, 0, 0, 0, 1, 3, 8, 15, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def z46b : (Nat × Nat) := (0x1e12040480612078400210040180206078141005078001000018000200, 13)
def z103 := unpackWitnesses s50StockWords []
def z247 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x884008440078c007440068c000018200162001510014144c00404003c4000000f 0x1731c5d8a1893458c7150284cc53162a4807110123e4d0e028b18a8c012200488628298a896281c04853280cc72d03ed00f6403b800ea1039500de6036400d4d02f2c0b8602d1007c201b0405c000f 10 4 12 5 1 4
def z3c3 : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x12695628b98e540a2a06e0314980e4404a206a09347014380bc0024c02e03151d8a0ec508012381680ca0a03e031c180d8005c001e0 i
def z539 := dagTraceTags z3b 13 (dagTagBases s50StockWords 0x3e01c001e000fc1e000f 0x2450c960a0c8a1128543 13) 5 z3c3
def z113 := dagTrace z3b s50StockWords 5 z3c3
def z35a (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4982257b9ac5a92139a0418912 5 i.val)
def z1b6 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4982257b9ac5a92139a0418912 5 i.val)
def z351 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1fafedc, 0), (0x2, 7), (0x20, 11), (0x1, 18)], [(0x100, 7), (0x10000, 11), (0x40000, 18)])], z35a, z1b6)]
def zc6 := dagMoves z351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z51e : DagMovesOK z3b s50Goal 25 zc6 := dagMovesOfCheck (by decide +kernel)
def z5e := dagCheckNode z3b s50Goal z249 (dagKnownCloses s50Goal zb0) 25 z113 zc6 z247 z46b z539
def z41a (token : Nat) : Bool :=
  let s := rootState s50StockWords 5 token
  !dagAllowedRoot z103 s.2.1 || dagLocal z3b s50Goal z249 (dagKnownCloses s50Goal zb0) s ||
  dagRef 25 z113 zc6 z247 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z283 : treeBlock 0 64 z41a = true := by decide +kernel
theorem z50d : dagCheckRoots z3b s50Goal z249 (dagKnownCloses s50Goal zb0) z103 (dagRef 25 z113 zc6 z247 0) s50StockWords 5 = true := z283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z45d : treeBlock 0 16 z5e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z382 : treeBlock 16 9 z5e = true := by decide +kernel
theorem z2e4 : treeBlock 0 25 z5e = true := (@treeBlock_merge 0 16 9 z5e z45d z382)
theorem z424 : treeBlock 0 25 z5e = true := z2e4
theorem z473 : Known zb0 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z3d7) z23e) z2e0) z25e) z21f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z44 : Lower z3b s50StockWords s50Goal 6 := by
  apply lowerDag _ _ _ _ z51e _ _ _ z473 _ z50d z424
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s50StockWords; decide +kernel
  · decide +kernel
  · simp only [zb0, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z204 : Nat := 0x5ac0b
abbrev s51Goal : Nat := sGoal &&& z204
abbrev s51StockWords : List Nat := projectDAGStock z204 sBase [0, 2, 5, 6, 8, 3]
def z58a : (Nat × List Nat × Nat × Nat) := (z204, s51StockWords, 6, s51Goal)
def z5ad (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c2327b98941ccb2b54408860 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z482 : Lower z204 s51StockWords s51Goal 6 := by
  apply lowerRelabelMasked z5ad z44
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z33 : Nat := 0x5ad60
abbrev s52Goal : Nat := sGoal &&& z33
abbrev s52StockWords : List Nat := projectDAGStock z33 sBase [1, 2, 5, 6, 8, 3]
def z3c6 : (Nat × List Nat × Nat × Nat) := (z33, s52StockWords, 6, s52Goal)
def zaf : List (Nat × List Nat × Nat × Nat) := [z592, z597, z3cc, z2a6, z3a7, z4f9]
def z233 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 6, 13, 16, 18, 5, 5, 5, 5, 5, 5, 11, 8, 15, 11, 11, 11, 11, 11, 11, 11, 11, 11], rfl⟩
def z3f0 : (Nat × Nat) := (0x1e12040481e1005840160d040341e0a058281006078141005, 11)
def zd3 := unpackWitnesses s52StockWords []
def z269 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x506440088bc8000f 0x18282b9a050a018384b28040e4c0f8607ad03b801d180e5606ee036121aa40bd085c202d080f8106c802e000f 9 4 10 3 4 4
def z3d3 : (Nat → Nat × Nat) := fun i => decodeNode 3 9 0x51a8af871b89b078 i
def z5af := dagTraceTags z33 11 (dagTagBases s52StockWords 0x3c066030806c3c007 0x28922519144864225 11) 5 z3d3
def z16b := dagTrace z33 s52StockWords 5 z3d3
def z2f1 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49b62a5ba4c7c128394c418820 5 i.val)
def z1c8 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49b62a5ba4c7c128394c418820 5 i.val)
def z34e (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c2327b8cc4152b3b54418820 5 i.val)
def z1c4 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c2327b8cc4152b3b54418820 5 i.val)
def z306 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49aa2d5b8ac4192f3ca0418820 5 i.val)
def z1cc (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab499a2543a0c7c92b3a9a418820 5 i.val)
def z313 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2d43a0c5992f3a8a418820 5 i.val)
def z1b2 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2d43a0c5992f3a8a418820 5 i.val)
def z2f4 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c2265ba4c4352f3954418820 5 i.val)
def z1ca (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49b6324394c7952b3c0c418820 5 i.val)
def z326 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49aa257b9ac4492b39a0418820 5 i.val)
def z1ac (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49aa257b9ac4492b39a0418820 5 i.val)
def z355 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab499a305b8ac7a9283c9a418820 5 i.val)
def z1a8 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab499a305b8ac7a9283c9a418820 5 i.val)
def z328 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49962a7b8cc5c1283b64418820 5 i.val)
def z1c0 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49962a7b8cc5c1283b64418820 5 i.val)
def z2e3 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab499a2543a0c7c92b3a9a418820 5 i.val)
def z1af (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49aa2d5b8ac4192f3ca0418820 5 i.val)
def z314 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1fa539f, 0), (0x20, 1), (0x800, 4), (0x2000, 5), (0x400, 6)], [(0x40, 1), (0x8000, 4), (0x40000, 5), (0x10000, 6)])], z2f1, z1c8), ([([(0x1fad29f, 0), (0x10000, 2), (0x100, 3), (0x20, 5), (0x40, 7)], [(0x40000, 2), (0x800, 3), (0x400, 5), (0x2000, 7)])], z34e, z1c4), ([([(0x1fa529f, 0), (0x2100, 3), (0x840, 4), (0x420, 8)], [(0x8000, 7), (0x10000, 11), (0x40000, 12)])], z306, z1cc), ([([(0x1fe5abf, 0), (0x2000, 3), (0x40, 4), (0x100, 7)], [(0x10000, 3), (0x400, 4), (0x8000, 7)])], z313, z1b2), ([([(0x1fa529f, 0), (0x20, 1), (0x10000, 2), (0x100, 3), (0x800, 4), (0x40, 10)], [(0x2000, 3), (0x40400, 5), (0x8000, 7)])], z2f4, z1ca), ([([(0x1faf2df, 0), (0x100, 3), (0x400, 8), (0x20, 11)], [(0x800, 3), (0x40000, 8), (0x10000, 11)])], z326, z1ac), ([([(0x1fb579f, 0), (0x800, 4), (0x20, 8), (0x40, 12)], [(0x8000, 4), (0x2000, 8), (0x40000, 12)])], z355, z1a8), ([([(0x1fadb9f, 0), (0x400, 6), (0x40, 7), (0x20, 13)], [(0x10000, 6), (0x2000, 7), (0x40000, 13)])], z328, z1c0), ([([(0x1fa529f, 0), (0x100, 7), (0x20, 11), (0x40, 12)], [(0x10800, 3), (0x8400, 4), (0x42000, 8)])], z2e3, z1af)]
def zca := dagMoves z314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4fc : DagMovesOK z33 s52Goal 25 zca := dagMovesOfCheck (by decide +kernel)
def z343 := dagCheckNode z33 s52Goal z233 (dagKnownCloses s52Goal zaf) 7 z16b zca z269 z3f0 z5af
def z407 (token : Nat) : Bool :=
  let s := rootState s52StockWords 5 token
  !dagAllowedRoot zd3 s.2.1 || dagLocal z33 s52Goal z233 (dagKnownCloses s52Goal zaf) s ||
  dagRef 7 z16b zca z269 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z27f : treeBlock 0 64 z407 = true := by decide +kernel
theorem z4af : dagCheckRoots z33 s52Goal z233 (dagKnownCloses s52Goal zaf) zd3 (dagRef 7 z16b zca z269 0) s52StockWords 5 = true := z27f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z44d : treeBlock 0 7 z343 = true := by decide +kernel
theorem z462 : treeBlock 0 7 z343 = true := z44d
theorem z4a2 : Known zaf := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z3d7) z322) z23e) z331) z4fd) z47a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z23c : Lower z33 s52StockWords s52Goal 6 := by
  apply lowerDag _ _ _ _ z4fc _ _ _ z4a2 _ z4af z462
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s52StockWords; decide +kernel
  · decide +kernel
  · simp only [zaf, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z203 : Nat := 0x681ad
abbrev s53Goal : Nat := sGoal &&& z203
abbrev s53StockWords : List Nat := projectDAGStock z203 sBase [0, 1, 5, 7, 8, 3]
def z3ac : (Nat × List Nat × Nat × Nat) := (z203, s53StockWords, 4, s53Goal)
def z299 := unpackWitnesses s53StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z338 : Lower z203 s53StockWords s53Goal 4 := by
  apply essentialLift (witnesses := z299) (cut := zdc)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s22StockWords) (by decide +kernel)
  · exact z487
  · decide +kernel
def z1dc : Nat := 0x6b40d
abbrev s54Goal : Nat := sGoal &&& z1dc
abbrev s54StockWords : List Nat := projectDAGStock z1dc sBase [0, 2, 5, 7, 8, 3]
def z54f : (Nat × List Nat × Nat × Nat) := (z1dc, s54StockWords, 6, s54Goal)
def z59a (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca0d1b96941ccf2a80488582 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4bb : Lower z1dc s54StockWords s54Goal 6 := by
  apply lowerRelabelMasked z59a z44
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1fc : Nat := 0x6b5a0
abbrev s55Goal : Nat := sGoal &&& z1fc
abbrev s55StockWords : List Nat := projectDAGStock z1fc sBase [1, 2, 5, 7, 8, 3]
def z538 : (Nat × List Nat × Nat × Nat) := (z1fc, s55StockWords, 6, s55Goal)
def z576 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca0d439693106f128a188187 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4f7 : Lower z1fc s55StockWords s55Goal 6 := by
  apply lowerRelabelMasked z576 z44
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1e7 : Nat := 0x701ce
abbrev s56Goal : Nat := sGoal &&& z1e7
abbrev s56StockWords : List Nat := projectDAGStock z1e7 sBase [0, 1, 6, 7, 8, 3]
def z3a8 : (Nat × List Nat × Nat × Nat) := (z1e7, s56StockWords, 6, s56Goal)
def z591 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9f08b9ac5a928298e418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z321 : Lower z1e7 s56StockWords s56Goal 6 := by
  apply lowerRelabelMasked z591 z44
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1d9 : Nat := 0x7380e
abbrev s57Goal : Nat := sGoal &&& z1d9
abbrev s57StockWords : List Nat := projectDAGStock z1d9 sBase [0, 2, 6, 7, 8, 3]
def z582 : (Nat × List Nat × Nat × Nat) := (z1d9, s57StockWords, 6, s57Goal)
def z5b2 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49bdca4a05161cc3934a40c160 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4ba : Lower z1d9 s57StockWords s57Goal 6 := by
  apply lowerRelabelMasked z5b2 z5a
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1d3 : Nat := 0x739c0
abbrev s58Goal : Nat := sGoal &&& z1d3
abbrev s58StockWords : List Nat := projectDAGStock z1d3 sBase [1, 2, 6, 7, 8, 3]
def z57f : (Nat × List Nat × Nat × Nat) := (z1d3, s58StockWords, 6, s58Goal)
def z55a (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49b5f2439492906b140c160227 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4a3 : Lower z1d3 s58StockWords s58Goal 6 := by
  apply lowerRelabelMasked z55a z44
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z3e : Nat := 0x98273
abbrev s59Goal : Nat := sGoal &&& z3e
abbrev s59StockWords : List Nat := projectDAGStock z3e sBase [0, 1, 5, 6, 9, 3]
def z2b9 : (Nat × List Nat × Nat × Nat) := (z3e, s59StockWords, 5, s59Goal)
def zd1 : List (Nat × List Nat × Nat × Nat) := [z2c2]
def z243 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 16, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 9, 15, 19, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def z3f4 : (Nat × Nat) := (0x98401e10048400210008181e05078000800, 8)
def zde := unpackWitnesses s59StockWords []
def z234 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x3 0xae6d0f 4 2 6 1 1 2
def z3c8 : (Nat → Nat × Nat) := fun i => decodeNode 2 8 0xb43c i
def z57a := dagTraceTags z3e 8 (dagTagBases s59StockWords 0xf000f8070c03 0xc6a118462019 8) 4 z3c8
def z185 := dagTrace z3e s59StockWords 4 z3c8
def z34b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab424a200b9ac5a928394d3189f0 5 i.val)
def z1a6 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab424a200b9ac5a928394d3189f0 5 i.val)
def z2ff : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1f67f8c, 0), (0x20, 1), (0x2, 14), (0x10, 15), (0x1, 16)], [(0x40, 1), (0x8000, 14), (0x80000, 15), (0x10000, 16)])], z34b, z1a6)]
def zda := dagMoves z2ff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4a9 : DagMovesOK z3e s59Goal 25 zda := dagMovesOfCheck (by decide +kernel)
def z349 := dagCheckNode z3e s59Goal z243 (dagKnownCloses s59Goal zd1) 2 z185 zda z234 z3f4 z57a
def z465 (token : Nat) : Bool :=
  let s := rootState s59StockWords 4 token
  !dagAllowedRoot zde s.2.1 || dagLocal z3e s59Goal z243 (dagKnownCloses s59Goal zd1) s ||
  dagRef 2 z185 zda z234 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z287 : treeBlock 0 64 z465 = true := by decide +kernel
theorem z4c2 : dagCheckRoots z3e s59Goal z243 (dagKnownCloses s59Goal zd1) zde (dagRef 2 z185 zda z234 0) s59StockWords 4 = true := z287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z40e : treeBlock 0 2 z349 = true := by decide +kernel
theorem z42b : treeBlock 0 2 z349 = true := z40e
theorem z4cc : Known zd1 := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z21f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z46 : Lower z3e s59StockWords s59Goal 5 := by
  apply lowerDag _ _ _ _ z4a9 _ _ _ z4cc _ z4c2 z42b
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s59StockWords; decide +kernel
  · decide +kernel
  · simp only [zd1, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def zc8 : Nat := 0x9ce60
abbrev s60Goal : Nat := sGoal &&& zc8
abbrev s60StockWords : List Nat := projectDAGStock zc8 sBase [1, 2, 5, 6, 9, 3]
def z3a2 : (Nat × List Nat × Nat × Nat) := (zc8, s60StockWords, 5, s60Goal)
def z551 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b58839123118ae0816a 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z241 : Lower zc8 s60StockWords s60Goal 5 := by
  apply lowerRelabelMasked z551 z46
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z20f : Nat := 0xb02d6
abbrev s61Goal : Nat := sGoal &&& z20f
abbrev s61StockWords : List Nat := projectDAGStock z20f sBase [0, 1, 6, 7, 9, 3]
def z3d8 : (Nat × List Nat × Nat × Nat) := (z20f, s61StockWords, 5, s61Goal)
def z52c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9f08b9ac5a928298e418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z329 : Lower z20f s61StockWords s61Goal 5 := by
  apply lowerRelabelMasked z52c z46
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z20c : Nat := 0xc8339
abbrev s62Goal : Nat := sGoal &&& z20c
abbrev s62StockWords : List Nat := projectDAGStock z20c sBase [0, 1, 5, 8, 9, 3]
def z2ca : (Nat × List Nat × Nat × Nat) := (z20c, s62StockWords, 4, s62Goal)
def z562 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab48c1cd64e4f5a92829cc418041 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z25f : Lower z20c s62StockWords s62Goal 4 := by
  apply lowerRelabelMasked z562 z223
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z201 : Nat := 0xe039c
abbrev s63Goal : Nat := sGoal &&& z201
abbrev s63StockWords : List Nat := projectDAGStock z201 sBase [0, 1, 7, 8, 9, 3]
def z3bc : (Nat × List Nat × Nat × Nat) := (z201, s63StockWords, 4, s63Goal)
def z56b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab483dcd64e515a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f0 : Lower z201 s63StockWords s63Goal 4 := by
  apply lowerRelabelMasked z56b z223
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zc4 : Nat := 0x738007
abbrev s64Goal : Nat := sGoal &&& zc4
abbrev s64StockWords : List Nat := projectDAGStock zc4 sBase [0, 3, 5, 6, 7, 4]
def z3b6 : (Nat × List Nat × Nat × Nat) := (zc4, s64StockWords, 5, s64Goal)
def z547 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bce4e6b16a4a2013d4d1116c478074 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z255 : Lower zc4 s64StockWords s64Goal 5 := by
  apply lowerRelabelMasked z547 z16
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z209 : Nat := 0xb5800b
abbrev s65Goal : Nat := sGoal &&& z209
abbrev s65StockWords : List Nat := projectDAGStock z209 sBase [0, 3, 5, 6, 8, 4]
def z5ab : (Nat × List Nat × Nat × Nat) := (z209, s65StockWords, 5, s65Goal)
def z557 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b4e2e6b16a4a00f3d0c3916e40c055 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z48a : Lower z209 s65StockWords s65Goal 5 := by
  apply lowerRelabelMasked z557 z16
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1d8 : Nat := 0xd6800d
abbrev s66Goal : Nat := sGoal &&& z1d8
abbrev s66StockWords : List Nat := projectDAGStock z1d8 sBase [0, 3, 5, 7, 8, 4]
def z3d1 : (Nat × List Nat × Nat × Nat) := (z1d8, s66StockWords, 5, s66Goal)
def z558 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace0e6b16a4a2433dcd1116c478034 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z327 : Lower z1d8 s66StockWords s66Goal 5 := by
  apply lowerRelabelMasked z558 z16
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zc1 : Nat := 0xd681a0
abbrev s67Goal : Nat := sGoal &&& zc1
abbrev s67StockWords : List Nat := projectDAGStock zc1 sBase [1, 3, 5, 7, 8, 4]
def z56c : (Nat × List Nat × Nat × Nat) := (zc1, s67StockWords, 5, s67Goal)
def z57c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace0e6b16a49a4825c7138ac179414 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z30e : Lower zc1 s67StockWords s67Goal 5 := by
  apply lowerRelabelMasked z57c z16
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1f3 : Nat := 0xe039c0
abbrev s68Goal : Nat := sGoal &&& z1f3
abbrev s68StockWords : List Nat := projectDAGStock z1f3 sBase [1, 2, 6, 7, 8, 4]
def z54d : (Nat × List Nat × Nat × Nat) := (z1f3, s68StockWords, 5, s68Goal)
def z533 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4e5183dca495a825c6c38ac159815 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z519 : Lower z1f3 s68StockWords s68Goal 5 := by
  apply lowerRelabelMasked z533 z16
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z20d : Nat := 0xe7000e
abbrev s69Goal : Nat := sGoal &&& z20d
abbrev s69StockWords : List Nat := projectDAGStock z20d sBase [0, 3, 6, 7, 8, 4]
def z53f : (Nat × List Nat × Nat × Nat) := (z20d, s69StockWords, 5, s69Goal)
def z5a3 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4dee6b16a4a0513d8c3916e40c015 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z503 : Lower z20d s69StockWords s69Goal 5 := by
  apply lowerRelabelMasked z5a3 z16
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1d4 : Nat := 0x1398013
abbrev s70Goal : Nat := sGoal &&& z1d4
abbrev s70StockWords : List Nat := projectDAGStock z1d4 sBase [0, 3, 5, 6, 9, 4]
def z5a8 : (Nat × List Nat × Nat × Nat) := (z1d4, s70StockWords, 5, s70Goal)
def z577 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b4a2e9b5907ad4941f062d68418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4aa : Lower z1d4 s70StockWords s70Goal 5 := by
  apply lowerRelabelMasked z577 z46
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1ef : Nat := 0x19c8320
abbrev s71Goal : Nat := sGoal &&& z1ef
abbrev s71StockWords : List Nat := projectDAGStock z1ef sBase [1, 3, 5, 8, 9, 4]
def z5ac : (Nat × List Nat × Nat × Nat) := (z1ef, s71StockWords, 5, s71Goal)
def z53b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16ac60e9b5927ad473130315e8908105 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4ab : Lower z1ef s71StockWords s71Goal 5 := by
  apply lowerRelabelMasked z53b z46
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1ee : Nat := 0x1a06b40
abbrev s72Goal : Nat := sGoal &&& z1ee
abbrev s72StockWords : List Nat := projectDAGStock z1ee sBase [1, 2, 6, 8, 9, 4]
def z598 : (Nat × List Nat × Nat × Nat) := (z1ee, s72StockWords, 5, s72Goal)
def z5aa (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16a4e51741ed5b1472930315ea908106 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z510 : Lower z1ee s72StockWords s72Goal 5 := by
  apply lowerRelabelMasked z5aa z46
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z3c : Nat := 0x6318c6
abbrev s73Goal : Nat := sGoal &&& z3c
abbrev s73StockWords : List Nat := projectDAGStock z3c sBase [0, 1, 2, 3, 6, 7, 4]
def z546 : (Nat × List Nat × Nat × Nat) := (z3c, s73StockWords, 5, s73Goal)
def zc5 : List (Nat × List Nat × Nat × Nat) := [z563]
def z219 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 16, 2, 7, 21, 22, 6, 6, 6, 6, 6, 6, 1, 11, 12, 17, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def z455 : (Nat × Nat) := (0x0, 0)
def ze5 := unpackWitnesses s73StockWords []
def z229 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z3b9 : (Nat → Nat × Nat) := fun _ => (0,0)
def z54c := dagTraceTags z3c 0 (dagTagBases s73StockWords 0x0 0x0 0) 4 z3b9
def z17e := dagTrace z3c s73StockWords 4 z3b9
def z323 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def zc2 := dagMoves z323
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4b4 : DagMovesOK z3c s73Goal 25 zc2 := dagMovesOfCheck (by decide +kernel)
def z51f := dagCheckNode z3c s73Goal z219 (dagKnownCloses s73Goal zc5) 0 z17e zc2 z229 z455 z54c
def z68 (token : Nat) : Bool :=
  let s := rootState s73StockWords 4 token
  !dagAllowedRoot ze5 s.2.1 || dagLocal z3c s73Goal z219 (dagKnownCloses s73Goal zc5) s ||
  dagRef 0 z17e zc2 z229 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z284 : treeBlock 0 64 z68 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z267 : treeBlock 64 64 z68 = true := by decide +kernel
theorem z1c1 : treeBlock 0 128 z68 = true := (@treeBlock_merge 0 64 64 z68 z284 z267)
theorem z4fb : dagCheckRoots z3c s73Goal z219 (dagKnownCloses s73Goal zc5) ze5 (dagRef 0 z17e zc2 z229 0) s73StockWords 4 = true := z1c1
theorem z404 : treeBlock 0 0 z51f = true := rfl
theorem z514 : Known zc5 := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z33e : Lower z3c s73StockWords s73Goal 5 := by
  apply lowerDag _ _ _ _ z4b4 _ _ _ z514 _ z4fb z404
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s73StockWords; decide +kernel
  · decide +kernel
  · simp only [zc5, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def z20b : Nat := 0xa5294a
abbrev s74Goal : Nat := sGoal &&& z20b
abbrev s74StockWords : List Nat := projectDAGStock z20b sBase [0, 1, 2, 3, 6, 8, 4]
def z560 : (Nat × List Nat × Nat × Nat) := (z20b, s74StockWords, 5, s74Goal)
def z569 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b56f49c56d7b9811a927848a411900 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z47f : Lower z20b s74StockWords s74Goal 5 := by
  apply lowerRelabelMasked z569 z33e
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z39 : Nat := 0xc6318c
abbrev s75Goal : Nat := sGoal &&& z39
abbrev s75StockWords : List Nat := projectDAGStock z39 sBase [0, 1, 2, 3, 7, 8, 4]
def z58e : (Nat × List Nat × Nat × Nat) := (z39, s75StockWords, 6, s75Goal)
def ze6 : List (Nat × List Nat × Nat × Nat) := [z58c, z3c4, z55e]
def z240 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 7, 13, 18, 22, 23, 2, 2, 2, 2, 2, 2, 12, 17, 3, 8, 12, 12, 12, 12, 12, 12, 12, 12], rfl⟩
def z420 : (Nat × Nat) := (0x0, 0)
def zf2 := unpackWitnesses s75StockWords []
def z225 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z3c7 : (Nat → Nat × Nat) := fun _ => (0,0)
def z54e := dagTraceTags z39 0 (dagTagBases s75StockWords 0x0 0x0 0) 5 z3c7
def z16f := dagTrace z39 s75StockWords 5 z3c7
def z316 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def zd6 := dagMoves z316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4d0 : DagMovesOK z39 s75Goal 25 zd6 := dagMovesOfCheck (by decide +kernel)
def z4d8 := dagCheckNode z39 s75Goal z240 (dagKnownCloses s75Goal ze6) 0 z16f zd6 z225 z420 z54e
def z75 (token : Nat) : Bool :=
  let s := rootState s75StockWords 5 token
  !dagAllowedRoot zf2 s.2.1 || dagLocal z39 s75Goal z240 (dagKnownCloses s75Goal ze6) s ||
  dagRef 0 z16f zd6 z225 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z281 : treeBlock 0 64 z75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z258 : treeBlock 64 64 z75 = true := by decide +kernel
theorem z1bf : treeBlock 0 128 z75 = true := (@treeBlock_merge 0 64 64 z75 z281 z258)
theorem z51a : dagCheckRoots z39 s75Goal z240 (dagKnownCloses s75Goal ze6) zf2 (dagRef 0 z16f zd6 z225 0) s75StockWords 5 = true := z1bf
theorem z43b : treeBlock 0 0 z4d8 = true := rfl
theorem z4b7 : Known ze6 := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z4f8) z300) z4b3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z511 : Lower z39 s75StockWords s75Goal 6 := by
  apply lowerDag _ _ _ _ z4d0 _ _ _ z4b7 _ z51a z43b
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s75StockWords; decide +kernel
  · decide +kernel
  · simp only [ze6, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def z40 : Nat := 0x3def
abbrev s76Goal : Nat := sGoal &&& z40
abbrev s76StockWords : List Nat := projectDAGStock z40 sBase [0, 1, 5, 6, 7, 8, 2]
def z3cb : (Nat × List Nat × Nat × Nat) := (z40, s76StockWords, 7, s76Goal)
def zff : List (Nat × List Nat × Nat × Nat) := [z3c1, z3bf, z3ce, z5b9, z2cc, z399, z2c8]
def z23b : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 2, 7, 10, 13, 0, 0, 0, 0, 0, 1, 3, 8, 11, 12, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def z3fe : (Nat × Nat) := (0x6034160d04034060d06028160a0601c10070081c1606040180206040141802040080202018000200, 18)
def zb8 := unpackWitnesses s76StockWords []
def z216 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xa4c00a04009c40098624846010000078800745c1000006c4000000000000594d9304b100000000921500010404 0x426507cc70e814219343f268764d11620203283c638700a0780e0e01c306385c070600811010220203d8a873100d3141803c2c048d49b1992c2cc6455880a1951331e2405440078500e0501c08038158a82310089360f258180a8180e01c38360f6241e8103c8003b 10 4 12 6 1 4
def z3a4 : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x3101c93484ca1c9347cc71c934740a1c07b024d8a92c28c71701c5d8c8a62028ca8a31e280a8a01044078a62a2d880b3142c078b0122c070a07a024d8392c0c0a8362a11880401c0c1e40c38040ec0 i
def z559 := dagTraceTags z40 18 (dagTagBases s76StockWords 0x3f000f00000e1c00700302303f80001f 0x33910312aa281044d140000212a04247 18) 6 z3a4
def z161 := dagTrace z40 s76StockWords 6 z3a4
def z354 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def zec := dagMoves z354
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z50f : DagMovesOK z40 s76Goal 25 zec := dagMovesOfCheck (by decide +kernel)
def z48 := dagCheckNode z40 s76Goal z23b (dagKnownCloses s76Goal zff) 35 z161 zec z216 z3fe z559
def z7d (token : Nat) : Bool :=
  let s := rootState s76StockWords 6 token
  !dagAllowedRoot zb8 s.2.1 || dagLocal z40 s76Goal z23b (dagKnownCloses s76Goal zff) s ||
  dagRef 35 z161 zec z216 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z27b : treeBlock 0 64 z7d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z26d : treeBlock 64 64 z7d = true := by decide +kernel
theorem z1b5 : treeBlock 0 128 z7d = true := (@treeBlock_merge 0 64 64 z7d z27b z26d)
theorem z522 : dagCheckRoots z40 s76Goal z23b (dagKnownCloses s76Goal zff) zb8 (dagRef 35 z161 zec z216 0) s76StockWords 6 = true := z1b5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z413 : treeBlock 0 16 z48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z377 : treeBlock 16 16 z48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z385 : treeBlock 32 3 z48 = true := by decide +kernel
theorem z30d : treeBlock 0 35 z48 = true := (@treeBlock_merge 0 16 19 z48 z413 (@treeBlock_merge 16 16 3 z48 z377 z385))
theorem z464 : treeBlock 0 35 z48 = true := z30d
theorem z507 : Known zff := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z49) z2b5) z1b) zb) z16) z2b) z5a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4d : Lower z40 s76StockWords s76Goal 7 := by
  apply lowerDag _ _ _ _ z50f _ _ _ z507 _ z522 z464
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s76StockWords; decide +kernel
  · decide +kernel
  · simp only [zff, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z1e0 : Nat := 0x77bd
abbrev s77Goal : Nat := sGoal &&& z1e0
abbrev s77StockWords : List Nat := projectDAGStock z1e0 sBase [0, 1, 5, 7, 8, 9, 2]
def z572 : (Nat × List Nat × Nat × Nat) := (z1e0, s77StockWords, 5, s77Goal)
def z2a8 := unpackWitnesses s77StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4e9 : Lower z1e0 s77StockWords s77Goal 5 := by
  apply essentialLift (witnesses := z2a8) (cut := z2e)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s45StockWords) (by decide +kernel)
  · exact z16
  · decide +kernel
def z29e : Nat := 0x7bde
abbrev s78Goal : Nat := sGoal &&& z29e
abbrev s78StockWords : List Nat := projectDAGStock z29e sBase [0, 1, 6, 7, 8, 9, 2]
def z29a := unpackWitnesses s78StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z47c : Lower z29e s78StockWords s78Goal 6 := by
  apply essentialLift (witnesses := z29a) (cut := z31)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s46StockWords) (by decide +kernel)
  · exact z5a
  · decide +kernel
def z1d7 : Nat := 0x39ce7
abbrev s79Goal : Nat := sGoal &&& z1d7
abbrev s79StockWords : List Nat := projectDAGStock z1d7 sBase [0, 1, 2, 5, 6, 7, 3]
def z3c9 : (Nat × List Nat × Nat × Nat) := (z1d7, s79StockWords, 7, s79Goal)
def z59e (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9cd4a2015988f028a388987 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z356 : Lower z1d7 s79StockWords s79Goal 7 := by
  apply lowerRelabelMasked z59e z4d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z42 : Nat := 0x5ad6b
abbrev s80Goal : Nat := sGoal &&& z42
abbrev s80StockWords : List Nat := projectDAGStock z42 sBase [0, 1, 2, 5, 6, 8, 3]
def z548 : (Nat × List Nat × Nat × Nat) := (z42, s80StockWords, 7, s80Goal)
def zba : List (Nat × List Nat × Nat × Nat) := [z58a, z3c6]
def z218 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 6, 13, 16, 18, 0, 0, 0, 0, 0, 1, 11, 3, 8, 15, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def z416 : (Nat × Nat) := (0x0, 0)
def zc9 := unpackWitnesses s80StockWords []
def z250 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z3b2 : (Nat → Nat × Nat) := fun _ => (0,0)
def z593 := dagTraceTags z42 0 (dagTagBases s80StockWords 0x0 0x0 0) 6 z3b2
def z10a := dagTrace z42 s80StockWords 6 z3b2
def z341 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z100 := dagMoves z341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4fa : DagMovesOK z42 s80Goal 25 z100 := dagMovesOfCheck (by decide +kernel)
def z494 := dagCheckNode z42 s80Goal z218 (dagKnownCloses s80Goal zba) 0 z10a z100 z250 z416 z593
def z6a (token : Nat) : Bool :=
  let s := rootState s80StockWords 6 token
  !dagAllowedRoot zc9 s.2.1 || dagLocal z42 s80Goal z218 (dagKnownCloses s80Goal zba) s ||
  dagRef 0 z10a z100 z250 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z286 : treeBlock 0 64 z6a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z26c : treeBlock 64 64 z6a = true := by decide +kernel
theorem z1cd : treeBlock 0 128 z6a = true := (@treeBlock_merge 0 64 64 z6a z286 z26c)
theorem z50a : dagCheckRoots z42 s80Goal z218 (dagKnownCloses s80Goal zba) zc9 (dagRef 0 z10a z100 z250 0) s80StockWords 6 = true := z1cd
theorem z3e8 : treeBlock 0 0 z494 = true := rfl
theorem z4c6 : Known zba := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z23c) z482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2ed : Lower z42 s80StockWords s80Goal 7 := by
  apply lowerDag _ _ _ _ z4fa _ _ _ z4c6 _ z50a z3e8
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s80StockWords; decide +kernel
  · decide +kernel
  · simp only [zba, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z38 : Nat := 0x6b5ad
abbrev s81Goal : Nat := sGoal &&& z38
abbrev s81StockWords : List Nat := projectDAGStock z38 sBase [0, 1, 2, 5, 7, 8, 3]
def z2d3 : (Nat × List Nat × Nat × Nat) := (z38, s81StockWords, 7, s81Goal)
def zc3 : List (Nat × List Nat × Nat × Nat) := [z54f, z538, z3ae, z2bd, z3ce, z2a2, z1eb, z3ac]
def z21e : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 2, 7, 13, 18, 0, 0, 0, 0, 0, 12, 3, 8, 15, 17, 12, 12, 12, 12, 12, 12, 12], rfl⟩
def z44b : (Nat × Nat) := (0x221207848101206034100d07828180a0881c1807078141005, 11)
def zd4 := unpackWitnesses s81StockWords []
def z24f : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xa40000844 0x1480904f87d0b605c 6 3 7 3 1 3
def z3b4 : (Nat → Nat × Nat) := fun i => decodeNode 3 10 0x217e0e8360206e0 i
def z583 := dagTraceTags z38 11 (dagTagBases s81StockWords 0x1c03e000c0663c007800 0x18a8a0c9c444250a0800 11) 6 z3b4
def z126 := dagTrace z38 s81StockWords 6 z3b4
def z334 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def zf9 := dagMoves z334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4e5 : DagMovesOK z38 s81Goal 25 zf9 := dagMovesOfCheck (by decide +kernel)
def z32c := dagCheckNode z38 s81Goal z21e (dagKnownCloses s81Goal zc3) 6 z126 zf9 z24f z44b z583
def z72 (token : Nat) : Bool :=
  let s := rootState s81StockWords 6 token
  !dagAllowedRoot zd4 s.2.1 || dagLocal z38 s81Goal z21e (dagKnownCloses s81Goal zc3) s ||
  dagRef 6 z126 zf9 z24f 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z280 : treeBlock 0 64 z72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z213 : treeBlock 64 64 z72 = true := by decide +kernel
theorem z1cb : treeBlock 0 128 z72 = true := (@treeBlock_merge 0 64 64 z72 z280 z213)
theorem z498 : dagCheckRoots z38 s81Goal z21e (dagKnownCloses s81Goal zc3) zd4 (dagRef 6 z126 zf9 z24f 0) s81StockWords 6 = true := z1cb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z457 : treeBlock 0 6 z32c = true := by decide +kernel
theorem z450 : treeBlock 0 6 z32c = true := z457
theorem z4bd : Known zc3 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z338) z101) z25e) z16) z5c) z33b) z4f7) z4bb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zeb : Lower z38 s81StockWords s81Goal 7 := by
  apply lowerDag _ _ _ _ z4e5 _ _ _ z4bd _ z498 z450
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s81StockWords; decide +kernel
  · decide +kernel
  · simp only [zc3, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z41 : Nat := 0x739ce
abbrev s82Goal : Nat := sGoal &&& z41
abbrev s82StockWords : List Nat := projectDAGStock z41 sBase [0, 1, 2, 6, 7, 8, 3]
def z3d5 : (Nat × List Nat × Nat × Nat) := (z41, s82StockWords, 8, s82Goal)
def zf1 : List (Nat × List Nat × Nat × Nat) := [z3c1, z3a8, z582, z57f, z2bd, z375, z3ba, z3cc, z1eb, z3b7, z3b0, z3ca, z3a1, z2c8, z38f, z5b6]
def z23a : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 2, 7, 13, 16, 18, 6, 6, 6, 6, 6, 6, 1, 11, 12, 3, 8, 17, 1, 1, 1, 1, 1, 1], rfl⟩
def z44e : (Nat × Nat) := (0x221206048161204048061200848221006040161004040061000840180d05834100d01834020d0881c18070581c10070181c0207088181806058181006018180206088081802058081002018080202, 35)
def zbb := unpackWitnesses s82StockWords []
def z26b : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xb610000b48ed01b28ec810000000b186c03af840000002b640002b410002b21ab0e94ca484000a19a841a08678500000009d0800000000009b8c0009b0660692ae462900e3e18d900008d040008c862478884000870e1a186040008584000839000083040007f9dfc10001fa17d89d700001cc500000000001c440001c2170040000001bc26aa5a6269040006695962648800064040000001884610982100017a400000005d8974100017215b880005b056a10000000000168100015e550b94014f093824d840004c0c000000000000000000000000489d128430d0a142050420000000000102100010013f08fa100000003e040003c10e083784dc13494d010000c8400000003108c2100000000000bc30000b0627a49a2000098100000002508000000000023107c81e0800000007611c0c6e100006c11a08661000000019045c4132000012084611104000000000000003c4000000000003630a1c014 0x63ca070d90382651b831c62e206f0cd16a038bf02861ca06eccd17c068bf01c5fb1a30650180650be01cdb18e2f310176c80ba334db98e2d80716c050b89405b99a2d40a389e99c6c4ce14a66e59037ac69b4628631a0310cd184650bd0405c81a2d00a152038b1c38a84962018aaa4c527d6205600f2a00714e050aec38244961f18815603ca601c566202ae5014f258426205298a294cd15326a4192c5431aa998d2aac40a431459620ac31008f870af94156ca05624b0fec55596293db102a8079460399431c4c01467f1011a0688901cc51946764b13ac419b32a4d80f2758d1372689f9354f49a1b24b138c418b32a4b81526807b260219231c4c01425c073226389331c4999a6458831e652913144780f23c0412b25894635b8310248c79206388e02a4680f228071152688bc404480e6831073388075c38d0ca0dce4d8e726b7592cc431b6598ab18c50a133650195264ca12c06c8c0344401521b0e1012594e62a3eb14d458810925a8392c41315d3d881018807c62a3eca01f19010b26a819343fc9691a4b0fcc6a7b62bab3151118a6aec4072634308141a8ca0ef8716992c38b151b4ca8ce05470628361945818a0d26505e01c394a01c5900e0c505d01cb031a18c070cc0386d640363141940a0b80386a64034b1a198070cc668676403281418cc70bc6505e63430c9a9824b0bec405d32a2e0151e7106e9870789413b4a01d64d8e926a7392c37b1b1b98a8d666c6832a3201b1880a8b6050520282a98e1400a0a203c4f01c2700f154caa7c6504d02a29c96149880a263c5031d2798e138c509a0245992da2c961618acaec55496292b310150c7898054486292180f0fc0707c0384201c244a0104070846504263421c9a904ca87a63a3d6341fb148f98807863e3b3142549a9264b08ec564662a22b149118808003c3a01c1718e0b4c706f8701992c133100c8c78566382a31c03e1c0d24b046c403131e191a00c4cd0586502d92c0b3100b0c50098701792c17b100b8cd8566682a32a067a20730e04f258386421b3200d58d866c683032a149940998d046c50266291249608d8d80d2582162b1031087d88017870279370d49b0264d43725825636113150798a032c68173280b18e0658a42a63c1031c0b194058ca02ec6c1533608994044c74072581362b09310040ca8158701c9370dc9b0364d435258186360a19503cca00ec68043280331400cca0118700762903314008c7808c6c036340119b0370e01926e0b9360549a8264b00ac6c0132a5983fe881fa500faa207b4383bde81da3a0ea7a073ad037ce41ba000db4b06b2d02f92c17a1c0ba3905b1401f8740dc1c05e0001f 14 5 12 8 1 5
def z3c0 : (Nat → Nat × Nat) := fun i => decodeNode 8 20 0x940c7340b4c40c5334b4940c3328b4940be328be634bf01cbe040b4c40ba640ba334ba034b4940b5334b5028b6028b5028b407f00c41a3c38b1c40a3941a3c38ae940a3c40ab940ab01ea3935a4635a492ca7634a4334a5314a401ca307b003368832a889359a9349a6349d6209a9349b01e9a328880289701c970368892c8d6358d3349331e8d3149131c8d0108f02a8d01e8d03488c40899348a01c8902a8807700c38869357b92d8292c8262b829347bc408092d7b6357b9407c6407c62b7b07300c415b9415bc38779405b9365b9355b92c5b9407064070628706365b62a5b6406c6286c3365b640696346932a5b6406533466028650365b31c6302a5b9355c92c5c6205c6345e32a5c02a5c0285b05f0092d4c62b4c62a4c6204c32a5531e4c92c4d6204d31e4d31d4d31c4d3144d0124d02a4c05e009353a92c3a9404862b3a62a3a6293a6203a935416344232a4101e3a6293b6203b6343d31f3b3143b01c3a05b0064229c3837640296362992c3463429340313343132a296202a3362a92c2c3142c3342a32a2a3282903f009371e629266361e92c236362362a1e62b1f6211f6201f6281e037009370f9360f92c0f629196360f63615328163361532a0f62b106201031d1132a103280f02f00c380193701936019350192c01c380662906628066360163602634023360232a0101f00 i
def z589 := dagTraceTags z41 35 (dagTagBases s82StockWords 0x1ffe000003f03e000000003f03f03f001f80001f000000001ffe000000003f 0x1040082080618c30c3618430c30249492492c31861860410820820618c30c3 35) 7 z3c0
def z116 := dagTrace z41 s82StockWords 7 z3c0
def z2f8 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab499d067b8430a931940a463560 5 i.val)
def z1a7 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab499d067b8430a931940a463560 5 i.val)
def z30a : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1f8c631, 0), (0x108, 9), (0x42, 10), (0x84, 11)], [(0x21000, 9), (0x10800, 10), (0x42000, 11)])], z2f8, z1a7)]
def zd9 := dagMoves z30a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4c0 : DagMovesOK z41 s82Goal 25 zd9 := dagMovesOfCheck (by decide +kernel)
def z1 := dagCheckNode z41 s82Goal z23a (dagKnownCloses s82Goal zf1) 200 z116 zd9 z26b z44e z589
def z6e (token : Nat) : Bool :=
  let s := rootState s82StockWords 7 token
  !dagAllowedRoot zbb s.2.1 || dagLocal z41 s82Goal z23a (dagKnownCloses s82Goal zf1) s ||
  dagRef 200 z116 zd9 z26b 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z27c : treeBlock 0 64 z6e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z248 : treeBlock 64 64 z6e = true := by decide +kernel
theorem z1c6 : treeBlock 0 128 z6e = true := (@treeBlock_merge 0 64 64 z6e z27c z248)
theorem z4b2 : dagCheckRoots z41 s82Goal z23a (dagKnownCloses s82Goal zf1) zbb (dagRef 200 z116 zd9 z26b 0) s82StockWords 7 = true := z1c6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3f6 : treeBlock 0 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z35e : treeBlock 16 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z381 : treeBlock 32 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z36b : treeBlock 48 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z370 : treeBlock 64 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z39e : treeBlock 80 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z386 : treeBlock 96 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z32e : treeBlock 112 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z309 : treeBlock 128 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2e2 : treeBlock 144 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z348 : treeBlock 160 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z335 : treeBlock 176 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z31f : treeBlock 192 8 z1 = true := by decide +kernel
theorem z31a : treeBlock 0 200 z1 = true := (@treeBlock_merge 0 96 104 z1 (@treeBlock_merge 0 48 48 z1 (@treeBlock_merge 0 16 32 z1 z3f6 (@treeBlock_merge 16 16 16 z1 z35e z381)) (@treeBlock_merge 48 16 32 z1 z36b (@treeBlock_merge 64 16 16 z1 z370 z39e))) (@treeBlock_merge 96 48 56 z1 (@treeBlock_merge 96 16 32 z1 z386 (@treeBlock_merge 112 16 16 z1 z32e z309)) (@treeBlock_merge 144 32 24 z1 (@treeBlock_merge 144 16 16 z1 z2e2 z348) (@treeBlock_merge 176 16 8 z1 z335 z31f))))
theorem z3e3 : treeBlock 0 200 z1 = true := z31a
theorem z50e : Known zf1 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z596) z2ae) z49) z2fa) z31d) z302) z2ea) z101) z331) z340) z2cd) z5c) z4a3) z4ba) z321) z5a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z226 : Lower z41 s82StockWords s82Goal 8 := by
  apply lowerDag _ _ _ _ z4c0 _ _ _ z50e _ z4b2 z3e3
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s82StockWords; decide +kernel
  · decide +kernel
  · simp only [zf1, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z1f7 : Nat := 0x781ef
abbrev s83Goal : Nat := sGoal &&& z1f7
abbrev s83StockWords : List Nat := projectDAGStock z1f7 sBase [0, 1, 5, 6, 7, 8, 3]
def z3d2 : (Nat × List Nat × Nat × Nat) := (z1f7, s83StockWords, 7, s83Goal)
def z57e (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c86e4360161971128e978085 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2e7 : Lower z1f7 s83StockWords s83Goal 7 := by
  apply lowerRelabelMasked z57e zeb
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def ze4 : Nat := 0x7bc0f
abbrev s84Goal : Nat := sGoal &&& ze4
abbrev s84StockWords : List Nat := projectDAGStock ze4 sBase [0, 2, 5, 6, 7, 8, 3]
def z55b : (Nat × List Nat × Nat × Nat) := (ze4, s84StockWords, 8, s84Goal)
def z5a5 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c86d726015a0ef028c588984 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z350 : Lower ze4 s84StockWords s84Goal 8 := by
  apply lowerRelabelMasked z5a5 z226
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1e6 : Nat := 0x7bde0
abbrev s85Goal : Nat := sGoal &&& z1e6
abbrev s85StockWords : List Nat := projectDAGStock z1e6 sBase [1, 2, 5, 6, 7, 8, 3]
def z55d : (Nat × List Nat × Nat × Nat) := (z1e6, s85StockWords, 7, s85Goal)
def z5b1 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9cd426045986f128a188187 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4da : Lower z1e6 s85StockWords s85Goal 7 := by
  apply lowerRelabelMasked z5b1 z2ed
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z2da : Nat := 0x9ce73
abbrev s86Goal : Nat := sGoal &&& z2da
abbrev s86StockWords : List Nat := projectDAGStock z2da sBase [0, 1, 2, 5, 6, 9, 3]
def z2a1 := unpackWitnesses s86StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z521 : Lower z2da s86StockWords s86Goal 5 := by
  apply essentialLift (witnesses := z2a1) (cut := zc8)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s60StockWords) (by decide +kernel)
  · exact z241
  · decide +kernel
def z3d : Nat := 0xb82f7
abbrev s87Goal : Nat := sGoal &&& z3d
abbrev s87StockWords : List Nat := projectDAGStock z3d sBase [0, 1, 5, 6, 7, 9, 3]
def z58b : (Nat × List Nat × Nat × Nat) := (z3d, s87StockWords, 6, s87Goal)
def zbe : List (Nat × List Nat × Nat × Nat) := [z565, z2b9, z3d8]
def z236 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 2, 7, 16, 0, 0, 0, 0, 0, 0, 1, 4, 9, 15, 17, 19, 1, 1, 1, 1, 1, 1], rfl⟩
def z42f : (Nat × Nat) := (0x0, 0)
def zfd := unpackWitnesses s87StockWords []
def z231 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z3b5 : (Nat → Nat × Nat) := fun _ => (0,0)
def z544 := dagTraceTags z3d 0 (dagTagBases s87StockWords 0x0 0x0 0) 5 z3b5
def z15e := dagTrace z3d s87StockWords 5 z3b5
def z333 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def ze2 := dagMoves z333
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4de : DagMovesOK z3d s87Goal 25 ze2 := dagMovesOfCheck (by decide +kernel)
def z4fe := dagCheckNode z3d s87Goal z236 (dagKnownCloses s87Goal zbe) 0 z15e ze2 z231 z42f z544
def z6f (token : Nat) : Bool :=
  let s := rootState s87StockWords 5 token
  !dagAllowedRoot zfd s.2.1 || dagLocal z3d s87Goal z236 (dagKnownCloses s87Goal zbe) s ||
  dagRef 0 z15e ze2 z231 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z288 : treeBlock 0 64 z6f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z238 : treeBlock 64 64 z6f = true := by decide +kernel
theorem z1b8 : treeBlock 0 128 z6f = true := (@treeBlock_merge 0 64 64 z6f z288 z238)
theorem z500 : dagCheckRoots z3d s87Goal z236 (dagKnownCloses s87Goal zbe) zfd (dagRef 0 z15e ze2 z231 0) s87StockWords 5 = true := z1b8
theorem z400 : treeBlock 0 0 z4fe = true := rfl
theorem z4e2 : Known zbe := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z329) z46) z518
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z26a : Lower z3d s87StockWords s87Goal 6 := by
  apply lowerDag _ _ _ _ z4de _ _ _ z4e2 _ z500 z400
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s87StockWords; decide +kernel
  · decide +kernel
  · simp only [zbe, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def z1e2 : Nat := 0xbdc17
abbrev s88Goal : Nat := sGoal &&& z1e2
abbrev s88StockWords : List Nat := projectDAGStock z1e2 sBase [0, 2, 5, 6, 7, 9, 3]
def z5a0 : (Nat × List Nat × Nat × Nat) := (z1e2, s88StockWords, 6, s88Goal)
def z567 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4935283ce0f89881008ae5a983 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4cb : Lower z1e2 s88StockWords s88Goal 6 := by
  apply lowerRelabelMasked z567 z47c
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z3a : Nat := 0xbdee0
abbrev s89Goal : Nat := sGoal &&& z3a
abbrev s89StockWords : List Nat := projectDAGStock z3a sBase [1, 2, 5, 6, 7, 9, 3]
def z3bb : (Nat × List Nat × Nat × Nat) := (z3a, s89StockWords, 6, s89Goal)
def zf6 : List (Nat × List Nat × Nat × Nat) := [z3a2]
def z253 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 6, 7, 16, 5, 5, 5, 5, 5, 5, 5, 11, 12, 9, 14, 15, 17, 19, 11, 11, 11, 11, 11], rfl⟩
def z408 : (Nat × Nat) := (0x2610088401e10058401e0a07028180a0981c1807060181e05, 11)
def zb2 := unpackWitnesses s89StockWords []
def z25b : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x799015383 0xd9345028201c202833341028406e806d002f 6 2 12 3 1 2
def z3d0 : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0x28a370cd08508282178 i
def z595 := dagTraceTags z3a 11 (dagTagBases s89StockWords 0x1e000000cf041c43800f 0x1d26142161005045b000 11) 5 z3d0
def z115 := dagTrace z3a s89StockWords 5 z3d0
def z34c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47498a5cdb17c128394c418820 5 i.val)
def z1cf (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47498a5cdb17c128394c418820 5 i.val)
def z358 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1f4239f, 0), (0x20, 1), (0x800, 4), (0x5000, 5), (0x400, 6)], [(0x40, 1), (0x8000, 4), (0xa0000, 5), (0x10000, 6)])], z34c, z1cf)]
def z102 := dagMoves z358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z51b : DagMovesOK z3a s89Goal 25 z102 := dagMovesOfCheck (by decide +kernel)
def z357 := dagCheckNode z3a s89Goal z253 (dagKnownCloses s89Goal zf6) 6 z115 z102 z25b z408 z595
def z79 (token : Nat) : Bool :=
  let s := rootState s89StockWords 5 token
  !dagAllowedRoot zb2 s.2.1 || dagLocal z3a s89Goal z253 (dagKnownCloses s89Goal zf6) s ||
  dagRef 6 z115 z102 z25b 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z279 : treeBlock 0 64 z79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z25c : treeBlock 64 64 z79 = true := by decide +kernel
theorem z1b7 : treeBlock 0 128 z79 = true := (@treeBlock_merge 0 64 64 z79 z279 z25c)
theorem z527 : dagCheckRoots z3a s89Goal z253 (dagKnownCloses s89Goal zf6) zb2 (dagRef 6 z115 z102 z25b 0) s89StockWords 5 = true := z1b7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3df : treeBlock 0 6 z357 = true := by decide +kernel
theorem z406 : treeBlock 0 6 z357 = true := z3df
theorem z52a : Known zf6 := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z222 : Lower z3a s89StockWords s89Goal 6 := by
  apply lowerDag _ _ _ _ z51b _ _ _ z52a _ z527 z406
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s89StockWords; decide +kernel
  · decide +kernel
  · simp only [zf6, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def z20a : Nat := 0xce739
abbrev s90Goal : Nat := sGoal &&& z20a
abbrev s90StockWords : List Nat := projectDAGStock z20a sBase [0, 1, 2, 5, 8, 9, 3]
def z54a : (Nat × List Nat × Nat × Nat) := (z20a, s90StockWords, 5, s90Goal)
def z579 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c6127a58b415c73354410460 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z506 : Lower z20a s90StockWords s90Goal 5 := by
  apply lowerRelabelMasked z579 z521
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z43 : Nat := 0xd837b
abbrev s91Goal : Nat := sGoal &&& z43
abbrev s91StockWords : List Nat := projectDAGStock z43 sBase [0, 1, 5, 6, 8, 9, 3]
def z53a : (Nat × List Nat × Nat × Nat) := (z43, s91StockWords, 7, s91Goal)
def zc7 : List (Nat × List Nat × Nat × Nat) := [z2b2, z2b9, z2c2, z2a2, z2ca]
def z262 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 16, 18, 0, 0, 0, 0, 0, 0, 0, 1, 3, 8, 4, 9, 15, 19, 1, 1, 1, 1, 1], rfl⟩
def z3e7 : (Nat × Nat) := (0x2612078481012018482610078400210048181006018180206078141205040140605008141e00020000200, 19)
def zee := unpackWitnesses s91StockWords []
def z261 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x9660025080092200240c440010c610c1100000000000000f140031b5e400170ad1582ac4002a1000000000000000011b8004420000015d0000000014100000091000222000808001e200025804 0x1a9943302862038d4cd1999a313346cc80d0cd1901a30028500389c071300e0592c52c40a0c5138152600809870b98a56b102c33656628400d8081aaa0294a05090048e0042162832050858d0b80e1601c2a0384c0701c961a6203265260c78b98a1602a2a0104c0a0161c2263540c527d880f19b1d3143806c240d4d814940282403a440488004050100e0500c040381a05034060683a4d46c960c6201666a28ca8498a080350c052100481008810085e0be8c178782e8001f 11 4 12 6 1 4
def z3a9 : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x19030334d4cd30334cc0d30334c40a3005f018a6462090cda4314900a6462098c52602a9802260289004a405e018d50634858a5062040cd90314400d9002941881532954c795314540a95008540a100284c075001240021005d024d4192c05880133504ca81314040d410341c0a410341404810340c04410080407c0 i
def z56f := dagTraceTags z43 19 (dagTagBases s91StockWords 0x1fc0000000780000fe00003fc07fc00007 0x198212242118630022128821086300931b 19) 6 z3a9
def z197 := dagTrace z43 s91StockWords 6 z3a9
def z2ec : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def zce := dagMoves z2ec
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z508 : DagMovesOK z43 s91Goal 25 zce := dagMovesOfCheck (by decide +kernel)
def z34 := dagCheckNode z43 s91Goal z262 (dagKnownCloses s91Goal zc7) 55 z197 zce z261 z3e7 z56f
def z7f (token : Nat) : Bool :=
  let s := rootState s91StockWords 6 token
  !dagAllowedRoot zee s.2.1 || dagLocal z43 s91Goal z262 (dagKnownCloses s91Goal zc7) s ||
  dagRef 55 z197 zce z261 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z27e : treeBlock 0 64 z7f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z252 : treeBlock 64 64 z7f = true := by decide +kernel
theorem z1bd : treeBlock 0 128 z7f = true := (@treeBlock_merge 0 64 64 z7f z27e z252)
theorem z490 : dagCheckRoots z43 s91Goal z262 (dagKnownCloses s91Goal zc7) zee (dagRef 55 z197 zce z261 0) s91StockWords 6 = true := z1bd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z46e : treeBlock 0 16 z34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z37a : treeBlock 16 16 z34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z371 : treeBlock 32 16 z34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z35f : treeBlock 48 7 z34 = true := by decide +kernel
theorem z352 : treeBlock 0 55 z34 = true := (@treeBlock_merge 0 32 23 z34 (@treeBlock_merge 0 16 16 z34 z46e z37a) (@treeBlock_merge 32 16 7 z34 z371 z35f))
theorem z41e : treeBlock 0 55 z34 = true := z352
theorem z4b9 : Known zc7 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z25f) z25e) z21f) z46) z44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z256 : Lower z43 s91StockWords s91Goal 7 := by
  apply lowerDag _ _ _ _ z508 _ _ _ z4b9 _ z490 z41e
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s91StockWords; decide +kernel
  · decide +kernel
  · simp only [zc7, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z1f4 : Nat := 0xe739c
abbrev s92Goal : Nat := sGoal &&& z1f4
abbrev s92StockWords : List Nat := projectDAGStock z1f4 sBase [0, 1, 2, 7, 8, 9, 3]
def z55c : (Nat × List Nat × Nat × Nat) := (z1f4, s92StockWords, 5, s92Goal)
def z297 := unpackWitnesses s92StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z483 : Lower z1f4 s92StockWords s92Goal 5 := by
  apply essentialLift (witnesses := z297) (cut := z30)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s35StockWords) (by decide +kernel)
  · exact z5c
  · decide +kernel
def z37 : Nat := 0xe83bd
abbrev s93Goal : Nat := sGoal &&& z37
abbrev s93StockWords : List Nat := projectDAGStock z37 sBase [0, 1, 5, 7, 8, 9, 3]
def z571 : (Nat × List Nat × Nat × Nat) := (z37, s93StockWords, 5, s93Goal)
def zb9 : List (Nat × List Nat × Nat × Nat) := [z3ac, z2ca, z3bc]
def z21d : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 2, 7, 18, 0, 0, 0, 0, 0, 0, 0, 3, 8, 4, 9, 15, 17, 19, 3, 3, 3, 3, 3], rfl⟩
def z43a : (Nat × Nat) := (0x0, 0)
def ze3 := unpackWitnesses s93StockWords []
def z24b : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z3b1 : (Nat → Nat × Nat) := fun _ => (0,0)
def z537 := dagTraceTags z37 0 (dagTagBases s93StockWords 0x0 0x0 0) 4 z3b1
def z134 := dagTrace z37 s93StockWords 4 z3b1
def z305 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def zd0 := dagMoves z305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z476 : DagMovesOK z37 s93Goal 25 zd0 := dagMovesOfCheck (by decide +kernel)
def z4c9 := dagCheckNode z37 s93Goal z21d (dagKnownCloses s93Goal zb9) 0 z134 zd0 z24b z43a z537
def z6c (token : Nat) : Bool :=
  let s := rootState s93StockWords 4 token
  !dagAllowedRoot ze3 s.2.1 || dagLocal z37 s93Goal z21d (dagKnownCloses s93Goal zb9) s ||
  dagRef 0 z134 zd0 z24b 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z274 : treeBlock 0 64 z6c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z23d : treeBlock 64 64 z6c = true := by decide +kernel
theorem z1a9 : treeBlock 0 128 z6c = true := (@treeBlock_merge 0 64 64 z6c z274 z23d)
theorem z4a4 : dagCheckRoots z37 s93Goal z21d (dagKnownCloses s93Goal zb9) ze3 (dagRef 0 z134 zd0 z24b 0) s93StockWords 4 = true := z1a9
theorem z471 : treeBlock 0 0 z4c9 = true := rfl
theorem z49e : Known zb9 := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z2f0) z25f) z338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4ff : Lower z37 s93StockWords s93Goal 5 := by
  apply lowerDag _ _ _ _ z476 _ _ _ z49e _ z4a4 z471
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s93StockWords; decide +kernel
  · decide +kernel
  · simp only [zb9, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def z1ff : Nat := 0xef41d
abbrev s94Goal : Nat := sGoal &&& z1ff
abbrev s94StockWords : List Nat := projectDAGStock z1ff sBase [0, 2, 5, 7, 8, 9, 3]
def z5a2 : (Nat × List Nat × Nat × Nat) := (z1ff, s94StockWords, 7, s94Goal)
def z556 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab420a001ad28399cc2a9b3885f2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4c8 : Lower z1ff s94StockWords s94Goal 7 := by
  apply lowerRelabelMasked z556 z256
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1e1 : Nat := 0xef7a0
abbrev s95Goal : Nat := sGoal &&& z1e1
abbrev s95StockWords : List Nat := projectDAGStock z1e1 sBase [1, 2, 5, 7, 8, 9, 3]
def z57d : (Nat × List Nat × Nat × Nat) := (z1e1, s95StockWords, 7, s95Goal)
def z536 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab449e0542cc4189cc0a9b3881f2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4e0 : Lower z1e1 s95StockWords s95Goal 7 := by
  apply lowerRelabelMasked z536 z256
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1d1 : Nat := 0x7380e7
abbrev s96Goal : Nat := sGoal &&& z1d1
abbrev s96StockWords : List Nat := projectDAGStock z1d1 sBase [0, 1, 3, 5, 6, 7, 4]
def z3a6 : (Nat × List Nat × Nat × Nat) := (z1d1, s96StockWords, 5, s96Goal)
def z2b6 := unpackWitnesses s96StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z33f : Lower z1d1 s96StockWords s96Goal 5 := by
  apply essentialLift (witnesses := z2b6) (cut := zc4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s64StockWords) (by decide +kernel)
  · exact z255
  · decide +kernel
def zae : Nat := 0x739c07
abbrev s97Goal : Nat := sGoal &&& zae
abbrev s97StockWords : List Nat := projectDAGStock zae sBase [0, 2, 3, 5, 6, 7, 4]
def z581 : (Nat × List Nat × Nat × Nat) := (zae, s97StockWords, 7, s97Goal)
def z542 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bce4e6a507316015d48f02a8388996 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z32b : Lower zae s97StockWords s97Goal 7 := by
  apply lowerRelabelMasked z542 z4d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z3f : Nat := 0xb5816b
abbrev s98Goal : Nat := sGoal &&& z3f
abbrev s98StockWords : List Nat := projectDAGStock z3f sBase [0, 1, 3, 5, 6, 8, 4]
def z2b4 : (Nat × List Nat × Nat × Nat) := (z3f, s98StockWords, 7, s98Goal)
def zb3 : List (Nat × List Nat × Nat × Nat) := [z2b2, z3be, z5ab, z3d6, z2a6, z3af, z587, z3cf, z578]
def z232 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 16, 18, 20, 21, 23, 0, 0, 0, 0, 15, 1, 3, 8, 15, 15, 15, 15, 15, 15, 15, 15], rfl⟩
def z436 : (Nat × Nat) := (0x405c0617008541e14008501e12040480612008481e10040401e06040180206078141005008141e00018000200, 20)
def ze7 := unpackWitnesses s98StockWords []
def z25a : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x2c9581ae2002b0800aa2000005329ad304004b192520638c16802f89e8800764e0c00000000d100033100000190ab7000a49408004e294800000464884002113e456800000246000888002023886880018228823004 0xdcc71a80e3401c72650e4c61b99a3533468650f1901db1a3a62470668d8ca198143031c60628c588179942432846638b24b1318f2131c3003c5004488042031c54c687cca0f18e276242e02098cd0f98c1601c46c4088c64e8091000840650740a12194a13283e63478c50d0149c01e1e01068ca09808170102e05060cd0b00e146342606840040800e113281e038b58d55b1a2962650c4094ca8d994190352a0544804470040b92c0c63c100784b1a030100c668080701808030280866808070631a8a63410c4c1d88029950102a6407eb80dc68178001f 11 4 12 6 1 4
def z3ab : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x19033634cd8933318e4cd33334dcca33334d0ca34028cc0fc0620bcc530328bc0dc06353a4b2c634398d2a62639880e6249ccd2632a38ca5c62088c66232870ca2031a70c51c02874079c32838ca1a03538cd160285c071602a398d130344c044e3283c071001c3c020e02f018d4192c2d8d0163425898162004cd0632a04cd020280c070202a0407c0 i
def z540 := dagTraceTags z3f 20 (dagTagBases s98StockWords 0xf8000c7800207c01803f07e00001f800007 0xc3292288491452414524822906984b 20) 6 z3ab
def z114 := dagTrace z3f s98StockWords 6 z3ab
def z315 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def zcd := dagMoves z315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4ee : DagMovesOK z3f s98Goal 25 zcd := dagMovesOfCheck (by decide +kernel)
def z32 := dagCheckNode z3f s98Goal z232 (dagKnownCloses s98Goal zb3) 61 z114 zcd z25a z436 z540
def z71 (token : Nat) : Bool :=
  let s := rootState s98StockWords 6 token
  !dagAllowedRoot ze7 s.2.1 || dagLocal z3f s98Goal z232 (dagKnownCloses s98Goal zb3) s ||
  dagRef 61 z114 zcd z25a 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z276 : treeBlock 0 64 z71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z259 : treeBlock 64 64 z71 = true := by decide +kernel
theorem z1a5 : treeBlock 0 128 z71 = true := (@treeBlock_merge 0 64 64 z71 z276 z259)
theorem z517 : dagCheckRoots z3f s98Goal z232 (dagKnownCloses s98Goal zb3) ze7 (dagRef 61 z114 zcd z25a 0) s98StockWords 6 = true := z1a5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z448 : treeBlock 0 16 z32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z379 : treeBlock 16 16 z32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z369 : treeBlock 32 16 z32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z37f : treeBlock 48 13 z32 = true := by decide +kernel
theorem z2f7 : treeBlock 0 61 z32 = true := (@treeBlock_merge 0 32 29 z32 (@treeBlock_merge 0 16 16 z32 z448 z379) (@treeBlock_merge 32 16 13 z32 z369 z37f))
theorem z414 : treeBlock 0 61 z32 = true := z2f7
theorem z4ec : Known zb3 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z2ef) z2de) z4a8) z214) z23e) z2e0) z48a) z34a) z44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z45 : Lower z3f s98StockWords s98Goal 7 := by
  apply lowerDag _ _ _ _ z4ee _ _ _ z4ec _ z517 z414
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s98StockWords; decide +kernel
  · decide +kernel
  · simp only [zb3, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z1e9 : Nat := 0xb5ac0b
abbrev s99Goal : Nat := sGoal &&& z1e9
abbrev s99StockWords : List Nat := projectDAGStock z1e9 sBase [0, 2, 3, 5, 6, 8, 4]
def z3d9 : (Nat × List Nat × Nat × Nat) := (z1e9, s99StockWords, 7, s99Goal)
def z534 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18adaf49c2327b98941ccb2b54408860 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z30b : Lower z1e9 s99StockWords s99Goal 7 := by
  apply lowerRelabelMasked z534 z45
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zdb : Nat := 0xb5ad60
abbrev s100Goal : Nat := sGoal &&& zdb
abbrev s100StockWords : List Nat := projectDAGStock zdb sBase [1, 2, 3, 5, 6, 8, 4]
def z4ca : (Nat × List Nat × Nat × Nat) := (zdb, s100StockWords, 6, s100Goal)
def z275 := unpackWitnesses s100StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z41d : Lower zdb s100StockWords s100Goal 6 := by
  apply essentialLift (witnesses := z275) (cut := z33)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s52StockWords) (by decide +kernel)
  · exact z23c
  · decide +kernel
def z224 : Nat := 0xd035ad
abbrev s101Goal : Nat := sGoal &&& z224
abbrev s101StockWords : List Nat := projectDAGStock z224 sBase [0, 1, 2, 5, 7, 8, 4]
def z27a := unpackWitnesses s101StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z446 : Lower z224 s101StockWords s101Goal 5 := by
  apply essentialLift (witnesses := z27a) (cut := z2e)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s45StockWords) (by decide +kernel)
  · exact z16
  · decide +kernel
def zbd : Nat := 0xd681ad
abbrev s102Goal : Nat := sGoal &&& zbd
abbrev s102StockWords : List Nat := projectDAGStock zbd sBase [0, 1, 3, 5, 7, 8, 4]
def z4c5 : (Nat × List Nat × Nat × Nat) := (zbd, s102StockWords, 5, s102Goal)
def z26e := unpackWitnesses s102StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z468 : Lower zbd s102StockWords s102Goal 5 := by
  apply essentialLift (witnesses := z26e) (cut := zc1)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s67StockWords) (by decide +kernel)
  · exact z30e
  · decide +kernel
def zc0 : Nat := 0xd6b40d
abbrev s103Goal : Nat := sGoal &&& zc0
abbrev s103StockWords : List Nat := projectDAGStock zc0 sBase [0, 2, 3, 5, 7, 8, 4]
def z32a : (Nat × List Nat × Nat × Nat) := (zc0, s103StockWords, 7, s103Goal)
def z4f1 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b569798a001b96941ccc2a9a4885f2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z292 : Lower zc0 s103StockWords s103Goal 7 := by
  apply lowerRelabelMasked z4f1 z45
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zea : Nat := 0xd6b5a0
abbrev s104Goal : Nat := sGoal &&& zea
abbrev s104StockWords : List Nat := projectDAGStock zea sBase [1, 2, 3, 5, 7, 8, 4]
def z30f : (Nat × List Nat × Nat × Nat) := (zea, s104StockWords, 7, s104Goal)
def z47e (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b569799e05439693106c129a1881f2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z28e : Lower zea s104StockWords s104Goal 7 := by
  apply lowerRelabelMasked z47e z45
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zfe : Nat := 0xe039ce
abbrev s105Goal : Nat := sGoal &&& zfe
abbrev s105StockWords : List Nat := projectDAGStock zfe sBase [0, 1, 2, 6, 7, 8, 4]
def z2fb : (Nat × List Nat × Nat × Nat) := (zfe, s105StockWords, 7, s105Goal)
def z524 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4e5183dca495a81dc8c38ac059835 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z28d : Lower zfe s105StockWords s105Goal 7 := by
  apply lowerRelabelMasked z524 z4d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def ze8 : Nat := 0xe701ce
abbrev s106Goal : Nat := sGoal &&& ze8
abbrev s106StockWords : List Nat := projectDAGStock ze8 sBase [0, 1, 3, 6, 7, 8, 4]
def z242 : (Nat × List Nat × Nat × Nat) := (ze8, s106StockWords, 7, s106Goal)
def z4e7 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2b69c9f08b9ac5a928298e418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z151 : Lower ze8 s106StockWords s106Goal 7 := by
  apply lowerRelabelMasked z4e7 z45
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zbf : Nat := 0xe7380e
abbrev s107Goal : Nat := sGoal &&& zbf
abbrev s107StockWords : List Nat := projectDAGStock zbf sBase [0, 2, 3, 6, 7, 8, 4]
def z479 : (Nat × List Nat × Nat × Nat) := (zbf, s107StockWords, 7, s107Goal)
def z4a0 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4dee525073145165883936e00c175 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z46d : Lower zbf s107StockWords s107Goal 7 := by
  apply lowerRelabelMasked z4a0 z4d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zd5 : Nat := 0xe739c0
abbrev s108Goal : Nat := sGoal &&& zd5
abbrev s108StockWords : List Nat := projectDAGStock zd5 sBase [1, 2, 3, 6, 7, 8, 4]
def z264 : (Nat × List Nat × Nat × Nat) := (zd5, s108StockWords, 7, s108Goal)
def z493 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b52b799de64394929071142416016d 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1a0 : Lower zd5 s108StockWords s108Goal 7 := by
  apply lowerRelabelMasked z493 z45
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1e : Nat := 0xf7800f
abbrev s109Goal : Nat := sGoal &&& z1e
abbrev s109StockWords : List Nat := projectDAGStock z1e sBase [0, 3, 5, 6, 7, 8, 4]
def z513 : (Nat × List Nat × Nat × Nat) := (z1e, s109StockWords, 6, s109Goal)
def z4f : List (Nat × List Nat × Nat × Nat) := [z3d1, z53f]
def z133 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 16, 2, 18, 20, 21, 22, 23, 0, 0, 0, 0, 15, 1, 17, 3, 15, 15, 15, 15, 15, 15, 15, 15], rfl⟩
def z396 : (Nat × Nat) := (0x0, 0)
def z95 := unpackWitnesses s109StockWords []
def z144 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z324 : (Nat → Nat × Nat) := fun _ => (0,0)
def z4dc := dagTraceTags z1e 0 (dagTagBases s109StockWords 0x0 0x0 0) 5 z324
def za7 := dagTrace z1e s109StockWords 5 z324
def z2c0 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z7e := dagMoves z2c0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z403 : DagMovesOK z1e s109Goal 25 z7e := dagMovesOfCheck (by decide +kernel)
def z3ee := dagCheckNode z1e s109Goal z133 (dagKnownCloses s109Goal z4f) 0 za7 z7e z144 z396 z4dc
def z4e (token : Nat) : Bool :=
  let s := rootState s109StockWords 5 token
  !dagAllowedRoot z95 s.2.1 || dagLocal z1e s109Goal z133 (dagKnownCloses s109Goal z4f) s ||
  dagRef 0 za7 z7e z144 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z244 : treeBlock 0 64 z4e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1ae : treeBlock 64 64 z4e = true := by decide +kernel
theorem z184 : treeBlock 0 128 z4e = true := (@treeBlock_merge 0 64 64 z4e z244 z1ae)
theorem z409 : dagCheckRoots z1e s109Goal z133 (dagKnownCloses s109Goal z4f) z95 (dagRef 0 za7 z7e z144 0) s109StockWords 5 = true := z184
theorem z39a : treeBlock 0 0 z3ee = true := rfl
theorem z456 : Known z4f := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z503) z327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z444 : Lower z1e s109StockWords s109Goal 6 := by
  apply lowerDag _ _ _ _ z403 _ _ _ z456 _ z409 z39a
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s109StockWords; decide +kernel
  · decide +kernel
  · simp only [z4f, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def zb7 : Nat := 0xf781e0
abbrev s110Goal : Nat := sGoal &&& zb7
abbrev s110StockWords : List Nat := projectDAGStock zb7 sBase [1, 3, 5, 6, 7, 8, 4]
def z4b0 : (Nat × List Nat × Nat × Nat) := (zb7, s110StockWords, 5, s110Goal)
def z4db (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1881a757358b5264825c7138ac179414 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3e4 : Lower zb7 s110StockWords s110Goal 5 := by
  apply lowerRelabelMasked z4db z446
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z67 : Nat := 0x17bdc00
abbrev s111Goal : Nat := sGoal &&& z67
abbrev s111StockWords : List Nat := projectDAGStock z67 sBase [2, 3, 5, 6, 7, 9, 4]
def z5bf : (Nat × List Nat × Nat × Nat) := (z67, s111StockWords, 6, s111Goal)
def z4ce (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x179352899e307b8cc5ab05b568418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3e2 : Lower z67 s111StockWords s111Goal 6 := by
  apply lowerRelabelMasked z4ce z222
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zf8 : Nat := 0x1bd801b
abbrev s112Goal : Nat := sGoal &&& zf8
abbrev s112StockWords : List Nat := projectDAGStock zf8 sBase [0, 3, 5, 6, 8, 9, 4]
def z4cf : (Nat × List Nat × Nat × Nat) := (zf8, s112StockWords, 6, s112Goal)
def z497 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x168b9ac22c600a92839b05bd2b3149f0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3f2 : Lower zf8 s112StockWords s112Goal 6 := by
  apply lowerRelabelMasked z497 z26a
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zf3 : Nat := 0x1de801d
abbrev s113Goal : Nat := sGoal &&& zf3
abbrev s113StockWords : List Nat := projectDAGStock zf3 sBase [0, 3, 5, 7, 8, 9, 4]
def z474 : (Nat × List Nat × Nat × Nat) := (zf3, s113StockWords, 6, s113Goal)
def z4d3 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x15839ac9ae327a92839b05b5e8408860 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z46c : Lower zf3 s113StockWords s113Goal 6 := by
  apply lowerRelabelMasked z4d3 z26a
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zb6 : Nat := 0x739ce7
abbrev s114Goal : Nat := sGoal &&& zb6
abbrev s114StockWords : List Nat := projectDAGStock zb6 sBase [0, 1, 2, 3, 5, 6, 7, 4]
def z48b : (Nat × List Nat × Nat × Nat) := (zb6, s114StockWords, 7, s114Goal)
def z278 := unpackWitnesses s114StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z44a : Lower zb6 s114StockWords s114Goal 7 := by
  apply essentialLift (witnesses := z278) (cut := zae)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s97StockWords) (by decide +kernel)
  · exact z32b
  · decide +kernel
def z27 : Nat := 0xb5ad6b
abbrev s115Goal : Nat := sGoal &&& z27
abbrev s115StockWords : List Nat := projectDAGStock z27 sBase [0, 1, 2, 3, 5, 6, 8, 4]
def z4f3 : (Nat × List Nat × Nat × Nat) := (z27, s115StockWords, 8, s115Goal)
def z5b : List (Nat × List Nat × Nat × Nat) := [z2b4, z3d9]
def z10b : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 6, 16, 13, 18, 20, 21, 23, 0, 0, 15, 1, 11, 3, 8, 15, 15, 15, 15, 15, 15, 15], rfl⟩
def z364 : (Nat × Nat) := (0x0, 0)
def z89 := unpackWitnesses s115StockWords []
def z166 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z2dc : (Nat → Nat × Nat) := fun _ => (0,0)
def z481 := dagTraceTags z27 0 (dagTagBases s115StockWords 0x0 0x0 0) 7 z2dc
def za9 := dagTrace z27 s115StockWords 7 z2dc
def z2a4 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z70 := dagMoves z2a4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3e6 : DagMovesOK z27 s115Goal 25 z70 := dagMovesOfCheck (by decide +kernel)
def z426 := dagCheckNode z27 s115Goal z10b (dagKnownCloses s115Goal z5b) 0 za9 z70 z166 z364 z481
def z11 (token : Nat) : Bool :=
  let s := rootState s115StockWords 7 token
  !dagAllowedRoot z89 s.2.1 || dagLocal z27 s115Goal z10b (dagKnownCloses s115Goal z5b) s ||
  dagRef 0 za9 z70 z166 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z265 : treeBlock 0 64 z11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1ce : treeBlock 64 64 z11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z17d : treeBlock 128 64 z11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z11e : treeBlock 192 64 z11 = true := by decide +kernel
theorem z13a : treeBlock 0 256 z11 = true := (@treeBlock_merge 0 128 128 z11 (@treeBlock_merge 0 64 64 z11 z265 z1ce) (@treeBlock_merge 128 64 64 z11 z17d z11e))
theorem z3ed : dagCheckRoots z27 s115Goal z10b (dagKnownCloses s115Goal z5b) z89 (dagRef 0 za9 z70 z166 0) s115StockWords 7 = true := z13a
theorem z38c : treeBlock 0 0 z426 = true := rfl
theorem z466 : Known z5b := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z30b) z45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3f3 : Lower z27 s115StockWords s115Goal 8 := by
  apply lowerDag _ _ _ _ z3e6 _ _ _ z466 _ z3ed z38c
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s115StockWords; decide +kernel
  · decide +kernel
  · simp only [z5b, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z25 : Nat := 0xd6b5ad
abbrev s116Goal : Nat := sGoal &&& z25
abbrev s116StockWords : List Nat := projectDAGStock z25 sBase [0, 1, 2, 3, 5, 7, 8, 4]
def z48c : (Nat × List Nat × Nat × Nat) := (z25, s116StockWords, 8, s116Goal)
def z54 : List (Nat × List Nat × Nat × Nat) := [z2d3, z32a, z30f]
def z119 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 2, 7, 13, 18, 20, 22, 23, 0, 0, 15, 12, 17, 3, 8, 15, 15, 15, 15, 15, 15, 15], rfl⟩
def z383 : (Nat × Nat) := (0x0, 0)
def z8a := unpackWitnesses s116StockWords []
def z12e : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z34f : (Nat → Nat × Nat) := fun _ => (0,0)
def z4a5 := dagTraceTags z25 0 (dagTagBases s116StockWords 0x0 0x0 0) 7 z34f
def z9d := dagTrace z25 s116StockWords 7 z34f
def z2bc : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z84 := dagMoves z2bc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z46f : DagMovesOK z25 s116Goal 25 z84 := dagMovesOfCheck (by decide +kernel)
def z454 := dagCheckNode z25 s116Goal z119 (dagKnownCloses s116Goal z54) 0 z9d z84 z12e z383 z4a5
def z10 (token : Nat) : Bool :=
  let s := rootState s116StockWords 7 token
  !dagAllowedRoot z8a s.2.1 || dagLocal z25 s116Goal z119 (dagKnownCloses s116Goal z54) s ||
  dagRef 0 z9d z84 z12e 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z239 : treeBlock 0 64 z10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1b9 : treeBlock 64 64 z10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z18c : treeBlock 128 64 z10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z10e : treeBlock 192 64 z10 = true := by decide +kernel
theorem z152 : treeBlock 0 256 z10 = true := (@treeBlock_merge 0 128 128 z10 (@treeBlock_merge 0 64 64 z10 z239 z1b9) (@treeBlock_merge 128 64 64 z10 z18c z10e))
theorem z447 : dagCheckRoots z25 s116Goal z119 (dagKnownCloses s116Goal z54) z8a (dagRef 0 z9d z84 z12e 0) s116StockWords 7 = true := z152
theorem z39c : treeBlock 0 0 z454 = true := rfl
theorem z435 : Known z54 := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z28e) z292) zeb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3f7 : Lower z25 s116StockWords s116Goal 8 := by
  apply lowerDag _ _ _ _ z46f _ _ _ z435 _ z447 z39c
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s116StockWords; decide +kernel
  · decide +kernel
  · simp only [z54, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def z13 : Nat := 0xe739ce
abbrev s117Goal : Nat := sGoal &&& z13
abbrev s117StockWords : List Nat := projectDAGStock z13 sBase [0, 1, 2, 3, 6, 7, 8, 4]
def z339 : (Nat × List Nat × Nat × Nat) := (z13, s117StockWords, 9, s117Goal)
def z56 : List (Nat × List Nat × Nat × Nat) := [z3d5, z2fb, z242, z479, z264, z3a8, z58e, z3aa, z3c4, z54d, z546, z560, z3ca, z3a1, z541, z3c2, z568, z5ae]
def z196 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 16, 2, 7, 13, 18, 21, 22, 23, 6, 6, 6, 1, 11, 12, 17, 3, 8, 1, 1, 1, 1, 1, 1], rfl⟩
def z362 : (Nat × Nat) := (0x10170185c221606058021605854021508848161204048061208840161004040180d05834100d0183422070401c0207088181006008182202018080202, 27)
def z8f := unpackWitnesses s117StockWords []
def z174 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xa1a504a8020009da8002725309978cb4a529281938c9863d11d18e080000011938c0c4d62070f10000000001096839000000000080b0000000ff20003e1dee20007b08001ea200078a0001e02000778bb0dc36d2f672330994400000031918a2be75d9ae856e60005a92d04000b31590800158caa20002a094e200052927613829a2000260800096200000012a200000025051ea8874041f880007b33d08000f047530001c8ce227010000000dc40003689a50c8a59b2a294c4a42000281131096200025091188440002088fc87c23b3000000072431817900000002e116109d44a424110980000001e30e887040001b10ba05840001510990394094004 0x33064cc718a30634c4380d12e634c10cd312334cbb0e12e92c3118832a3364a80a92a340c001003ef444cb0e0c892c4c19092c640c918ab16342bf8d01280363680d2d83403600d12464c4898a2fc34c348102f8334c40cd2f63400abd124cc3847a4b11c6424698ab14342bd0d010c0364480a110028448d011031cbc8102f004045993114628bb8d310e0344300a1026343e98a0ec3343c8cd104c3840a4b078620400cd8e402a36807ad43403600701ec383ea4b0f86203c0cd8e002a3d8078f23343c0c72ecc383b24b06c620b78cdad431e3780a8d401e3898a0e693038a4c0e8c3c390d00e031c378100d6034358040da340360c70d4040083d1108c381ea4b1066423f9900fc62a3d18a0ee3423a8d00dc0363480a855250953d10ccc38cd253b2694cc824db18934c2993ad064c4d0d0926340480cd918334428108d0040b225027a640320cd07a034ac98d0680283118d27833431a4f0c4634998cd06601caa8d00cac38322508c2642aa1902763423000d85a0282b18d2743342580a09401c2e9900a06342480a0b66362718a2643342c0c709001c2cb0e0ae6312b18a4aa336980ca08e01ea20ca08801ca90c70a401c2180709e620a30c7aa092da724b0a662b28989ca06212718828032a2000788a328240ca272028250cd086328240ca2620282100708401c2324b08a620220ca8863142080a834c382624b0966362498808e336200cd2700360f30e0bc9372e24b4b492c2a18d89a6349b8cd87e02a1e18d06c3341e18d25c334198070723281c8ca0620101d18d8703361800706c634970cd05c01c190ca05e0281918806202a1780a06892c198cd8603341700d87a9421d99086e6401a8d085a02814bd10ccc4393b1084ec4194b0e2be9429f2502586422f8cd87c3341600d84c9340b0d303e3400a8cd0200400f0cd028334098d001e0341325083a342090ca01c0420680d0180368a30e04893711a4b036336110ca8160360e18a0140340d00a8266400480d0100280e30e0320360380a0346280c8c7040f440b25043e9350f24d03a62a0d98a0300420300d0266280280d0080280998d8060360b31082a9420a2500246280101081e628028100080340798d0120340180701a6290380a01801e040c70083340424b014c380298d41231e038c700831c020ca00a934018c70209350718a8166280300d00402a943d1054c4314b10850c4113b0e04a93610a4d02e342088cd8020423381fc5606f80017c0003f 13 4 13 8 1 4
def z2f5 : (Nat → Nat × Nat) := fun i => decodeNode 8 20 0x34268c38946429492c976409434095036943406864c91628913366892c8d6428d62a8d3346864c86628863408831c88034860288604268c386964269c388092c80336806406962a6992c7b6207b01e7b628693347831c783426992c7634069c3c6f930733406f9307131c6f0406f036693406a31c6a0106b0406a02a690406807f00c432cc38609426093c626346264260036603362c9373f6405d92d3f6365b92c3fc385531c586315562955336556363f62b4e01c526274e6214e6204f6204e6343f92c40636403344a62040328483364092c416204132a413144101c4202a413344002a3f3342c9422d6343c6422d6363832839336386402d634363422d92c2e3362e6203102a313342e0282f0362e0282d0362c06f00c4301c4201c4101c380194226936019372292c2232a2293401f4418935189341862a18c381c628186281931c190421834201c42129421294012636136281233601935026340f62a026290c01e0c62802c380731e0792c0831c0703402934033280431c0302a020420103f00 i
def z4cd := dagTraceTags z13 27 (dagTagBases s117StockWords 0xfe0000183c7800e000e3830e03801fc00000078000000fc0000007 0x180c9a48c44892074484921102482916002011248251024b 27) 8 z2f5
def z9b := dagTrace z13 s117StockWords 8 z2f5
def z2d2 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5eb499d067b8430a931940a463560 5 i.val)
def z187 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5eb499d067b8430a931940a463560 5 i.val)
def z2d8 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x138c631, 0), (0x400000, 1), (0x108, 9), (0x42, 10), (0x84, 11)], [(0x800000, 1), (0x21000, 9), (0x10800, 10), (0x42000, 11)])], z2d2, z187)]
def z76 := dagMoves z2d8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z43e : DagMovesOK z13 s117Goal 25 z76 := dagMovesOfCheck (by decide +kernel)
def z2 := dagCheckNode z13 s117Goal z196 (dagKnownCloses s117Goal z56) 155 z9b z76 z174 z362 z4cd
def z17 (token : Nat) : Bool :=
  let s := rootState s117StockWords 8 token
  !dagAllowedRoot z8f s.2.1 || dagLocal z13 s117Goal z196 (dagKnownCloses s117Goal z56) s ||
  dagRef 155 z9b z76 z174 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z251 : treeBlock 0 64 z17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1b3 : treeBlock 64 64 z17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z169 : treeBlock 128 64 z17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z18e : treeBlock 192 64 z17 = true := by decide +kernel
theorem z172 : treeBlock 0 256 z17 = true := (@treeBlock_merge 0 128 128 z17 (@treeBlock_merge 0 64 64 z17 z251 z1b3) (@treeBlock_merge 128 64 64 z17 z169 z18e))
theorem z3ff : dagCheckRoots z13 s117Goal z196 (dagKnownCloses s117Goal z56) z8f (dagRef 155 z9b z76 z174 0) s117StockWords 8 = true := z172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z37b : treeBlock 0 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2e1 : treeBlock 16 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2ee : treeBlock 32 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f9 : treeBlock 48 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z33d : treeBlock 64 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z344 : treeBlock 80 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z345 : treeBlock 96 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2d5 : treeBlock 112 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2d6 : treeBlock 128 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2aa : treeBlock 144 11 z2 = true := by decide +kernel
theorem z2a3 : treeBlock 0 155 z2 = true := (@treeBlock_merge 0 80 75 z2 (@treeBlock_merge 0 32 48 z2 (@treeBlock_merge 0 16 16 z2 z37b z2e1) (@treeBlock_merge 32 16 32 z2 z2ee (@treeBlock_merge 48 16 16 z2 z2f9 z33d))) (@treeBlock_merge 80 32 43 z2 (@treeBlock_merge 80 16 16 z2 z344 z345) (@treeBlock_merge 112 16 27 z2 z2d5 (@treeBlock_merge 128 16 11 z2 z2d6 z2aa))))
theorem z36e : treeBlock 0 155 z2 = true := z2a3
theorem z3fc : Known z56 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z4d7) z4e1) z2fe) z4be) z2fa) z31d) z47f) z33e) z519) z300) z2f3) z511) z321) z1a0) z46d) z151) z28d) z226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z167 : Lower z13 s117StockWords s117Goal 9 := by
  apply lowerDag _ _ _ _ z43e _ _ _ z3fc _ z3ff z36e
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s117StockWords; decide +kernel
  · decide +kernel
  · simp only [z56, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z18 : Nat := 0x7bdef
abbrev s118Goal : Nat := sGoal &&& z18
abbrev s118StockWords : List Nat := projectDAGStock z18 sBase [0, 1, 2, 5, 6, 7, 8, 3]
def z4b6 : (Nat × List Nat × Nat × Nat) := (z18, s118StockWords, 9, s118Goal)
def z65 : List (Nat × List Nat × Nat × Nat) := [z3d5, z55b, z3cb, z3c9, z548, z2d3, z3d2, z55d, z3c6]
def z148 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 6, 2, 7, 13, 16, 18, 0, 0, 0, 1, 11, 12, 3, 8, 15, 17, 1, 1, 1, 1, 1], rfl⟩
def z374 : (Nat × Nat) := (0x88481e12040480612088401e1005840160d04034060d06028160a0881c1807058180206018000200, 18)
def z87 := unpackWitnesses s118StockWords []
def z10d : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x19 0x4a0f5 3 1 8 1 1 1
def z359 : (Nat → Nat × Nat) := fun i => decodeNode 2 10 0x287d4 i
def z489 := dagTraceTags z18 18 (dagTagBases s118StockWords 0xfe003c700000c0380c0030c07c0000f00003 0xcc080c302882c00c4d440000cd8208004107 18) 8 z359
def z9f := dagTrace z18 s118StockWords 8 z359
def z2be : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z74 := dagMoves z2be
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3dd : DagMovesOK z18 s118Goal 25 z74 := dagMovesOfCheck (by decide +kernel)
def z28b := dagCheckNode z18 s118Goal z148 (dagKnownCloses s118Goal z65) 2 z9f z74 z10d z374 z489
def z19 (token : Nat) : Bool :=
  let s := rootState s118StockWords 8 token
  !dagAllowedRoot z87 s.2.1 || dagLocal z18 s118Goal z148 (dagKnownCloses s118Goal z65) s ||
  dagRef 2 z9f z74 z10d 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z24c : treeBlock 0 64 z19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1bb : treeBlock 64 64 z19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z131 : treeBlock 128 64 z19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z14f : treeBlock 192 64 z19 = true := by decide +kernel
theorem z19e : treeBlock 0 256 z19 = true := (@treeBlock_merge 0 128 128 z19 (@treeBlock_merge 0 64 64 z19 z24c z1bb) (@treeBlock_merge 128 64 64 z19 z131 z14f))
theorem z3de : dagCheckRoots z18 s118Goal z148 (dagKnownCloses s118Goal z65) z87 (dagRef 2 z9f z74 z10d 0) s118StockWords 8 = true := z19e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z389 : treeBlock 0 2 z28b = true := by decide +kernel
theorem z384 : treeBlock 0 2 z28b = true := z389
theorem z441 : Known z65 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z23c) z4da) z2e7) zeb) z2ed) z356) z4d) z350) z226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z28c : Lower z18 s118StockWords s118Goal 9 := by
  apply lowerDag _ _ _ _ z3dd _ _ _ z441 _ z3de z384
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s118StockWords; decide +kernel
  · decide +kernel
  · simp only [z65, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z24 : Nat := 0xbdef7
abbrev s119Goal : Nat := sGoal &&& z24
abbrev s119StockWords : List Nat := projectDAGStock z24 sBase [0, 1, 2, 5, 6, 7, 9, 3]
def z49d : (Nat × List Nat × Nat × Nat) := (z24, s119StockWords, 8, s119Goal)
def z64 : List (Nat × List Nat × Nat × Nat) := [z3c9, z58b, z5a0, z3bb, z535, z2b9, z3a2, z3d8, z3ba]
def z14a : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 6, 2, 7, 16, 0, 0, 0, 0, 0, 1, 11, 12, 4, 9, 14, 15, 17, 19, 1, 1, 1], rfl⟩
def z373 : (Nat × Nat) := (0x98402210078401810058400210088281e0a07028180a05828020a0881c18070481c1606048180206078141205088081802058080802008081e00058000800, 28)
def z8b := unpackWitnesses s119StockWords []
def z189 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x8918720000008610000008427f57e17b30007a17820007620000007510000007416f50000000006c36480006220000006110006010005e20005d15675515325215114980000004814714524234113f23d23b23a13640003510003410003310000002e50002d10002c12b10002a10000000002821f91e10000001d11a30ce0b1000092000081053005 0x5403456628530285664054c405364059f4c5894c576405563452034483344d6344b334473284531c4d9344431c4b93441034453284562848c38479364662044336400364263c410344001c50f444fc424e92c4c6424a3424932a433283f04238634363343a034389343693434034340343df443cc423b9413992c3764235342330421c034296341b0281a0341901c2fc382b92c2e636266202331e1e02a180280b01e2b9401501c299341401c2231c130280a01c1201c269401101c200341001c0f028090100e01c23c40223340d02808010200341ec40153281a92c176201932a123140f01217634156280e010126340f9340e0281cc381b9361893416620143361332911314100360d01209010099340bc400a3340801031f4430c422dc402c9352a92c286422763525620243422131e1f0421d02a0c0280701e046340492c0232a0234005c380364001336510bf3e0be320bd060bb0003f 12 4 12 7 1 4
def z30c : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x3d3294a652640a4c81598d2962053640a6069482fc07a23fc427f258fe4d26b213f93496684fcca9fe1c4493688c41118a2299b443287ec79000d2000e400427e17c03d119e213394166068ea4b19c9a3864267268d8d09981a340426617a03d103e2107c385cc6cbb1003c9a87940572581e4d14b21076350f2809988039a107c404466888c78381a200420f880780a83e1c0d9361b25864ca8cc9a0d6342ec40358a0a99b0d3291ac6848c50681b0d9341c05038048681407c4010668224d048080801e0e176030e00c96046400268008cd8081f80 i
def z49b := dagTraceTags z24 28 (dagTagBases s119StockWords 0xfc000000000000000e0f8fc01c0003f030703f0000000ff0000000ff 0xe3082848082911524c0c00c3142a210020418e506200029000410419 28) 7 z30c
def za6 := dagTrace z24 s119StockWords 7 z30c
def z2d1 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z73 := dagMoves z2d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z430 : DagMovesOK z24 s119Goal 25 z73 := dagMovesOfCheck (by decide +kernel)
def za := dagCheckNode z24 s119Goal z14a (dagKnownCloses s119Goal z64) 90 za6 z73 z189 z373 z49b
def z15 (token : Nat) : Bool :=
  let s := rootState s119StockWords 7 token
  !dagAllowedRoot z8b s.2.1 || dagLocal z24 s119Goal z14a (dagKnownCloses s119Goal z64) s ||
  dagRef 90 za6 z73 z189 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z24a : treeBlock 0 64 z15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1ab : treeBlock 64 64 z15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z141 : treeBlock 128 64 z15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z175 : treeBlock 192 64 z15 = true := by decide +kernel
theorem z15f : treeBlock 0 256 z15 = true := (@treeBlock_merge 0 128 128 z15 (@treeBlock_merge 0 64 64 z15 z24a z1ab) (@treeBlock_merge 128 64 64 z15 z141 z175))
theorem z40f : dagCheckRoots z24 s119Goal z14a (dagKnownCloses s119Goal z64) z8b (dagRef 90 za6 z73 z189 0) s119StockWords 7 = true := z15f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z378 : treeBlock 0 16 za = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z318 : treeBlock 16 16 za = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z320 : treeBlock 32 16 za = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2e6 : treeBlock 48 16 za = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z32d : treeBlock 64 16 za = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z307 : treeBlock 80 10 za = true := by decide +kernel
theorem z2a7 : treeBlock 0 90 za = true := (@treeBlock_merge 0 48 42 za (@treeBlock_merge 0 16 32 za z378 (@treeBlock_merge 16 16 16 za z318 z320)) (@treeBlock_merge 48 16 26 za z2e6 (@treeBlock_merge 64 16 10 za z32d z307)))
theorem z39d : treeBlock 0 90 za = true := z2a7
theorem z428 : Known z64 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z340) z329) z241) z46) z4f4) z222) z4cb) z26a) z356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z78 : Lower z24 s119StockWords s119Goal 8 := by
  apply lowerDag _ _ _ _ z430 _ _ _ z428 _ z40f z39d
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s119StockWords; decide +kernel
  · decide +kernel
  · simp only [z64, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z23 : Nat := 0xef7bd
abbrev s120Goal : Nat := sGoal &&& z23
abbrev s120StockWords : List Nat := projectDAGStock z23 sBase [0, 1, 2, 5, 7, 8, 9, 3]
def z4ac : (Nat × List Nat × Nat × Nat) := (z23, s120StockWords, 8, s120Goal)
def z58 : List (Nat × List Nat × Nat × Nat) := [z2d3, z5a2, z57d, z3ae, z2bd, z572, z54a, z55c, z571, z2cc, z1eb, z549, z2ca, z3bc]
def z18a : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 2, 7, 13, 18, 0, 0, 0, 0, 0, 12, 3, 8, 4, 9, 14, 15, 17, 19, 12, 12, 12], rfl⟩
def z392 : (Nat × Nat) := (0x2612088481e12040481c0d06034100d088281e0a07028180a0981c1207048142202060081e00, 17)
def z90 := unpackWitnesses s120StockWords []
def z137 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xb23ac3000000a44000a219470000000009028278010000007e17640000000000007416a56810000006610000006220006015465210004a40004620004410004210000004010003460003210003010002e1283033001 0x52c54400a42804326345c668780d141a02d3344e638700d0d00e326296266cb0ca0781aa202932050100207014830085cc52a0cd56994ac328420523404410040701030050a70e1431b273362e06c38cd11c9e0f64044c6884cd0600e1b328300206cc98d00f180283ec64798a4e99b1c329326505c048580e1593228c6c480a8500e120401203838ca071940b626218703d8d8699b0c03614068240a8380f0301c06038164b021950202a6f870da4ddac96b492c66c6ec18d97b102b3365463e98c79298ea43144006e580d8981a9102b1003a180480804000bc 12 5 12 6 1 5
def z317 : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0xc38064dc192d064b01637058a71336c58d81620058a6c329b0ca2c33604c7c1c389d8da73369cc78131d04c50193c858d21334840dc16325d8a573365cca5732668079a3285c0a180125c0d81932518d9403504101202b070e0963624ca0e336240d896262c0d0902a24074101e1c048192c08ca8201c0c0a82008042f00 i
def z48e := dagTraceTags z23 17 (dagTagBases s120StockWords 0xf00000003f800003601e487f0000700007 0xe192c42e048008a4620808630848300000 17) 7 z317
def za5 := dagTrace z23 s120StockWords 7 z317
def z2c3 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z7a := dagMoves z2c3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z401 : DagMovesOK z23 s120Goal 25 z7a := dagMovesOfCheck (by decide +kernel)
def z1c := dagCheckNode z23 s120Goal z18a (dagKnownCloses s120Goal z58) 56 za5 z7a z137 z392 z48e
def ze (token : Nat) : Bool :=
  let s := rootState s120StockWords 7 token
  !dagAllowedRoot z90 s.2.1 || dagLocal z23 s120Goal z18a (dagKnownCloses s120Goal z58) s ||
  dagRef 56 za5 z7a z137 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z24d : treeBlock 0 64 ze = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1be : treeBlock 64 64 ze = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z13d : treeBlock 128 64 ze = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z14c : treeBlock 192 64 ze = true := by decide +kernel
theorem z155 : treeBlock 0 256 ze = true := (@treeBlock_merge 0 128 128 ze (@treeBlock_merge 0 64 64 ze z24d z1be) (@treeBlock_merge 128 64 64 ze z13d z14c))
theorem z449 : dagCheckRoots z23 s120Goal z18a (dagKnownCloses s120Goal z58) z90 (dagRef 56 za5 z7a z137 0) s120StockWords 7 = true := z155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z365 : treeBlock 0 16 z1c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z336 : treeBlock 16 16 z1c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z311 : treeBlock 32 16 z1c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z342 : treeBlock 48 8 z1c = true := by decide +kernel
theorem z29f : treeBlock 0 56 z1c = true := (@treeBlock_merge 0 32 24 z1c (@treeBlock_merge 0 16 16 z1c z365 z336) (@treeBlock_merge 32 16 8 z1c z311 z342))
theorem z368 : treeBlock 0 56 z1c = true := z29f
theorem z458 : Known z58 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z2f0) z25f) z223) z101) z1b) z4ff) z483) z506) z4e9) z5c) z33b) z4e0) z4c8) zeb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3e9 : Lower z23 s120StockWords s120Goal 8 := by
  apply lowerDag _ _ _ _ z401 _ _ _ z458 _ z449 z368
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s120StockWords; decide +kernel
  · decide +kernel
  · simp only [z58, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z29 : Nat := 0xf03def
abbrev s121Goal : Nat := sGoal &&& z29
abbrev s121StockWords : List Nat := projectDAGStock z29 sBase [0, 1, 2, 5, 6, 7, 8, 4]
def z2fd : (Nat × List Nat × Nat × Nat) := (z29, s121StockWords, 8, s121Goal)
def z55 : List (Nat × List Nat × Nat × Nat) := [z3cb, z2fb, z3bf, z3aa, z399, z3c2]
def z157 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 6, 2, 7, 13, 20, 21, 22, 23, 0, 1, 11, 12, 3, 8, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def z35d : (Nat × Nat) := (0x10170185c181604058061605854101500854180d05834100d01834180a0582818070081c1606008181005060080202018000200, 23)
def z99 := unpackWitnesses s121StockWords []
def z194 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x2c495c39aa4b8e4c924190147863451818a14296086fc47d080000000007b10001c920000003885958c816213008000be15c1ac8d548000540a984000000000252400090200023840008c143180010440004008000fc20003e098b4bc40002e08000b4254328113840004c100000009044041e100007420001c08c8c070001 0xc86303d334a9328280343c328a731c270284bc38c8932b392c9462a8e6298662048332c032a4032938328ad31eb131da531c333143102a2d02925028140120e0110600837328ab31c24028473284531c23028430102201c47334210282001c453341f0282201c43334210284864046334443281e03442010b031c130281101040640af328120341001039328bb31c3b0103c92c3a62639620b631e8c31d853143601e0c01d0500836034b7c383e92cb562a8b62984620bd3363d33538334373143502a0b029040081701c33334160283001c9901030034313402f0289801c0c3289b31c0a0102d6400b3349a3280801026328230242792c2662083314230261d01e1301d1b01219011170082201c20010220282002823334210281f01c099301d0341b03419334170282bc382a92c82620293362833525334243141e0321c02a120291a01e1801d16008133281102813334113341464012334100340c3280a028090340c3340a334090300e6400d33c0b334080340501c03010050280302806334040280201cc9f44b2c388f936879358192ccc6424c6414a640c1631496204133ebf3363f33534334ac32aae32995328323142e0362c035150340f012070110100800077 13 5 12 7 1 5
def z31b : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x32081c3896c80058800b20423348e66908cd22994423348602108cf80b204033503258d4cd5ac963901076c4ce5881c99a353146a068d80a9a99a013346662804d01781a300285e06c05901681a81c382d25858cd8b19a9692c4cc4098cd0b18a163343e050880a0f8142001c3e064580d0e815160343603c58cd0c80e960282e010580d00b20103342666840cd0881a1001202c8020cf0419a0c33410668240c0481a0801102668080a02814020280603808020083b80 i
def z480 := dagTraceTags z29 23 (dagTagBases s121StockWords 0xff000181e000e00c6038060000c2601f800000f800000f 0x1b460488228402a2e5000000499d22488082488a7 23) 7 z31b
def zac := dagTrace z29 s121StockWords 7 z31b
def z29b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18514149ca307b9a81dd2c38ac459835 5 i.val)
def z16a (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18514149ca307b9a81dd2c38ac459835 5 i.val)
def z2c7 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x11fe292, 0), (0x104, 4), (0x8, 8), (0x400, 13), (0x20, 17), (0x1, 21)], [(0x1040, 4), (0x800, 8), (0x800000, 13), (0x400000, 17), (0x200000, 21)])], z29b, z16a)]
def z81 := dagMoves z2c7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z437 : DagMovesOK z29 s121Goal 25 z81 := dagMovesOfCheck (by decide +kernel)
def zc := dagCheckNode z29 s121Goal z157 (dagKnownCloses s121Goal z55) 77 zac z81 z194 z35d z480
def z14 (token : Nat) : Bool :=
  let s := rootState s121StockWords 7 token
  !dagAllowedRoot z99 s.2.1 || dagLocal z29 s121Goal z157 (dagKnownCloses s121Goal z55) s ||
  dagRef 77 zac z81 z194 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z227 : treeBlock 0 64 z14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1ad : treeBlock 64 64 z14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z14e : treeBlock 128 64 z14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z129 : treeBlock 192 64 z14 = true := by decide +kernel
theorem z168 : treeBlock 0 256 z14 = true := (@treeBlock_merge 0 128 128 z14 (@treeBlock_merge 0 64 64 z14 z227 z1ad) (@treeBlock_merge 128 64 64 z14 z14e z129))
theorem z439 : dagCheckRoots z29 s121Goal z157 (dagKnownCloses s121Goal z55) z99 (dagRef 77 zac z81 z194 0) s121StockWords 7 = true := z168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z366 : treeBlock 0 16 zc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z332 : treeBlock 16 16 zc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z31c : treeBlock 32 16 zc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2fc : treeBlock 48 16 zc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z301 : treeBlock 64 13 zc = true := by decide +kernel
theorem z298 : treeBlock 0 77 zc = true := (@treeBlock_merge 0 32 45 zc (@treeBlock_merge 0 16 16 zc z366 z332) (@treeBlock_merge 32 16 29 zc z31c (@treeBlock_merge 48 16 13 zc z2fc z301)))
theorem z36d : treeBlock 0 77 zc = true := z298
theorem z434 : Known z55 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z2fe) z2b5) z2f3) z2b) z28d) z4d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z28a : Lower z29 s121StockWords s121Goal 8 := by
  apply lowerDag _ _ _ _ z437 _ _ _ z434 _ z439 z36d
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s121StockWords; decide +kernel
  · decide +kernel
  · simp only [z55, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z21 : Nat := 0xf781ef
abbrev s122Goal : Nat := sGoal &&& z21
abbrev s122StockWords : List Nat := projectDAGStock z21 sBase [0, 1, 3, 5, 6, 7, 8, 4]
def z2f6 : (Nat × List Nat × Nat × Nat) := (z21, s122StockWords, 8, s122Goal)
def z53 : List (Nat × List Nat × Nat × Nat) := [z3d2, z2b4, z242, z513, z52b, z552, z3b6, z3d1, z56c, z3a6, z4c5, z4b0]
def z132 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 16, 2, 7, 18, 20, 21, 22, 23, 0, 15, 1, 17, 3, 8, 15, 15, 15, 15, 15, 15, 15], rfl⟩
def z380 : (Nat × Nat) := (0x10170185c2216008542212040480612078401007040180206018000200, 13)
def z8d := unpackWitnesses s122StockWords []
def z191 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x1d6400121c1 0x36504c70d8a93145c4298805940057 6 2 11 3 1 2
def z346 : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0xc42710162a98a265042b8 i
def z4f0 := dagTraceTags z21 13 (dagTagBases s122StockWords 0xf00670082022c0018780038003 0x6368a002050101482130a47 13) 7 z346
def zaa := dagTrace z21 s122StockWords 7 z346
def z2b1 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z80 := dagMoves z2b1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z429 : DagMovesOK z21 s122Goal 25 z80 := dagMovesOfCheck (by decide +kernel)
def z290 := dagCheckNode z21 s122Goal z132 (dagKnownCloses s122Goal z53) 6 zaa z80 z191 z380 z4f0
def z1a (token : Nat) : Bool :=
  let s := rootState s122StockWords 7 token
  !dagAllowedRoot z8d s.2.1 || dagLocal z21 s122Goal z132 (dagKnownCloses s122Goal z53) s ||
  dagRef 6 zaa z80 z191 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z21c : treeBlock 0 64 z1a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1ba : treeBlock 64 64 z1a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z12f : treeBlock 128 64 z1a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z17f : treeBlock 192 64 z1a = true := by decide +kernel
theorem z16d : treeBlock 0 256 z1a = true := (@treeBlock_merge 0 128 128 z1a (@treeBlock_merge 0 64 64 z1a z21c z1ba) (@treeBlock_merge 128 64 64 z1a z12f z17f))
theorem z427 : dagCheckRoots z21 s122Goal z132 (dagKnownCloses s122Goal z53) z8d (dagRef 6 zaa z80 z191 0) s122StockWords 7 = true := z16d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z36a : treeBlock 0 6 z290 = true := by decide +kernel
theorem z38e : treeBlock 0 6 z290 = true := z36a
theorem z461 : Known z53 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z3e4) z468) z33f) z30e) z327) z255) z49c) z485) z444) z151) z45) z2e7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z293 : Lower z21 s122StockWords s122Goal 8 := by
  apply lowerDag _ _ _ _ z429 _ _ _ z461 _ z427 z38e
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s122StockWords; decide +kernel
  · decide +kernel
  · simp only [z53, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def zed : Nat := 0xf7bc0f
abbrev s123Goal : Nat := sGoal &&& zed
abbrev s123StockWords : List Nat := projectDAGStock zed sBase [0, 2, 3, 5, 6, 7, 8, 4]
def z491 : (Nat × List Nat × Nat × Nat) := (zed, s123StockWords, 8, s123Goal)
def z27d := unpackWitnesses s123StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z438 : Lower zed s123StockWords s123Goal 8 := by
  apply essentialLift (witnesses := z27d) (cut := ze4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s84StockWords) (by decide +kernel)
  · exact z350
  · decide +kernel
def z1d : Nat := 0xf7bde0
abbrev s124Goal : Nat := sGoal &&& z1d
abbrev s124StockWords : List Nat := projectDAGStock z1d sBase [1, 2, 3, 5, 6, 7, 8, 4]
def z515 : (Nat × List Nat × Nat × Nat) := (z1d, s124StockWords, 8, s124Goal)
def z5d : List (Nat × List Nat × Nat × Nat) := [z30f, z264]
def z18d : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 6, 16, 7, 13, 18, 20, 21, 22, 23, 5, 15, 11, 12, 17, 8, 15, 15, 15, 15, 15, 15, 15], rfl⟩
def z35c : (Nat × Nat) := (0x0, 0)
def z98 := unpackWitnesses s124StockWords []
def z192 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z308 : (Nat → Nat × Nat) := fun _ => (0,0)
def z526 := dagTraceTags z1d 0 (dagTagBases s124StockWords 0x0 0x0 0) 7 z308
def za0 := dagTrace z1d s124StockWords 7 z308
def z2c1 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z82 := dagMoves z2c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z452 : DagMovesOK z1d s124Goal 25 z82 := dagMovesOfCheck (by decide +kernel)
def z3e1 := dagCheckNode z1d s124Goal z18d (dagKnownCloses s124Goal z5d) 0 za0 z82 z192 z35c z526
def zf (token : Nat) : Bool :=
  let s := rootState s124StockWords 7 token
  !dagAllowedRoot z98 s.2.1 || dagLocal z1d s124Goal z18d (dagKnownCloses s124Goal z5d) s ||
  dagRef 0 za0 z82 z192 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z22f : treeBlock 0 64 zf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1a4 : treeBlock 64 64 zf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z112 : treeBlock 128 64 zf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z11b : treeBlock 192 64 zf = true := by decide +kernel
theorem z18b : treeBlock 0 256 zf = true := (@treeBlock_merge 0 128 128 zf (@treeBlock_merge 0 64 64 zf z22f z1a4) (@treeBlock_merge 128 64 64 zf z112 z11b))
theorem z42c : dagCheckRoots z1d s124Goal z18d (dagKnownCloses s124Goal z5d) z98 (dagRef 0 za0 z82 z192 0) s124StockWords 7 = true := z18b
theorem z38a : treeBlock 0 0 z3e1 = true := rfl
theorem z460 : Known z5d := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z1a0) z28e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z412 : Lower z1d s124StockWords s124Goal 8 := by
  apply lowerDag _ _ _ _ z452 _ _ _ z460 _ z42c z38a
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s124StockWords; decide +kernel
  · decide +kernel
  · simp only [z5d, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z62 : Nat := 0x17bdc17
abbrev s125Goal : Nat := sGoal &&& z62
abbrev s125StockWords : List Nat := projectDAGStock z62 sBase [0, 2, 3, 5, 6, 7, 9, 4]
def z529 : (Nat × List Nat × Nat × Nat) := (z62, s125StockWords, 8, s125Goal)
def z478 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x179352899e307b8cc5ab05b568418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z294 : Lower z62 s125StockWords s125Goal 8 := by
  apply lowerRelabelMasked z478 z78
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zad : Nat := 0x17bdee0
abbrev s126Goal : Nat := sGoal &&& zad
abbrev s126StockWords : List Nat := projectDAGStock zad sBase [1, 2, 3, 5, 6, 7, 9, 4]
def z4b5 : (Nat × List Nat × Nat × Nat) := (zad, s126StockWords, 6, s126Goal)
def z270 := unpackWitnesses s126StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z445 : Lower zad s126StockWords s126Goal 6 := by
  apply essentialLift (witnesses := z270) (cut := z67)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s111StockWords) (by decide +kernel)
  · exact z3e2
  · decide +kernel
def z2c : Nat := 0x1bd837b
abbrev s127Goal : Nat := sGoal &&& z2c
abbrev s127StockWords : List Nat := projectDAGStock z2c sBase [0, 1, 3, 5, 6, 8, 9, 4]
def z22e : (Nat × List Nat × Nat × Nat) := (z2c, s127StockWords, 8, s127Goal)
def z61 : List (Nat × List Nat × Nat × Nat) := [z53a, z2b4, z4cf, z3be, z5a8, z5ac, z3af]
def z108 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 16, 18, 20, 21, 23, 0, 0, 0, 0, 15, 1, 3, 8, 4, 9, 19, 24, 15, 15, 15, 15], rfl⟩
def z387 : (Nat × Nat) := (0x30170405c0617008541e14040500614008502612078481012018482610078401206040180206098141e05048141005098001e00020000200, 25)
def z8c := unpackWitnesses s127StockWords []
def z111 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x40400000038800d160ac400a1002443001 0xe6405b20298d10c78401c1008100704020d92c6314a5898ec40632a298f0c0a8203c003f 9 4 12 4 1 4
def z2e8 : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x640e92c16291640a634a626163c8620132a131e101c402a1010201e103f0 i
def z523 := dagTraceTags z2c 25 (dagTagBases s127StockWords 0xff0000000000383c000201f000f007f807e000000fe000000f 0x80000040452a998c4202201010844220466331108c60662103 25) 7 z2e8
def za4 := dagTrace z2c s127StockWords 7 z2e8
def z2d7 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z7c := dagMoves z2d7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3f9 : DagMovesOK z2c s127Goal 25 z7c := dagMovesOfCheck (by decide +kernel)
def z28f := dagCheckNode z2c s127Goal z108 (dagKnownCloses s127Goal z61) 15 za4 z7c z111 z387 z523
def z12 (token : Nat) : Bool :=
  let s := rootState s127StockWords 7 token
  !dagAllowedRoot z8c s.2.1 || dagLocal z2c s127Goal z108 (dagKnownCloses s127Goal z61) s ||
  dagRef 15 za4 z7c z111 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z220 : treeBlock 0 64 z12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1bc : treeBlock 64 64 z12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z13b : treeBlock 128 64 z12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z15b : treeBlock 192 64 z12 = true := by decide +kernel
theorem z140 : treeBlock 0 256 z12 = true := (@treeBlock_merge 0 128 128 z12 (@treeBlock_merge 0 64 64 z12 z220 z1bc) (@treeBlock_merge 128 64 64 z12 z13b z15b))
theorem z411 : dagCheckRoots z2c s127Goal z108 (dagKnownCloses s127Goal z61) z8c (dagRef 15 za4 z7c z111 0) s127StockWords 7 = true := z140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z390 : treeBlock 0 15 z28f = true := by decide +kernel
theorem z39f : treeBlock 0 15 z28f = true := z390
theorem z43c : Known z61 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z214) z4ab) z4aa) z34a) z3f2) z45) z256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f : Lower z2c s127StockWords s127Goal 8 := by
  apply lowerDag _ _ _ _ z3f9 _ _ _ z43c _ z411 z39f
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s127StockWords; decide +kernel
  · decide +kernel
  · simp only [z61, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def ze1 : Nat := 0x1bdec1b
abbrev s128Goal : Nat := sGoal &&& ze1
abbrev s128StockWords : List Nat := projectDAGStock ze1 sBase [0, 2, 3, 5, 6, 8, 9, 4]
def z475 : (Nat × List Nat × Nat × Nat) := (ze1, s128StockWords, 8, s128Goal)
def z492 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18adaf49c2327b128399cb2b54408860 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z423 : Lower ze1 s128StockWords s128Goal 8 := by
  apply lowerRelabelMasked z492 z2f
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zcc : Nat := 0x1def41d
abbrev s129Goal : Nat := sGoal &&& zcc
abbrev s129StockWords : List Nat := projectDAGStock zcc sBase [0, 2, 3, 5, 7, 8, 9, 4]
def z2eb : (Nat × List Nat × Nat × Nat) := (zcc, s129StockWords, 8, s129Goal)
def z484 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b569720a001ad28399cc2a9b3885f2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z289 : Lower zcc s129StockWords s129Goal 8 := by
  apply lowerRelabelMasked z484 z2f
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zd7 : Nat := 0x1def7a0
abbrev s130Goal : Nat := sGoal &&& zd7
abbrev s130StockWords : List Nat := projectDAGStock zd7 sBase [1, 2, 3, 5, 7, 8, 9, 4]
def z245 : (Nat × List Nat × Nat × Nat) := (zd7, s130StockWords, 8, s130Goal)
def z4ed (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b569749e0542cc4189cc0a9b3881f2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z12b : Lower zd7 s130StockWords s130Goal 8 := by
  apply lowerRelabelMasked z4ed z2f
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def ze0 : Nat := 0x1e07bde
abbrev s131Goal : Nat := sGoal &&& ze0
abbrev s131StockWords : List Nat := projectDAGStock ze0 sBase [0, 1, 2, 6, 7, 8, 9, 4]
def z2e5 : (Nat × List Nat × Nat × Nat) := (ze0, s131StockWords, 8, s131Goal)
def z4e3 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x149ca3073d6d6114118b05adec901907 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z291 : Lower ze0 s131StockWords s131Goal 8 := by
  apply lowerRelabelMasked z4e3 z78
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zf5 : Nat := 0x1ef03de
abbrev s132Goal : Nat := sGoal &&& zf5
abbrev s132StockWords : List Nat := projectDAGStock zf5 sBase [0, 1, 3, 6, 7, 8, 9, 4]
def z4d1 : (Nat × List Nat × Nat × Nat) := (zf5, s132StockWords, 8, s132Goal)
def z47b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2b69c9f08b9ac5a928298e418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3f1 : Lower zf5 s132StockWords s132Goal 8 := by
  apply lowerRelabelMasked z47b z2f
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zdd : Nat := 0x1ef781e
abbrev s133Goal : Nat := sGoal &&& zdd
abbrev s133StockWords : List Nat := projectDAGStock zdd sBase [0, 2, 3, 6, 7, 8, 9, 4]
def z520 : (Nat × List Nat × Nat × Nat) := (zdd, s133StockWords, 8, s133Goal)
def z4a7 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x147a92821c221b8cb63705adaf304232 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z41f : Lower zdd s133StockWords s133Goal 8 := by
  apply lowerRelabelMasked z4a7 z78
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zfc : Nat := 0x1ef7bc0
abbrev s134Goal : Nat := sGoal &&& zfc
abbrev s134StockWords : List Nat := projectDAGStock zfc sBase [1, 2, 3, 6, 7, 8, 9, 4]
def z496 : (Nat × List Nat × Nat × Nat) := (zfc, s134StockWords, 8, s134Goal)
def z472 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b52b749de6428a418a710c24e6016d 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z42e : Lower zfc s134StockWords s134Goal 8 := by
  apply lowerRelabelMasked z472 z2f
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zdf : Nat := 0xfffff
abbrev s135Goal : Nat := sGoal &&& zdf
abbrev s135StockWords : List Nat := projectDAGStock zdf sBase [0, 1, 2, 5, 6, 7, 8, 9, 3]
def z4df : (Nat × List Nat × Nat × Nat) := (zdf, s135StockWords, 9, s135Goal)
def z26f := unpackWitnesses s135StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3e0 : Lower zdf s135StockWords s135Goal 9 := by
  apply essentialLift (witnesses := z26f) (cut := z18)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s118StockWords) (by decide +kernel)
  · exact z28c
  · decide +kernel
def z28 : Nat := 0xf7bdef
abbrev s136Goal : Nat := sGoal &&& z28
abbrev s136StockWords : List Nat := projectDAGStock z28 sBase [0, 1, 2, 3, 5, 6, 7, 8, 4]
def z4b1 : (Nat × List Nat × Nat × Nat) := (z28, s136StockWords, 10, s136Goal)
def z51 : List (Nat × List Nat × Nat × Nat) := [z339, z4b6, z4f3, z48c, z2fd, z2f6, z491, z515, z581, z3d9, z32a, z48b, z545, z2b2, z4ca, z3b6, z3a6, z3a7, z3cf]
def z106 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 6, 16, 2, 7, 13, 18, 20, 21, 22, 15, 1, 11, 12, 17, 3, 8, 15, 15, 15, 15, 15], rfl⟩
def z367 : (Nat × Nat) := (0x405c061708858181605854021507850221207848101201848221007840161005834100d01834180a058280207008181005018000200, 24)
def z97 := unpackWitnesses s136StockWords []
def z19c : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x3edc6bd0000154a100001248940800f200001540049208ac1801 0x48cd0e328240d1132834c70602857d11464240cd0c328140d12c3844cd903403b0e0d33630d007334100a09c38224dc792c18cd8302a118d830402b0e05340080d9364c3cd00b3340410000ef 9 3 12 5 1 3
def z32f : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x3d128c85464c0e1c44cda268103400e1c34cd9a680c3340e1c0b0e0d26e692c319b18d004c6c4040181b0810021de0 i
def z4b8 := dagTraceTags z28 24 (dagTagBases s136StockWords 0xfe0000c1e3803000100c1c0802006701fc000003e000001c000003 0xc061863110400c063902880023980018066080410444209b 24) 9 z32f
def z9a := dagTrace z28 s136StockWords 9 z32f
def z2ce : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z86 := dagMoves z2ce
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z431 : DagMovesOK z28 s136Goal 25 z86 := dagMovesOfCheck (by decide +kernel)
def z4c := dagCheckNode z28 s136Goal z106 (dagKnownCloses s136Goal z51) 22 z9a z86 z19c z367 z4b8
def z6 (token : Nat) : Bool :=
  let s := rootState s136StockWords 9 token
  !dagAllowedRoot z97 s.2.1 || dagLocal z28 s136Goal z106 (dagKnownCloses s136Goal z51) s ||
  dagRef 22 z9a z86 z19c 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z21a : treeBlock 0 64 z6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1aa : treeBlock 64 64 z6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z153 : treeBlock 128 64 z6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z12a : treeBlock 192 64 z6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z15a : treeBlock 256 64 z6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z165 : treeBlock 320 64 z6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z14d : treeBlock 384 64 z6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z118 : treeBlock 448 64 z6 = true := by decide +kernel
theorem z171 : treeBlock 0 512 z6 = true := (@treeBlock_merge 0 256 256 z6 (@treeBlock_merge 0 128 128 z6 (@treeBlock_merge 0 64 64 z6 z21a z1aa) (@treeBlock_merge 128 64 64 z6 z153 z12a)) (@treeBlock_merge 256 128 128 z6 (@treeBlock_merge 256 64 64 z6 z15a z165) (@treeBlock_merge 384 64 64 z6 z14d z118)))
theorem z459 : dagCheckRoots z28 s136Goal z106 (dagKnownCloses s136Goal z51) z97 (dagRef 22 z9a z86 z19c 0) s136StockWords 9 = true := z171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z37e : treeBlock 0 16 z4c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z303 : treeBlock 16 6 z4c = true := by decide +kernel
theorem z296 : treeBlock 0 22 z4c = true := (@treeBlock_merge 0 16 6 z4c z37e z303)
theorem z35b : treeBlock 0 22 z4c = true := z296
theorem z421 : Known z51 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z2de) z322) z33f) z255) z41d) z44) z4c7) z44a) z292) z30b) z32b) z412) z438) z293) z28a) z3f7) z3f3) z28c) z167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z419 : Lower z28 s136StockWords s136Goal 10 := by
  apply lowerDag _ _ _ _ z431 _ _ _ z421 _ z459 z35b
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s136StockWords; decide +kernel
  · decide +kernel
  · simp only [z51, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def zfb : Nat := 0x17bdef7
abbrev s137Goal : Nat := sGoal &&& zfb
abbrev s137StockWords : List Nat := projectDAGStock zfb sBase [0, 1, 2, 3, 5, 6, 7, 9, 4]
def z486 : (Nat × List Nat × Nat × Nat) := (zfb, s137StockWords, 8, s137Goal)
def z277 := unpackWitnesses s137StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z41c : Lower zfb s137StockWords s137Goal 8 := by
  apply essentialLift (witnesses := z277) (cut := z62)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s125StockWords) (by decide +kernel)
  · exact z294
  · decide +kernel
def z26 : Nat := 0x1bdef7b
abbrev s138Goal : Nat := sGoal &&& z26
abbrev s138StockWords : List Nat := projectDAGStock z26 sBase [0, 1, 2, 3, 5, 6, 8, 9, 4]
def z4a6 : (Nat × List Nat × Nat × Nat) := (z26, s138StockWords, 9, s138Goal)
def z60 : List (Nat × List Nat × Nat × Nat) := [z22e, z475]
def z120 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 6, 16, 13, 18, 20, 21, 23, 0, 0, 15, 1, 11, 3, 8, 4, 9, 14, 19, 24, 15, 15], rfl⟩
def z361 : (Nat × Nat) := (0x0, 0)
def z96 := unpackWitnesses s138StockWords []
def z163 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z325 : (Nat → Nat × Nat) := fun _ => (0,0)
def z51c := dagTraceTags z26 0 (dagTagBases s138StockWords 0x0 0x0 0) 8 z325
def zab := dagTrace z26 s138StockWords 8 z325
def z2b8 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z6d := dagMoves z2b8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z40c : DagMovesOK z26 s138Goal 25 z6d := dagMovesOfCheck (by decide +kernel)
def z44f := dagCheckNode z26 s138Goal z120 (dagKnownCloses s138Goal z60) 0 zab z6d z163 z361 z51c
def z7 (token : Nat) : Bool :=
  let s := rootState s138StockWords 8 token
  !dagAllowedRoot z96 s.2.1 || dagLocal z26 s138Goal z120 (dagKnownCloses s138Goal z60) s ||
  dagRef 0 zab z6d z163 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z22c : treeBlock 0 64 z7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c2 : treeBlock 64 64 z7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z176 : treeBlock 128 64 z7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z139 : treeBlock 192 64 z7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z17c : treeBlock 256 64 z7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z15c : treeBlock 320 64 z7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z122 : treeBlock 384 64 z7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z147 : treeBlock 448 64 z7 = true := by decide +kernel
theorem z195 : treeBlock 0 512 z7 = true := (@treeBlock_merge 0 256 256 z7 (@treeBlock_merge 0 128 128 z7 (@treeBlock_merge 0 64 64 z7 z22c z1c2) (@treeBlock_merge 128 64 64 z7 z176 z139)) (@treeBlock_merge 256 128 128 z7 (@treeBlock_merge 256 64 64 z7 z17c z15c) (@treeBlock_merge 384 64 64 z7 z122 z147)))
theorem z45b : dagCheckRoots z26 s138Goal z120 (dagKnownCloses s138Goal z60) z96 (dagRef 0 zab z6d z163 0) s138StockWords 8 = true := z195
theorem z395 : treeBlock 0 0 z44f = true := rfl
theorem z40d : Known z60 := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z423) z2f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3ef : Lower z26 s138StockWords s138Goal 9 := by
  apply lowerDag _ _ _ _ z40c _ _ _ z40d _ z45b z395
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s138StockWords; decide +kernel
  · decide +kernel
  · simp only [z60, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z22 : Nat := 0x1def7bd
abbrev s139Goal : Nat := sGoal &&& z22
abbrev s139StockWords : List Nat := projectDAGStock z22 sBase [0, 1, 2, 3, 5, 7, 8, 9, 4]
def z48d : (Nat × List Nat × Nat × Nat) := (z22, s139StockWords, 9, s139Goal)
def z5f : List (Nat × List Nat × Nat × Nat) := [z4ac, z2eb, z245]
def z17b : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 2, 7, 13, 18, 20, 22, 23, 0, 0, 15, 12, 17, 3, 8, 4, 9, 14, 19, 24, 15, 15], rfl⟩
def z38b : (Nat × Nat) := (0x0, 0)
def z88 := unpackWitnesses s139StockWords []
def z142 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z347 : (Nat → Nat × Nat) := fun _ => (0,0)
def z4bf := dagTraceTags z22 0 (dagTagBases s139StockWords 0x0 0x0 0) 8 z347
def za8 := dagTrace z22 s139StockWords 8 z347
def z2a0 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z69 := dagMoves z2a0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z467 : DagMovesOK z22 s139Goal 25 z69 := dagMovesOfCheck (by decide +kernel)
def z41b := dagCheckNode z22 s139Goal z17b (dagKnownCloses s139Goal z5f) 0 za8 z69 z142 z38b z4bf
def z9 (token : Nat) : Bool :=
  let s := rootState s139StockWords 8 token
  !dagAllowedRoot z88 s.2.1 || dagLocal z22 s139Goal z17b (dagKnownCloses s139Goal z5f) s ||
  dagRef 0 za8 z69 z142 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z260 : treeBlock 0 64 z9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c3 : treeBlock 64 64 z9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z130 : treeBlock 128 64 z9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z143 : treeBlock 192 64 z9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z159 : treeBlock 256 64 z9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z105 : treeBlock 320 64 z9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z10f : treeBlock 384 64 z9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z10c : treeBlock 448 64 z9 = true := by decide +kernel
theorem z15d : treeBlock 0 512 z9 = true := (@treeBlock_merge 0 256 256 z9 (@treeBlock_merge 0 128 128 z9 (@treeBlock_merge 0 64 64 z9 z260 z1c3) (@treeBlock_merge 128 64 64 z9 z130 z143)) (@treeBlock_merge 256 128 128 z9 (@treeBlock_merge 256 64 64 z9 z159 z105) (@treeBlock_merge 384 64 64 z9 z10f z10c)))
theorem z3db : dagCheckRoots z22 s139Goal z17b (dagKnownCloses s139Goal z5f) z88 (dagRef 0 za8 z69 z142 0) s139StockWords 8 = true := z15d
theorem z394 : treeBlock 0 0 z41b = true := rfl
theorem z440 : Known z5f := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z12b) z289) z3e9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z432 : Lower z22 s139StockWords s139Goal 9 := by
  apply lowerDag _ _ _ _ z467 _ _ _ z440 _ z3db z394
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s139StockWords; decide +kernel
  · decide +kernel
  · simp only [z5f, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def zb5 : Nat := 0x1ef7bde
abbrev s140Goal : Nat := sGoal &&& zb5
abbrev s140StockWords : List Nat := projectDAGStock zb5 sBase [0, 1, 2, 3, 6, 7, 8, 9, 4]
def z4e4 : (Nat × List Nat × Nat × Nat) := (zb5, s140StockWords, 9, s140Goal)
def z272 := unpackWitnesses s140StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z410 : Lower zb5 s140StockWords s140Goal 9 := by
  apply essentialLift (witnesses := z272) (cut := z13)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s117StockWords) (by decide +kernel)
  · exact z167
  · decide +kernel
def z1f : Nat := 0x1f07fff
abbrev s141Goal : Nat := sGoal &&& z1f
abbrev s141StockWords : List Nat := projectDAGStock z1f sBase [0, 1, 2, 5, 6, 7, 8, 9, 4]
def z516 : (Nat × List Nat × Nat × Nat) := (z1f, s141StockWords, 9, s141Goal)
def z63 : List (Nat × List Nat × Nat × Nat) := [z2fd, z2e5]
def z11a : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 6, 2, 7, 13, 20, 21, 22, 23, 0, 1, 11, 12, 3, 8, 4, 9, 14, 24, 1, 1, 1], rfl⟩
def z39b : (Nat × Nat) := (0x0, 0)
def z91 := unpackWitnesses s141StockWords []
def z17a : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z33a : (Nat → Nat × Nat) := fun _ => (0,0)
def z4f5 := dagTraceTags z1f 0 (dagTagBases s141StockWords 0x0 0x0 0) 8 z33a
def za1 := dagTrace z1f s141StockWords 8 z33a
def z2cf : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z85 := dagMoves z2cf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z443 : DagMovesOK z1f s141Goal 25 z85 := dagMovesOfCheck (by decide +kernel)
def z40b := dagCheckNode z1f s141Goal z11a (dagKnownCloses s141Goal z63) 0 za1 z85 z17a z39b z4f5
def z8 (token : Nat) : Bool :=
  let s := rootState s141StockWords 8 token
  !dagAllowedRoot z91 s.2.1 || dagLocal z1f s141Goal z11a (dagKnownCloses s141Goal z63) s ||
  dagRef 0 za1 z85 z17a 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z266 : treeBlock 0 64 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1b0 : treeBlock 64 64 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z179 : treeBlock 128 64 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z121 : treeBlock 192 64 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z149 : treeBlock 256 64 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z127 : treeBlock 320 64 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z150 : treeBlock 384 64 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z13f : treeBlock 448 64 z8 = true := by decide +kernel
theorem z154 : treeBlock 0 512 z8 = true := (@treeBlock_merge 0 256 256 z8 (@treeBlock_merge 0 128 128 z8 (@treeBlock_merge 0 64 64 z8 z266 z1b0) (@treeBlock_merge 128 64 64 z8 z179 z121)) (@treeBlock_merge 256 128 128 z8 (@treeBlock_merge 256 64 64 z8 z149 z127) (@treeBlock_merge 384 64 64 z8 z150 z13f)))
theorem z453 : dagCheckRoots z1f s141Goal z11a (dagKnownCloses s141Goal z63) z91 (dagRef 0 za1 z85 z17a 0) s141StockWords 8 = true := z154
theorem z3a0 : treeBlock 0 0 z40b = true := rfl
theorem z3e5 : Known z63 := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z291) z28a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z422 : Lower z1f s141StockWords s141Goal 9 := by
  apply lowerDag _ _ _ _ z443 _ _ _ z3e5 _ z453 z3a0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s141StockWords; decide +kernel
  · decide +kernel
  · simp only [z63, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z2d : Nat := 0x1ff83ff
abbrev s142Goal : Nat := sGoal &&& z2d
abbrev s142StockWords : List Nat := projectDAGStock z2d sBase [0, 1, 3, 5, 6, 7, 8, 9, 4]
def z4d4 : (Nat × List Nat × Nat × Nat) := (z2d, s142StockWords, 9, s142Goal)
def z57 : List (Nat × List Nat × Nat × Nat) := [z2f6, z22e, z4d1]
def z178 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 16, 2, 7, 18, 20, 21, 22, 23, 0, 15, 1, 17, 3, 8, 4, 9, 19, 24, 15, 15, 15], rfl⟩
def z372 : (Nat × Nat) := (0x0, 0)
def z93 := unpackWitnesses s142StockWords []
def z145 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z319 : (Nat → Nat × Nat) := fun _ => (0,0)
def z4f2 := dagTraceTags z2d 0 (dagTagBases s142StockWords 0x0 0x0 0) 8 z319
def za2 := dagTrace z2d s142StockWords 8 z319
def z295 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z83 := dagMoves z295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z43d : DagMovesOK z2d s142Goal 25 z83 := dagMovesOfCheck (by decide +kernel)
def z3f5 := dagCheckNode z2d s142Goal z178 (dagKnownCloses s142Goal z57) 0 za2 z83 z145 z372 z4f2
def z5 (token : Nat) : Bool :=
  let s := rootState s142StockWords 8 token
  !dagAllowedRoot z93 s.2.1 || dagLocal z2d s142Goal z178 (dagKnownCloses s142Goal z57) s ||
  dagRef 0 za2 z83 z145 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z254 : treeBlock 0 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c5 : treeBlock 64 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z12c : treeBlock 128 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z109 : treeBlock 192 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z135 : treeBlock 256 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z124 : treeBlock 320 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z13c : treeBlock 384 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z16c : treeBlock 448 64 z5 = true := by decide +kernel
theorem z162 : treeBlock 0 512 z5 = true := (@treeBlock_merge 0 256 256 z5 (@treeBlock_merge 0 128 128 z5 (@treeBlock_merge 0 64 64 z5 z254 z1c5) (@treeBlock_merge 128 64 64 z5 z12c z109)) (@treeBlock_merge 256 128 128 z5 (@treeBlock_merge 256 64 64 z5 z135 z124) (@treeBlock_merge 384 64 64 z5 z13c z16c)))
theorem z44c : dagCheckRoots z2d s142Goal z178 (dagKnownCloses s142Goal z57) z93 (dagRef 0 za2 z83 z145 0) s142StockWords 8 = true := z162
theorem z388 : treeBlock 0 0 z3f5 = true := rfl
theorem z3fd : Known z57 := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z3f1) z2f) z293
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z463 : Lower z2d s142StockWords s142Goal 9 := by
  apply lowerDag _ _ _ _ z43d _ _ _ z3fd _ z44c z388
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s142StockWords; decide +kernel
  · decide +kernel
  · simp only [z57, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def z2a : Nat := 0x1fffc1f
abbrev s143Goal : Nat := sGoal &&& z2a
abbrev s143StockWords : List Nat := projectDAGStock z2a sBase [0, 2, 3, 5, 6, 7, 8, 9, 4]
def z48f : (Nat × List Nat × Nat × Nat) := (z2a, s143StockWords, 9, s143Goal)
def z52 : List (Nat × List Nat × Nat × Nat) := [z2eb, z520]
def z188 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 10, 16, 2, 13, 18, 20, 21, 22, 23, 0, 0, 15, 1, 11, 12, 17, 3, 4, 14, 19, 24, 15, 15], rfl⟩
def z398 : (Nat × Nat) := (0x0, 0)
def z8e := unpackWitnesses s143StockWords []
def z11d : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z33c : (Nat → Nat × Nat) := fun _ => (0,0)
def z505 := dagTraceTags z2a 0 (dagTagBases s143StockWords 0x0 0x0 0) 8 z33c
def z9c := dagTrace z2a s143StockWords 8 z33c
def z2af : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z6b := dagMoves z2af
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z42a : DagMovesOK z2a s143Goal 25 z6b := dagMovesOfCheck (by decide +kernel)
def z3ea := dagCheckNode z2a s143Goal z188 (dagKnownCloses s143Goal z52) 0 z9c z6b z11d z398 z505
def z3 (token : Nat) : Bool :=
  let s := rootState s143StockWords 8 token
  !dagAllowedRoot z8e s.2.1 || dagLocal z2a s143Goal z188 (dagKnownCloses s143Goal z52) s ||
  dagRef 0 z9c z6b z11d 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z221 : treeBlock 0 64 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c9 : treeBlock 64 64 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z104 : treeBlock 128 64 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z12d : treeBlock 192 64 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z125 : treeBlock 256 64 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z107 : treeBlock 320 64 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z146 : treeBlock 384 64 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z198 : treeBlock 448 64 z3 = true := by decide +kernel
theorem z182 : treeBlock 0 512 z3 = true := (@treeBlock_merge 0 256 256 z3 (@treeBlock_merge 0 128 128 z3 (@treeBlock_merge 0 64 64 z3 z221 z1c9) (@treeBlock_merge 128 64 64 z3 z104 z12d)) (@treeBlock_merge 256 128 128 z3 (@treeBlock_merge 256 64 64 z3 z125 z107) (@treeBlock_merge 384 64 64 z3 z146 z198)))
theorem z43f : dagCheckRoots z2a s143Goal z188 (dagKnownCloses s143Goal z52) z8e (dagRef 0 z9c z6b z11d 0) s143StockWords 8 = true := z182
theorem z363 : treeBlock 0 0 z3ea = true := rfl
theorem z470 : Known z52 := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z41f) z289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3fb : Lower z2a s143StockWords s143Goal 9 := by
  apply lowerDag _ _ _ _ z42a _ _ _ z470 _ z43f z363
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s143StockWords; decide +kernel
  · decide +kernel
  · simp only [z52, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z20 : Nat := 0x1ffffe0
abbrev s144Goal : Nat := sGoal &&& z20
abbrev s144StockWords : List Nat := projectDAGStock z20 sBase [1, 2, 3, 5, 6, 7, 8, 9, 4]
def z49a : (Nat × List Nat × Nat × Nat) := (z20, s144StockWords, 9, s144Goal)
def z59 : List (Nat × List Nat × Nat × Nat) := [z245, z496]
def z156 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 6, 16, 7, 13, 18, 20, 21, 22, 23, 5, 15, 11, 12, 17, 8, 9, 14, 19, 24, 15, 15, 15], rfl⟩
def z393 : (Nat × Nat) := (0x0, 0)
def z94 := unpackWitnesses s144StockWords []
def z193 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z310 : (Nat → Nat × Nat) := fun _ => (0,0)
def z4dd := dagTraceTags z20 0 (dagTagBases s144StockWords 0x0 0x0 0) 8 z310
def z9e := dagTrace z20 s144StockWords 8 z310
def z2c9 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z7b := dagMoves z2c9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z415 : DagMovesOK z20 s144Goal 25 z7b := dagMovesOfCheck (by decide +kernel)
def z46a := dagCheckNode z20 s144Goal z156 (dagKnownCloses s144Goal z59) 0 z9e z7b z193 z393 z4dd
def z4 (token : Nat) : Bool :=
  let s := rootState s144StockWords 8 token
  !dagAllowedRoot z94 s.2.1 || dagLocal z20 s144Goal z156 (dagKnownCloses s144Goal z59) s ||
  dagRef 0 z9e z7b z193 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z22b : treeBlock 0 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1b4 : treeBlock 64 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z190 : treeBlock 128 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z19a : treeBlock 192 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z14b : treeBlock 256 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z11f : treeBlock 320 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z123 : treeBlock 384 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z186 : treeBlock 448 64 z4 = true := by decide +kernel
theorem z110 : treeBlock 0 512 z4 = true := (@treeBlock_merge 0 256 256 z4 (@treeBlock_merge 0 128 128 z4 (@treeBlock_merge 0 64 64 z4 z22b z1b4) (@treeBlock_merge 128 64 64 z4 z190 z19a)) (@treeBlock_merge 256 128 128 z4 (@treeBlock_merge 256 64 64 z4 z14b z11f) (@treeBlock_merge 384 64 64 z4 z123 z186)))
theorem z3da : dagCheckRoots z20 s144Goal z156 (dagKnownCloses s144Goal z59) z94 (dagRef 0 z9e z7b z193 0) s144StockWords 8 = true := z110
theorem z360 : treeBlock 0 0 z46a = true := rfl
theorem z42d : Known z59 := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z42e) z12b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3eb : Lower z20 s144StockWords s144Goal 9 := by
  apply lowerDag _ _ _ _ z415 _ _ _ z42d _ z3da z360
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s144StockWords; decide +kernel
  · decide +kernel
  · simp only [z59, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z35 : Nat := 0x1ffffff
abbrev s145Goal : Nat := sGoal &&& z35
abbrev s145StockWords : List Nat := projectDAGStock z35 sBase [0, 1, 2, 3, 5, 6, 7, 8, 9, 4]
def z66 : List (Nat × List Nat × Nat × Nat) := [z4b1, z339, z4df, z4a6, z48d, z4e4, z516, z4d4, z48f, z49a, z49d, z529, z22e, z245, z2e5, z486, z242, z264, z3bb, z474, z4b5, z598]
def z117 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 6, 16, 2, 7, 13, 18, 20, 21, 22, 15, 1, 11, 12, 17, 3, 8, 4, 9, 14, 19, 24], rfl⟩
def z36f : (Nat × Nat) := (0xc05c10170185c30160885818160c0541615008543014078502612088481e1204048061209840221007840181005840021007034160d04034060d00834220a078281c0a0602822070601c1207058181206040180606008181e05048142202060081602020080202078000800, 48)
def z92 := unpackWitnesses s145StockWords []
def z180 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x3dbf0fabdfb5cd2b3acab21c66fcbc6e2af40000000a8e9900291a240000273002699322c84dfb0000000000001ce000006cc000019b000000018355800000004ec004a8f73a4e132c00000ba2c4a200000248892047918c00000521243a0003100006 0xfc6805a0401d01a1f0d30ac098380283d1a61501306c0509af444c4a1259908f06985204c1a01a2198d0ec6984c04c1901a1d0d308c0988a628391a62218a0e06806e3403619a22a4d5112586a340420151a0101086386604c47620a330e10cc506434c4101b1fb0e0f8c6c7a336351941b8c70d86386e629363101a0078d002072935384961a8c70cc054786403b3141d0d00c86685c64028314128d00b0c684e6282419a173d10b5870589422b31b150cd88808450f44274a110810895e884894220021110cd084638400343092817b138a4c804c628231a00f813875870386361b19b0d190064c509494c4949a24193100c80623581e02c0c01004c080240341649a8aa4b04408026629123100880a0506682004c0e7a206a508300980e0280600e0530e024c6c0a02807496030ca814668106400401a0119005c5fe1e2fe0b17e818bec045ee000ff 10 3 13 7 1 3
def z353 : (Nat → Nat × Nat) := fun i => decodeNode 7 20 0x7a24b4a14b3214b4a61849a1832618620c161c4149ac4496443144118e4201b413201861c3d31b3d19b3d32032314321a03249ab349633314b63103618e33008340153319a321ac189281f6271f7a22a61c2a4a12a31b2a19b2a3201f7a2274a1273141f7a2244a1241a01f19a2018e2001a200271f02c1861c1b31b1b19b1b32019314190201817f8049a954961519a103149231012014110261017f007a20d4a10d0260c17e8061c0931b0932004496061950619a0501a0417d803200217b8007f80 i
def z50b := dagTraceTags z35 48 (dagTagBases s145StockWords 0xffe000000000000000000000e01f03e000001c000001c07c0380fc003e000060001e0183001ffc000000000003fe000000000001ff8000000000007f 0x924000000000925082045089600300c00c000c085013806001800d202214002420080102083ce019014205001b06a03040020080588020810460060d 48) 10 z353
def za3 := dagTrace z35 s145StockWords 10 z353
def z2c4 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z77 := dagMoves z2c4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z402 : DagMovesOK z35 s145Goal 25 z77 := dagMovesOfCheck (by decide +kernel)
def zd := dagCheckNode z35 s145Goal z117 (dagKnownCloses s145Goal z66) 78 za3 z77 z180 z36f z50b
def z0 (token : Nat) : Bool :=
  let s := rootState s145StockWords 10 token
  !dagAllowedRoot z92 s.2.1 || dagLocal z35 s145Goal z117 (dagKnownCloses s145Goal z66) s ||
  dagRef 78 za3 z77 z180 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z235 : treeBlock 0 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1b1 : treeBlock 64 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z19b : treeBlock 128 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z16e : treeBlock 192 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z136 : treeBlock 256 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z183 : treeBlock 320 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z11c : treeBlock 384 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z164 : treeBlock 448 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z160 : treeBlock 512 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z170 : treeBlock 576 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z158 : treeBlock 640 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z177 : treeBlock 704 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z173 : treeBlock 768 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z19f : treeBlock 832 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z18f : treeBlock 896 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z128 : treeBlock 960 64 z0 = true := by decide +kernel
theorem z19d : treeBlock 0 1024 z0 = true := (@treeBlock_merge 0 512 512 z0 (@treeBlock_merge 0 256 256 z0 (@treeBlock_merge 0 128 128 z0 (@treeBlock_merge 0 64 64 z0 z235 z1b1) (@treeBlock_merge 128 64 64 z0 z19b z16e)) (@treeBlock_merge 256 128 128 z0 (@treeBlock_merge 256 64 64 z0 z136 z183) (@treeBlock_merge 384 64 64 z0 z11c z164))) (@treeBlock_merge 512 256 256 z0 (@treeBlock_merge 512 128 128 z0 (@treeBlock_merge 512 64 64 z0 z160 z170) (@treeBlock_merge 640 64 64 z0 z158 z177)) (@treeBlock_merge 768 128 128 z0 (@treeBlock_merge 768 64 64 z0 z173 z19f) (@treeBlock_merge 896 64 64 z0 z18f z128))))
theorem z45c : dagCheckRoots z35 s145Goal z117 (dagKnownCloses s145Goal z66) z92 (dagRef 78 za3 z77 z180 0) s145StockWords 10 = true := z19d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z36c : treeBlock 0 16 zd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z304 : treeBlock 16 16 zd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2e9 : treeBlock 32 16 zd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2db : treeBlock 48 16 zd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2df : treeBlock 64 14 zd = true := by decide +kernel
theorem z2b0 : treeBlock 0 78 zd = true := (@treeBlock_merge 0 32 46 zd (@treeBlock_merge 0 16 16 zd z36c z304) (@treeBlock_merge 32 16 30 zd z2e9 (@treeBlock_merge 48 16 14 zd z2db z2df)))
theorem z376 : treeBlock 0 78 zd = true := z2b0
theorem z442 : Known z66 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z510) z445) z46c) z222) z1a0) z151) z41c) z291) z12b) z2f) z294) z78) z3eb) z3fb) z463) z422) z410) z432) z3ef) z3e0) z167) z419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3f8 : Lower z35 s145StockWords s145Goal 11 := by
  apply lowerDag _ _ _ _ z402 _ _ _ z442 _ z45c z376
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s145StockWords; decide +kernel
  · decide +kernel
  · simp only [z66, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 7]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [17, 18]⟩, ⟨.not, [19]⟩], 20⟩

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
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065765 (5 * i.val + j.val)) C := by
  refine ⟨witnessCircuit, witnessFan, witnessReadsBack, by decide, ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C →
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065765 (5 * i.val + j.val)) C →
    11 ≤ C.size := by
  intro C hfan _ hrep
  by_contra hlt
  have hle : C.size ≤ 10 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
  let raw : List (BitVec (5 * 5)) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec (5 * 5) := 0xf524e5
  let stock : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000]
  have checked : Lower (fullMask (5 * 5)) stock target.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) z3f8
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  exact promiseLower raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel)
    ⟨C, hfan, hle, hrep⟩

end PEqualNP.Outside.V_meta_123885__k11_aux

open PEqualNP.Outside.V_meta_123885__k11_aux in
theorem PEqualNP.Outside.V_meta_123885__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065765 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065765 (5 * i.val + j.val)) C →
  11 ≤ C.size) := by
  exact ⟨upper, lower⟩
