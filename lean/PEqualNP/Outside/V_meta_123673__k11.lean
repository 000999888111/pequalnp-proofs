import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123673__k11_aux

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
def sGoal : Nat := 0xa498a5
def z2a : Nat := 0xc03
abbrev s0Goal : Nat := sGoal &&& z2a
abbrev s0StockWords : List Nat := projectDAGStock z2a sBase [0, 5, 6, 2]
def z1e6 : (Nat × List Nat × Nat × Nat) := (z2a, s0StockWords, 3, s0Goal)
def z1a2 : List (Nat × List Nat × Nat × Nat) := []
def z1fb : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def z35d : (Nat × Nat) := (0x502c0200, 2)
def z120 := unpackWitnesses s0StockWords []
def z201 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x4 0x78a8a83 6 3 4 2 1 3
def z38b : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def z466 := dagTraceTags z2a 2 (dagTagBases s0StockWords 0xa5 0x99 2) 2 z38b
def z17b := dagTrace z2a s0StockWords 2 z38b
def z289 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z145 := dagMoves z289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z44f : DagMovesOK z2a s0Goal 25 z145 := dagMovesOfCheck (by decide +kernel)
def z2a8 := dagCheckNode z2a s0Goal z1fb (dagKnownCloses s0Goal z1a2) 4 z17b z145 z201 z35d z466
def z341 (token : Nat) : Bool :=
  let s := rootState s0StockWords 2 token
  !dagAllowedRoot z120 s.2.1 || dagLocal z2a s0Goal z1fb (dagKnownCloses s0Goal z1a2) s ||
  dagRef 4 z17b z145 z201 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1de : treeBlock 0 16 z341 = true := by decide +kernel
theorem z44b : dagCheckRoots z2a s0Goal z1fb (dagKnownCloses s0Goal z1a2) z120 (dagRef 4 z17b z145 z201 0) s0StockWords 2 = true := z1de
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z363 : treeBlock 0 4 z2a8 = true := by decide +kernel
theorem z352 : treeBlock 0 4 z2a8 = true := z363
theorem z41e : Known z1a2 := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z21 : Lower z2a s0StockWords s0Goal 3 := by
  apply lowerDag _ _ _ _ z44f _ _ _ z41e _ z44b z352
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp only [z1a2, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def z21a : Nat := 0xc60
abbrev s1Goal : Nat := sGoal &&& z21a
abbrev s1StockWords : List Nat := projectDAGStock z21a sBase [1, 5, 6, 2]
def z46d : (Nat × List Nat × Nat × Nat) := (z21a, s1StockWords, 3, s1Goal)
def z46f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a92839062080c5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z45f : Lower z21a s1StockWords s1Goal 3 := by
  apply lowerRelabelMasked z46f z21
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z20d : Nat := 0x29400
abbrev s2Goal : Nat := sGoal &&& z20d
abbrev s2StockWords : List Nat := projectDAGStock z20d sBase [2, 5, 7, 3]
def z392 : (Nat × List Nat × Nat × Nat) := (z20d, s2StockWords, 3, s2Goal)
def z465 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca0e6ad287c4e6290620814c 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2ac : Lower z20d s2StockWords s2Goal 3 := by
  apply lowerRelabelMasked z465 z21
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1ec : Nat := 0x52800
abbrev s3Goal : Nat := sGoal &&& z1ec
abbrev s3StockWords : List Nat := projectDAGStock z1ec sBase [2, 6, 8, 3]
def z35e : (Nat × List Nat × Nat × Nat) := (z1ec, s3StockWords, 3, s3Goal)
def z464 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c5ee62928940e629062081ab 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2a4 : Lower z1ec s3StockWords s3Goal 3 := by
  apply lowerRelabelMasked z464 z21
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1f2 : Nat := 0x6000c
abbrev s4Goal : Nat := sGoal &&& z1f2
abbrev s4StockWords : List Nat := projectDAGStock z1f2 sBase [0, 7, 8, 3]
def z469 : (Nat × List Nat × Nat × Nat) := (z1f2, s4StockWords, 3, s4Goal)
def z462 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c1ee6b16a94528398a408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z456 : Lower z1f2 s4StockWords s4Goal 3 := by
  apply lowerRelabelMasked z462 z21
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1f5 : Nat := 0x600006
abbrev s5Goal : Nat := sGoal &&& z1f5
abbrev s5StockWords : List Nat := projectDAGStock z1f5 sBase [0, 6, 7, 4]
def z463 : (Nat × List Nat × Nat × Nat) := (z1f5, s5StockWords, 3, s5Goal)
def z46e (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2728c1ee6b16aad928398a418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z440 : Lower z1f5 s5StockWords s5Goal 3 := by
  apply lowerRelabelMasked z46e z21
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z217 : Nat := 0x900009
abbrev s6Goal : Nat := sGoal &&& z217
abbrev s6StockWords : List Nat := projectDAGStock z217 sBase [0, 5, 8, 4]
def z46c : (Nat × List Nat × Nat × Nat) := (z217, s6StockWords, 3, s6Goal)
def z468 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b56728c1ee6b16abd128398a410460 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z42a : Lower z217 s6StockWords s6Goal 3 := by
  apply lowerRelabelMasked z468 z21
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z28 : Nat := 0xc63
abbrev s7Goal : Nat := sGoal &&& z28
abbrev s7StockWords : List Nat := projectDAGStock z28 sBase [0, 1, 5, 6, 2]
def z1e8 : (Nat × List Nat × Nat × Nat) := (z28, s7StockWords, 4, s7Goal)
def z189 : List (Nat × List Nat × Nat × Nat) := [z1e6, z46d]
def z21c : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def z3cc : (Nat × Nat) := (0x502c0c0b050140c05, 4)
def z11f := unpackWitnesses s7StockWords []
def z1e9 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x3 0x5c3814 4 2 5 2 1 2
def z380 : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x1c3050 i
def z46b := dagTraceTags z28 4 (dagTagBases s7StockWords 0xcc330 0xa5a50 4) 3 z380
def z1a5 := dagTrace z28 s7StockWords 3 z380
def z283 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z152 := dagMoves z283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z41c : DagMovesOK z28 s7Goal 25 z152 := dagMovesOfCheck (by decide +kernel)
def z296 := dagCheckNode z28 s7Goal z21c (dagKnownCloses s7Goal z189) 3 z1a5 z152 z1e9 z3cc z46b
def z385 (token : Nat) : Bool :=
  let s := rootState s7StockWords 3 token
  !dagAllowedRoot z11f s.2.1 || dagLocal z28 s7Goal z21c (dagKnownCloses s7Goal z189) s ||
  dagRef 3 z1a5 z152 z1e9 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1e0 : treeBlock 0 32 z385 = true := by decide +kernel
theorem z3f5 : dagCheckRoots z28 s7Goal z21c (dagKnownCloses s7Goal z189) z11f (dagRef 3 z1a5 z152 z1e9 0) s7StockWords 3 = true := z1e0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z340 : treeBlock 0 3 z296 = true := by decide +kernel
theorem z329 : treeBlock 0 3 z296 = true := z340
theorem z3e3 : Known z189 := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z45f) z21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7 : Lower z28 s7StockWords s7Goal 4 := by
  apply lowerDag _ _ _ _ z41c _ _ _ z3e3 _ z3f5 z329
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7StockWords; decide +kernel
  · decide +kernel
  · simp only [z189, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z29 : Nat := 0x1c07
abbrev s8Goal : Nat := sGoal &&& z29
abbrev s8StockWords : List Nat := projectDAGStock z29 sBase [0, 5, 6, 7, 2]
def z26f : (Nat × List Nat × Nat × Nat) := (z29, s8StockWords, 4, s8Goal)
def z198 : List (Nat × List Nat × Nat × Nat) := [z1e6]
def z1e4 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 11, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def z3bc : (Nat × Nat) := (0x5030020b050000200, 4)
def z121 := unpackWitnesses s8StockWords []
def z1ef : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x2 0x2b07 4 2 5 1 1 2
def z331 : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def z461 := dagTraceTags z29 4 (dagTagBases s8StockWords 0xc8433 0xa05a5 4) 3 z331
def z178 := dagTrace z29 s8StockWords 3 z331
def z277 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9a200528398a41b14b 5 i.val)
def z17c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9a200528398a41b14b 5 i.val)
def z270 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1ffe3f8, 0), (0x2, 9), (0x4, 10), (0x1, 11)], [(0x400, 9), (0x1000, 10), (0x800, 11)])], z277, z17c)]
def z150 := dagMoves z270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3e0 : DagMovesOK z29 s8Goal 25 z150 := dagMovesOfCheck (by decide +kernel)
def z2b4 := dagCheckNode z29 s8Goal z1e4 (dagKnownCloses s8Goal z198) 1 z178 z150 z1ef z3bc z461
def z33a (token : Nat) : Bool :=
  let s := rootState s8StockWords 3 token
  !dagAllowedRoot z121 s.2.1 || dagLocal z29 s8Goal z1e4 (dagKnownCloses s8Goal z198) s ||
  dagRef 1 z178 z150 z1ef 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1df : treeBlock 0 32 z33a = true := by decide +kernel
theorem z442 : dagCheckRoots z29 s8Goal z1e4 (dagKnownCloses s8Goal z198) z121 (dagRef 1 z178 z150 z1ef 0) s8StockWords 3 = true := z1df
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z350 : treeBlock 0 1 z2b4 = true := by decide +kernel
theorem z3bf : treeBlock 0 1 z2b4 = true := z350
theorem z41b : Known z198 := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z10 : Lower z29 s8StockWords s8Goal 4 := by
  apply lowerDag _ _ _ _ z3e0 _ _ _ z41b _ z442 z3bf
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s8StockWords; decide +kernel
  · decide +kernel
  · simp only [z198, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def z20f : Nat := 0x1ce0
abbrev s9Goal : Nat := sGoal &&& z20f
abbrev s9StockWords : List Nat := projectDAGStock z20f sBase [1, 5, 6, 7, 2]
def z46a : (Nat × List Nat × Nat × Nat) := (z20f, s9StockWords, 4, s9Goal)
def z467 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a92820c4101cc5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z409 : Lower z20f s9StockWords s9Goal 4 := by
  apply lowerRelabelMasked z467 z10
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z15a : Nat := 0x18c03
abbrev s10Goal : Nat := sGoal &&& z15a
abbrev s10StockWords : List Nat := projectDAGStock z15a sBase [0, 2, 5, 6, 3]
def z1f6 : (Nat × List Nat × Nat × Nat) := (z15a, s10StockWords, 4, s10Goal)
def z438 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2e6b1285a8e62c1e418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z18c : Lower z15a s10StockWords s10Goal 4 := by
  apply lowerRelabelMasked z438 z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z61 : Nat := 0x18c60
abbrev s11Goal : Nat := sGoal &&& z61
abbrev s11StockWords : List Nat := projectDAGStock z61 sBase [1, 2, 5, 6, 3]
def z482 : (Nat × List Nat × Nat × Nat) := (z61, s11StockWords, 4, s11Goal)
def z3f7 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2e6b1285a8e41c1e2080c5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z334 : Lower z61 s11StockWords s11Goal 4 := by
  apply lowerRelabelMasked z3f7 z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z16b : Nat := 0x29405
abbrev s12Goal : Nat := sGoal &&& z16b
abbrev s12StockWords : List Nat := projectDAGStock z16b sBase [0, 2, 5, 7, 3]
def z162 : (Nat × List Nat × Nat × Nat) := (z16b, s12StockWords, 4, s12Goal)
def z445 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca0e6ad207a9073148308a2c 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z85 : Lower z16b s12StockWords s12Goal 4 := by
  apply lowerRelabelMasked z445 z10
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z6f : Nat := 0x294a0
abbrev s13Goal : Nat := sGoal &&& z6f
abbrev s13StockWords : List Nat := projectDAGStock z6f sBase [1, 2, 5, 7, 3]
def z476 : (Nat × List Nat × Nat × Nat) := (z6f, s13StockWords, 4, s13Goal)
def z414 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca0e6ad257a90620c4101e2c 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3c9 : Lower z6f s13StockWords s13Goal 4 := by
  apply lowerRelabelMasked z414 z10
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def za8 : Nat := 0x39c00
abbrev s14Goal : Nat := sGoal &&& za8
abbrev s14StockWords : List Nat := projectDAGStock za8 sBase [2, 5, 6, 7, 3]
def z2a7 : (Nat × List Nat × Nat × Nat) := (za8, s14StockWords, 4, s14Goal)
def z3d9 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9cd4a0e67a8a41c5820820b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z182 : Lower za8 s14StockWords s14Goal 4 := by
  apply lowerRelabelMasked z3d9 z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z13f : Nat := 0x5ac00
abbrev s15Goal : Nat := sGoal &&& z13f
abbrev s15StockWords : List Nat := projectDAGStock z13f sBase [2, 5, 6, 8, 3]
def z2ae : (Nat × List Nat × Nat × Nat) := (z13f, s15StockWords, 4, s15Goal)
def z3f9 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c5cc4a0e65c0a41b6420814f 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z242 : Lower z13f s15StockWords s15Goal 4 := by
  apply lowerRelabelMasked z3f9 z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z160 : Nat := 0x6018c
abbrev s16Goal : Nat := sGoal &&& z160
abbrev s16StockWords : List Nat := projectDAGStock z160 sBase [0, 1, 7, 8, 3]
def z405 : (Nat × List Nat × Nat × Nat) := (z160, s16StockWords, 4, s16Goal)
def z3e5 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c1ee6b16a945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z31f : Lower z160 s16StockWords s16Goal 4 := by
  apply lowerRelabelMasked z3e5 z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z142 : Nat := 0x6300c
abbrev s17Goal : Nat := sGoal &&& z142
abbrev s17StockWords : List Nat := projectDAGStock z142 sBase [0, 2, 7, 8, 3]
def z3da : (Nat × List Nat × Nat × Nat) := (z142, s17StockWords, 4, s17Goal)
def z3f3 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c1ee5a928944e62b58408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3cd : Lower z142 s17StockWords s17Goal 4 := by
  apply lowerRelabelMasked z3f3 z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z134 : Nat := 0x6800d
abbrev s18Goal : Nat := sGoal &&& z134
abbrev s18StockWords : List Nat := projectDAGStock z134 sBase [0, 5, 7, 8, 3]
def z2af : (Nat × List Nat × Nat × Nat) := (z134, s18StockWords, 4, s18Goal)
def z425 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c1cd62d4f94528398a408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z234 : Lower z134 s18StockWords s18Goal 4 := by
  apply lowerRelabelMasked z425 z10
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z151 : Nat := 0x6b400
abbrev s19Goal : Nat := sGoal &&& z151
abbrev s19StockWords : List Nat := projectDAGStock z151 sBase [2, 5, 7, 8, 3]
def z2a0 : (Nat × List Nat × Nat × Nat) := (z151, s19StockWords, 4, s19Goal)
def z43d (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c1cb4a0e6644a41b6420814f 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z256 : Lower z151 s19StockWords s19Goal 4 := by
  apply lowerRelabelMasked z43d z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z157 : Nat := 0x73800
abbrev s20Goal : Nat := sGoal &&& z157
abbrev s20StockWords : List Nat := projectDAGStock z157 sBase [2, 6, 7, 8, 3]
def z2a1 : (Nat × List Nat × Nat × Nat) := (z157, s20StockWords, 4, s20Goal)
def z459 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49bdca4a0e6934a41c5820820b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z22d : Lower z157 s20StockWords s20Goal 4 := by
  apply lowerRelabelMasked z459 z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z171 : Nat := 0x300063
abbrev s21Goal : Nat := sGoal &&& z171
abbrev s21StockWords : List Nat := projectDAGStock z171 sBase [0, 1, 5, 6, 4]
def z29a : (Nat × List Nat × Nat × Nat) := (z171, s21StockWords, 4, s21Goal)
def z415 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda728c1ee6b16aad128398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z264 : Lower z171 s21StockWords s21Goal 4 := by
  apply lowerRelabelMasked z415 z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z16f : Nat := 0x6000c6
abbrev s22Goal : Nat := sGoal &&& z16f
abbrev s22StockWords : List Nat := projectDAGStock z16f sBase [0, 1, 6, 7, 4]
def z164 : (Nat × List Nat × Nat × Nat) := (z16f, s22StockWords, 4, s22Goal)
def z433 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2728c1ee6b16aad928298e418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z62 : Lower z16f s22StockWords s22Goal 4 := by
  apply lowerRelabelMasked z433 z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z159 : Nat := 0x601806
abbrev s23Goal : Nat := sGoal &&& z159
abbrev s23StockWords : List Nat := projectDAGStock z159 sBase [0, 2, 6, 7, 4]
def z2a3 : (Nat × List Nat × Nat × Nat) := (z159, s23StockWords, 4, s23Goal)
def z403 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2728c1ee6a92ba850731483032c2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z22b : Lower z159 s23StockWords s23Goal 4 := by
  apply lowerRelabelMasked z403 z10
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z13d : Nat := 0x6018c0
abbrev s24Goal : Nat := sGoal &&& z13d
abbrev s24StockWords : List Nat := projectDAGStock z13d sBase [1, 2, 6, 7, 4]
def z44d : (Nat × List Nat × Nat × Nat) := (z13d, s24StockWords, 4, s24Goal)
def z428 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2728c1ee6a92ba990520c41032c7 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z32d : Lower z13d s24StockWords s24Goal 4 := by
  apply lowerRelabelMasked z428 z10
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z78 : Nat := 0x7000e0
abbrev s25Goal : Nat := sGoal &&& z78
abbrev s25StockWords : List Nat := projectDAGStock z78 sBase [1, 5, 6, 7, 4]
def z47b : (Nat × List Nat × Nat × Nat) := (z78, s25StockWords, 4, s25Goal)
def z3ff (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bce5183dcd62d49a99041d8e208285 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3a1 : Lower z78 s25StockWords s25Goal 4 := by
  apply lowerRelabelMasked z3ff z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z158 : Nat := 0x900129
abbrev s26Goal : Nat := sGoal &&& z158
abbrev s26StockWords : List Nat := projectDAGStock z158 sBase [0, 1, 5, 8, 4]
def z447 : (Nat × List Nat × Nat × Nat) := (z158, s26StockWords, 4, s26Goal)
def z3dd (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b56728c1ee6b16abd127320a410460 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3d4 : Lower z158 s26StockWords s26Goal 4 := by
  apply lowerRelabelMasked z3dd z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z14d : Nat := 0x948009
abbrev s27Goal : Nat := sGoal &&& z14d
abbrev s27StockWords : List Nat := projectDAGStock z14d sBase [0, 3, 5, 8, 4]
def z429 : (Nat × List Nat × Nat × Nat) := (z14d, s27StockWords, 4, s27Goal)
def z3ed (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5671839ac5a932b8d07314820be80 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z38d : Lower z14d s27StockWords s27Goal 4 := by
  apply lowerRelabelMasked z3ed z10
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z13e : Nat := 0xa52800
abbrev s28Goal : Nat := sGoal &&& z13e
abbrev s28StockWords : List Nat := projectDAGStock z13e sBase [2, 3, 6, 8, 4]
def z40a : (Nat × List Nat × Nat × Nat) := (z13e, s28StockWords, 4, s28Goal)
def z3e1 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b52717b98a4a0f7934c520c410560b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z369 : Lower z13e s28StockWords s28Goal 4 := by
  apply lowerRelabelMasked z3e1 z10
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z80 : Nat := 0xb00160
abbrev s29Goal : Nat := sGoal &&& z80
abbrev s29StockWords : List Nat := projectDAGStock z80 sBase [1, 5, 6, 8, 4]
def z412 : (Nat × List Nat × Nat × Nat) := (z80, s29StockWords, 4, s29Goal)
def z44c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b4e5183dcd62d492d0e41a2e2080d5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z258 : Lower z80 s29StockWords s29Goal 4 := by
  apply lowerRelabelMasked z44c z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z139 : Nat := 0xb58000
abbrev s30Goal : Nat := sGoal &&& z139
abbrev s30StockWords : List Nat := projectDAGStock z139 sBase [3, 5, 6, 8, 4]
def z448 : (Nat × List Nat × Nat × Nat) := (z139, s30StockWords, 4, s30Goal)
def z453 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b4e2e6b16a4a0f7ad0c520c4104a0f 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3c7 : Lower z139 s30StockWords s30Goal 4 := by
  apply lowerRelabelMasked z453 z10
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z15e : Nat := 0xe03800
abbrev s31Goal : Nat := sGoal &&& z15e
abbrev s31StockWords : List Nat := projectDAGStock z15e sBase [2, 6, 7, 8, 4]
def z3fb : (Nat × List Nat × Nat × Nat) := (z15e, s31StockWords, 4, s31Goal)
def z3e9 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4e5183dca4a0f5bd8c520c4102dac 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3d1 : Lower z15e s31StockWords s31Goal 4 := by
  apply lowerRelabelMasked z3e9 z10
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z155 : Nat := 0x18c63
abbrev s32Goal : Nat := sGoal &&& z155
abbrev s32StockWords : List Nat := projectDAGStock z155 sBase [0, 1, 2, 5, 6, 3]
def z45e : (Nat × List Nat × Nat × Nat) := (z155, s32StockWords, 4, s32Goal)
def z218 := unpackWitnesses s32StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z17e : Lower z155 s32StockWords s32Goal 4 := by
  apply essentialLift (witnesses := z218) (cut := z61)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s11StockWords) (by decide +kernel)
  · exact z334
  · decide +kernel
def z143 : Nat := 0x294a5
abbrev s33Goal : Nat := sGoal &&& z143
abbrev s33StockWords : List Nat := projectDAGStock z143 sBase [0, 1, 2, 5, 7, 3]
def z2b1 : (Nat × List Nat × Nat × Nat) := (z143, s33StockWords, 4, s33Goal)
def z200 := unpackWitnesses s33StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z23c : Lower z143 s33StockWords s33Goal 4 := by
  apply essentialLift (witnesses := z200) (cut := z6f)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s13StockWords) (by decide +kernel)
  · exact z3c9
  · decide +kernel
def z16d : Nat := 0x6318c
abbrev s34Goal : Nat := sGoal &&& z16d
abbrev s34StockWords : List Nat := projectDAGStock z16d sBase [0, 1, 2, 7, 8, 3]
def z401 : (Nat × List Nat × Nat × Nat) := (z16d, s34StockWords, 4, s34Goal)
def z3e7 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c1ed6396a945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z366 : Lower z16d s34StockWords s34Goal 4 := by
  apply lowerRelabelMasked z3e7 z17e
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1f : Nat := 0x7bc00
abbrev s35Goal : Nat := sGoal &&& z1f
abbrev s35StockWords : List Nat := projectDAGStock z1f sBase [2, 5, 6, 7, 8, 3]
def z40f : (Nat × List Nat × Nat × Nat) := (z1f, s35StockWords, 5, s35Goal)
def z74 : List (Nat × List Nat × Nat × Nat) := [z2a0, z2a1]
def z192 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 12, 15, 18, 11, 11, 11, 11, 11, 11, 11, 11, 10, 13, 16, 17, 10, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def z2c9 : (Nat × Nat) := (0x0, 0)
def z72 := unpackWitnesses s35StockWords []
def z1a7 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z29c : (Nat → Nat × Nat) := fun _ => (0,0)
def z43a := dagTraceTags z1f 0 (dagTagBases s35StockWords 0x0 0x0 0) 4 z29c
def z104 := dagTrace z1f s35StockWords 4 z29c
def z222 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def zbc := dagMoves z222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3d0 : DagMovesOK z1f s35Goal 25 zbc := dagMovesOfCheck (by decide +kernel)
def z3c6 := dagCheckNode z1f s35Goal z192 (dagKnownCloses s35Goal z74) 0 z104 zbc z1a7 z2c9 z43a
def z2e9 (token : Nat) : Bool :=
  let s := rootState s35StockWords 4 token
  !dagAllowedRoot z72 s.2.1 || dagLocal z1f s35Goal z192 (dagKnownCloses s35Goal z74) s ||
  dagRef 0 z104 zbc z1a7 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1b9 : treeBlock 0 64 z2e9 = true := by decide +kernel
theorem z3b5 : dagCheckRoots z1f s35Goal z192 (dagKnownCloses s35Goal z74) z72 (dagRef 0 z104 zbc z1a7 0) s35StockWords 4 = true := z1b9
theorem z2de : treeBlock 0 0 z3c6 = true := rfl
theorem z336 : Known z74 := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z22d) z256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem za0 : Lower z1f s35StockWords s35Goal 5 := by
  apply lowerDag _ _ _ _ z3d0 _ _ _ z336 _ z3b5 z2de
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s35StockWords; decide +kernel
  · decide +kernel
  · simp only [z74, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z20e : Nat := 0xbdc00
abbrev s36Goal : Nat := sGoal &&& z20e
abbrev s36StockWords : List Nat := projectDAGStock z20e sBase [2, 5, 6, 7, 9, 3]
def z1e2 := unpackWitnesses s36StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z246 : Lower z20e s36StockWords s36Goal 4 := by
  apply essentialLift (witnesses := z1e2) (cut := za8)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s14StockWords) (by decide +kernel)
  · exact z182
  · decide +kernel
def z69 : Nat := 0x300c63
abbrev s37Goal : Nat := sGoal &&& z69
abbrev s37StockWords : List Nat := projectDAGStock z69 sBase [0, 1, 2, 5, 6, 4]
def z168 : (Nat × List Nat × Nat × Nat) := (z69, s37StockWords, 5, s37Goal)
def z3f6 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda728d4c15c285029ee6b12839062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z34 : Lower z69 s37StockWords s37Goal 5 := by
  apply lowerRelabelMasked z3f6 za0
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z15b : Nat := 0x318063
abbrev s38Goal : Nat := sGoal &&& z15b
abbrev s38StockWords : List Nat := projectDAGStock z15b sBase [0, 1, 3, 5, 6, 4]
def z416 : (Nat × List Nat × Nat × Nat) := (z15b, s38StockWords, 4, s38Goal)
def z3f1 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda728b9b07b16aad128398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z325 : Lower z15b s38StockWords s38Goal 4 := by
  apply lowerRelabelMasked z3f1 z17e
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z65 : Nat := 0x318c60
abbrev s39Goal : Nat := sGoal &&& z65
abbrev s39StockWords : List Nat := projectDAGStock z65 sBase [1, 2, 3, 5, 6, 4]
def z47e : (Nat × List Nat × Nat × Nat) := (z65, s39StockWords, 5, s39Goal)
def z408 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda728d6065ba8f2a9ac4a0e418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z337 : Lower z65 s39StockWords s39Goal 5 := by
  apply lowerRelabelMasked z408 za0
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1d : Nat := 0x6018c6
abbrev s40Goal : Nat := sGoal &&& z1d
abbrev s40StockWords : List Nat := projectDAGStock z1d sBase [0, 1, 2, 6, 7, 4]
def z1ea : (Nat × List Nat × Nat × Nat) := (z1d, s40StockWords, 5, s40Goal)
def z9a : List (Nat × List Nat × Nat × Nat) := [z164, z2a3, z44d]
def z1a1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 2, 7, 12, 21, 11, 11, 11, 11, 11, 11, 11, 1, 6, 22, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def z2eb : (Nat × Nat) := (0x0, 0)
def zb0 := unpackWitnesses s40StockWords []
def z18f : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z29e : (Nat → Nat × Nat) := fun _ => (0,0)
def z44a := dagTraceTags z1d 0 (dagTagBases s40StockWords 0x0 0x0 0) 4 z29e
def z106 := dagTrace z1d s40StockWords 4 z29e
def z23d : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z94 := dagMoves z23d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z35c : DagMovesOK z1d s40Goal 25 z94 := dagMovesOfCheck (by decide +kernel)
def z3bd := dagCheckNode z1d s40Goal z1a1 (dagKnownCloses s40Goal z9a) 0 z106 z94 z18f z2eb z44a
def z2d7 (token : Nat) : Bool :=
  let s := rootState s40StockWords 4 token
  !dagAllowedRoot zb0 s.2.1 || dagLocal z1d s40Goal z1a1 (dagKnownCloses s40Goal z9a) s ||
  dagRef 0 z106 z94 z18f 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1ae : treeBlock 0 64 z2d7 = true := by decide +kernel
theorem z377 : dagCheckRoots z1d s40Goal z1a1 (dagKnownCloses s40Goal z9a) zb0 (dagRef 0 z106 z94 z18f 0) s40StockWords 4 = true := z1ae
theorem z30e : treeBlock 0 0 z3bd = true := rfl
theorem z3ac : Known z9a := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z32d) z22b) z62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z35 : Lower z1d s40StockWords s40Goal 5 := by
  apply lowerDag _ _ _ _ z35c _ _ _ z3ac _ z377 z30e
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s40StockWords; decide +kernel
  · decide +kernel
  · simp only [z9a, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def z14b : Nat := 0x6300c6
abbrev s41Goal : Nat := sGoal &&& z14b
abbrev s41StockWords : List Nat := projectDAGStock z14b sBase [0, 1, 3, 6, 7, 4]
def z441 : (Nat × List Nat × Nat × Nat) := (z14b, s41StockWords, 4, s41Goal)
def z443 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd27283cc1ac5c7159ac5a92829060 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3b0 : Lower z14b s41StockWords s41Goal 4 := by
  apply lowerRelabelMasked z443 z246
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z147 : Nat := 0x902529
abbrev s42Goal : Nat := sGoal &&& z147
abbrev s42StockWords : List Nat := projectDAGStock z147 sBase [0, 1, 2, 5, 8, 4]
def z450 : (Nat × List Nat × Nat × Nat) := (z147, s42StockWords, 4, s42Goal)
def z427 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b56726c503baa05051ee62d2731041 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3c0 : Lower z147 s42StockWords s42Goal 4 := by
  apply lowerRelabelMasked z427 z246
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z13a : Nat := 0x948129
abbrev s43Goal : Nat := sGoal &&& z13a
abbrev s43StockWords : List Nat := projectDAGStock z13a sBase [0, 1, 3, 5, 8, 4]
def z436 : (Nat × List Nat × Nat × Nat) := (z13a, s43StockWords, 5, s43Goal)
def z446 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b52f59c60e6b16f929272a0c410061 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3d6 : Lower z13a s43StockWords s43Goal 5 := by
  apply lowerRelabelMasked z446 z35
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z140 : Nat := 0xc6018c
abbrev s44Goal : Nat := sGoal &&& z140
abbrev s44StockWords : List Nat := projectDAGStock z140 sBase [0, 1, 3, 7, 8, 4]
def z45a : (Nat × List Nat × Nat × Nat) := (z140, s44StockWords, 5, s44Goal)
def z42c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2707dd0393ac7145ac5a92629020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z39e : Lower z140 s44StockWords s44Goal 5 := by
  apply lowerRelabelMasked z42c za0
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z19 : Nat := 0x1ce7
abbrev s45Goal : Nat := sGoal &&& z19
abbrev s45StockWords : List Nat := projectDAGStock z19 sBase [0, 1, 5, 6, 7, 2]
def z460 : (Nat × List Nat × Nat × Nat) := (z19, s45StockWords, 5, s45Goal)
def zac : List (Nat × List Nat × Nat × Nat) := [z1e8, z26f, z46a]
def z181 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 2, 7, 11, 12, 0, 0, 0, 0, 0, 0, 1, 6, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def z2fa : (Nat × Nat) := (0x140c0502c020b0301c1400, 5)
def z81 := unpackWitnesses s45StockWords []
def z179 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x61 0x2c7883402c 4 2 10 2 1 2
def z299 : (Nat → Nat × Nat) := fun i => decodeNode 2 12 0xc790690b0 i
def z420 := dagTraceTags z19 5 (dagTagBases s45StockWords 0x39260441 0x32036444 5) 4 z299
def zd8 := dagTrace z19 s45StockWords 4 z299
def z236 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z77 := dagMoves z236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z387 : DagMovesOK z19 s45Goal 25 z77 := dagMovesOfCheck (by decide +kernel)
def z249 := dagCheckNode z19 s45Goal z181 (dagKnownCloses s45Goal zac) 3 zd8 z77 z179 z2fa z420
def z2f7 (token : Nat) : Bool :=
  let s := rootState s45StockWords 4 token
  !dagAllowedRoot z81 s.2.1 || dagLocal z19 s45Goal z181 (dagKnownCloses s45Goal zac) s ||
  dagRef 3 zd8 z77 z179 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c0 : treeBlock 0 64 z2f7 = true := by decide +kernel
theorem z355 : dagCheckRoots z19 s45Goal z181 (dagKnownCloses s45Goal zac) z81 (dagRef 3 zd8 z77 z179 0) s45StockWords 4 = true := z1c0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2b9 : treeBlock 0 3 z249 = true := by decide +kernel
theorem z300 : treeBlock 0 3 z249 = true := z2b9
theorem z3c1 : Known zac := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z409) z10) z7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z187 : Lower z19 s45StockWords s45Goal 5 := by
  apply lowerDag _ _ _ _ z387 _ _ _ z3c1 _ z355 z300
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s45StockWords; decide +kernel
  · decide +kernel
  · simp only [zac, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def z149 : Nat := 0x2d6b
abbrev s46Goal : Nat := sGoal &&& z149
abbrev s46StockWords : List Nat := projectDAGStock z149 sBase [0, 1, 5, 6, 8, 2]
def z3e6 : (Nat × List Nat × Nat × Nat) := (z149, s46StockWords, 4, s46Goal)
def z215 := unpackWitnesses s46StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2b : Lower z149 s46StockWords s46Goal 4 := by
  apply essentialLift (witnesses := z215) (cut := z28)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s7StockWords) (by decide +kernel)
  · exact z7
  · decide +kernel
def z15d : Nat := 0x4e73
abbrev s47Goal : Nat := sGoal &&& z15d
abbrev s47StockWords : List Nat := projectDAGStock z15d sBase [0, 1, 5, 6, 9, 2]
def z2b2 : (Nat × List Nat × Nat × Nat) := (z15d, s47StockWords, 4, s47Goal)
def z44e (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b5cc5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z244 : Lower z15d s47StockWords s47Goal 4 := by
  apply lowerRelabelMasked z44e z2b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z23 : Nat := 0x39c07
abbrev s48Goal : Nat := sGoal &&& z23
abbrev s48StockWords : List Nat := projectDAGStock z23 sBase [0, 2, 5, 6, 7, 3]
def z2a9 : (Nat × List Nat × Nat × Nat) := (z23, s48StockWords, 6, s48Goal)
def za1 : List (Nat × List Nat × Nat × Nat) := [z26f, z1f6, z162, z2a7, z392]
def z180 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 2, 12, 15, 0, 0, 0, 0, 0, 0, 0, 10, 1, 16, 17, 10, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def z2ba : (Nat × Nat) := (0x220f0803c140f0083c220c05030200b0502c020b088080202050000200, 13)
def zb5 := unpackWitnesses s48StockWords []
def z1a4 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x2210021100201001f170c006c40060c000000058800001424c400001213cc0f 0x180285807120104807149344cca1101c3d880e628b4ca4d01d280a0901c98ca4601e08070201d10ca4301e04073003edc0f5703bac0e95039a00de00369c0d5002f300b8b02d2007c701b1405c000f 10 4 12 5 1 4
def z2b3 : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x51803b000e580e412691328880e48072205e06207b1434075a05c002d001424071203e001b000f1805c0652101e080e88070201e0 i
def z410 := dagTraceTags z23 13 (dagTagBases s48StockWords 0x3c0018c038780c3e000f 0x329110852a9288944215 13) 5 z2b3
def zeb := dagTrace z23 s48StockWords 5 z2b3
def z260 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c8305b9a07a928398a418a2c 5 i.val)
def z12f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c8305b9a07a928398a418a2c 5 i.val)
def z22e : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1fd67fc, 0), (0x800, 4), (0x1, 12), (0x2, 16)], [(0x8000, 4), (0x1000, 12), (0x20000, 16)])], z260, z12f)]
def z79 := dagMoves z22e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z335 : DagMovesOK z23 s48Goal 25 z79 := dagMovesOfCheck (by decide +kernel)
def z3b := dagCheckNode z23 s48Goal z180 (dagKnownCloses s48Goal za1) 25 zeb z79 z1a4 z2ba z410
def z2da (token : Nat) : Bool :=
  let s := rootState s48StockWords 5 token
  !dagAllowedRoot zb5 s.2.1 || dagLocal z23 s48Goal z180 (dagKnownCloses s48Goal za1) s ||
  dagRef 25 zeb z79 z1a4 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1ac : treeBlock 0 64 z2da = true := by decide +kernel
theorem z3a4 : dagCheckRoots z23 s48Goal z180 (dagKnownCloses s48Goal za1) zb5 (dagRef 25 zeb z79 z1a4 0) s48StockWords 5 = true := z1ac
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2c7 : treeBlock 0 16 z3b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z276 : treeBlock 16 9 z3b = true := by decide +kernel
theorem z259 : treeBlock 0 25 z3b = true := (@treeBlock_merge 0 16 9 z3b z2c7 z276)
theorem z2e7 : treeBlock 0 25 z3b = true := z259
theorem z362 : Known za1 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z2ac) z182) z85) z18c) z10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z26 : Lower z23 s48StockWords s48Goal 6 := by
  apply lowerDag _ _ _ _ z335 _ _ _ z362 _ z3a4 z2e7
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s48StockWords; decide +kernel
  · decide +kernel
  · simp only [za1, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def zb3 : Nat := 0x39ce0
abbrev s49Goal : Nat := sGoal &&& zb3
abbrev s49StockWords : List Nat := projectDAGStock zb3 sBase [1, 2, 5, 6, 7, 3]
def z478 : (Nat × List Nat × Nat × Nat) := (zb3, s49StockWords, 6, s49Goal)
def z3e2 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a92820c4101cc5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3cf : Lower zb3 s49StockWords s49Goal 6 := by
  apply lowerRelabelMasked z3e2 z26
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1b : Nat := 0x5ac0b
abbrev s50Goal : Nat := sGoal &&& z1b
abbrev s50StockWords : List Nat := projectDAGStock z1b sBase [0, 2, 5, 6, 8, 3]
def z3ea : (Nat × List Nat × Nat × Nat) := (z1b, s50StockWords, 6, s50Goal)
def zbb : List (Nat × List Nat × Nat × Nat) := [z1f6, z2ae, z1e6, z35e]
def z17d : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 15, 18, 0, 0, 0, 0, 0, 0, 0, 0, 10, 1, 3, 13, 16, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def z2df : (Nat × Nat) := (0x80481a1201848200f0503c200b0682c140b0082c2000068001400018000200, 14)
def z99 := unpackWitnesses s50StockWords []
def z174 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xbc400b8400b4400b06930000098c00765c1001b164800001720015200141000004c4003d00f 0x740a1b01c5c0717010658d1831c580a13620b8c50e008064b31629b5883432a50ca5232884c51101134020e01c38070f32a340a8b0282807283292007830280c044531d100a820280404b503ef00f6903b800ea6039700dec036680d5502f400b8c02d2407c701b1805c000f 10 4 12 5 1 4
def z2b0 : (Nat → Nat × Nat) := fun i => decodeNode 5 16 0x51d06e0039b06a0c69663960217051605e06531c4136511023105c0654d038e054d05a0050a038a03e003c8036002e063a1054102230501024101e0 i
def z43b := dagTraceTags z1b 14 (dagTagBases s50StockWords 0xf803800078061f078001f 0x944188a94c42444b30823 14) 5 z2b0
def z112 := dagTrace z1b s50StockWords 5 z2b0
def z237 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49822a7b82c5c128398a4189b2 5 i.val)
def z130 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49822a7b82c5c128398a4189b2 5 i.val)
def z265 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1fadbfc, 0), (0x400, 6), (0x2, 12), (0x1, 18)], [(0x10000, 6), (0x2000, 12), (0x40000, 18)])], z237, z130)]
def zb7 := dagMoves z265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z321 : DagMovesOK z1b s50Goal 25 zb7 := dagMovesOfCheck (by decide +kernel)
def z36 := dagCheckNode z1b s50Goal z17d (dagKnownCloses s50Goal zbb) 30 z112 zb7 z174 z2df z43b
def z31a (token : Nat) : Bool :=
  let s := rootState s50StockWords 5 token
  !dagAllowedRoot z99 s.2.1 || dagLocal z1b s50Goal z17d (dagKnownCloses s50Goal zbb) s ||
  dagRef 30 z112 zb7 z174 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1af : treeBlock 0 64 z31a = true := by decide +kernel
theorem z3b3 : dagCheckRoots z1b s50Goal z17d (dagKnownCloses s50Goal zbb) z99 (dagRef 30 z112 zb7 z174 0) s50StockWords 5 = true := z1af
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2d4 : treeBlock 0 16 z36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z292 : treeBlock 16 14 z36 = true := by decide +kernel
theorem z269 : treeBlock 0 30 z36 = true := (@treeBlock_merge 0 16 14 z36 z2d4 z292)
theorem z2b7 : treeBlock 0 30 z36 = true := z269
theorem z356 : Known zbb := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z2a4) z21) z242) z18c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zd : Lower z1b s50StockWords s50Goal 6 := by
  apply lowerDag _ _ _ _ z321 _ _ _ z356 _ z3b3 z2b7
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s50StockWords; decide +kernel
  · decide +kernel
  · simp only [zbb, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def zb8 : Nat := 0x5ad60
abbrev s51Goal : Nat := sGoal &&& zb8
abbrev s51StockWords : List Nat := projectDAGStock zb8 sBase [1, 2, 5, 6, 8, 3]
def z47d : (Nat × List Nat × Nat × Nat) := (zb8, s51StockWords, 6, s51Goal)
def z43f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a92720c41400c5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3ab : Lower zb8 s51StockWords s51Goal 6 := by
  apply lowerRelabelMasked z43f zd
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z16c : Nat := 0x681ad
abbrev s52Goal : Nat := sGoal &&& z16c
abbrev s52StockWords : List Nat := projectDAGStock z16c sBase [0, 1, 5, 7, 8, 3]
def z3fe : (Nat × List Nat × Nat × Nat) := (z16c, s52StockWords, 5, s52Goal)
def z42d (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c1cd62d4f945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3d2 : Lower z16c s52StockWords s52Goal 5 := by
  apply lowerRelabelMasked z42d z187
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z156 : Nat := 0x6b40d
abbrev s53Goal : Nat := sGoal &&& z156
abbrev s53StockWords : List Nat := projectDAGStock z156 sBase [0, 2, 5, 7, 8, 3]
def z2a6 : (Nat × List Nat × Nat × Nat) := (z156, s53StockWords, 6, s53Goal)
def z3fa (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c14d6396f94528398a408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z25d : Lower z156 s53StockWords s53Goal 6 := by
  apply lowerRelabelMasked z3fa z26
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z153 : Nat := 0x7380e
abbrev s54Goal : Nat := sGoal &&& z153
abbrev s54StockWords : List Nat := projectDAGStock z153 sBase [0, 2, 6, 7, 8, 3]
def z2a2 : (Nat × List Nat × Nat × Nat) := (z153, s54StockWords, 6, s54Goal)
def z439 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49aded63a0a94528398a408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z225 : Lower z153 s54StockWords s54Goal 6 := by
  apply lowerRelabelMasked z439 zd
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z165 : Nat := 0x9cc13
abbrev s55Goal : Nat := sGoal &&& z165
abbrev s55StockWords : List Nat := projectDAGStock z165 sBase [0, 2, 5, 6, 9, 3]
def z40e : (Nat × List Nat × Nat × Nat) := (z165, s55StockWords, 4, s55Goal)
def z406 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4945ac4a1c75a8d32c1e320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z347 : Lower z165 s55StockWords s55Goal 4 := by
  apply lowerRelabelMasked z406 z2b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z20 : Nat := 0xad415
abbrev s56Goal : Nat := sGoal &&& z20
abbrev s56StockWords : List Nat := projectDAGStock z20 sBase [0, 2, 5, 7, 9, 3]
def z422 : (Nat × List Nat × Nat × Nat) := (z20, s56StockWords, 5, s56Goal)
def zba : List (Nat × List Nat × Nat × Nat) := [z162]
def z18b : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 12, 15, 0, 0, 0, 0, 0, 0, 0, 0, 10, 4, 14, 17, 19, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def z2ec : (Nat × Nat) := (0x983c220f0503c080f088301c0c088081400, 8)
def z9c := unpackWitnesses s56StockWords []
def z188 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x3 0x6ead0f 4 2 6 1 1 2
def z295 : (Nat → Nat × Nat) := fun i => decodeNode 2 8 0xb83c i
def z435 := dagTraceTags z20 8 (dagTagBases s56StockWords 0xf0000ef10c03 0xca944a212510 8) 4 z295
def zc5 := dagTrace z20 s56StockWords 4 z295
def z228 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47495064daf5c528398a418022 5 i.val)
def z122 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47495064daf5c528398a418022 5 i.val)
def z22a : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1f52bfa, 0), (0x1, 2), (0x1000, 3), (0x4000, 5), (0x400, 7)], [(0x4, 2), (0x8000, 3), (0x80000, 5), (0x20000, 7)])], z228, z122)]
def z7f := dagMoves z22a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z391 : DagMovesOK z20 s56Goal 25 z7f := dagMovesOfCheck (by decide +kernel)
def z261 := dagCheckNode z20 s56Goal z18b (dagKnownCloses s56Goal zba) 2 zc5 z7f z188 z2ec z435
def z303 (token : Nat) : Bool :=
  let s := rootState s56StockWords 4 token
  !dagAllowedRoot z9c s.2.1 || dagLocal z20 s56Goal z18b (dagKnownCloses s56Goal zba) s ||
  dagRef 2 zc5 z7f z188 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c1 : treeBlock 0 64 z303 = true := by decide +kernel
theorem z379 : dagCheckRoots z20 s56Goal z18b (dagKnownCloses s56Goal zba) z9c (dagRef 2 zc5 z7f z188 0) s56StockWords 4 = true := z1c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2e4 : treeBlock 0 2 z261 = true := by decide +kernel
theorem z318 : treeBlock 0 2 z261 = true := z2e4
theorem z3a2 : Known zba := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z177 : Lower z20 s56StockWords s56Goal 5 := by
  apply lowerDag _ _ _ _ z391 _ _ _ z3a2 _ z379 z318
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s56StockWords; decide +kernel
  · decide +kernel
  · simp only [zba, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def z63 : Nat := 0xad6a0
abbrev s57Goal : Nat := sGoal &&& z63
abbrev s57StockWords : List Nat := projectDAGStock z63 sBase [1, 2, 5, 7, 9, 3]
def z477 : (Nat × List Nat × Nat × Nat) := (z63, s57StockWords, 5, s57Goal)
def z451 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a90620c4909c05 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z32a : Lower z63 s57StockWords s57Goal 5 := by
  apply lowerRelabelMasked z451 z177
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z137 : Nat := 0xe039c
abbrev s58Goal : Nat := sGoal &&& z137
abbrev s58StockWords : List Nat := projectDAGStock z137 sBase [0, 1, 7, 8, 9, 3]
def z45d : (Nat × List Nat × Nat × Nat) := (z137, s58StockWords, 4, s58Goal)
def z43e (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab483dcd62e6a944c92a0e120062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z360 : Lower z137 s58StockWords s58Goal 4 := by
  apply lowerRelabelMasked z43e z2b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z166 : Nat := 0x7000e7
abbrev s59Goal : Nat := sGoal &&& z166
abbrev s59StockWords : List Nat := projectDAGStock z166 sBase [0, 1, 5, 6, 7, 4]
def z29f : (Nat × List Nat × Nat × Nat) := (z166, s59StockWords, 4, s59Goal)
def z20a := unpackWitnesses s59StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z267 : Lower z166 s59StockWords s59Goal 4 := by
  apply essentialLift (witnesses := z20a) (cut := z78)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s25StockWords) (by decide +kernel)
  · exact z3a1
  · decide +kernel
def z13c : Nat := 0x701c07
abbrev s60Goal : Nat := sGoal &&& z13c
abbrev s60StockWords : List Nat := projectDAGStock z13c sBase [0, 2, 5, 6, 7, 4]
def z2ab : (Nat × List Nat × Nat × Nat) := (z13c, s60StockWords, 6, s60Goal)
def z45c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bce5183ed4ab9a200528398a41b14b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z25c : Lower z13c s60StockWords s60Goal 6 := by
  apply lowerRelabelMasked z45c z26
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z15f : Nat := 0x701ce0
abbrev s61Goal : Nat := sGoal &&& z15f
abbrev s61StockWords : List Nat := projectDAGStock z15f sBase [1, 2, 5, 6, 7, 4]
def z411 : (Nat × List Nat × Nat × Nat) := (z15f, s61StockWords, 6, s61Goal)
def z404 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bce5183ed4ab9a72992820c410314b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z359 : Lower z15f s61StockWords s61Goal 6 := by
  apply lowerRelabelMasked z404 z26
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z16e : Nat := 0x738007
abbrev s62Goal : Nat := sGoal &&& z16e
abbrev s62StockWords : List Nat := projectDAGStock z16e sBase [0, 3, 5, 6, 7, 4]
def z454 : (Nat × List Nat × Nat × Nat) := (z16e, s62StockWords, 6, s62Goal)
def z3f4 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bce4e6bd9402e0aa8528398a488ec2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z35b : Lower z16e s62StockWords s62Goal 6 := by
  apply lowerRelabelMasked z3f4 zd
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z8a : Nat := 0x7380e0
abbrev s63Goal : Nat := sGoal &&& z8a
abbrev s63StockWords : List Nat := projectDAGStock z8a sBase [1, 3, 5, 6, 7, 4]
def z47f : (Nat × List Nat × Nat × Nat) := (z8a, s63StockWords, 6, s63Goal)
def z455 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bce4e6bd942ae0aa992820c41882c7 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z322 : Lower z8a s63StockWords s63Goal 6 := by
  apply lowerRelabelMasked z455 zd
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z135 : Nat := 0xb0016b
abbrev s64Goal : Nat := sGoal &&& z135
abbrev s64StockWords : List Nat := projectDAGStock z135 sBase [0, 1, 5, 6, 8, 4]
def z400 : (Nat × List Nat × Nat × Nat) := (z135, s64StockWords, 4, s64Goal)
def z1e5 := unpackWitnesses s64StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3bb : Lower z135 s64StockWords s64Goal 4 := by
  apply essentialLift (witnesses := z1e5) (cut := z80)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s29StockWords) (by decide +kernel)
  · exact z258
  · decide +kernel
def z16a : Nat := 0xb02c0b
abbrev s65Goal : Nat := sGoal &&& z16a
abbrev s65StockWords : List Nat := projectDAGStock z16a sBase [0, 2, 5, 6, 8, 4]
def z2a5 : (Nat × List Nat × Nat × Nat) := (z16a, s65StockWords, 6, s65Goal)
def z458 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b4e5185df4ab86c00528398a46894b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z23b : Lower z16a s65StockWords s65Goal 6 := by
  apply lowerRelabelMasked z458 zd
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z144 : Nat := 0xb02d60
abbrev s66Goal : Nat := sGoal &&& z144
abbrev s66StockWords : List Nat := projectDAGStock z144 sBase [1, 2, 5, 6, 8, 4]
def z40c : (Nat × List Nat × Nat × Nat) := (z144, s66StockWords, 6, s66Goal)
def z449 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b4e5185df4ab90c2992720c416814b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z31e : Lower z144 s66StockWords s66Goal 6 := by
  apply lowerRelabelMasked z449 zd
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z14c : Nat := 0xd0340d
abbrev s67Goal : Nat := sGoal &&& z14c
abbrev s67StockWords : List Nat := projectDAGStock z14c sBase [0, 2, 5, 7, 8, 4]
def z42b : (Nat × List Nat × Nat × Nat) := (z14c, s67StockWords, 6, s67Goal)
def z42f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace51831f6139abb8d28398a450680 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z368 : Lower z14c s67StockWords s67Goal 6 := by
  apply lowerRelabelMasked z42f zd
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z138 : Nat := 0xd6800d
abbrev s68Goal : Nat := sGoal &&& z138
abbrev s68StockWords : List Nat := projectDAGStock z138 sBase [0, 3, 5, 7, 8, 4]
def z434 : (Nat × List Nat × Nat × Nat) := (z138, s68StockWords, 6, s68Goal)
def z431 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace0e6b296bad4010d28398a40be32 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3b1 : Lower z138 s68StockWords s68Goal 6 := by
  apply lowerRelabelMasked z431 z26
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z163 : Nat := 0xd6b400
abbrev s69Goal : Nat := sGoal &&& z163
abbrev s69StockWords : List Nat := projectDAGStock z163 sBase [2, 3, 5, 7, 8, 4]
def z423 : (Nat × List Nat × Nat × Nat) := (z163, s69StockWords, 6, s69Goal)
def z41a (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace0e5bd3192147634c520c41a02d7 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3a5 : Lower z163 s69StockWords s69Goal 6 := by
  apply lowerRelabelMasked z41a zd
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z14a : Nat := 0xe7000e
abbrev s70Goal : Nat := sGoal &&& z14a
abbrev s70StockWords : List Nat := projectDAGStock z14a sBase [0, 3, 6, 7, 8, 4]
def z432 : (Nat × List Nat × Nat × Nat) := (z14a, s70StockWords, 6, s70Goal)
def z413 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4dee6d596bac2a10d28398a480232 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z398 : Lower z14a s70StockWords s70Goal 6 := by
  apply lowerRelabelMasked z413 zd
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z13b : Nat := 0xe73800
abbrev s71Goal : Nat := sGoal &&& z13b
abbrev s71StockWords : List Nat := projectDAGStock z13b sBase [2, 3, 6, 7, 8, 4]
def z3d7 : (Nat × List Nat × Nat × Nat) := (z13b, s71StockWords, 6, s71Goal)
def z3e8 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4dee52611920eb634c520c41056d7 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z353 : Lower z13b s71StockWords s71Goal 6 := by
  apply lowerRelabelMasked z3e8 z26
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z169 : Nat := 0x1300273
abbrev s72Goal : Nat := sGoal &&& z169
abbrev s72StockWords : List Nat := projectDAGStock z169 sBase [0, 1, 5, 6, 9, 4]
def z1fe : (Nat × List Nat × Nat × Nat) := (z169, s72StockWords, 4, s72Goal)
def z421 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b4e5183dcd62f0aad109398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z17f : Lower z169 s72StockWords s72Goal 4 := by
  apply lowerRelabelMasked z421 z2b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z15c : Nat := 0x16002d6
abbrev s73Goal : Nat := sGoal &&& z15c
abbrev s73StockWords : List Nat := projectDAGStock z15c sBase [0, 1, 6, 7, 9, 4]
def z203 : (Nat × List Nat × Nat × Nat) := (z15c, s73StockWords, 4, s73Goal)
def z3de (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17a4e5183dcd62f0aad909298e320022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z176 : Lower z15c s73StockWords s73Goal 4 := by
  apply lowerRelabelMasked z3de z2b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z9d : Nat := 0x1605ac0
abbrev s74Goal : Nat := sGoal &&& z9d
abbrev s74StockWords : List Nat := projectDAGStock z9d sBase [1, 2, 6, 7, 9, 4]
def z480 : (Nat × List Nat × Nat × Nat) := (z9d, s74StockWords, 5, s74Goal)
def z43c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17a4e51c42cfaa5a75190520c4e0b00b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z39c : Lower z9d s74StockWords s74Goal 5 := by
  apply lowerRelabelMasked z43c z177
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z148 : Nat := 0x318c63
abbrev s75Goal : Nat := sGoal &&& z148
abbrev s75StockWords : List Nat := projectDAGStock z148 sBase [0, 1, 2, 3, 5, 6, 4]
def z42e : (Nat × List Nat × Nat × Nat) := (z148, s75StockWords, 5, s75Goal)
def z1e7 := unpackWitnesses s75StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z241 : Lower z148 s75StockWords s75Goal 5 := by
  apply essentialLift (witnesses := z1e7) (cut := z65)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s39StockWords) (by decide +kernel)
  · exact z337
  · decide +kernel
def z24 : Nat := 0x5294a5
abbrev s76Goal : Nat := sGoal &&& z24
abbrev s76StockWords : List Nat := projectDAGStock z24 sBase [0, 1, 2, 3, 5, 7, 4]
def z3e4 : (Nat × List Nat × Nat × Nat) := (z24, s76StockWords, 5, s76Goal)
def zb6 : List (Nat × List Nat × Nat × Nat) := [z2b1]
def z191 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 15, 2, 7, 12, 0, 0, 0, 0, 0, 0, 10, 17, 20, 22, 10, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def z2e2 : (Nat × Nat) := (0x0, 0)
def zbf := unpackWitnesses s76StockWords []
def z193 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z29b : (Nat → Nat × Nat) := fun _ => (0,0)
def z45b := dagTraceTags z24 0 (dagTagBases s76StockWords 0x0 0x0 0) 4 z29b
def z119 := dagTrace z24 s76StockWords 4 z29b
def z26b : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def za5 := dagMoves z26b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z37e : DagMovesOK z24 s76Goal 25 za5 := dagMovesOfCheck (by decide +kernel)
def z328 := dagCheckNode z24 s76Goal z191 (dagKnownCloses s76Goal zb6) 0 z119 za5 z193 z2e2 z45b
def z4b (token : Nat) : Bool :=
  let s := rootState s76StockWords 4 token
  !dagAllowedRoot zbf s.2.1 || dagLocal z24 s76Goal z191 (dagKnownCloses s76Goal zb6) s ||
  dagRef 0 z119 za5 z193 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1b1 : treeBlock 0 64 z4b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z194 : treeBlock 64 64 z4b = true := by decide +kernel
theorem z126 : treeBlock 0 128 z4b = true := (@treeBlock_merge 0 64 64 z4b z1b1 z194)
theorem z358 : dagCheckRoots z24 s76Goal z191 (dagKnownCloses s76Goal zb6) zbf (dagRef 0 z119 za5 z193 0) s76StockWords 4 = true := z126
theorem z2bf : treeBlock 0 0 z328 = true := rfl
theorem z351 : Known zb6 := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z23c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z365 : Lower z24 s76StockWords s76Goal 5 := by
  apply lowerDag _ _ _ _ z37e _ _ _ z351 _ z358 z2bf
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s76StockWords; decide +kernel
  · decide +kernel
  · simp only [zb6, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def z1e1 : Nat := 0x6318c6
abbrev s77Goal : Nat := sGoal &&& z1e1
abbrev s77StockWords : List Nat := projectDAGStock z1e1 sBase [0, 1, 2, 3, 6, 7, 4]
def z209 := unpackWitnesses s77StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z36c : Lower z1e1 s77StockWords s77Goal 5 := by
  apply essentialLift (witnesses := z209) (cut := z1d)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s40StockWords) (by decide +kernel)
  · exact z35
  · decide +kernel
def z154 : Nat := 0x94a529
abbrev s78Goal : Nat := sGoal &&& z154
abbrev s78StockWords : List Nat := projectDAGStock z154 sBase [0, 1, 2, 3, 5, 8, 4]
def z40b : (Nat × List Nat × Nat × Nat) := (z154, s78StockWords, 5, s78Goal)
def z3db (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b52f59c54d8398f92d272a0c410061 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z32b : Lower z154 s78StockWords s78Goal 5 := by
  apply lowerRelabelMasked z3db z36c
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z170 : Nat := 0xc6318c
abbrev s79Goal : Nat := sGoal &&& z170
abbrev s79StockWords : List Nat := projectDAGStock z170 sBase [0, 1, 2, 3, 7, 8, 4]
def z3f8 : (Nat × List Nat × Nat × Nat) := (z170, s79StockWords, 5, s79Goal)
def z417 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f69c1ed6396a945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z384 : Lower z170 s79StockWords s79Goal 5 := by
  apply lowerRelabelMasked z417 z241
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z210 : Nat := 0x3def
abbrev s80Goal : Nat := sGoal &&& z210
abbrev s80StockWords : List Nat := projectDAGStock z210 sBase [0, 1, 5, 6, 7, 8, 2]
def z1f8 := unpackWitnesses s80StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z21f : Lower z210 s80StockWords s80Goal 5 := by
  apply essentialLift (witnesses := z1f8) (cut := z19)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s45StockWords) (by decide +kernel)
  · exact z187
  · decide +kernel
def zaf : Nat := 0x5ef7
abbrev s81Goal : Nat := sGoal &&& zaf
abbrev s81StockWords : List Nat := projectDAGStock zaf sBase [0, 1, 5, 6, 7, 9, 2]
def z2ad : (Nat × List Nat × Nat × Nat) := (zaf, s81StockWords, 5, s81Goal)
def z430 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b5cc5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z185 : Lower zaf s81StockWords s81Goal 5 := by
  apply lowerRelabelMasked z430 z21f
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z136 : Nat := 0x39ce7
abbrev s82Goal : Nat := sGoal &&& z136
abbrev s82StockWords : List Nat := projectDAGStock z136 sBase [0, 1, 2, 5, 6, 7, 3]
def z41d : (Nat × List Nat × Nat × Nat) := (z136, s82StockWords, 6, s82Goal)
def z207 := unpackWitnesses s82StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z247 : Lower z136 s82StockWords s82Goal 6 := by
  apply essentialLift (witnesses := z207) (cut := zb3)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s49StockWords) (by decide +kernel)
  · exact z3cf
  · decide +kernel
def z14f : Nat := 0x5ad6b
abbrev s83Goal : Nat := sGoal &&& z14f
abbrev s83StockWords : List Nat := projectDAGStock z14f sBase [0, 1, 2, 5, 6, 8, 3]
def z418 : (Nat × List Nat × Nat × Nat) := (z14f, s83StockWords, 6, s83Goal)
def z1fc := unpackWitnesses s83StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z26a : Lower z14f s83StockWords s83Goal 6 := by
  apply essentialLift (witnesses := z1fc) (cut := zb8)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s51StockWords) (by decide +kernel)
  · exact z3ab
  · decide +kernel
def z172 : Nat := 0x6b5ad
abbrev s84Goal : Nat := sGoal &&& z172
abbrev s84StockWords : List Nat := projectDAGStock z172 sBase [0, 1, 2, 5, 7, 8, 3]
def z457 : (Nat × List Nat × Nat × Nat) := (z172, s84StockWords, 6, s84Goal)
def z419 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c14d6396f945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3a0 : Lower z172 s84StockWords s84Goal 6 := by
  apply lowerRelabelMasked z419 z247
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z161 : Nat := 0x739ce
abbrev s85Goal : Nat := sGoal &&& z161
abbrev s85StockWords : List Nat := projectDAGStock z161 sBase [0, 1, 2, 6, 7, 8, 3]
def z3ee : (Nat × List Nat × Nat × Nat) := (z161, s85StockWords, 6, s85Goal)
def z444 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49aded63a0a945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z34b : Lower z161 s85StockWords s85Goal 6 := by
  apply lowerRelabelMasked z444 z26a
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1a : Nat := 0x7bc0f
abbrev s86Goal : Nat := sGoal &&& z1a
abbrev s86StockWords : List Nat := projectDAGStock z1a sBase [0, 2, 5, 6, 7, 8, 3]
def z426 : (Nat × List Nat × Nat × Nat) := (z1a, s86StockWords, 8, s86Goal)
def zab : List (Nat × List Nat × Nat × Nat) := [z2a9, z3ea, z2a6, z2a2, z40f, z26f, z162, z2a7, z2ae, z3da, z2af, z2a0, z2a1, z1e6, z35e, z469]
def z19d : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 2, 12, 15, 18, 0, 0, 0, 0, 0, 0, 10, 1, 3, 13, 16, 17, 10, 10, 10, 10, 10, 10], rfl⟩
def z2ce : (Nat × Nat) := (0x2212080481a1205048061200848220f0803c1a0f0503c060f0083c220c080301a0c05030060c00830220b0802c1a0b0502c060b0082c2202080081a02050080602008082000068001400018000200, 35)
def z87 := unpackWitnesses s86StockWords []
def z18d : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xb68c000b50c000b486ca40002c81b012be10002bc10002b63ad04000ac84000ab0e94ca38e8c1a284000a090000a00672700026c39a840009a0666100000009792507938400093064829184000910640288421e10002164850612182140000002042000202100000000001fc37c19de90001da200000000001d240001ce20001cc16f21ba10001ae66b05aa1681400000019c2668400000000000001943621972b5c040000001665000000000015e400015a2000158151a53e44d913414c092e14a8926248880004804000478400000011c14494000440400000010e100010c140940000000fe200000003e8800037b80003590000340c0000000cc20000ca10000bc70000ae70000ac10000a630000000288800000009e200009c1232086321048211f880001f040001e840001c9070100006e11a88000000000016a0543148450113080001284000120400010103e100003c10e0800000000000a20014 0xdfca031d9016c021c2c40629a02ec07378050c3c40611a06f40d16a021b701c604a02fd90370050ba01c5e0142f24d17b880bb0285d0082dc0a16ec68b89405b01a2d407383e99bec4ce34a67119318c680c4334609942f8c7372081b40345c8142d007360c81a73404d0082bccd336651af92c57b106b4ca95a03cad03422e1c2c64b338c6cb03365719a6a80d958054aa640d29a027807148068a3034cfb146924b346c54a4314518091130e34126ca86205399b298c794a06ca20344f80e27c0d1406809e0284d81426ccd138c809a03421fa267710b33285b2642d5b206a4d0b426813f0421f820ac80d556068a90295081427407532023430084700e25b0e2726289101d400042300711602019c3849b10240045120207e00848ca0240ca1140201892c4598a2280202f8708e6364698a23007512039380080b7a225e5092b28094329491944dcc511e03a8801c3f80421b0e1000528492d41c962080ae6c010806343f00e1f80d82b8708563640b1a1fc0de6806c130353e80ecd4020e20387ac389618a1d4074d002530011310041c00a0dc02007c383b98a1d0074da038600083ab201d0c70de0200692c3798a1b80200b870726203899b1c0044da0212b008027a21ed908f2c807831d3b18e4a8c50e60526c028350094bc044c20106864034e1c1a24b24c054620299480419a4b4cb2586402b94004188cd0c0020600363561c80f0e0ce66c633343081bc940d80206a5f01193804164c70a40504a01c2280816cca0a20504901c22008120040b66684701c2800e164d009e05055028210081340708202055040280081400d0a6c40520352881493c046840104d0342400e1200a0966284a0352481491c07682010450402201a108100820685d3412e19a968ca4b063b403142b8209580d4a80524e0282600e91807086024400111f8040f70e076052390111b0080eccd4700251b0101c9a00e00d06c0683c3358a18a0e80a46e02635012910088d002065258303141701a8a40485802228010130040c0ca05c6522b012848080b0cd0560802902914014098074626522f3158118a0b40d45402627012880088940204203a1e01c0c80886c04030020213290b8090740483a0501f3140f00e87004c360101801c0c014064cd02e050233291118a08007434038160130a809050044260100f0290501401c04412038060100798e814048160200b01e06b1003007c1402209008030140180700e650050340898e840c501c052080280200980c04804022010085983fa601fa7c0fb8707bbe03d4481e6d60ef5e0768003aa1c1bcf80dd3306d3582f97817a480ba3e03f1981d8900dc2405e0001f 14 5 12 8 1 5
def z29d : (Nat → Nat × Nat) := fun i => decodeNode 8 20 0x640c7340b4340c5334b4c40c2340c2328b4940bf640bf31cb4c40ba934bc028ba010ba028b4940b5634b7034b501cb501cb407f000359992cac336ac620af334ac034ad02aac03499640aa02999620a2336a231ea2036a2314a3012a3034a2028993409e0349f0289e01d996409a3349b0349a0119907e0094288c389694088329886209332888940903289001d88636893148901d893148a0088a01c8901c8806f00c38866367d92d8292c8202b826347d634800377d0367e01d7d06e006426cc387a6406c31d6c3147731c6c6407431c740296c6206d3366d0116d3146e0086e0106d0286c05f00c395fc386892c683365f92d6492c6402b643345f334620375f036600115f05e003413f3353f3345b3293f3405931d3f0413f0353f040550293f6204f0354f0294f034500114f0283f0344d01d3f3144703547029470284801d4701c3f04044034440123f04041034410113f0083f03f00c383d335343353b0293434038034380133403436012340083403b0092c323292532830315253292e035253342b0402b0132502928028280122501d26008250370032913314133292101d133141b01d1b0281d0131b0081b01c133341702818028170131301213011130081302f0031d013140131d0f029016200901f0901e0b0110900809028013280501c06034050130101201011010080101f00 i
def z3f0 := dagTraceTags z1a 35 (dagTagBases s86StockWords 0x1ffe000003f00000000007e07e000003f00007e00007c003ffc000000007ff 0x1861861840a28a28a5410410400451451462208208210c30c30c6061861863 35) 7 z29d
def zee := dagTrace z1a s86StockWords 7 z29d
def z25f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ad4d63a0f94528398a408062 5 i.val)
def z132 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ad4d63a0f94528398a408062 5 i.val)
def z250 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1f843f0, 0), (0x3, 2), (0x3000, 3), (0xc00, 7)], [(0xc, 2), (0x18000, 3), (0x60000, 7)])], z25f, z132)]
def zb9 := dagMoves z250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z354 : DagMovesOK z1a s86Goal 25 zb9 := dagMovesOfCheck (by decide +kernel)
def z1 := dagCheckNode z1a s86Goal z19d (dagKnownCloses s86Goal zab) 200 zee zb9 z18d z2ce z3f0
def z46 (token : Nat) : Bool :=
  let s := rootState s86StockWords 7 token
  !dagAllowedRoot z87 s.2.1 || dagLocal z1a s86Goal z19d (dagKnownCloses s86Goal zab) s ||
  dagRef 200 zee zb9 z18d 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c6 : treeBlock 0 64 z46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z197 : treeBlock 64 64 z46 = true := by decide +kernel
theorem z12a : treeBlock 0 128 z46 = true := (@treeBlock_merge 0 64 64 z46 z1c6 z197)
theorem z3ad : dagCheckRoots z1a s86Goal z19d (dagKnownCloses s86Goal zab) z87 (dagRef 200 zee zb9 z18d 0) s86StockWords 7 = true := z12a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2d2 : treeBlock 0 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z27c : treeBlock 16 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z27d : treeBlock 32 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z279 : treeBlock 48 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z271 : treeBlock 64 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z291 : treeBlock 80 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z286 : treeBlock 96 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z24c : treeBlock 112 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z263 : treeBlock 128 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z23a : treeBlock 144 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z227 : treeBlock 160 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z231 : treeBlock 176 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z239 : treeBlock 192 8 z1 = true := by decide +kernel
theorem z238 : treeBlock 0 200 z1 = true := (@treeBlock_merge 0 96 104 z1 (@treeBlock_merge 0 48 48 z1 (@treeBlock_merge 0 16 32 z1 z2d2 (@treeBlock_merge 16 16 16 z1 z27c z27d)) (@treeBlock_merge 48 16 32 z1 z279 (@treeBlock_merge 64 16 16 z1 z271 z291))) (@treeBlock_merge 96 48 56 z1 (@treeBlock_merge 96 16 32 z1 z286 (@treeBlock_merge 112 16 16 z1 z24c z263)) (@treeBlock_merge 144 32 24 z1 (@treeBlock_merge 144 16 16 z1 z23a z227) (@treeBlock_merge 176 16 8 z1 z231 z239))))
theorem z30d : treeBlock 0 200 z1 = true := z238
theorem z3ce : Known zab := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z456) z2a4) z21) z22d) z256) z234) z3cd) z242) z182) z85) z10) za0) z225) z25d) zd) z26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z9 : Lower z1a s86StockWords s86Goal 8 := by
  apply lowerDag _ _ _ _ z354 _ _ _ z3ce _ z3ad z30d
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s86StockWords; decide +kernel
  · decide +kernel
  · simp only [zab, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def zc3 : Nat := 0x7bde0
abbrev s87Goal : Nat := sGoal &&& zc3
abbrev s87StockWords : List Nat := projectDAGStock zc3 sBase [1, 2, 5, 6, 7, 8, 3]
def z47a : (Nat × List Nat × Nat × Nat) := (zc3, s87StockWords, 8, s87Goal)
def z452 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a9241882041cc5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z38a : Lower zc3 s87StockWords s87Goal 8 := by
  apply lowerRelabelMasked z452 z9
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z14e : Nat := 0xad6b5
abbrev s88Goal : Nat := sGoal &&& z14e
abbrev s88StockWords : List Nat := projectDAGStock z14e sBase [0, 1, 2, 5, 7, 9, 3]
def z3ec : (Nat × List Nat × Nat × Nat) := (z14e, s88StockWords, 5, s88Goal)
def z21b := unpackWitnesses s88StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z34d : Lower z14e s88StockWords s88Goal 5 := by
  apply essentialLift (witnesses := z21b) (cut := z63)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s57StockWords) (by decide +kernel)
  · exact z32a
  · decide +kernel
def z27 : Nat := 0xbdc17
abbrev s89Goal : Nat := sGoal &&& z27
abbrev s89StockWords : List Nat := projectDAGStock z27 sBase [0, 2, 5, 6, 7, 9, 3]
def z90 : List (Nat × List Nat × Nat × Nat) := [z2a9, z422, z1f6, z162, z40e]
def z19c : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 2, 12, 15, 0, 0, 0, 0, 0, 0, 0, 10, 1, 4, 14, 16, 17, 19, 10, 10, 10, 10, 10], rfl⟩
def z2f4 : (Nat × Nat) := (0x983c220f0803c140f0083c220c07030140c0802c1c0b0502c020b088082002020080202050000800, 18)
def z83 := unpackWitnesses s89StockWords []
def z19a : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x9a33040000092600240c4486308400411000000003a772200000381000001b10006a2a3538800000948000000009040023100062cb88002c2544a0800000000000000003d40000000000025804 0x1a18e3331c69268cd8d1880e310106d880d6501918e3002858c50a18d163142a92c52c54a1881218a2201e3e02258021080e243344466884c70fb1a03c385d26cb64b15b1b276344cc5494cd5198a120360206a800a8f0089500834c50698a0b014163280c0680b0e0e49b1b92c32c6c618a8b98a150361806a500a8980e92008140502007038140601c1525825880418a070110c010430e07c9b0e6201a63a30c505814850280803c0c0481008810085e0be74178882e8001f 11 4 12 6 1 4
def z298 : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x31030940c24d33634ccc730010c40a3005f024d9e92c798a2c6367a4b2862aa18828634798a9e33578cd2431478cd2131c840a9e6347c045e05e024d9292c498a1a636498a9231448ca16036480a9201d48021205d030e0193605880131d04c501029064b0662018c5060111802060280407810120404410080407c0 i
def z3eb := dagTraceTags z27 18 (dagTagBases s89StockWords 0x3e000000001c3c00f03e00307f00003f 0x3923082425102028950448213608204d 18) 6 z298
def z118 := dagTrace z27 s89StockWords 6 z298
def z25b : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z92 := dagMoves z25b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z344 : DagMovesOK z27 s89Goal 25 z92 := dagMovesOfCheck (by decide +kernel)
def z1e := dagCheckNode z27 s89Goal z19c (dagKnownCloses s89Goal z90) 55 z118 z92 z19a z2f4 z3eb
def z41 (token : Nat) : Bool :=
  let s := rootState s89StockWords 6 token
  !dagAllowedRoot z83 s.2.1 || dagLocal z27 s89Goal z19c (dagKnownCloses s89Goal z90) s ||
  dagRef 55 z118 z92 z19a 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1aa : treeBlock 0 64 z41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1a3 : treeBlock 64 64 z41 = true := by decide +kernel
theorem z129 : treeBlock 0 128 z41 = true := (@treeBlock_merge 0 64 64 z41 z1aa z1a3)
theorem z323 : dagCheckRoots z27 s89Goal z19c (dagKnownCloses s89Goal z90) z83 (dagRef 55 z118 z92 z19a 0) s89StockWords 6 = true := z129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2d3 : treeBlock 0 16 z1e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z28d : treeBlock 16 16 z1e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z28a : treeBlock 32 16 z1e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z27e : treeBlock 48 7 z1e = true := by decide +kernel
theorem z24d : treeBlock 0 55 z1e = true := (@treeBlock_merge 0 32 23 z1e (@treeBlock_merge 0 16 16 z1e z2d3 z28d) (@treeBlock_merge 32 16 7 z1e z28a z27e))
theorem z311 : treeBlock 0 55 z1e = true := z24d
theorem z34f : Known z90 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z347) z85) z18c) z177) z26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7d : Lower z27 s89StockWords s89Goal 7 := by
  apply lowerDag _ _ _ _ z344 _ _ _ z34f _ z323 z311
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s89StockWords; decide +kernel
  · decide +kernel
  · simp only [z90, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z9e : Nat := 0xbdee0
abbrev s90Goal : Nat := sGoal &&& z9e
abbrev s90StockWords : List Nat := projectDAGStock z9e sBase [1, 2, 5, 6, 7, 9, 3]
def z479 : (Nat × List Nat × Nat × Nat) := (z9e, s90StockWords, 7, s90Goal)
def z3fc (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a9041882901cc5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z374 : Lower z9e s90StockWords s90Goal 7 := by
  apply lowerRelabelMasked z3fc z7d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z206 : Nat := 0xdec1b
abbrev s91Goal : Nat := sGoal &&& z206
abbrev s91StockWords : List Nat := projectDAGStock z206 sBase [0, 2, 5, 6, 8, 9, 3]
def z214 := unpackWitnesses s91StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z19b : Lower z206 s91StockWords s91Goal 6 := by
  apply essentialLift (witnesses := z214) (cut := z1b)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s50StockWords) (by decide +kernel)
  · exact zd
  · decide +kernel
def za6 : Nat := 0xdef60
abbrev s92Goal : Nat := sGoal &&& za6
abbrev s92StockWords : List Nat := projectDAGStock za6 sBase [1, 2, 5, 6, 8, 9, 3]
def z481 : (Nat × List Nat × Nat × Nat) := (za6, s92StockWords, 6, s92Goal)
def z3f2 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8e418829400c5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3b4 : Lower za6 s92StockWords s92Goal 6 := by
  apply lowerRelabelMasked z3f2 z19b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z167 : Nat := 0xe83bd
abbrev s93Goal : Nat := sGoal &&& z167
abbrev s93StockWords : List Nat := projectDAGStock z167 sBase [0, 1, 5, 7, 8, 9, 3]
def z40d : (Nat × List Nat × Nat × Nat) := (z167, s93StockWords, 5, s93Goal)
def z424 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4839ac5aa6f944c92a0e120062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3c8 : Lower z167 s93StockWords s93Goal 5 := by
  apply lowerRelabelMasked z424 z21f
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z22 : Nat := 0x701ce7
abbrev s94Goal : Nat := sGoal &&& z22
abbrev s94StockWords : List Nat := projectDAGStock z22 sBase [0, 1, 2, 5, 6, 7, 4]
def z294 : (Nat × List Nat × Nat × Nat) := (z22, s94StockWords, 7, s94Goal)
def z88 : List (Nat × List Nat × Nat × Nat) := [z2ab, z411, z168, z1ea, z460, z29a, z164, z29f]
def z196 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 11, 2, 7, 12, 21, 0, 0, 0, 0, 0, 10, 1, 6, 20, 22, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def z30a : (Nat × Nat) := (0x2c150a0540c150b030140c0502c020b0b01c0c07050142800, 11)
def z8b := unpackWitnesses s94StockWords []
def z199 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xa40021004 0x15411c4f87d07605c 6 3 7 3 1 3
def z2aa : (Nat → Nat × Nat) := fun i => decodeNode 3 10 0x517e0e80e2d82e0 i
def z3df := dagTraceTags z22 11 (dagTagBases s94StockWords 0x1c00667300063c007001 0x1a26441144c618882010 11) 6 z2aa
def z109 := dagTrace z22 s94StockWords 6 z2aa
def z252 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z82 := dagMoves z252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z349 : DagMovesOK z22 s94Goal 25 z82 := dagMovesOfCheck (by decide +kernel)
def z24b := dagCheckNode z22 s94Goal z196 (dagKnownCloses s94Goal z88) 6 z109 z82 z199 z30a z3df
def z44 (token : Nat) : Bool :=
  let s := rootState s94StockWords 6 token
  !dagAllowedRoot z8b s.2.1 || dagLocal z22 s94Goal z196 (dagKnownCloses s94Goal z88) s ||
  dagRef 6 z109 z82 z199 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1b6 : treeBlock 0 64 z44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z183 : treeBlock 64 64 z44 = true := by decide +kernel
theorem z124 : treeBlock 0 128 z44 = true := (@treeBlock_merge 0 64 64 z44 z1b6 z183)
theorem z38e : dagCheckRoots z22 s94Goal z196 (dagKnownCloses s94Goal z88) z8b (dagRef 6 z109 z82 z199 0) s94StockWords 6 = true := z124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2bb : treeBlock 0 6 z24b = true := by decide +kernel
theorem z2d1 : treeBlock 0 6 z24b = true := z2bb
theorem z35a : Known z88 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z267) z62) z264) z187) z35) z34) z359) z25c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z184 : Lower z22 s94StockWords s94Goal 7 := by
  apply lowerDag _ _ _ _ z349 _ _ _ z35a _ z38e z2d1
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s94StockWords; decide +kernel
  · decide +kernel
  · simp only [z88, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z146 : Nat := 0x7380e7
abbrev s95Goal : Nat := sGoal &&& z146
abbrev s95StockWords : List Nat := projectDAGStock z146 sBase [0, 1, 3, 5, 6, 7, 4]
def z437 : (Nat × List Nat × Nat × Nat) := (z146, s95StockWords, 6, s95Goal)
def z1ff := unpackWitnesses s95StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3ae : Lower z146 s95StockWords s95Goal 6 := by
  apply essentialLift (witnesses := z1ff) (cut := z8a)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s63StockWords) (by decide +kernel)
  · exact z322
  · decide +kernel
def z93 : Nat := 0x739c07
abbrev s96Goal : Nat := sGoal &&& z93
abbrev s96StockWords : List Nat := projectDAGStock z93 sBase [0, 2, 3, 5, 6, 7, 4]
def z41f : (Nat × List Nat × Nat × Nat) := (z93, s96StockWords, 8, s96Goal)
def z3ef (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bce4e6bd540260ba8507314838b2c2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z220 : Lower z93 s96StockWords s96Goal 8 := by
  apply lowerRelabelMasked z3ef z9
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z76 : Nat := 0x739ce0
abbrev s97Goal : Nat := sGoal &&& z76
abbrev s97StockWords : List Nat := projectDAGStock z76 sBase [1, 2, 3, 5, 6, 7, 4]
def z47c : (Nat × List Nat × Nat × Nat) := (z76, s97StockWords, 8, s97Goal)
def z407 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bce4e6bd542a60ba9904188208b2c7 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z33e : Lower z76 s97StockWords s97Goal 8 := by
  apply lowerRelabelMasked z407 z9
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z25 : Nat := 0xb02d6b
abbrev s98Goal : Nat := sGoal &&& z25
abbrev s98StockWords : List Nat := projectDAGStock z25 sBase [0, 1, 2, 5, 6, 8, 4]
def z3dc : (Nat × List Nat × Nat × Nat) := (z25, s98StockWords, 7, s98Goal)
def z70 : List (Nat × List Nat × Nat × Nat) := [z2a5, z40c, z168, z1e8, z29a, z447, z412, z450, z3e6, z400]
def z18e : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 11, 21, 23, 0, 0, 0, 0, 0, 0, 0, 10, 1, 6, 3, 8, 13, 20, 10, 10, 10, 10, 10], rfl⟩
def z2cd : (Nat × Nat) := (0x28170685c10170a05402150682c140b0302c2805040141400, 11)
def z71 := unpackWitnesses s98StockWords []
def z18a : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x79007100006200520000422404 0x601428070a63a301c2b14080a06638201d3c96198a88656102a583e241d100d8005c 8 3 12 4 1 3
def z297 : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x28c07c001ca074006c092c162a1628532b131c201d202a105c0 i
def z3fd := dagTraceTags z25 11 (dagTagBases s98StockWords 0x1f03800f800e0e003001 0x12119104892a8c485040 11) 6 z297
def z113 := dagTrace z25 s98StockWords 6 z297
def z233 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z97 := dagMoves z233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z39d : DagMovesOK z25 s98Goal 25 z97 := dagMovesOfCheck (by decide +kernel)
def z224 := dagCheckNode z25 s98Goal z18e (dagKnownCloses s98Goal z70) 13 z113 z97 z18a z2cd z3fd
def z45 (token : Nat) : Bool :=
  let s := rootState s98StockWords 6 token
  !dagAllowedRoot z71 s.2.1 || dagLocal z25 s98Goal z18e (dagKnownCloses s98Goal z70) s ||
  dagRef 13 z113 z97 z18a 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1ba : treeBlock 0 64 z45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1a0 : treeBlock 64 64 z45 = true := by decide +kernel
theorem z12d : treeBlock 0 128 z45 = true := (@treeBlock_merge 0 64 64 z45 z1ba z1a0)
theorem z333 : dagCheckRoots z25 s98Goal z18e (dagKnownCloses s98Goal z70) z71 (dagRef 13 z113 z97 z18a 0) s98StockWords 6 = true := z12d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2b6 : treeBlock 0 13 z224 = true := by decide +kernel
theorem z312 : treeBlock 0 13 z224 = true := z2b6
theorem z364 : Known z70 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z3bb) z2b) z3c0) z258) z3d4) z264) z7) z34) z31e) z23b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z21e : Lower z25 s98StockWords s98Goal 7 := by
  apply lowerDag _ _ _ _ z39d _ _ _ z364 _ z333 z312
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s98StockWords; decide +kernel
  · decide +kernel
  · simp only [z70, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z141 : Nat := 0xb5ac0b
abbrev s99Goal : Nat := sGoal &&& z141
abbrev s99StockWords : List Nat := projectDAGStock z141 sBase [0, 2, 3, 5, 6, 8, 4]
def z3d8 : (Nat × List Nat × Nat × Nat) := (z141, s99StockWords, 8, s99Goal)
def z402 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b4e2e62e01aa54f05107314826c877 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z38f : Lower z141 s99StockWords s99Goal 8 := by
  apply lowerRelabelMasked z402 z9
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z31 : Nat := 0xb5ad60
abbrev s100Goal : Nat := sGoal &&& z31
abbrev s100StockWords : List Nat := projectDAGStock z31 sBase [1, 2, 3, 5, 6, 8, 4]
def z473 : (Nat × List Nat × Nat × Nat) := (z31, s100StockWords, 8, s100Goal)
def z339 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b4e2e62e06aa54f2d0e4188206c917 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2fd : Lower z31 s100StockWords s100Goal 8 := by
  apply lowerRelabelMasked z339 z9
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z5f : Nat := 0xd681ad
abbrev s101Goal : Nat := sGoal &&& z5f
abbrev s101StockWords : List Nat := projectDAGStock z5f sBase [0, 1, 3, 5, 7, 8, 4]
def z3d3 : (Nat × List Nat × Nat × Nat) := (z5f, s101StockWords, 7, s101Goal)
def z33d (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f69c1cd62d4f945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f5 : Lower z5f s101StockWords s101Goal 7 := by
  apply lowerRelabelMasked z33d z184
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zb4 : Nat := 0xd6b40d
abbrev s102Goal : Nat := sGoal &&& zb4
abbrev s102StockWords : List Nat := projectDAGStock zb4 sBase [0, 2, 3, 5, 7, 8, 4]
def z35f : (Nat × List Nat × Nat × Nat) := (zb4, s102StockWords, 8, s102Goal)
def z361 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace0e5b236125b2b8d073148153e80 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2c1 : Lower zb4 s102StockWords s102Goal 8 := by
  apply lowerRelabelMasked z361 z9
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z6e : Nat := 0xe701ce
abbrev s103Goal : Nat := sGoal &&& z6e
abbrev s103StockWords : List Nat := projectDAGStock z6e sBase [0, 1, 3, 6, 7, 8, 4]
def z37c : (Nat × List Nat × Nat × Nat) := (z6e, s103StockWords, 7, s103Goal)
def z34c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f69bdcd62e0a945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2c6 : Lower z6e s103StockWords s103Goal 7 := by
  apply lowerRelabelMasked z34c z21e
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z91 : Nat := 0xe7380e
abbrev s104Goal : Nat := sGoal &&& z91
abbrev s104StockWords : List Nat := projectDAGStock z91 sBase [0, 2, 3, 6, 7, 8, 4]
def z372 : (Nat × List Nat × Nat × Nat) := (z91, s104StockWords, 8, s104Goal)
def z36b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4dee549a3ba62c159073148082c35 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2c3 : Lower z91 s104StockWords s104Goal 8 := by
  apply lowerRelabelMasked z36b z9
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z68 : Nat := 0xf03c0f
abbrev s105Goal : Nat := sGoal &&& z68
abbrev s105StockWords : List Nat := projectDAGStock z68 sBase [0, 2, 5, 6, 7, 8, 4]
def z324 : (Nat × List Nat × Nat × Nat) := (z68, s105StockWords, 8, s105Goal)
def z31c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189ca307ded4ab86200528398a46b14b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z30f : Lower z68 s105StockWords s105Goal 8 := by
  apply lowerRelabelMasked z31c z9
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z2f : Nat := 0xf03de0
abbrev s106Goal : Nat := sGoal &&& z2f
abbrev s106StockWords : List Nat := projectDAGStock z2f sBase [1, 2, 5, 6, 7, 8, 4]
def z471 : (Nat × List Nat × Nat × Nat) := (z2f, s106StockWords, 8, s106Goal)
def z32f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189ca307ded4ab90729924188206b14b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2bd : Lower z2f s106StockWords s106Goal 8 := by
  apply lowerRelabelMasked z32f z9
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z7e : Nat := 0xf7800f
abbrev s107Goal : Nat := sGoal &&& z7e
abbrev s107StockWords : List Nat := projectDAGStock z7e sBase [0, 3, 5, 6, 7, 8, 4]
def z342 : (Nat × List Nat × Nat × Nat) := (z7e, s107StockWords, 8, s107Goal)
def z393 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189b9ac5d696ba82010d28398a483e32 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2bc : Lower z7e s107StockWords s107Goal 8 := by
  apply lowerRelabelMasked z393 z9
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z66 : Nat := 0xf7bc00
abbrev s108Goal : Nat := sGoal &&& z66
abbrev s108StockWords : List Nat := projectDAGStock z66 sBase [2, 3, 5, 6, 7, 8, 4]
def z3af : (Nat × List Nat × Nat × Nat) := (z66, s108StockWords, 8, s108Goal)
def z346 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189b9283be119194b634a418820a56d7 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f1 : Lower z66 s108StockWords s108Goal 8 := by
  apply lowerRelabelMasked z346 z9
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z64 : Nat := 0x1304e73
abbrev s109Goal : Nat := sGoal &&& z64
abbrev s109StockWords : List Nat := projectDAGStock z64 sBase [0, 1, 2, 5, 6, 9, 4]
def z3ba : (Nat × List Nat × Nat × Nat) := (z64, s109StockWords, 5, s109Goal)
def z1b3 := unpackWitnesses s109StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1d3 : Lower z64 s109StockWords s109Goal 5 := by
  apply essentialLift (witnesses := z1b3) (cut := z69)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s37StockWords) (by decide +kernel)
  · exact z34
  · decide +kernel
def zb1 : Nat := 0x1605ad6
abbrev s110Goal : Nat := sGoal &&& zb1
abbrev s110StockWords : List Nat := projectDAGStock zb1 sBase [0, 1, 2, 6, 7, 9, 4]
def z230 : (Nat × List Nat × Nat × Nat) := (zb1, s110StockWords, 5, s110Goal)
def z1b4 := unpackWitnesses s110StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1cf : Lower zb1 s110StockWords s110Goal 5 := by
  apply essentialLift (witnesses := z1b4) (cut := z9d)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s74StockWords) (by decide +kernel)
  · exact z39c
  · decide +kernel
def z15 : Nat := 0x17002f7
abbrev s111Goal : Nat := sGoal &&& z15
abbrev s111StockWords : List Nat := projectDAGStock z15 sBase [0, 1, 5, 6, 7, 9, 4]
def z240 : (Nat × List Nat × Nat × Nat) := (z15, s111StockWords, 5, s111Goal)
def z32 : List (Nat × List Nat × Nat × Nat) := [z29f, z1fe, z203]
def zec : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 2, 7, 21, 0, 0, 0, 0, 0, 0, 0, 1, 6, 4, 9, 20, 22, 24, 1, 1, 1, 1, 1], rfl⟩
def z284 : (Nat × Nat) := (0x0, 0)
def z51 := unpackWitnesses s111StockWords []
def z114 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z25a : (Nat → Nat × Nat) := fun _ => (0,0)
def z3b7 := dagTraceTags z15 0 (dagTagBases s111StockWords 0x0 0x0 0) 4 z25a
def z56 := dagTrace z15 s111StockWords 4 z25a
def z1e3 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z4c := dagMoves z1e3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f6 : DagMovesOK z15 s111Goal 25 z4c := dagMovesOfCheck (by decide +kernel)
def z2d0 := dagCheckNode z15 s111Goal zec (dagKnownCloses s111Goal z32) 0 z56 z4c z114 z284 z3b7
def z2c (token : Nat) : Bool :=
  let s := rootState s111StockWords 4 token
  !dagAllowedRoot z51 s.2.1 || dagLocal z15 s111Goal zec (dagKnownCloses s111Goal z32) s ||
  dagRef 0 z56 z4c z114 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z190 : treeBlock 0 64 z2c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z133 : treeBlock 64 64 z2c = true := by decide +kernel
theorem zc7 : treeBlock 0 128 z2c = true := (@treeBlock_merge 0 64 64 z2c z190 z133)
theorem z316 : dagCheckRoots z15 s111Goal zec (dagKnownCloses s111Goal z32) z51 (dagRef 0 z56 z4c z114 0) s111StockWords 4 = true := zc7
theorem z293 : treeBlock 0 0 z2d0 = true := rfl
theorem z2fc : Known z32 := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z176) z17f) z267
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1d4 : Lower z15 s111StockWords s111Goal 5 := by
  apply lowerDag _ _ _ _ z2f6 _ _ _ z2fc _ z316 z293
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s111StockWords; decide +kernel
  · decide +kernel
  · simp only [z32, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def z6c : Nat := 0x1705c17
abbrev s112Goal : Nat := sGoal &&& z6c
abbrev s112StockWords : List Nat := projectDAGStock z6c sBase [0, 2, 5, 6, 7, 9, 4]
def z3c4 : (Nat × List Nat × Nat × Nat) := (z6c, s112StockWords, 7, s112Goal)
def z394 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x179ca30c3ed4a91a200528398ae1b14b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f9 : Lower z6c s112StockWords s112Goal 7 := by
  apply lowerRelabelMasked z394 z7d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z96 : Nat := 0x1705ee0
abbrev s113Goal : Nat := sGoal &&& z96
abbrev s113StockWords : List Nat := projectDAGStock z96 sBase [1, 2, 5, 6, 7, 9, 4]
def z386 : (Nat × List Nat × Nat × Nat) := (z96, s113StockWords, 7, s113Goal)
def z327 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x179ca30c3ed4aa5a7299041882e0314b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2b5 : Lower z96 s113StockWords s113Goal 7 := by
  apply lowerRelabelMasked z327 z7d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z73 : Nat := 0x17b8017
abbrev s114Goal : Nat := sGoal &&& z73
abbrev s114StockWords : List Nat := projectDAGStock z73 sBase [0, 3, 5, 6, 7, 9, 4]
def z3b2 : (Nat × List Nat × Nat × Nat) := (z73, s114StockWords, 6, s114Goal)
def z37a (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17939ac20961062caad128398b388e0f 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z30c : Lower z73 s114StockWords s114Goal 6 := by
  apply lowerRelabelMasked z37a z19b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z6a : Nat := 0x17b82e0
abbrev s115Goal : Nat := sGoal &&& z6a
abbrev s115StockWords : List Nat := projectDAGStock z6a sBase [1, 3, 5, 6, 7, 9, 4]
def z338 : (Nat × List Nat × Nat × Nat) := (z6a, s115StockWords, 6, s115Goal)
def z348 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17939ac49d662e2caad104188338820f 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2ca : Lower z6a s115StockWords s115Goal 6 := by
  apply lowerRelabelMasked z348 z19b
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z3d : Nat := 0x1bd8360
abbrev s116Goal : Nat := sGoal &&& z3d
abbrev s116StockWords : List Nat := projectDAGStock z3d sBase [1, 3, 5, 6, 8, 9, 4]
def z475 : (Nat × List Nat × Nat × Nat) := (z3d, s116StockWords, 7, s116Goal)
def z37f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x168b9ac4ad062e157ad0e41883304a0f 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2e5 : Lower z3d s116StockWords s116Goal 7 := by
  apply lowerRelabelMasked z37f z7d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zbe : Nat := 0x1ce039c
abbrev s117Goal : Nat := sGoal &&& zbe
abbrev s117StockWords : List Nat := projectDAGStock zbe sBase [0, 1, 3, 7, 8, 9, 4]
def z389 : (Nat × List Nat × Nat × Nat) := (zbe, s117StockWords, 5, s117Goal)
def z3a6 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f683dcd64d6a945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2e8 : Lower zbe s117StockWords s117Goal 5 := by
  apply lowerRelabelMasked z3a6 z1d3
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z7c : Nat := 0x7fff
abbrev s118Goal : Nat := sGoal &&& z7c
abbrev s118StockWords : List Nat := projectDAGStock z7c sBase [0, 1, 5, 6, 7, 8, 9, 2]
def z367 : (Nat × List Nat × Nat × Nat) := (z7c, s118StockWords, 5, s118Goal)
def z1c5 := unpackWitnesses s118StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1d1 : Lower z7c s118StockWords s118Goal 5 := by
  apply essentialLift (witnesses := z1c5) (cut := zaf)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s81StockWords) (by decide +kernel)
  · exact z185
  · decide +kernel
def za7 : Nat := 0xf83ff
abbrev s119Goal : Nat := sGoal &&& za7
abbrev s119StockWords : List Nat := projectDAGStock za7 sBase [0, 1, 5, 6, 7, 8, 9, 3]
def z397 : (Nat × List Nat × Nat × Nat) := (za7, s119StockWords, 5, s119Goal)
def z39a (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47358b54e0f945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f2 : Lower za7 s119StockWords s119Goal 5 := by
  apply lowerRelabelMasked z39a z1d1
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z8f : Nat := 0xffc1f
abbrev s120Goal : Nat := sGoal &&& z8f
abbrev s120StockWords : List Nat := projectDAGStock z8f sBase [0, 2, 5, 6, 7, 8, 9, 3]
def z3aa : (Nat × List Nat × Nat × Nat) := (z8f, s120StockWords, 8, s120Goal)
def z1be := unpackWitnesses s120StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1d9 : Lower z8f s120StockWords s120Goal 8 := by
  apply essentialLift (witnesses := z1be) (cut := z1a)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s86StockWords) (by decide +kernel)
  · exact z9
  · decide +kernel
def zc0 : Nat := 0xfffe0
abbrev s121Goal : Nat := sGoal &&& zc0
abbrev s121StockWords : List Nat := projectDAGStock zc0 sBase [1, 2, 5, 6, 7, 8, 9, 3]
def z36f : (Nat × List Nat × Nat × Nat) := (zc0, s121StockWords, 8, s121Goal)
def z33c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8831040941cc5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2cb : Lower zc0 s121StockWords s121Goal 8 := by
  apply lowerRelabelMasked z33c z1d9
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zc1 : Nat := 0x739ce7
abbrev s122Goal : Nat := sGoal &&& zc1
abbrev s122StockWords : List Nat := projectDAGStock zc1 sBase [0, 1, 2, 3, 5, 6, 7, 4]
def z371 : (Nat × List Nat × Nat × Nat) := (zc1, s122StockWords, 8, s122Goal)
def z1b8 := unpackWitnesses s122StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1d5 : Lower zc1 s122StockWords s122Goal 8 := by
  apply essentialLift (witnesses := z1b8) (cut := z76)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s97StockWords) (by decide +kernel)
  · exact z33e
  · decide +kernel
def za4 : Nat := 0xb5ad6b
abbrev s123Goal : Nat := sGoal &&& za4
abbrev s123StockWords : List Nat := projectDAGStock za4 sBase [0, 1, 2, 3, 5, 6, 8, 4]
def z370 : (Nat × List Nat × Nat × Nat) := (za4, s123StockWords, 8, s123Goal)
def z1b0 := unpackWitnesses s123StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1ca : Lower za4 s123StockWords s123Goal 8 := by
  apply essentialLift (witnesses := z1b0) (cut := z31)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s100StockWords) (by decide +kernel)
  · exact z2fd
  · decide +kernel
def zc2 : Nat := 0xd6b5ad
abbrev s124Goal : Nat := sGoal &&& zc2
abbrev s124StockWords : List Nat := projectDAGStock zc2 sBase [0, 1, 2, 3, 5, 7, 8, 4]
def z34a : (Nat × List Nat × Nat × Nat) := (zc2, s124StockWords, 8, s124Goal)
def z3b6 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f69c14d6396f945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z317 : Lower zc2 s124StockWords s124Goal 8 := by
  apply lowerRelabelMasked z3b6 z1d5
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def za9 : Nat := 0xe739ce
abbrev s125Goal : Nat := sGoal &&& za9
abbrev s125StockWords : List Nat := projectDAGStock za9 sBase [0, 1, 2, 3, 6, 7, 8, 4]
def z383 : (Nat × List Nat × Nat × Nat) := (za9, s125StockWords, 8, s125Goal)
def z3ca (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f69aded63a0a945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2ea : Lower za9 s125StockWords s125Goal 8 := by
  apply lowerRelabelMasked z3ca z1ca
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z12 : Nat := 0x16b5ad6
abbrev s126Goal : Nat := sGoal &&& z12
abbrev s126StockWords : List Nat := projectDAGStock z12 sBase [0, 1, 2, 3, 6, 7, 9, 4]
def z357 : (Nat × List Nat × Nat × Nat) := (z12, s126StockWords, 6, s126Goal)
def z30 : List (Nat × List Nat × Nat × Nat) := [z230]
def z10f : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 2, 7, 12, 21, 11, 11, 11, 11, 11, 11, 11, 1, 6, 16, 17, 4, 9, 14, 19, 22, 24, 1, 1], rfl⟩
def z27b : (Nat × Nat) := (0x0, 0)
def z50 := unpackWitnesses s126StockWords []
def zd6 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z223 : (Nat → Nat × Nat) := fun _ => (0,0)
def z32c := dagTraceTags z12 0 (dagTagBases s126StockWords 0x0 0x0 0) 5 z223
def z5e := dagTrace z12 s126StockWords 5 z223
def z1f9 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z43 := dagMoves z1f9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2fe : DagMovesOK z12 s126Goal 25 z43 := dagMovesOfCheck (by decide +kernel)
def z2c4 := dagCheckNode z12 s126Goal z10f (dagKnownCloses s126Goal z30) 0 z5e z43 zd6 z27b z32c
def za (token : Nat) : Bool :=
  let s := rootState s126StockWords 5 token
  !dagAllowedRoot z50 s.2.1 || dagLocal z12 s126Goal z10f (dagKnownCloses s126Goal z30) s ||
  dagRef 0 z5e z43 zd6 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z19f : treeBlock 0 64 za = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z125 : treeBlock 64 64 za = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zf8 : treeBlock 128 64 za = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zcb : treeBlock 192 64 za = true := by decide +kernel
theorem zd9 : treeBlock 0 256 za = true := (@treeBlock_merge 0 128 128 za (@treeBlock_merge 0 64 64 za z19f z125) (@treeBlock_merge 128 64 64 za zf8 zcb))
theorem z308 : dagCheckRoots z12 s126Goal z10f (dagKnownCloses s126Goal z30) z50 (dagRef 0 z5e z43 zd6 0) s126StockWords 5 = true := zd9
theorem z282 : treeBlock 0 0 z2c4 = true := rfl
theorem z2c8 : Known z30 := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z1cf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c9 : Lower z12 s126StockWords s126Goal 6 := by
  apply lowerDag _ _ _ _ z2fe _ _ _ z2c8 _ z308 z282
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s126StockWords; decide +kernel
  · decide +kernel
  · simp only [z30, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def zb2 : Nat := 0x19ce739
abbrev s127Goal : Nat := sGoal &&& zb2
abbrev s127StockWords : List Nat := projectDAGStock zb2 sBase [0, 1, 2, 3, 5, 8, 9, 4]
def z37b : (Nat × List Nat × Nat × Nat) := (zb2, s127StockWords, 6, s127Goal)
def z326 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b52f57454d84d8f92d272a0c410061 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2db : Lower zb2 s127StockWords s127Goal 6 := by
  apply lowerRelabelMasked z326 z1c9
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z7a : Nat := 0x7bdef
abbrev s128Goal : Nat := sGoal &&& z7a
abbrev s128StockWords : List Nat := projectDAGStock z7a sBase [0, 1, 2, 5, 6, 7, 8, 3]
def z36e : (Nat × List Nat × Nat × Nat) := (z7a, s128StockWords, 8, s128Goal)
def z1a8 := unpackWitnesses s128StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2ff : Lower z7a s128StockWords s128Goal 8 := by
  apply essentialLift (witnesses := z1a8) (cut := zc3)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s87StockWords) (by decide +kernel)
  · exact z38a
  · decide +kernel
def z60 : Nat := 0xbdef7
abbrev s129Goal : Nat := sGoal &&& z60
abbrev s129StockWords : List Nat := projectDAGStock z60 sBase [0, 1, 2, 5, 6, 7, 9, 3]
def z39f : (Nat × List Nat × Nat × Nat) := (z60, s129StockWords, 7, s129Goal)
def z1ad := unpackWitnesses s129StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1d8 : Lower z60 s129StockWords s129Goal 7 := by
  apply essentialLift (witnesses := z1ad) (cut := z9e)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s90StockWords) (by decide +kernel)
  · exact z374
  · decide +kernel
def z84 : Nat := 0xdef7b
abbrev s130Goal : Nat := sGoal &&& z84
abbrev s130StockWords : List Nat := projectDAGStock z84 sBase [0, 1, 2, 5, 6, 8, 9, 3]
def z378 : (Nat × List Nat × Nat × Nat) := (z84, s130StockWords, 6, s130Goal)
def z1bb := unpackWitnesses s130StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1cc : Lower z84 s130StockWords s130Goal 6 := by
  apply essentialLift (witnesses := z1bb) (cut := za6)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s92StockWords) (by decide +kernel)
  · exact z3b4
  · decide +kernel
def z6b : Nat := 0xef7bd
abbrev s131Goal : Nat := sGoal &&& z6b
abbrev s131StockWords : List Nat := projectDAGStock z6b sBase [0, 1, 2, 5, 7, 8, 9, 3]
def z3c5 : (Nat × List Nat × Nat × Nat) := (z6b, s131StockWords, 7, s131Goal)
def z3c3 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47414d64d6f945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2d9 : Lower z6b s131StockWords s131Goal 7 := by
  apply lowerRelabelMasked z3c3 z1d8
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z8d : Nat := 0xf7bde
abbrev s132Goal : Nat := sGoal &&& z8d
abbrev s132StockWords : List Nat := projectDAGStock z8d sBase [0, 1, 2, 6, 7, 8, 9, 3]
def z375 : (Nat × List Nat × Nat × Nat) := (z8d, s132StockWords, 6, s132Goal)
def z395 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab472ded64e0a945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2dd : Lower z8d s132StockWords s132Goal 6 := by
  apply lowerRelabelMasked z395 z1cc
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z95 : Nat := 0xf03def
abbrev s133Goal : Nat := sGoal &&& z95
abbrev s133StockWords : List Nat := projectDAGStock z95 sBase [0, 1, 2, 5, 6, 7, 8, 4]
def z330 : (Nat × List Nat × Nat × Nat) := (z95, s133StockWords, 8, s133Goal)
def z1c3 := unpackWitnesses s133StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2c2 : Lower z95 s133StockWords s133Goal 8 := by
  apply essentialLift (witnesses := z1c3) (cut := z2f)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s106StockWords) (by decide +kernel)
  · exact z2bd
  · decide +kernel
def zc : Nat := 0xf7bc0f
abbrev s134Goal : Nat := sGoal &&& zc
abbrev s134StockWords : List Nat := projectDAGStock zc sBase [0, 2, 3, 5, 6, 7, 8, 4]
def z470 : (Nat × List Nat × Nat × Nat) := (zc, s134StockWords, 10, s134Goal)
def z37 : List (Nat × List Nat × Nat × Nat) := [z426, z41f, z3d8, z35f, z372, z324, z342, z3af, z2a6, z2a2, z2ab, z454, z2a5, z42b, z434, z423, z432, z3d7, z2af, z2a3, z429, z40a, z448, z3fb, z463, z46c]
def zfe : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 15, 11, 2, 12, 18, 21, 23, 0, 0, 0, 0, 10, 1, 16, 17, 3, 13, 20, 22, 10, 10, 10, 10], rfl⟩
def z28b : (Nat × Nat) := (0xa05c1a170185c2c150a05420150685414150185402150b0482212080481a1201848280f0883c1a0f0503c060f0083c2c0c0a030220c080301a0c05030280b0802c1a0b0182c020b0b0082802088082002050080602008082800080001400018000200, 44)
def z52 := unpackWitnesses s134StockWords []
def ze5 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x2c8b602a8453868c8000000000274d2a88d4458a18b082830c089eccf417623a09cc2e416c33585a44d0167080018c8000000310570c0005b0aa9800000000027991d06f03609a840000003408000bca5832b09504000000000148490a4231d200007023610000d04642019 0x67494c07e64c35a33446602827401c34e32844c01c77ef4477a94287a63507e62034033407a31ef7a042440028a46028676c4c07a34ca6403407201027663527462027234107633507431407201e670c4c87894108092c07c64c33a34007832a46003407001c86af4485ec4275e62906a62085432805e31ef5e04205403485831c052028736c4c06a64c06232805003403601c85664004c02804603485834004202876494106692c85464006462a06231404003403e034738f4c05e94c03c04003402805664004e02884432884a01c058c3805692c73e31d05231404801c03e01204401005234004201c84a33404a33484492c84a62004a31404400804403404e92c74663504c62004833404631e04200803e64005ac3805464073c32905031404002803c012234641238629236620038329036314034012732f4c06c94c75c63506862006033405c31e03a04003202893125866ef58830c5876e95833064c36e64056e63453062846e34c43034023033426e32816e04c13004006e03403002812234002433402692c124c3802863712262902462002233602c93502a92c02034001833401232801462011292c11862a01833501632b01231401c64101a62001033411e64c10e64001e33400e32800a92c00833400462000232802e0ffe0c0fe30c0fd20c0fb80c0f7c000f63060f54000f370c0efb060ee3000ed4060eb90c0dfd000de5000dd2060db60c0bfa060be5060bd2000bb00c07f10607710006f00605f00003f 13 5 13 7 4 5
def z22c : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x496386207ec98e0d31e9953833572628e4079c80e380343129865931ab101992c62c54c4c51899a1994c5e63c670e0f61c2b92c56c8078d01498a1e92c42c4084c51299a2131e420688802108141e6403e02478100c9949a31434024680a0c814180ff0126a424b0831b9192c26c4044cd889a0103340ec8221880419a8932b12c4028c50499a083280e0fe024b0299a0405f00c4008ca0081f80 i
def z396 := dagTraceTags zc 44 (dagTagBases s134StockWords 0xffc00000000e03e0000000000007e0fe01fc0001f0000001f80001f003ff800000000007ff00000000000fff 0x98210610c106286504604210308500a000448088912989012230494041881883084304606408420c21803063 44) 9 z22c
def z5c := dagTrace zc s134StockWords 9 z22c
def z1f1 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f69ad4d63a0f94528398a408062 5 i.val)
def z110 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f69ad4d63a0f94528398a408062 5 i.val)
def z1f4 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18945f09ded4ab86200528398a46b14b 5 i.val)
def z108 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18945f09ded4ab86200528398a46b14b 5 i.val)
def z208 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x185a98d9d696bb82010d28398a483e32 5 i.val)
def z117 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x187c2519802313a95bd928398a452dac 5 i.val)
def z1f7 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x187c2519802313a95bd928398a452dac 5 i.val)
def z10d (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x185a98d9d696bb82010d28398a483e32 5 i.val)
def z20c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x186356a9886103ad7ad128398a48ca0f 5 i.val)
def zdd (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x186356a9886103ad7ad128398a48ca0f 5 i.val)
def z219 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18936e39bd5403a0ba8528398a48b2c2 5 i.val)
def z102 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a85709dc6d93ac264528398a4a014f 5 i.val)
def z1dc (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x185c2a19b236139b2b8d28398a453e80 5 i.val)
def z115 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x185c2a19b236139b2b8d28398a453e80 5 i.val)
def z1db (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x187a8149c9a3bba2c15928398a482c35 5 i.val)
def z11c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x187a8149c9a3bba2c15928398a482c35 5 i.val)
def z212 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18644569ae01ab94f05128398a46c877 5 i.val)
def z100 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18051ea98ad16387793528398a40d60b 5 i.val)
def z1fd (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b8e4d9d4305ba807a928398a4b0a2c 5 i.val)
def zc4 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b8e4d9d4305ba807a928398a4b0a2c 5 i.val)
def z1bf (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a85709dc6d93ac264528398a4a014f 5 i.val)
def z8e (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18936e39bd5403a0ba8528398a48b2c2 5 i.val)
def z1bc (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18051ea98ad16387793528398a40d60b 5 i.val)
def zae (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18644569ae01ab94f05128398a46c877 5 i.val)
def z1b7 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18159919828a7b8355c128398a41ddb2 5 i.val)
def z9b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18159919828a7b8355c128398a41ddb2 5 i.val)
def z1b2 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18004439be119394b63528398a4a56d7 5 i.val)
def z86 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18004439be119394b63528398a4a56d7 5 i.val)
def z1b5 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1810c019b1aa5ba327c128398a4b5e95 5 i.val)
def z75 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1810c019b1aa5ba327c128398a4b5e95 5 i.val)
def z1f0 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x10843f0, 0), (0x300003, 2), (0x3000, 3), (0xc00, 7)], [(0xc0000c, 2), (0x18000, 3), (0x60000, 7)])], z1f1, z110), ([([(0x10843f0, 0), (0x10000, 4), (0x60000, 5), (0x8000, 6), (0x2, 9), (0xc, 10), (0x1, 11)], [(0x100000, 4), (0xc00000, 5), (0x200000, 6), (0x400, 9), (0x3000, 10), (0x800, 11)])], z1f4, z108), ([([(0x10843f0, 0), (0x2008, 7), (0x1004, 9), (0xc03, 12)], [(0x300000, 3), (0x400000, 6), (0x800000, 8), (0x18000, 13), (0x20000, 16), (0x40000, 18)])], z208, z117), ([([(0x10843f0, 0), (0x60000, 3), (0x10000, 6), (0x8000, 8), (0xc, 13), (0x2, 16), (0x1, 18)], [(0x100400, 7), (0x200800, 9), (0xc03000, 12)])], z1f7, z10d), ([([(0x10843f0, 0), (0x2000, 9), (0xc00, 10), (0x1000, 11), (0x8, 14), (0x3, 15), (0x4, 16)], [(0x400000, 9), (0x300000, 10), (0x800000, 11), (0x20000, 14), (0x18000, 15), (0x40000, 16)])], z20c, zdd), ([([(0x10843f0, 0), (0x800, 1), (0x8000, 3), (0x40000, 5), (0x400, 7), (0x2002, 9), (0x1, 15), (0x8, 17)], [(0x800004, 2), (0x10000, 3), (0x100000, 4), (0x201000, 10), (0x20000, 14), (0x400000, 21)])], z219, z102), ([([(0x12a63f1, 0), (0x11000, 6), (0x8, 7), (0x800, 12), (0x4, 13), (0x2, 19)], [(0x440000, 6), (0x400, 7), (0x800000, 12), (0x8000, 13), (0x100000, 19)])], z1dc, z115), ([([(0x11c53f2, 0), (0x2000, 4), (0x8000, 8), (0x4, 9), (0x400, 12), (0x8, 13), (0x1, 21)], [(0x20000, 4), (0x800000, 8), (0x800, 9), (0x400000, 12), (0x10000, 13), (0x200000, 21)])], z1db, z11c), ([([(0x10843f0, 0), (0x10000, 1), (0x400, 3), (0x20000, 5), (0x800, 7), (0x1001, 11), (0x2, 15), (0x4, 19)], [(0x400008, 2), (0x8000, 3), (0x200000, 6), (0x102000, 10), (0x40000, 16), (0x800000, 23)])], z212, z100), ([([(0x18947f4, 0), (0x40000, 3), (0x800, 4), (0x2000, 7), (0x1, 12), (0x2, 16), (0x8, 19)], [(0x200000, 3), (0x8000, 4), (0x100000, 7), (0x1000, 12), (0x20000, 16), (0x400000, 19)])], z1fd, zc4), ([([(0x10843f0, 0), (0x200001, 2), (0x2000, 3), (0x10000, 4), (0x804, 10), (0x8, 14), (0x2, 21)], [(0x1000, 1), (0x40000, 3), (0x800000, 5), (0x20000, 7), (0x400400, 9), (0x8000, 15), (0x100000, 17)])], z1bf, z8e), ([([(0x10843f0, 0), (0x100002, 2), (0x1000, 3), (0x8000, 6), (0x408, 10), (0x4, 16), (0x1, 23)], [(0x20000, 1), (0x2000, 3), (0x400000, 5), (0x40000, 7), (0x800800, 11), (0x10000, 15), (0x200000, 19)])], z1bc, zae), ([([(0x148cbf8, 0), (0x20000, 3), (0x400, 6), (0x1000, 9), (0x2, 12), (0x1, 18), (0x4, 21)], [(0x100000, 3), (0x10000, 6), (0x200000, 9), (0x2000, 12), (0x40000, 18), (0x800000, 21)])], z1b7, z9b), ([([(0x10843f0, 0), (0x10800, 1), (0x8400, 3), (0x8, 17), (0x4, 19), (0x2, 21), (0x1, 23)], [(0x21000, 1), (0x42000, 3), (0x100000, 17), (0x200000, 19), (0x400000, 21), (0x800000, 23)])], z1b2, z86), ([([(0x10843f0, 0), (0x2800, 4), (0x1400, 6), (0xa, 19), (0x5, 21)], [(0x28000, 4), (0x50000, 6), (0x500000, 19), (0xa00000, 21)])], z1b5, z75)]
def z3f := dagMoves z1f0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z307 : DagMovesOK zc s134Goal 25 z3f := dagMovesOfCheck (by decide +kernel)
def z8 := dagCheckNode zc s134Goal zfe (dagKnownCloses s134Goal z37) 65 z5c z3f ze5 z28b z396
def ze (token : Nat) : Bool :=
  let s := rootState s134StockWords 9 token
  !dagAllowedRoot z52 s.2.1 || dagLocal zc s134Goal zfe (dagKnownCloses s134Goal z37) s ||
  dagRef 65 z5c z3f ze5 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z195 : treeBlock 0 64 ze = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z12e : treeBlock 64 64 ze = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zc6 : treeBlock 128 64 ze = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zdc : treeBlock 192 64 ze = true := by decide +kernel
theorem zcc : treeBlock 0 256 ze = true := (@treeBlock_merge 0 128 128 ze (@treeBlock_merge 0 64 64 ze z195 z12e) (@treeBlock_merge 128 64 64 ze zc6 zdc))
theorem z305 : dagCheckRoots zc s134Goal zfe (dagKnownCloses s134Goal z37) z52 (dagRef 65 z5c z3f ze5 0) s134StockWords 9 = true := zcc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z288 : treeBlock 0 16 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z251 : treeBlock 16 16 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z221 : treeBlock 32 16 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z245 : treeBlock 48 16 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z226 : treeBlock 64 1 z8 = true := by decide +kernel
theorem z204 : treeBlock 0 65 z8 = true := (@treeBlock_merge 0 32 33 z8 (@treeBlock_merge 0 16 16 z8 z288 z251) (@treeBlock_merge 32 16 17 z8 z221 (@treeBlock_merge 48 16 1 z8 z245 z226)))
theorem z28e : treeBlock 0 65 z8 = true := z204
theorem z301 : Known z37 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z42a) z440) z3d1) z3c7) z369) z38d) z22b) z234) z353) z398) z3a5) z3b1) z368) z23b) z35b) z25c) z225) z25d) z2f1) z2bc) z30f) z2c3) z2c1) z38f) z220) z9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1d2 : Lower zc s134StockWords s134Goal 10 := by
  apply lowerDag _ _ _ _ z307 _ _ _ z301 _ z305 z28e
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s134StockWords; decide +kernel
  · decide +kernel
  · simp only [z37, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z3e : Nat := 0xf7bde0
abbrev s135Goal : Nat := sGoal &&& z3e
abbrev s135StockWords : List Nat := projectDAGStock z3e sBase [1, 2, 3, 5, 6, 7, 8, 4]
def z474 : (Nat × List Nat × Nat × Nat) := (z3e, s135StockWords, 10, s135Goal)
def z3a7 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a9241882041cc5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2dc : Lower z3e s135StockWords s135Goal 10 := by
  apply lowerRelabelMasked z3a7 z1d2
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z13 : Nat := 0x1705ef7
abbrev s136Goal : Nat := sGoal &&& z13
abbrev s136StockWords : List Nat := projectDAGStock z13 sBase [0, 1, 2, 5, 6, 7, 9, 4]
def z254 : (Nat × List Nat × Nat × Nat) := (z13, s136StockWords, 8, s136Goal)
def z3a : List (Nat × List Nat × Nat × Nat) := [z294, z3c4, z386, z168, z1ea, z2ad, z3ba, z230, z240, z1e8, z164, z2b2, z1fe, z203]
def z105 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 11, 2, 7, 12, 21, 0, 0, 0, 0, 0, 10, 1, 6, 4, 9, 14, 20, 22, 24, 10, 10, 10], rfl⟩
def z278 : (Nat × Nat) := (0x30150b0542815030542c0c0a0301c0c050301c0b0502c0c0b0481c3005048142c020a0001400, 17)
def z53 := unpackWitnesses s136StockWords []
def zda : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xb23a470000009e30000000009649419020008278010000000007e17640007410000006a56810000006610000006220006015465210004a40004810004420004210004010000003e10003260003010002e1283033001 0x50c6a380742804346294e66ac0ca56994230291a02210021a49a2c3343c0689e501849a26328380686c070600e830085cc6cb58a161948b03542052640a010041202830050a30e13c9b263362e06c30cd11c9a2263c1668084cd050081a028300386cc78d013180283e66478ca4e81b1c029320505c0744808156322866c4007840081201d200801c04061940c6281264c3b0e06c9b0b3361406c200d0380f0301c06638164b023150202a6f870da4d9ac963363764c42c5881799bab33654656a4ca92994a43144006e580d8981a9102a1e03e180440804000bc 12 5 12 6 1 5
def z235 : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0xc38064d8192c064d34637058841620064d30337058dac628b0ca6c33604cac132a070e2693698cda632904c501934858f21334840dc13325cca570365c0a5731e68099a0285c0a1801d5c0d8163250cd9403504075202a04101001f070e079361d8a0c3361c0d87326240d0701e1c044192c098a8231c0c0a82008042f00 i
def z38c := dagTraceTags z13 17 (dagTagBases s136StockWords 0xf000000003c49e1c0000d87f0000700007 0xec0b414e120082040254181e0440d00000 17) 7 z235
def z5a := dagTrace z13 s136StockWords 7 z235
def z213 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z48 := dagMoves z213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z314 : DagMovesOK z13 s136Goal 25 z48 := dagMovesOfCheck (by decide +kernel)
def z11 := dagCheckNode z13 s136Goal z105 (dagKnownCloses s136Goal z3a) 56 z5a z48 zda z278 z38c
def zf (token : Nat) : Bool :=
  let s := rootState s136StockWords 7 token
  !dagAllowedRoot z53 s.2.1 || dagLocal z13 s136Goal z105 (dagKnownCloses s136Goal z3a) s ||
  dagRef 56 z5a z48 zda 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z173 : treeBlock 0 64 zf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z127 : treeBlock 64 64 zf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zf7 : treeBlock 128 64 zf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ze7 : treeBlock 192 64 zf = true := by decide +kernel
theorem zd7 : treeBlock 0 256 zf = true := (@treeBlock_merge 0 128 128 zf (@treeBlock_merge 0 64 64 zf z173 z127) (@treeBlock_merge 128 64 64 zf zf7 ze7))
theorem z2cc : dagCheckRoots z13 s136Goal z105 (dagKnownCloses s136Goal z3a) z53 (dagRef 56 z5a z48 zda 0) s136StockWords 7 = true := zd7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z28f : treeBlock 0 16 z11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z243 : treeBlock 16 16 z11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z23e : treeBlock 32 16 z11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z23f : treeBlock 48 8 z11 = true := by decide +kernel
theorem z202 : treeBlock 0 56 z11 = true := (@treeBlock_merge 0 32 24 z11 (@treeBlock_merge 0 16 16 z11 z28f z243) (@treeBlock_merge 32 16 8 z11 z23e z23f))
theorem z281 : treeBlock 0 56 z11 = true := z202
theorem z304 : Known z3a := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z176) z17f) z244) z62) z7) z1d4) z1cf) z1d3) z185) z35) z34) z2b5) z2f9) z184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1cb : Lower z13 s136StockWords s136Goal 8 := by
  apply lowerDag _ _ _ _ z314 _ _ _ z304 _ z2cc z281
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s136StockWords; decide +kernel
  · decide +kernel
  · simp only [z3a, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z17 : Nat := 0x17b82f7
abbrev s137Goal : Nat := sGoal &&& z17
abbrev s137StockWords : List Nat := projectDAGStock z17 sBase [0, 1, 3, 5, 6, 7, 9, 4]
def z3cb : (Nat × List Nat × Nat × Nat) := (z17, s137StockWords, 7, s137Goal)
def z33 : List (Nat × List Nat × Nat × Nat) := [z437, z3b2, z338, z240, z164, z416, z441, z1fe, z203]
def ze0 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 15, 2, 7, 21, 0, 0, 0, 0, 0, 0, 1, 6, 16, 17, 4, 9, 19, 20, 22, 24, 1, 1], rfl⟩
def z285 : (Nat × Nat) := (0xc0542c150a054201503054280f0983c220f0803c2207048142c02020082800, 14)
def z4e := unpackWitnesses s137StockWords []
def z116 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xa9930089817200690000610059430f01 0xa050a328401410071803830105314080410c50301c198e164b08c54202a761c364d96c649336381b18078203800bc 8 3 12 4 1 3
def z232 : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0xc381936101cc6321628a33616288036101e192c262a231c302a201c10bc0 i
def z33f := dagTraceTags z17 14 (dagTagBases s137StockWords 0xf800000005be0007a41e00060007 0xe41608a415062024044f00820002 14) 6 z232
def z57 := dagTrace z17 s137StockWords 6 z232
def z1f3 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z47 := dagMoves z1f3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f3 : DagMovesOK z17 s137Goal 25 z47 := dagMovesOfCheck (by decide +kernel)
def z1ce := dagCheckNode z17 s137Goal ze0 (dagKnownCloses s137Goal z33) 15 z57 z47 z116 z285 z33f
def zb (token : Nat) : Bool :=
  let s := rootState s137StockWords 6 token
  !dagAllowedRoot z4e s.2.1 || dagLocal z17 s137Goal ze0 (dagKnownCloses s137Goal z33) s ||
  dagRef 15 z57 z47 z116 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z186 : treeBlock 0 64 zb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z131 : treeBlock 64 64 zb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zf6 : treeBlock 128 64 zb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zfb : treeBlock 192 64 zb = true := by decide +kernel
theorem z103 : treeBlock 0 256 zb = true := (@treeBlock_merge 0 128 128 zb (@treeBlock_merge 0 64 64 zb z186 z131) (@treeBlock_merge 128 64 64 zb zf6 zfb))
theorem z2e0 : dagCheckRoots z17 s137Goal ze0 (dagKnownCloses s137Goal z33) z4e (dagRef 15 z57 z47 z116 0) s137StockWords 6 = true := z103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z275 : treeBlock 0 15 z1ce = true := by decide +kernel
theorem z26e : treeBlock 0 15 z1ce = true := z275
theorem z2c5 : Known z33 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z176) z17f) z3b0) z325) z62) z1d4) z2ca) z30c) z3ae
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1d0 : Lower z17 s137StockWords s137Goal 7 := by
  apply lowerDag _ _ _ _ z2f3 _ _ _ z2c5 _ z2e0 z26e
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s137StockWords; decide +kernel
  · decide +kernel
  · simp only [z33, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z7b : Nat := 0x17bdc17
abbrev s138Goal : Nat := sGoal &&& z7b
abbrev s138StockWords : List Nat := projectDAGStock z7b sBase [0, 2, 3, 5, 6, 7, 9, 4]
def z3a8 : (Nat × List Nat × Nat × Nat) := (z7b, s138StockWords, 8, s138Goal)
def z1c2 := unpackWitnesses s138StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z10c : Lower z7b s138StockWords s138Goal 8 := by
  apply essentialLift (witnesses := z1c2) (cut := z93)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s96StockWords) (by decide +kernel)
  · exact z220
  · decide +kernel
def zbd : Nat := 0x17bdee0
abbrev s139Goal : Nat := sGoal &&& zbd
abbrev s139StockWords : List Nat := projectDAGStock zbd sBase [1, 2, 3, 5, 6, 7, 9, 4]
def z3b9 : (Nat × List Nat × Nat × Nat) := (zbd, s139StockWords, 8, s139Goal)
def z39b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a9041882901cc5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2e6 : Lower zbd s139StockWords s139Goal 8 := by
  apply lowerRelabelMasked z39b z10c
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z67 : Nat := 0x1bd837b
abbrev s140Goal : Nat := sGoal &&& z67
abbrev s140StockWords : List Nat := projectDAGStock z67 sBase [0, 1, 3, 5, 6, 8, 9, 4]
def z343 : (Nat × List Nat × Nat × Nat) := (z67, s140StockWords, 7, s140Goal)
def z1ab := unpackWitnesses s140StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1d6 : Lower z67 s140StockWords s140Goal 7 := by
  apply essentialLift (witnesses := z1ab) (cut := z3d)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s116StockWords) (by decide +kernel)
  · exact z2e5
  · decide +kernel
def z3c : Nat := 0x1bdef60
abbrev s141Goal : Nat := sGoal &&& z3c
abbrev s141StockWords : List Nat := projectDAGStock z3c sBase [1, 2, 3, 5, 6, 8, 9, 4]
def z472 : (Nat × List Nat × Nat × Nat) := (z3c, s141StockWords, 8, s141Goal)
def z388 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xeb356a4c5062e197ad0e41883304a0f 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2fb : Lower z3c s141StockWords s141Goal 8 := by
  apply lowerRelabelMasked z388 z10c
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z8c : Nat := 0x1d077bd
abbrev s142Goal : Nat := sGoal &&& z8c
abbrev s142StockWords : List Nat := projectDAGStock z8c sBase [0, 1, 2, 5, 7, 8, 9, 4]
def z32e : (Nat × List Nat × Nat × Nat) := (z8c, s142StockWords, 7, s142Goal)
def z376 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f674d4d64a307ad262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2d5 : Lower z8c s142StockWords s142Goal 7 := by
  apply lowerRelabelMasked z376 z1d0
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def zad : Nat := 0x1e07bde
abbrev s143Goal : Nat := sGoal &&& zad
abbrev s143StockWords : List Nat := projectDAGStock zad sBase [0, 1, 2, 6, 7, 8, 9, 4]
def z320 : (Nat × List Nat × Nat × Nat) := (zad, s143StockWords, 7, s143Goal)
def z37d (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f672e6d64a307a9262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z31b : Lower zad s143StockWords s143Goal 7 := by
  apply lowerRelabelMasked z37d z1d6
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z14 : Nat := 0xfffff
abbrev s144Goal : Nat := sGoal &&& z14
abbrev s144StockWords : List Nat := projectDAGStock z14 sBase [0, 1, 2, 5, 6, 7, 8, 9, 3]
def z34e : (Nat × List Nat × Nat × Nat) := (z14, s144StockWords, 9, s144Goal)
def z2d : List (Nat × List Nat × Nat × Nat) := [z3aa, z36f, z36e, z39f, z3c5, z41d, z418, z457, z3ee, z378, z375, z3fe, z2ad, z3ec, z40d, z367, z397, z1e8, z405, z45e, z2b1, z401, z2b2, z45d, z392]
def zf2 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 11, 2, 7, 12, 15, 18, 0, 0, 0, 0, 10, 1, 6, 3, 8, 13, 4, 9, 14, 16, 17, 19], rfl⟩
def z287 : (Nat × Nat) := (0x261208848201206848141204048260f0883c200f0703c140f088301c0c06830140c0882c200b0702c140b0302c1c070481c0c07048141005088081400, 27)
def z4f := unpackWitnesses s144StockWords []
def zcf : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x8d0e1eb0002183831a0637f15f827c100007b85e83788de010001dc20001d827129be36f05b630001a876909a216804000649d8e26304000618d6ae5a055e500015c15608000550952100014e200014c100000005285405000130800012e14a0d2420001221470c00000011a1450c00044851013bc4ea239880000000e223690d620000ce40000c64300cbe12f040002e84b2400000002b88ac100000002a84a43259c903228c881210800020847851d0800000007021b840001b04000000068200005e5000000016884a8000048100004610000000100c3e100000000e882e600d8001 0x1303403f18e0c00720be891c942ba32157590100c553c342999a01f4ca8f6651770421681552cd00fc6382601ca53265f58a24a6987d340250200940a20787172336a399a40bd12e2c85466403d99a1080d2d06803f0288cca05bd900de068190103bb154598d0e0068160103918e0e80702402165340a29a01c8c7234c687033484fa248a508eac85646403a3151cccd8e26546f0421c8150440423cc68673342d014164070c46806c3342c0144230e242c6c663363019a1a8ca8bc63c4901ea019a15c078ac0391532833b14999880ca66d133289d8149540788a023533282980e148070c32595432aa200958a4b6c12586362b31310981882b86574f32aa018a17007c9e03c4c013a180910c04480010480102f4964c40d49c0544b01123808170d023e650560282901a1640a282068563288a014144070a20385492c29995148c50a00554100883e1c1698d8b0c41203362b98a1540d89e0684e0129381a130d009663929040a201a12004090c404992ca181a11c0408925904c382299b10ccd082054400348361c1b64dcd725a6992c8eb1b1a1880c866c5f3342e98f4f40de6a06a5b02b2681512807c8c03c4201d1f8040ec0d0200203a034078080ecd00746383d64c1e3140e41001c020363401a18e0d9880620522c01e148088d0c525c06a30029158094b8c705c0682801c138080bc0d05e020313401818e0b81004c0382c0401580809c0a04e06829340140200980d06f258353401998e0c81045a06a2a02a1280ec618d036068180288c31a0680d02c050153340f8140500703e65021c381031b0780d8260501001e0901a03c07036c681a3340b99405cca02b2581432a8561c0618d82c66c133340918f040d001e6390bf4411ca10899083ac801c62a0c8210440d01c0540a328051940230e00e66c04012018080100d0060200cc3805b1b024cd80c6680531e0100f407d121b2857992cb73214f9902fec5538343921a09fccd4f86577a32a3d1949e4c50f0087760423b0209b80d47c0683802b12015034044020100017c 14 5 12 8 1 5
def z24f : (Nat → Nat × Nat) := fun i => decodeNode 8 20 0x62a803350131c7e3407d32b013347b32901314010430162a77041016426f62a6f3366f31c7232a6f334700426f035019373f3346c92d3f32a6a92c3f6203f6296562065336653363f62b606216092c61620603343f92c5e31e3f3405c02b3f6364e028596204e3144e328560364e92c5032a503145001c5102a500344e0124e02a3f3404b31c4b01f3f92c47620480104701e3f3364392c443344301d3f02a41034400083f0340164c39628393403a31c3a0403902b0192c2562036340253143431c25041253402e31c2e0102f0402e035250402b0102b02a253402604026034270342601d2502a019420e6420ec381e6361e3281f0361e6400e62a0e6341a3341a0420e63612328173361292c1432a143341231e120340e3400f31c0f02a0e01101c3802636023280a33602c3807336073340231e02034030100301e020080117c00 i
def z3d5 := dagTraceTags z14 27 (dagTagBases s144StockWords 0x7ff00000000001f8000000078390000f8003e001a003fe0000003e0000003 0x71c8c0282484d028080110444011040490082220230dcd0410005e0000000 27) 8 z24f
def z5b := dagTrace z14 s144StockWords 8 z24f
def z1da (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab472d4d64e0f945262a0e408062 5 i.val)
def zdb (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab472d4d64e0f945262a0e408062 5 i.val)
def z216 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1f00210, 0), (0x63, 2), (0x3000, 3), (0x4000, 5), (0xc00, 7)], [(0x18c, 2), (0x18000, 3), (0x80000, 5), (0x60000, 7)])], z1da, zdb)]
def z49 := dagMoves z216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2d6 : DagMovesOK z14 s144Goal 25 z49 := dagMovesOfCheck (by decide +kernel)
def z2 := dagCheckNode z14 s144Goal zf2 (dagKnownCloses s144Goal z2d) 129 z5b z49 zcf z287 z3d5
def z5 (token : Nat) : Bool :=
  let s := rootState s144StockWords 8 token
  !dagAllowedRoot z4f s.2.1 || dagLocal z14 s144Goal zf2 (dagKnownCloses s144Goal z2d) s ||
  dagRef 129 z5b z49 zcf 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1a6 : treeBlock 0 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z12b : treeBlock 64 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ze6 : treeBlock 128 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ze8 : treeBlock 192 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z10e : treeBlock 256 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ze2 : treeBlock 320 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zfc : treeBlock 384 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z10a : treeBlock 448 64 z5 = true := by decide +kernel
theorem zea : treeBlock 0 512 z5 = true := (@treeBlock_merge 0 256 256 z5 (@treeBlock_merge 0 128 128 z5 (@treeBlock_merge 0 64 64 z5 z1a6 z12b) (@treeBlock_merge 128 64 64 z5 ze6 ze8)) (@treeBlock_merge 256 128 128 z5 (@treeBlock_merge 256 64 64 z5 z10e ze2) (@treeBlock_merge 384 64 64 z5 zfc z10a)))
theorem z315 : dagCheckRoots z14 s144Goal zf2 (dagKnownCloses s144Goal z2d) z4f (dagRef 129 z5b z49 zcf 0) s144StockWords 8 = true := zea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z26d : treeBlock 0 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z255 : treeBlock 16 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z24e : treeBlock 32 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z25e : treeBlock 48 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z22f : treeBlock 64 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z21d : treeBlock 80 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z262 : treeBlock 96 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1eb : treeBlock 112 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z205 : treeBlock 128 1 z2 = true := by decide +kernel
theorem z211 : treeBlock 0 129 z2 = true := (@treeBlock_merge 0 64 65 z2 (@treeBlock_merge 0 32 32 z2 (@treeBlock_merge 0 16 16 z2 z26d z255) (@treeBlock_merge 32 16 16 z2 z24e z25e)) (@treeBlock_merge 64 32 33 z2 (@treeBlock_merge 64 16 16 z2 z22f z21d) (@treeBlock_merge 96 16 17 z2 z262 (@treeBlock_merge 112 16 1 z2 z1eb z205))))
theorem z28c : treeBlock 0 129 z2 = true := z211
theorem z306 : Known z2d := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z2ac) z360) z244) z366) z23c) z17e) z31f) z7) z2f2) z1d1) z3c8) z34d) z185) z3d2) z2dd) z1cc) z34b) z3a0) z26a) z247) z2d9) z1d8) z2ff) z2cb) z1d9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z313 : Lower z14 s144StockWords s144Goal 9 := by
  apply lowerDag _ _ _ _ z2d6 _ _ _ z306 _ z315 z28c
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s144StockWords; decide +kernel
  · decide +kernel
  · simp only [z2d, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z6d : Nat := 0xf7bdef
abbrev s145Goal : Nat := sGoal &&& z6d
abbrev s145StockWords : List Nat := projectDAGStock z6d sBase [0, 1, 2, 3, 5, 6, 7, 8, 4]
def z373 : (Nat × List Nat × Nat × Nat) := (z6d, s145StockWords, 10, s145Goal)
def z1bd := unpackWitnesses s145StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2e1 : Lower z6d s145StockWords s145Goal 10 := by
  apply essentialLift (witnesses := z1bd) (cut := z3e)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s135StockWords) (by decide +kernel)
  · exact z2dc
  · decide +kernel
def z18 : Nat := 0x17bdef7
abbrev s146Goal : Nat := sGoal &&& z18
abbrev s146StockWords : List Nat := projectDAGStock z18 sBase [0, 1, 2, 3, 5, 6, 7, 9, 4]
def z3a9 : (Nat × List Nat × Nat × Nat) := (z18, s146StockWords, 9, s146Goal)
def z38 : List (Nat × List Nat × Nat × Nat) := [z254, z3a8, z3b9]
def zd1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 15, 11, 2, 7, 12, 21, 0, 0, 0, 0, 10, 1, 6, 16, 17, 4, 9, 14, 19, 20, 22, 24], rfl⟩
def z273 : (Nat × Nat) := (0x0, 0)
def z4d := unpackWitnesses s146StockWords []
def zed : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z266 : (Nat → Nat × Nat) := fun _ => (0,0)
def z3be := dagTraceTags z18 0 (dagTagBases s146StockWords 0x0 0x0 0) 8 z266
def z58 := dagTrace z18 s146StockWords 8 z266
def z20b : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z40 := dagMoves z20b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f8 : DagMovesOK z18 s146Goal 25 z40 := dagMovesOfCheck (by decide +kernel)
def z309 := dagCheckNode z18 s146Goal zd1 (dagKnownCloses s146Goal z38) 0 z58 z40 zed z273 z3be
def z3 (token : Nat) : Bool :=
  let s := rootState s146StockWords 8 token
  !dagAllowedRoot z4d s.2.1 || dagLocal z18 s146Goal zd1 (dagKnownCloses s146Goal z38) s ||
  dagRef 0 z58 z40 zed 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z17a : treeBlock 0 64 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z123 : treeBlock 64 64 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zfa : treeBlock 128 64 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zf1 : treeBlock 192 64 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z11d : treeBlock 256 64 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ze3 : treeBlock 320 64 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zfd : treeBlock 384 64 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zf0 : treeBlock 448 64 z3 = true := by decide +kernel
theorem z10b : treeBlock 0 512 z3 = true := (@treeBlock_merge 0 256 256 z3 (@treeBlock_merge 0 128 128 z3 (@treeBlock_merge 0 64 64 z3 z17a z123) (@treeBlock_merge 128 64 64 z3 zfa zf1)) (@treeBlock_merge 256 128 128 z3 (@treeBlock_merge 256 64 64 z3 z11d ze3) (@treeBlock_merge 384 64 64 z3 zfd zf0)))
theorem z2ee : dagCheckRoots z18 s146Goal zd1 (dagKnownCloses s146Goal z38) z4d (dagRef 0 z58 z40 zed 0) s146StockWords 8 = true := z10b
theorem z280 : treeBlock 0 0 z309 = true := rfl
theorem z2e3 : Known z38 := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z2e6) z10c) z1cb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1d7 : Lower z18 s146StockWords s146Goal 9 := by
  apply lowerDag _ _ _ _ z2f8 _ _ _ z2e3 _ z2ee z280
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s146StockWords; decide +kernel
  · decide +kernel
  · simp only [z38, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def z98 : Nat := 0x1bdef7b
abbrev s147Goal : Nat := sGoal &&& z98
abbrev s147StockWords : List Nat := projectDAGStock z98 sBase [0, 1, 2, 3, 5, 6, 8, 9, 4]
def z3a3 : (Nat × List Nat × Nat × Nat) := (z98, s147StockWords, 8, s147Goal)
def z1a9 := unpackWitnesses s147StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c8 : Lower z98 s147StockWords s147Goal 8 := by
  apply essentialLift (witnesses := z1a9) (cut := z3c)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s141StockWords) (by decide +kernel)
  · exact z2fb
  · decide +kernel
def za3 : Nat := 0x1def7bd
abbrev s148Goal : Nat := sGoal &&& za3
abbrev s148StockWords : List Nat := projectDAGStock za3 sBase [0, 1, 2, 3, 5, 7, 8, 9, 4]
def z399 : (Nat × List Nat × Nat × Nat) := (za3, s148StockWords, 9, s148Goal)
def z381 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f67414d64d6f945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z30b : Lower za3 s148StockWords s148Goal 9 := by
  apply lowerRelabelMasked z381 z1d7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z89 : Nat := 0x1ef7bde
abbrev s149Goal : Nat := sGoal &&& z89
abbrev s149StockWords : List Nat := projectDAGStock z89 sBase [0, 1, 2, 3, 6, 7, 8, 9, 4]
def z382 : (Nat × List Nat × Nat × Nat) := (z89, s149StockWords, 8, s149Goal)
def z332 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f672ded64e0a945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2ef : Lower z89 s149StockWords s149Goal 8 := by
  apply lowerRelabelMasked z332 z1c8
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z16 : Nat := 0x1f07fff
abbrev s150Goal : Nat := sGoal &&& z16
abbrev s150StockWords : List Nat := projectDAGStock z16 sBase [0, 1, 2, 5, 6, 7, 8, 9, 4]
def z3c2 : (Nat × List Nat × Nat × Nat) := (z16, s150StockWords, 9, s150Goal)
def z2e : List (Nat × List Nat × Nat × Nat) := [z330, z254]
def z111 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 11, 2, 7, 12, 21, 23, 0, 0, 0, 0, 10, 1, 6, 3, 8, 13, 4, 9, 14, 20, 22, 24], rfl⟩
def z27a : (Nat × Nat) := (0x0, 0)
def z55 := unpackWitnesses s150StockWords []
def zf3 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z257 : (Nat → Nat × Nat) := fun _ => (0,0)
def z33b := dagTraceTags z16 0 (dagTagBases s150StockWords 0x0 0x0 0) 8 z257
def z5d := dagTrace z16 s150StockWords 8 z257
def z1ee : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z4a := dagMoves z1ee
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z319 : DagMovesOK z16 s150Goal 25 z4a := dagMovesOfCheck (by decide +kernel)
def z2be := dagCheckNode z16 s150Goal z111 (dagKnownCloses s150Goal z2e) 0 z5d z4a zf3 z27a z33b
def z4 (token : Nat) : Bool :=
  let s := rootState s150StockWords 8 token
  !dagAllowedRoot z55 s.2.1 || dagLocal z16 s150Goal z111 (dagKnownCloses s150Goal z2e) s ||
  dagRef 0 z5d z4a zf3 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z175 : treeBlock 0 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z128 : treeBlock 64 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zde : treeBlock 128 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zdf : treeBlock 192 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zd5 : treeBlock 256 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zca : treeBlock 320 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zd2 : treeBlock 384 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z101 : treeBlock 448 64 z4 = true := by decide +kernel
theorem ze1 : treeBlock 0 512 z4 = true := (@treeBlock_merge 0 256 256 z4 (@treeBlock_merge 0 128 128 z4 (@treeBlock_merge 0 64 64 z4 z175 z128) (@treeBlock_merge 128 64 64 z4 zde zdf)) (@treeBlock_merge 256 128 128 z4 (@treeBlock_merge 256 64 64 z4 zd5 zca) (@treeBlock_merge 384 64 64 z4 zd2 z101)))
theorem z2c0 : dagCheckRoots z16 s150Goal z111 (dagKnownCloses s150Goal z2e) z55 (dagRef 0 z5d z4a zf3 0) s150StockWords 8 = true := ze1
theorem z272 : treeBlock 0 0 z2be = true := rfl
theorem z302 : Known z2e := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z1cb) z2c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1cd : Lower z16 s150StockWords s150Goal 9 := by
  apply lowerDag _ _ _ _ z319 _ _ _ z302 _ z2c0 z272
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s150StockWords; decide +kernel
  · decide +kernel
  · simp only [z2e, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z9f : Nat := 0x1ff83ff
abbrev s151Goal : Nat := sGoal &&& z9f
abbrev s151StockWords : List Nat := projectDAGStock z9f sBase [0, 1, 3, 5, 6, 7, 8, 9, 4]
def z31d : (Nat × List Nat × Nat × Nat) := (z9f, s151StockWords, 9, s151Goal)
def z390 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f67358b54e0f945262a0e408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2d8 : Lower z9f s151StockWords s151Goal 9 := by
  apply lowerRelabelMasked z390 z1cd
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def za2 : Nat := 0x1fffc1f
abbrev s152Goal : Nat := sGoal &&& za2
abbrev s152StockWords : List Nat := projectDAGStock za2 sBase [0, 2, 3, 5, 6, 7, 8, 9, 4]
def z345 : (Nat × List Nat × Nat × Nat) := (za2, s152StockWords, 10, s152Goal)
def z1c4 := unpackWitnesses s152StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c7 : Lower za2 s152StockWords s152Goal 10 := by
  apply essentialLift (witnesses := z1c4) (cut := zc)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s134StockWords) (by decide +kernel)
  · exact z1d2
  · decide +kernel
def zaa : Nat := 0x1ffffe0
abbrev s153Goal : Nat := sGoal &&& zaa
abbrev s153StockWords : List Nat := projectDAGStock zaa sBase [1, 2, 3, 5, 6, 7, 8, 9, 4]
def z36a : (Nat × List Nat × Nat × Nat) := (zaa, s153StockWords, 10, s153Goal)
def z3b8 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8831040941cc5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z310 : Lower zaa s153StockWords s153Goal 10 := by
  apply lowerRelabelMasked z3b8 z1c7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1c : Nat := 0x1ffffff
abbrev s154Goal : Nat := sGoal &&& z1c
abbrev s154StockWords : List Nat := projectDAGStock z1c sBase [0, 1, 2, 3, 5, 6, 7, 8, 9, 4]
def z39 : List (Nat × List Nat × Nat × Nat) := [z373, z345, z36a, z34e, z3a9, z399, z3c2, z31d, z371, z370, z34a, z383, z3a3, z382, z294, z3dc, z3d3, z37c, z3cb, z343, z32e, z320, z357, z37b, z168, z1ea, z436, z45a, z42e, z3e4, z40b, z3f8, z389]
def zf4 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 15, 11, 2, 7, 12, 18, 21, 23, 0, 0, 10, 1, 6, 16, 17, 3, 8, 13, 4, 9, 14, 19], rfl⟩
def z27f : (Nat × Nat) := (0xc05c2c170a05c1a170405c30150b0542815080540c15098482212080481a120504810120983c220f0803c140f088301c0c06830140c0882c1c0b0502c0c0b0481c0c070481410050b00822020a0001400, 36)
def z54 := unpackWitnesses s154StockWords []
def z11a : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x5f12e89721b525a06cc35e4ad154928133c29d0cc9260200094249864832028d1c588001141871c28a0870020003f85f06f617a0bb8dd44d4b6622e28000000591ac05584000550aa04000a230002789382000000268528600000000011c68c100000000008a141218c08dc42200010047843a11c080006840001908000548000140871805a001 0x4f6344d628c23288d31cbe3288c31c3e04c0c034bb31c4f6404c628ba328380408e31c350344d6404c6348f32834040b231c320284a92cc531c310340b02a4692c4462a3f32b3d32a393293731d33314ad01c88012436289801c9301c4692c323149201c850123c31c44c38436360e6343b31c2a01c23010a201c870103ff442101c860103c31c9d0103c92c3dc383b31c9c0103631c2001c39c383531c1c01c363288901c3692c37c38353288a01c17010160103392c3262012010a931c2902830c389a62995620ac31ea831c2c029280289f01e1f01d1a01115008943149e0121e011140082e6209b31f0931d973142b01f2401e22013a00121d011130082c3292b31419012270102992c26010276202601c2801d2501124008a2c38223141e3141e6202092c1f32b1d3141bc381a33619036140081431417620163141501f13008ad92c9862b0a629926202f32baa31fa331d2d3142a02b2302a2101f9c01e1c01d180138a0111200848c38479370f9354592c4262a41337403363e32b3a32a383293431d313141101c840120e6280a01c0e6340601c0301005010093140962807011073140a934083140601d05008030280fc400d6280c3290b3140401c02012cbc41c9c38d19365164150637ce6364e6354b62949620903288131e1004001036002fc 13 5 12 7 1 5
def z24a : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x19040b1b816409ec6a05902631a4c62903259298800e1c11937232591a4b08e1c4363686c5444cdc899b11f447e656470e1dc963c31c76654470e1c99491c386b258d8ca1a98e9192c64c40c8c508e1c3032b24c40b8c509194ab314560564a4b1480ea46204e0389804520042402a246288807c94961d32b3ac4078c50e80e92c383266c640d8c80992620266284c07c998a140082601048070882001c4004c68398a011948231405268158a0498a053140e03a14020280e0202806024080d8097e00 i
def z36d := dagTraceTags z1c 36 (dagTagBases s154StockWords 0xffc000000000000000f83f0000000000f0cc07c000f000000f0033003ff000000000ff000000000f000000000f 0xe7000000a8420844a018050201042104880c00c82014021021120300b8e88041006176010841001f0000000000 36) 10 z24a
def z59 := dagTrace z1c s154StockWords 10 z24a
def z1ed (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f672d4d64e0f945262a0e408062 5 i.val)
def zd0 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2f672d4d64e0f945262a0e408062 5 i.val)
def z1dd : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1000210, 0), (0x300063, 2), (0x3000, 3), (0x4000, 5), (0xc00, 7)], [(0xc0018c, 2), (0x18000, 3), (0x80000, 5), (0x60000, 7)])], z1ed, zd0)]
def z42 := dagMoves z1dd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2b8 : DagMovesOK z1c s154Goal 25 z42 := dagMovesOfCheck (by decide +kernel)
def z6 := dagCheckNode z1c s154Goal zf4 (dagKnownCloses s154Goal z39) 82 z59 z42 z11a z27f z36d
def z0 (token : Nat) : Bool :=
  let s := rootState s154StockWords 10 token
  !dagAllowedRoot z54 s.2.1 || dagLocal z1c s154Goal zf4 (dagKnownCloses s154Goal z39) s ||
  dagRef 82 z59 z42 z11a 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z19e : treeBlock 0 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z12c : treeBlock 64 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zce : treeBlock 128 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zc8 : treeBlock 192 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z107 : treeBlock 256 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zd3 : treeBlock 320 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z11e : treeBlock 384 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ze9 : treeBlock 448 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zff : treeBlock 512 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zcd : treeBlock 576 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zf9 : treeBlock 640 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z11b : treeBlock 704 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zd4 : treeBlock 768 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zc9 : treeBlock 832 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zf5 : treeBlock 896 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ze4 : treeBlock 960 64 z0 = true := by decide +kernel
theorem zef : treeBlock 0 1024 z0 = true := (@treeBlock_merge 0 512 512 z0 (@treeBlock_merge 0 256 256 z0 (@treeBlock_merge 0 128 128 z0 (@treeBlock_merge 0 64 64 z0 z19e z12c) (@treeBlock_merge 128 64 64 z0 zce zc8)) (@treeBlock_merge 256 128 128 z0 (@treeBlock_merge 256 64 64 z0 z107 zd3) (@treeBlock_merge 384 64 64 z0 z11e ze9))) (@treeBlock_merge 512 256 256 z0 (@treeBlock_merge 512 128 128 z0 (@treeBlock_merge 512 64 64 z0 zff zcd) (@treeBlock_merge 640 64 64 z0 zf9 z11b)) (@treeBlock_merge 768 128 128 z0 (@treeBlock_merge 768 64 64 z0 zd4 zc9) (@treeBlock_merge 896 64 64 z0 zf5 ze4))))
theorem z2f0 : dagCheckRoots z1c s154Goal zf4 (dagKnownCloses s154Goal z39) z54 (dagRef 82 z59 z42 z11a 0) s154StockWords 10 = true := zef
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z290 : treeBlock 0 16 z6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z268 : treeBlock 16 16 z6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z248 : treeBlock 32 16 z6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z229 : treeBlock 48 16 z6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z253 : treeBlock 64 16 z6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z26c : treeBlock 80 2 z6 = true := by decide +kernel
theorem z1fa : treeBlock 0 82 z6 = true := (@treeBlock_merge 0 48 34 z6 (@treeBlock_merge 0 16 32 z6 z290 (@treeBlock_merge 16 16 16 z6 z268 z248)) (@treeBlock_merge 48 16 18 z6 z229 (@treeBlock_merge 64 16 2 z6 z253 z26c)))
theorem z274 : treeBlock 0 82 z6 = true := z1fa
theorem z2cf : Known z39 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z2e8) z384) z32b) z365) z241) z39e) z3d6) z35) z34) z2db) z1c9) z31b) z2d5) z1d6) z1d0) z2c6) z2f5) z21e) z184) z2ef) z1c8) z2ea) z317) z1ca) z1d5) z2d8) z1cd) z30b) z1d7) z313) z310) z1c7) z2e1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2ed : Lower z1c s154StockWords s154Goal 11 := by
  apply lowerDag _ _ _ _ z2b8 _ _ _ z2cf _ z2f0 z274
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s154StockWords; decide +kernel
  · decide +kernel
  · simp only [z39, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [12]⟩, ⟨.and, [5, 13]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [16, 19]⟩], 20⟩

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
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786981 (5 * i.val + j.val)) C := by
  refine ⟨witnessCircuit, witnessFan, witnessReadsBack, by decide, ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C →
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786981 (5 * i.val + j.val)) C →
    11 ≤ C.size := by
  intro C hfan _ hrep
  by_contra hlt
  have hle : C.size ≤ 10 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
  let raw : List (BitVec (5 * 5)) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec (5 * 5) := 0xa498a5
  let stock : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000]
  have checked : Lower (fullMask (5 * 5)) stock target.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) z2ed
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  exact promiseLower raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel)
    ⟨C, hfan, hle, hrep⟩

end PEqualNP.Outside.V_meta_123673__k11_aux

open PEqualNP.Outside.V_meta_123673__k11_aux in
theorem PEqualNP.Outside.V_meta_123673__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786981 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786981 (5 * i.val + j.val)) C →
  11 ≤ C.size) := by
  exact ⟨upper, lower⟩
