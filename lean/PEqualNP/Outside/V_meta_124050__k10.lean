import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124050__k10_aux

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
def sGoal : Nat := 0x19bbd4a
def s0Mask : Nat := 0xc0018
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 8, 9, 3]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 3, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[3, 19, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 18, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], rfl⟩
def s0Sample : (Nat × Nat) := (0x904c0803, 2)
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
def s1Mask : Nat := 0xc0300
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [1, 8, 9, 3]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 3, s1Goal)
def s1Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8e62906940820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 3 := by
  apply lowerRelabelMasked s1Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s2Mask : Nat := 0xc6000
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [2, 8, 9, 3]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 3, s2Goal)
def s2Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b16a4a0e62906e68820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 3 := by
  apply lowerRelabelMasked s2Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s3Mask : Nat := 0x1200012
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 6, 9, 4]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 3, s3Goal)
def s3Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b5272c56307b9ac5a928398a408c40 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 3 := by
  apply lowerRelabelMasked s3Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s4Mask : Nat := 0x1405000
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [2, 7, 9, 4]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 3, s4Goal)
def s4Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17ad272c5a307b56a4a0e62906e60820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 3 := by
  apply lowerRelabelMasked s4Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s5Mask : Nat := 0xc0318
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 8, 9, 3]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 4, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s1Fact]
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[3, 8, 19, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 9, 18, 4, 4, 4, 4, 4, 4, 4, 4, 4], rfl⟩
def s5Sample : (Nat × Nat) := (0x904c1213090201208, 4)
def s5Witnesses := unpackWitnesses s5StockWords []
def s5Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x3 0x5c3814 4 2 5 2 1 2
def s5Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x1c3050 i
def s5Tags := dagTraceTags s5Mask 4 (dagTagBases s5StockWords 0xcc330 0xa5a50 4) 3 s5Data
def s5States := dagTrace s5Mask s5StockWords 3 s5Data
def s5MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s5Moves := dagMoves s5MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Autos : DagMovesOK s5Mask s5Goal 25 s5Moves := dagMovesOfCheck (by decide +kernel)
def s5Check := dagCheckNode s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) 3 s5States s5Moves s5Links s5Sample s5Tags
def s5RootAt (token : Nat) : Bool :=
  let s := rootState s5StockWords 3 token
  !dagAllowedRoot s5Witnesses s.2.1 || dagLocal s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s ||
  dagRef 3 s5States s5Moves s5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5RootBlock0 : treeBlock 0 32 s5RootAt = true := by decide +kernel
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 3 s5States s5Moves s5Links 0) s5StockWords 3 = true := s5RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 3 s5Check = true := by decide +kernel
theorem s5Blocks : treeBlock 0 3 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s0Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 4 := by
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
    rcases h with rfl | rfl <;> decide +kernel
def s6Mask : Nat := 0xc6018
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 2, 8, 9, 3]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 4, s6Goal)
def s6Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b16a4a1cd398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 4 := by
  apply lowerRelabelMasked s6Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s7Mask : Nat := 0xc8019
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 5, 8, 9, 3]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 4, s7Goal)
def s7Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab41ca307358b5249341cc079441 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 4 := by
  apply lowerRelabelMasked s7Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s8Mask : Nat := 0xc8320
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [1, 5, 8, 9, 3]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 4, s8Goal)
def s8Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab444a307358b51d333106578820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 4 := by
  apply lowerRelabelMasked s8Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s9Mask : Nat := 0xce400
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [2, 5, 8, 9, 3]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 4, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 13, 15, 19, 10, 10, 10, 10, 10, 10, 10, 10, 14, 18, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], rfl⟩
def s9Sample : (Nat × Nat) := (0x904c1c13090341c0a, 4)
def s9Witnesses := unpackWitnesses s9StockWords []
def s9Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x2 0x2e0d 4 2 5 1 1 2
def s9Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1a i
def s9Tags := dagTraceTags s9Mask 4 (dagTagBases s9StockWords 0xcc213 0xa5a05 4) 3 s9Data
def s9States := dagTrace s9Mask s9StockWords 3 s9Data
def s9Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab46ba3054a6c5bd28398a418820 5 i.val)
def s9Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab46ba3054a6c5bd28398a418820 5 i.val)
def s9MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1f31bff, 0), (0x4000, 4), (0x400, 5), (0x2000, 6)], [(0x40000, 4), (0x8000, 5), (0x80000, 6)])], s9Move0Map, s9Move0Inverse)]
def s9Moves := dagMoves s9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Autos : DagMovesOK s9Mask s9Goal 25 s9Moves := dagMovesOfCheck (by decide +kernel)
def s9Check := dagCheckNode s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) 1 s9States s9Moves s9Links s9Sample s9Tags
def s9RootAt (token : Nat) : Bool :=
  let s := rootState s9StockWords 3 token
  !dagAllowedRoot s9Witnesses s.2.1 || dagLocal s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s ||
  dagRef 1 s9States s9Moves s9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootBlock0 : treeBlock 0 32 s9RootAt = true := by decide +kernel
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 1 s9States s9Moves s9Links 0) s9StockWords 3 = true := s9RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 1 s9Check = true := by decide +kernel
theorem s9Blocks : treeBlock 0 1 s9Check = true := s9Block0
theorem s9Known : Known s9Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 4 := by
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
    rcases h with rfl <;> decide +kernel
def s10Mask : Nat := 0xd001a
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 6, 8, 9, 3]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 4, s10Goal)
def s10Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2f8106e6858b5250731440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 4 := by
  apply lowerRelabelMasked s10Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s11Mask : Nat := 0xd0340
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [1, 6, 8, 9, 3]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 4, s11Goal)
def s11Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2f8250e6998b51ca418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 4 := by
  apply lowerRelabelMasked s11Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s12Mask : Nat := 0xd6800
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [2, 6, 8, 9, 3]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 4, s12Goal)
def s12Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2f839ac52d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 4 := by
  apply lowerRelabelMasked s12Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s13Mask : Nat := 0xe7000
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [2, 7, 8, 9, 3]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 4, s13Goal)
def s13Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca0f8b9ab53128398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 4 := by
  apply lowerRelabelMasked s13Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s14Mask : Nat := 0x1200252
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 6, 9, 4]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 4, s14Goal)
def s14Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b5272c56307b9ac5a92641ca408c40 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 4 := by
  apply lowerRelabelMasked s14Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s15Mask : Nat := 0x1204812
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 2, 6, 9, 4]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 4, s15Goal)
def s15Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b5272c56307b58a4a1cb398a408c40 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 4 := by
  apply lowerRelabelMasked s15Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s16Mask : Nat := 0x1290012
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 3, 6, 9, 4]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 4, s16Goal)
def s16Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b5251c11ee9d42d6416a4a0e628c40 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 4 := by
  apply lowerRelabelMasked s16Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s17Mask : Nat := 0x14a5000
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [2, 3, 7, 9, 4]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 4, s17Goal)
def s17Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17ad250c39ed9d98b54528398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 4 := by
  apply lowerRelabelMasked s17Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s18Mask : Nat := 0x1505400
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [2, 5, 7, 9, 4]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 4, s18Goal)
def s18Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17ace51c5a0fa398d5a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 4 := by
  apply lowerRelabelMasked s18Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s19Mask : Nat := 0x1605800
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [2, 6, 7, 9, 4]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 4, s19Goal)
def s19Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17a4e51c3a0f6a92839acc2907558820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 4 := by
  apply lowerRelabelMasked s19Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s20Mask : Nat := 0x18c0018
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 3, 8, 9, 4]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 4, s20Goal)
def s20Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16ad230991eec486d65d6a4a0e628820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 4 := by
  apply lowerRelabelMasked s20Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s21Mask : Nat := 0x1a0001a
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 6, 8, 9, 4]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 4, s21Goal)
def s21Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16a4e51c560fb902e68d8b5250731440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 4 := by
  apply lowerRelabelMasked s21Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s22Mask : Nat := 0x1ad0000
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [3, 6, 8, 9, 4]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 4, s22Goal)
def s22Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16a45eebd5acc4a0b54d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 4 := by
  apply lowerRelabelMasked s22Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s23Mask : Nat := 0x1c07000
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [2, 7, 8, 9, 4]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 4, s23Goal)
def s23Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x15a4e51c5a0fbb98b53528398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 4 := by
  apply lowerRelabelMasked s23Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s24Mask : Nat := 0xd801b
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 5, 6, 8, 9, 3]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 5, s24Goal)
def s24Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact, s10Fact]
def s24Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 3, 15, 16, 19, 1, 1, 1, 1, 1, 1, 1, 0, 4, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s24Sample : (Nat × Nat) := (0x0, 0)
def s24Witnesses := unpackWitnesses s24StockWords []
def s24Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s24Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s24Tags := dagTraceTags s24Mask 0 (dagTagBases s24StockWords 0x0 0x0 0) 4 s24Data
def s24States := dagTrace s24Mask s24StockWords 4 s24Data
def s24MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s24Moves := dagMoves s24MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Autos : DagMovesOK s24Mask s24Goal 25 s24Moves := dagMovesOfCheck (by decide +kernel)
def s24Check := dagCheckNode s24Mask s24Goal s24Chart (dagKnownCloses s24Goal s24Cuts) 0 s24States s24Moves s24Links s24Sample s24Tags
def s24RootAt (token : Nat) : Bool :=
  let s := rootState s24StockWords 4 token
  !dagAllowedRoot s24Witnesses s.2.1 || dagLocal s24Mask s24Goal s24Chart (dagKnownCloses s24Goal s24Cuts) s ||
  dagRef 0 s24States s24Moves s24Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootBlock0 : treeBlock 0 64 s24RootAt = true := by decide +kernel
theorem s24Roots : dagCheckRoots s24Mask s24Goal s24Chart (dagKnownCloses s24Goal s24Cuts) s24Witnesses (dagRef 0 s24States s24Moves s24Links 0) s24StockWords 4 = true := s24RootBlock0
theorem s24Blocks : treeBlock 0 0 s24Check = true := rfl
theorem s24Known : Known s24Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s10Stock) s7Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 5 := by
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
    rcases h with rfl | rfl <;> decide +kernel
def s25Mask : Nat := 0xdec00
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [2, 5, 6, 8, 9, 3]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 4, s25Goal)
def s25Witnesses := unpackWitnesses s25StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 4 := by
  apply essentialLift (witnesses := s25Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact s12Stock
  · decide +kernel
def s26Mask : Nat := 0xef400
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [2, 5, 7, 8, 9, 3]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 4, s26Goal)
def s26Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca117b9ab62928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 4 := by
  apply lowerRelabelMasked s26Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s27Mask : Nat := 0xf001e
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 6, 7, 8, 9, 3]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 5, s27Goal)
def s27Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9f08b9ac5a928398a418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 5 := by
  apply lowerRelabelMasked s27Rows s24Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s28Mask : Nat := 0xf7800
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [2, 6, 7, 8, 9, 3]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 4, s28Goal)
def s28Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9f1839aa62d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 4 := by
  apply lowerRelabelMasked s28Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s29Mask : Nat := 0x1290252
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [0, 1, 3, 6, 9, 4]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 5, s29Goal)
def s29Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b5251355f00b9ac5a90728c49c0264 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 5 := by
  apply lowerRelabelMasked s29Rows s24Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s30Mask : Nat := 0x1294812
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [0, 2, 3, 6, 9, 4]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 5, s30Goal)
def s30Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b52515d5f00b58a4a0e628c4ec0264 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 5 := by
  apply lowerRelabelMasked s30Rows s24Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s31Mask : Nat := 0x1705c00
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [2, 5, 6, 7, 9, 4]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 5, s31Goal)
def s31Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x179ca30639ea5b528398a418836c0295 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 5 := by
  apply lowerRelabelMasked s31Rows s24Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s32Mask : Nat := 0x18c0318
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [0, 1, 3, 8, 9, 4]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 5, s32Goal)
def s32Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16ad230449f71b9ac5a8e62882998304 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 5 := by
  apply lowerRelabelMasked s32Rows s24Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s33Mask : Nat := 0x1d07400
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [2, 5, 7, 8, 9, 4]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 4, s33Goal)
def s33Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x159ca30c59f7a398b6a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 4 := by
  apply lowerRelabelMasked s33Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s34Mask : Nat := 0x1e07800
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [2, 6, 7, 8, 9, 4]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 5, s34Goal)
def s34Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x149ca30639ed5a928398a418836c02f5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34StockWords s34Goal 5 := by
  apply lowerRelabelMasked s34Rows s24Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s35Mask : Nat := 0xc8339
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 1, 5, 8, 9, 3]
def s35Witnesses := unpackWitnesses s35StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35StockWords s35Goal 4 := by
  apply essentialLift (witnesses := s35Witnesses) (cut := s8Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s8StockWords) (by decide +kernel)
  · exact s8Stock
  · decide +kernel
def s36Mask : Nat := 0xce419
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [0, 2, 5, 8, 9, 3]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 6, s36Goal)
def s36Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s7Fact, s9Fact, s2Fact]
def s36Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 3, 13, 15, 19, 10, 10, 10, 10, 10, 10, 10, 0, 4, 14, 18, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s36Sample : (Nat × Nat) := (0x24130704c08130903c000f090341c0d07028000a0900c1c030200c0003, 13)
def s36Witnesses := unpackWitnesses s36StockWords []
def s36Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xbc400b8400acea100000002820022600000809f1001e16cc006840000191550005052200000408003c40f 0x3e6387d8a1049a1e31c3a05060040c98a18008acc542d880d98a1a01e2e03858048a31a1301c200204004279951131e1e03c2804850140d32a186502cc78480f0731c032581188023150331c02c55480fae01e9c03b90074540e6301bc00368a06a480bc70170802d0c03e1406c100b8000f 10 4 12 6 1 4
def s36Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x24d1d6287cc71d028740ec031458079631460021801c580496039018d1301c4c0bc031e3c041001e3c0b8032a24ca0931e240a0a01e240b4031c1c07c001b018a8331c0c05c062a0403c0 i
def s36Tags := dagTraceTags s36Mask 13 (dagTagBases s36StockWords 0x3e01c000678cc01e000f 0x2510c6694404450c8513 13) 5 s36Data
def s36States := dagTrace s36Mask s36StockWords 5 s36Data
def s36Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab41ca30681ec5a928398a49882e 5 i.val)
def s36Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab41ca30681ec5a928398a49882e 5 i.val)
def s36MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1f71ff6, 0), (0x2000, 2), (0x1, 14), (0x8, 16)], [(0x8000, 2), (0x4000, 14), (0x80000, 16)])], s36Move0Map, s36Move0Inverse)]
def s36Moves := dagMoves s36MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Autos : DagMovesOK s36Mask s36Goal 25 s36Moves := dagMovesOfCheck (by decide +kernel)
def s36Check := dagCheckNode s36Mask s36Goal s36Chart (dagKnownCloses s36Goal s36Cuts) 33 s36States s36Moves s36Links s36Sample s36Tags
def s36RootAt (token : Nat) : Bool :=
  let s := rootState s36StockWords 5 token
  !dagAllowedRoot s36Witnesses s.2.1 || dagLocal s36Mask s36Goal s36Chart (dagKnownCloses s36Goal s36Cuts) s ||
  dagRef 33 s36States s36Moves s36Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36RootBlock0 : treeBlock 0 64 s36RootAt = true := by decide +kernel
theorem s36Roots : dagCheckRoots s36Mask s36Goal s36Chart (dagKnownCloses s36Goal s36Cuts) s36Witnesses (dagRef 33 s36States s36Moves s36Links 0) s36StockWords 5 = true := s36RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Block0 : treeBlock 0 16 s36Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Block16 : treeBlock 16 16 s36Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Block32 : treeBlock 32 1 s36Check = true := by decide +kernel
theorem s36Verified : treeBlock 0 33 s36Check = true := (@treeBlock_merge 0 16 17 s36Check s36Block0 (@treeBlock_merge 16 16 1 s36Check s36Block16 s36Block32))
theorem s36Blocks : treeBlock 0 33 s36Check = true := s36Verified
theorem s36Known : Known s36Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s9Stock) s7Stock) s6Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36StockWords s36Goal 6 := by
  apply lowerDag _ _ _ _ s36Autos _ _ _ s36Known _ s36Roots s36Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s36StockWords; decide +kernel
  · decide +kernel
  · simp only [s36Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s37Mask : Nat := 0xce720
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [1, 2, 5, 8, 9, 3]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 6, s37Goal)
def s37Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8e620c4940405 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37StockWords s37Goal 6 := by
  apply lowerRelabelMasked s37Rows s36Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s38Mask : Nat := 0xd035a
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [0, 1, 6, 8, 9, 3]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 5, s38Goal)
def s38Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s10Fact, s11Fact]
def s38Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 6, 3, 8, 16, 19, 1, 1, 1, 1, 1, 1, 4, 9, 18, 4, 4, 4, 4, 4, 4, 4, 4, 4], rfl⟩
def s38Sample : (Nat × Nat) := (0x24130484c2410090201206, 5)
def s38Witnesses := unpackWitnesses s38StockWords []
def s38Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x61 0x2c78834038 4 2 10 2 1 2
def s38Data : (Nat → Nat × Nat) := fun i => decodeNode 2 12 0xc790690e0 i
def s38Tags := dagTraceTags s38Mask 5 (dagTagBases s38StockWords 0x39811460 0x2c9b0120 5) 4 s38Data
def s38States := dagTrace s38Mask s38StockWords 4 s38Data
def s38MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s38Moves := dagMoves s38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Autos : DagMovesOK s38Mask s38Goal 25 s38Moves := dagMovesOfCheck (by decide +kernel)
def s38Check := dagCheckNode s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) 3 s38States s38Moves s38Links s38Sample s38Tags
def s38RootAt (token : Nat) : Bool :=
  let s := rootState s38StockWords 4 token
  !dagAllowedRoot s38Witnesses s.2.1 || dagLocal s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) s ||
  dagRef 3 s38States s38Moves s38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38RootBlock0 : treeBlock 0 64 s38RootAt = true := by decide +kernel
theorem s38Roots : dagCheckRoots s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) s38Witnesses (dagRef 3 s38States s38Moves s38Links 0) s38StockWords 4 = true := s38RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block0 : treeBlock 0 3 s38Check = true := by decide +kernel
theorem s38Blocks : treeBlock 0 3 s38Check = true := s38Block0
theorem s38Known : Known s38Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s10Stock) s5Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38StockWords s38Goal 5 := by
  apply lowerDag _ _ _ _ s38Autos _ _ _ s38Known _ s38Roots s38Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s38StockWords; decide +kernel
  · decide +kernel
  · simp only [s38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s39Mask : Nat := 0xd681a
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [0, 2, 6, 8, 9, 3]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 5, s39Goal)
def s39Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b14941dcd32ca418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39StockWords s39Goal 5 := by
  apply lowerRelabelMasked s39Rows s38Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s40Mask : Nat := 0xd6b40
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [1, 2, 6, 8, 9, 3]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 5, s40Goal)
def s40Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b147291cd1ac49404c0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40StockWords s40Goal 5 := by
  apply lowerRelabelMasked s40Rows s38Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s41Mask : Nat := 0xe701c
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [0, 2, 7, 8, 9, 3]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 6, s41Goal)
def s41Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca0f8b9ab53128398a418402 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41StockWords s41Goal 6 := by
  apply lowerRelabelMasked s41Rows s36Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s42Mask : Nat := 0x1300273
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [0, 1, 5, 6, 9, 4]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 4, s42Goal)
def s42Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b4e51c560fa39ac5a92641ca408c40 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42StockWords s42Goal 4 := by
  apply lowerRelabelMasked s42Rows s35Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s43Mask : Nat := 0x1304c13
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [0, 2, 5, 6, 9, 4]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 6, s43Goal)
def s43Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b4e51c560fa396d62928398a408c40 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43StockWords s43Goal 6 := by
  apply lowerRelabelMasked s43Rows s36Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s44Mask : Nat := 0x1398013
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [0, 3, 5, 6, 9, 4]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 5, s44Goal)
def s44Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b4a2e0d5b062d4941c9834ca0a0de2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44StockWords s44Goal 5 := by
  apply lowerRelabelMasked s44Rows s38Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s45Mask : Nat := 0x1505415
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [0, 2, 5, 7, 9, 4]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45StockWords, 5, s45Goal)
def s45Cuts : List (Nat × List Nat × Nat × Nat) := [s18Fact]
def s45Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 12, 20, 24, 10, 10, 10, 10, 10, 10, 10, 10, 0, 2, 4, 14, 22, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s45Sample : (Nat × Nat) := (0xb0601c180206000180b0501c0c010301c0a, 8)
def s45Witnesses := unpackWitnesses s45StockWords []
def s45Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x3 0x7ab62e 4 2 6 1 1 2
def s45Data : (Nat → Nat × Nat) := fun i => decodeNode 2 8 0xe8b8 i
def s45Tags := dagTraceTags s45Mask 8 (dagTagBases s45StockWords 0xf8f006090700 0x88658a104532 8) 4 s45Data
def s45States := dagTrace s45Mask s45StockWords 4 s45Data
def s45Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xcbbaaa9ca307d9b85d128398a219020 5 i.val)
def s45Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xcbbaaa9ca307d9b85d128398a219020 5 i.val)
def s45MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0xafabeb, 0), (0x4, 2), (0x4000, 8), (0x400, 10), (0x1000, 12)], [(0x10, 2), (0x400000, 8), (0x100000, 10), (0x1000000, 12)])], s45Move0Map, s45Move0Inverse)]
def s45Moves := dagMoves s45MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Autos : DagMovesOK s45Mask s45Goal 25 s45Moves := dagMovesOfCheck (by decide +kernel)
def s45Check := dagCheckNode s45Mask s45Goal s45Chart (dagKnownCloses s45Goal s45Cuts) 2 s45States s45Moves s45Links s45Sample s45Tags
def s45RootAt (token : Nat) : Bool :=
  let s := rootState s45StockWords 4 token
  !dagAllowedRoot s45Witnesses s.2.1 || dagLocal s45Mask s45Goal s45Chart (dagKnownCloses s45Goal s45Cuts) s ||
  dagRef 2 s45States s45Moves s45Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45RootBlock0 : treeBlock 0 64 s45RootAt = true := by decide +kernel
theorem s45Roots : dagCheckRoots s45Mask s45Goal s45Chart (dagKnownCloses s45Goal s45Cuts) s45Witnesses (dagRef 2 s45States s45Moves s45Links 0) s45StockWords 4 = true := s45RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block0 : treeBlock 0 2 s45Check = true := by decide +kernel
theorem s45Blocks : treeBlock 0 2 s45Check = true := s45Block0
theorem s45Known : Known s45Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s18Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45StockWords s45Goal 5 := by
  apply lowerDag _ _ _ _ s45Autos _ _ _ s45Known _ s45Roots s45Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s45StockWords; decide +kernel
  · decide +kernel
  · simp only [s45Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s46Mask : Nat := 0x16002d6
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [0, 1, 6, 7, 9, 4]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46StockWords, 4, s46Goal)
def s46Witnesses := unpackWitnesses s46StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46StockWords s46Goal 4 := by
  apply essentialLift (witnesses := s46Witnesses) (cut := s14Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s14StockWords) (by decide +kernel)
  · exact s14Stock
  · decide +kernel
def s47Mask : Nat := 0x1605816
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [0, 2, 6, 7, 9, 4]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 6, s47Goal)
def s47Cuts : List (Nat × List Nat × Nat × Nat) := [s15Fact, s19Fact, s3Fact, s4Fact]
def s47Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 11, 12, 24, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4, 14, 21, 22, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s47Sample : (Nat × Nat) := (0x2c180a8601c18020602c0c07030040c0a82c1c0b0a8041c01020040401, 13)
def s47Witnesses := unpackWitnesses s47StockWords []
def s47Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x2e2002c2ac400002a19cc000000090db9684000000064554001410013100121408003c40f 0x758d1c31ce8ca9a01e580716328618d1731c540a0462090c5110080e4b23620cccaad3144c07b201248045001034020b0102c078e32a340a8c01e28070802810040401c14c743012040a3403eec0f5b03ba40e99039500dcf036240d6702f880ba602d1c07c601b0805c000f 10 4 12 5 1 4
def s47Data : (Nat → Nat × Nat) := fun i => decodeNode 5 16 0xc69c639c076003da0720c69563956516051506e003d002300111021006c0654a054a03ca03cb038a06a0050803e0036063a30384024302e0050101e0 i
def s47Tags := dagTraceTags s47Mask 13 (dagTagBases s47StockWords 0x3c01e000e000fc3e000f 0x32506968a0a0a0928243 13) 5 s47Data
def s47States := dagTrace s47Mask s47StockWords 5 s47Data
def s47Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b91d49ca307d5a15a928398b618980 5 i.val)
def s47Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b91d49ca307d5a15a928398b618980 5 i.val)
def s47MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x19fafed, 0), (0x4000, 7), (0x2, 11), (0x10, 18)], [(0x200000, 7), (0x1000, 11), (0x400000, 18)])], s47Move0Map, s47Move0Inverse)]
def s47Moves := dagMoves s47MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Autos : DagMovesOK s47Mask s47Goal 25 s47Moves := dagMovesOfCheck (by decide +kernel)
def s47Check := dagCheckNode s47Mask s47Goal s47Chart (dagKnownCloses s47Goal s47Cuts) 30 s47States s47Moves s47Links s47Sample s47Tags
def s47RootAt (token : Nat) : Bool :=
  let s := rootState s47StockWords 5 token
  !dagAllowedRoot s47Witnesses s.2.1 || dagLocal s47Mask s47Goal s47Chart (dagKnownCloses s47Goal s47Cuts) s ||
  dagRef 30 s47States s47Moves s47Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47RootBlock0 : treeBlock 0 64 s47RootAt = true := by decide +kernel
theorem s47Roots : dagCheckRoots s47Mask s47Goal s47Chart (dagKnownCloses s47Goal s47Cuts) s47Witnesses (dagRef 30 s47States s47Moves s47Links 0) s47StockWords 5 = true := s47RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Block0 : treeBlock 0 16 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Block16 : treeBlock 16 14 s47Check = true := by decide +kernel
theorem s47Verified : treeBlock 0 30 s47Check = true := (@treeBlock_merge 0 16 14 s47Check s47Block0 s47Block16)
theorem s47Blocks : treeBlock 0 30 s47Check = true := s47Verified
theorem s47Known : Known s47Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s3Stock) s19Stock) s15Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47StockWords s47Goal 6 := by
  apply lowerDag _ _ _ _ s47Autos _ _ _ s47Known _ s47Roots s47Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s47StockWords; decide +kernel
  · decide +kernel
  · simp only [s47Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s48Mask : Nat := 0x1605ac0
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [1, 2, 6, 7, 9, 4]
def s48Fact : (Nat × List Nat × Nat × Nat) := (s48Mask, s48StockWords, 6, s48Goal)
def s48Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a90520c4909cc0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : Lower s48Mask s48StockWords s48Goal 6 := by
  apply lowerRelabelMasked s48Rows s47Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s49Mask : Nat := 0x16b5800
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [2, 3, 6, 7, 9, 4]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49StockWords, 5, s49Goal)
def s49Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17a49edc39534a0e6292cc1c45558600 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : Lower s49Mask s49StockWords s49Goal 5 := by
  apply lowerRelabelMasked s49Rows s38Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s50Mask : Nat := 0x1a0035a
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50StockWords : List Nat := projectDAGStock s50Mask sBase [0, 1, 6, 8, 9, 4]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50StockWords, 5, s50Goal)
def s50Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16a4e51c56177b9ac5a9263a0a408860 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : Lower s50Mask s50StockWords s50Goal 5 := by
  apply lowerRelabelMasked s50Rows s38Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s51Mask : Nat := 0x1ad001a
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51StockWords : List Nat := projectDAGStock s51Mask sBase [0, 3, 6, 8, 9, 4]
def s51Cuts : List (Nat × List Nat × Nat × Nat) := [s16Fact, s20Fact, s21Fact, s22Fact, s3Fact]
def s51Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 16, 3, 19, 23, 24, 1, 1, 1, 1, 1, 1, 18, 4, 21, 18, 18, 18, 18, 18, 18, 18, 18, 18], rfl⟩
def s51Sample : (Nat × Nat) := (0x2a18020602a170905c24130204c2a100904008030a8040801, 11)
def s51Witnesses := unpackWitnesses s51StockWords []
def s51Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x171a95040000913cc000f 0x80a09f34070a01010040780c1c05ca88b2802072583e160f5983b800e8c039560ddc036110d5182f410b8402d0607c041b2005c000f 9 4 10 4 4 4
def s51Data : (Nat → Nat × Nat) := fun i => decodeNode 4 14 0x2880a1c1f0ca881e3070c1c206c00f0 i
def s51Tags := dagTraceTags s51Mask 11 (dagTagBases s51StockWords 0x3c066030806c3c007 0x28922519144864225 11) 5 s51Data
def s51States := dagTrace s51Mask s51StockWords 5 s51Data
def s51Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1385a54c56377b9ac5a928398a408860 5 i.val)
def s51Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1385a54c56377b9ac5a928398a408860 5 i.val)
def s51Move1Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c5ab4192217b9ac5a928398b298a00 5 i.val)
def s51Move1Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c5ab4192217b9ac5a928398b298a00 5 i.val)
def s51Move2Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x109da54092237b9ac5a928398b5c0ae0 5 i.val)
def s51Move2Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x30d894bd6387b9ac5a928398b280a60 5 i.val)
def s51Move3Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189d894bca237b9ac5a928398b580820 5 i.val)
def s51Move3Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189d894bca237b9ac5a928398b580820 5 i.val)
def s51Move4Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x171da54c12337b9ac5a928398b508a00 5 i.val)
def s51Move4Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x13c5894856217b9ac5a928398b2b8860 5 i.val)
def s51Move5Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x100dab4992387b9ac5a928398b218ae0 5 i.val)
def s51Move5Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x100dab4992387b9ac5a928398b218ae0 5 i.val)
def s51Move6Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x3bda540d6307b9ac5a928398a4c0a60 5 i.val)
def s51Move6Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x3bda540d6307b9ac5a928398a4c0a60 5 i.val)
def s51Move7Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x185ab41ca377b9ac5a928398a498b00 5 i.val)
def s51Move7Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x185ab41ca377b9ac5a928398a498b00 5 i.val)
def s51Move8Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x30d894bd6387b9ac5a928398b280a60 5 i.val)
def s51Move8Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x109da54092237b9ac5a928398b5c0ae0 5 i.val)
def s51MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x52fff5, 0), (0x2, 2), (0x40000, 3), (0x80000, 5), (0x10000, 7)], [(0x8, 2), (0x200000, 3), (0x1000000, 5), (0x800000, 7)])], s51Move0Map, s51Move0Inverse), ([([(0x72ffe5, 0), (0x800000, 1), (0x10, 14), (0x2, 15), (0x8, 16)], [(0x1000000, 1), (0x40000, 14), (0x10000, 15), (0x80000, 16)])], s51Move1Map, s51Move1Inverse), ([([(0x52ffe5, 0), (0x40000, 3), (0x80000, 4), (0x10000, 8), (0x8, 13), (0x10, 14), (0x2, 18)], [(0x200000, 17), (0x1000000, 21), (0x800000, 22)])], s51Move2Map, s51Move2Inverse), ([([(0x156ffe7, 0), (0x80000, 4), (0x8, 13), (0x10, 17)], [(0x800000, 4), (0x10000, 13), (0x200000, 17)])], s51Move3Map, s51Move3Inverse), ([([(0x52ffe5, 0), (0x800000, 1), (0x2, 2), (0x40000, 3), (0x10, 14), (0x8, 20)], [(0x80000, 3), (0x1000000, 5), (0x10000, 15), (0x200000, 17)])], s51Move4Map, s51Move4Inverse), ([([(0x7affed, 0), (0x10000, 8), (0x10, 14), (0x2, 22)], [(0x1000000, 8), (0x40000, 14), (0x800000, 22)])], s51Move5Map, s51Move5Inverse), ([([(0xd3fff5, 0), (0x40000, 3), (0x2, 18), (0x8, 21)], [(0x200000, 3), (0x80000, 18), (0x1000000, 21)])], s51Move6Map, s51Move6Inverse), ([([(0x76fff5, 0), (0x10000, 7), (0x8, 16), (0x2, 23)], [(0x800000, 7), (0x80000, 16), (0x1000000, 23)])], s51Move7Map, s51Move7Inverse), ([([(0x52ffe5, 0), (0x10, 17), (0x8, 21), (0x2, 22)], [(0x200000, 3), (0x800000, 4), (0x1000000, 8), (0x10000, 13), (0x40000, 14), (0x80000, 18)])], s51Move8Map, s51Move8Inverse)]
def s51Moves := dagMoves s51MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Autos : DagMovesOK s51Mask s51Goal 25 s51Moves := dagMovesOfCheck (by decide +kernel)
def s51Check := dagCheckNode s51Mask s51Goal s51Chart (dagKnownCloses s51Goal s51Cuts) 9 s51States s51Moves s51Links s51Sample s51Tags
def s51RootAt (token : Nat) : Bool :=
  let s := rootState s51StockWords 5 token
  !dagAllowedRoot s51Witnesses s.2.1 || dagLocal s51Mask s51Goal s51Chart (dagKnownCloses s51Goal s51Cuts) s ||
  dagRef 9 s51States s51Moves s51Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootBlock0 : treeBlock 0 64 s51RootAt = true := by decide +kernel
theorem s51Roots : dagCheckRoots s51Mask s51Goal s51Chart (dagKnownCloses s51Goal s51Cuts) s51Witnesses (dagRef 9 s51States s51Moves s51Links 0) s51StockWords 5 = true := s51RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block0 : treeBlock 0 9 s51Check = true := by decide +kernel
theorem s51Blocks : treeBlock 0 9 s51Check = true := s51Block0
theorem s51Known : Known s51Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s22Stock) s21Stock) s20Stock) s16Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : Lower s51Mask s51StockWords s51Goal 6 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s52Mask : Nat := 0x1ad0340
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52StockWords : List Nat := projectDAGStock s52Mask sBase [1, 3, 6, 8, 9, 4]
def s52Fact : (Nat × List Nat × Nat × Nat) := (s52Mask, s52StockWords, 6, s52Goal)
def s52Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8e520c49404c0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : Lower s52Mask s52StockWords s52Goal 6 := by
  apply lowerRelabelMasked s52Rows s51Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s53Mask : Nat := 0x1ad6800
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53StockWords : List Nat := projectDAGStock s53Mask sBase [2, 3, 6, 8, 9, 4]
def s53Fact : (Nat × List Nat × Nat × Nat) := (s53Mask, s53StockWords, 6, s53Goal)
def s53Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b14941cc520c4e68560 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : Lower s53Mask s53StockWords s53Goal 6 := by
  apply lowerRelabelMasked s53Rows s51Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s54Mask : Nat := 0x1ce001c
abbrev s54Goal : Nat := sGoal &&& s54Mask
abbrev s54StockWords : List Nat := projectDAGStock s54Mask sBase [0, 3, 7, 8, 9, 4]
def s54Fact : (Nat × List Nat × Nat × Nat) := (s54Mask, s54StockWords, 6, s54Goal)
def s54Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x15a41ee8c9ac9daeb56128398a218404 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : Lower s54Mask s54StockWords s54Goal 6 := by
  apply lowerRelabelMasked s54Rows s36Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s55Mask : Nat := 0x1ce7000
abbrev s55Goal : Nat := sGoal &&& s55Mask
abbrev s55StockWords : List Nat := projectDAGStock s55Mask sBase [2, 3, 7, 8, 9, 4]
def s55Fact : (Nat × List Nat × Nat × Nat) := (s55Mask, s55StockWords, 6, s55Goal)
def s55Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6d49ca117ad4941cc520c4e68580 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : Lower s55Mask s55StockWords s55Goal 6 := by
  apply lowerRelabelMasked s55Rows s51Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s56Mask : Nat := 0xf801f
abbrev s56Goal : Nat := sGoal &&& s56Mask
abbrev s56StockWords : List Nat := projectDAGStock s56Mask sBase [0, 5, 6, 7, 8, 9, 3]
def s56Witnesses := unpackWitnesses s56StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Stock : Lower s56Mask s56StockWords s56Goal 5 := by
  apply essentialLift (witnesses := s56Witnesses) (cut := s27Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s27StockWords) (by decide +kernel)
  · exact s27Stock
  · decide +kernel
def s57Mask : Nat := 0xffc00
abbrev s57Goal : Nat := sGoal &&& s57Mask
abbrev s57StockWords : List Nat := projectDAGStock s57Mask sBase [2, 5, 6, 7, 8, 9, 3]
def s57Fact : (Nat × List Nat × Nat × Nat) := (s57Mask, s57StockWords, 4, s57Goal)
def s57Witnesses := unpackWitnesses s57StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Stock : Lower s57Mask s57StockWords s57Goal 4 := by
  apply essentialLift (witnesses := s57Witnesses) (cut := s28Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s28StockWords) (by decide +kernel)
  · exact s28Stock
  · decide +kernel
def s58Mask : Nat := 0x1294a52
abbrev s58Goal : Nat := sGoal &&& s58Mask
abbrev s58StockWords : List Nat := projectDAGStock s58Mask sBase [0, 1, 2, 3, 6, 9, 4]
def s58Fact : (Nat × List Nat × Nat × Nat) := (s58Mask, s58StockWords, 5, s58Goal)
def s58Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b52515d4d00bdac520e51880ec2664 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Stock : Lower s58Mask s58StockWords s58Goal 5 := by
  apply lowerRelabelMasked s58Rows s56Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s59Mask : Nat := 0x18c6318
abbrev s59Goal : Nat := sGoal &&& s59Mask
abbrev s59StockWords : List Nat := projectDAGStock s59Mask sBase [0, 1, 2, 3, 8, 9, 4]
def s59Fact : (Nat × List Nat × Nat × Nat) := (s59Mask, s59StockWords, 5, s59Goal)
def s59Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16ad2306c9171bd8b51cc51040e9a704 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59Stock : Lower s59Mask s59StockWords s59Goal 5 := by
  apply lowerRelabelMasked s59Rows s56Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s60Mask : Nat := 0xce739
abbrev s60Goal : Nat := sGoal &&& s60Mask
abbrev s60StockWords : List Nat := projectDAGStock s60Mask sBase [0, 1, 2, 5, 8, 9, 3]
def s60Witnesses := unpackWitnesses s60StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Stock : Lower s60Mask s60StockWords s60Goal 6 := by
  apply essentialLift (witnesses := s60Witnesses) (cut := s37Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s37StockWords) (by decide +kernel)
  · exact s37Stock
  · decide +kernel
def s61Mask : Nat := 0xd6b5a
abbrev s61Goal : Nat := sGoal &&& s61Mask
abbrev s61StockWords : List Nat := projectDAGStock s61Mask sBase [0, 1, 2, 6, 8, 9, 3]
def s61Fact : (Nat × List Nat × Nat × Nat) := (s61Mask, s61StockWords, 5, s61Goal)
def s61Witnesses := unpackWitnesses s61StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Stock : Lower s61Mask s61StockWords s61Goal 5 := by
  apply essentialLift (witnesses := s61Witnesses) (cut := s40Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s40StockWords) (by decide +kernel)
  · exact s40Stock
  · decide +kernel
def s62Mask : Nat := 0xd837b
abbrev s62Goal : Nat := sGoal &&& s62Mask
abbrev s62StockWords : List Nat := projectDAGStock s62Mask sBase [0, 1, 5, 6, 8, 9, 3]
def s62Fact : (Nat × List Nat × Nat × Nat) := (s62Mask, s62StockWords, 5, s62Goal)
def s62Witnesses := unpackWitnesses s62StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Stock : Lower s62Mask s62StockWords s62Goal 5 := by
  apply essentialLift (witnesses := s62Witnesses) (cut := s38Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s38StockWords) (by decide +kernel)
  · exact s38Stock
  · decide +kernel
def s63Mask : Nat := 0xdec1b
abbrev s63Goal : Nat := sGoal &&& s63Mask
abbrev s63StockWords : List Nat := projectDAGStock s63Mask sBase [0, 2, 5, 6, 8, 9, 3]
def s63Cuts : List (Nat × List Nat × Nat × Nat) := [s36Fact, s24Fact, s39Fact, s6Fact, s10Fact, s12Fact, s25Fact]
def s63Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 1, 11, 3, 13, 15, 16, 19, 10, 10, 10, 10, 0, 4, 14, 18, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s63Sample : (Nat × Nat) := (0x904c1c130204c24100903c1c0f0003c240d02034000d0702c240a07028000a0900c1c03020040001, 18)
def s63Witnesses := unpackWitnesses s63StockWords []
def s63Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x1a8b48e810019c400661000003215e6b856c4005a1001646b9561aa200000541a6200000000a42000004c6855009f13d1764e85c8b636a2d0400331000b1d51000000001410004e298528a4100000111000000000001e40006186d8c11620000000000024822804 0x46328420284431c4101c4693444630429344133449c404893c47640453284331c40028393283201c3101c3c01c2f010396282e0102d01034010340102f01c2f31c3262a31620303142e02a2d01e2c0123e9363d92c3b6323a620383363732a3631e3502a3301e2b01c243281501c213341401c200281f3342701c1e33412010246281f324100100f0100e010200102262a216201f3261e3141a01e170120b0101901c0a0101a0341901c170341201c0e0280c0281231c110240f31e0e3140d01a0c0081562a14620133141002a0b0280a01e299362892c2663225620233361d3341c32a1b31e1802a1601e0901c0331c0231c0392c0262007c380692c056360462a0131c3f0772a0760807500037 11 4 12 7 1 4
def s63Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x3102049e406408126918ca203184431c8126904cd20814400770126cae4b1580e3c63256c40ad8a1c99b2b32a5663cac0a958083401e56c54b1881618a2c31c5e054b007960092c01c560ec024d84c960901c4ec64258804b142433612c5479880f008203263c62878cd049950931e1206864070c815090342e03c258a853100a314146384409088150a31e186283006860040c0281403c28070483a80c3803258058d80b150192c04c4008c70081b80 i
def s63Tags := dagTraceTags s63Mask 18 (dagTagBases s63StockWords 0x3f800e0000070c1020c387001fc0000f 0x2644864a9a6448000000911442908b13 18) 6 s63Data
def s63States := dagTrace s63Mask s63StockWords 6 s63Data
def s63MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s63Moves := dagMoves s63MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Autos : DagMovesOK s63Mask s63Goal 25 s63Moves := dagMovesOfCheck (by decide +kernel)
def s63Check := dagCheckNode s63Mask s63Goal s63Chart (dagKnownCloses s63Goal s63Cuts) 74 s63States s63Moves s63Links s63Sample s63Tags
def s63RootAt (token : Nat) : Bool :=
  let s := rootState s63StockWords 6 token
  !dagAllowedRoot s63Witnesses s.2.1 || dagLocal s63Mask s63Goal s63Chart (dagKnownCloses s63Goal s63Cuts) s ||
  dagRef 74 s63States s63Moves s63Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63RootBlock0 : treeBlock 0 64 s63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63RootBlock64 : treeBlock 64 64 s63RootAt = true := by decide +kernel
theorem s63RootVerified : treeBlock 0 128 s63RootAt = true := (@treeBlock_merge 0 64 64 s63RootAt s63RootBlock0 s63RootBlock64)
theorem s63Roots : dagCheckRoots s63Mask s63Goal s63Chart (dagKnownCloses s63Goal s63Cuts) s63Witnesses (dagRef 74 s63States s63Moves s63Links 0) s63StockWords 6 = true := s63RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Block0 : treeBlock 0 16 s63Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Block16 : treeBlock 16 16 s63Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Block32 : treeBlock 32 16 s63Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Block48 : treeBlock 48 16 s63Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Block64 : treeBlock 64 10 s63Check = true := by decide +kernel
theorem s63Verified : treeBlock 0 74 s63Check = true := (@treeBlock_merge 0 32 42 s63Check (@treeBlock_merge 0 16 16 s63Check s63Block0 s63Block16) (@treeBlock_merge 32 16 26 s63Check s63Block32 (@treeBlock_merge 48 16 10 s63Check s63Block48 s63Block64)))
theorem s63Blocks : treeBlock 0 74 s63Check = true := s63Verified
theorem s63Known : Known s63Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s25Stock) s12Stock) s10Stock) s6Stock) s39Stock) s24Stock) s36Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Stock : Lower s63Mask s63StockWords s63Goal 7 := by
  apply lowerDag _ _ _ _ s63Autos _ _ _ s63Known _ s63Roots s63Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s63StockWords; decide +kernel
  · decide +kernel
  · simp only [s63Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s64Mask : Nat := 0xdef60
abbrev s64Goal : Nat := sGoal &&& s64Mask
abbrev s64StockWords : List Nat := projectDAGStock s64Mask sBase [1, 2, 5, 6, 8, 9, 3]
def s64Fact : (Nat × List Nat × Nat × Nat) := (s64Mask, s64StockWords, 7, s64Goal)
def s64Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8e418829400c5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Stock : Lower s64Mask s64StockWords s64Goal 7 := by
  apply lowerRelabelMasked s64Rows s63Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s65Mask : Nat := 0xef41d
abbrev s65Goal : Nat := sGoal &&& s65Mask
abbrev s65StockWords : List Nat := projectDAGStock s65Mask sBase [0, 2, 5, 7, 8, 9, 3]
def s65Witnesses := unpackWitnesses s65StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Stock : Lower s65Mask s65StockWords s65Goal 6 := by
  apply essentialLift (witnesses := s65Witnesses) (cut := s41Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s41StockWords) (by decide +kernel)
  · exact s41Stock
  · decide +kernel
def s66Mask : Nat := 0xef7a0
abbrev s66Goal : Nat := sGoal &&& s66Mask
abbrev s66StockWords : List Nat := projectDAGStock s66Mask sBase [1, 2, 5, 7, 8, 9, 3]
def s66Fact : (Nat × List Nat × Nat × Nat) := (s66Mask, s66StockWords, 6, s66Goal)
def s66Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8c41882941c05 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Stock : Lower s66Mask s66StockWords s66Goal 6 := by
  apply lowerRelabelMasked s66Rows s65Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s67Mask : Nat := 0xf03de
abbrev s67Goal : Nat := sGoal &&& s67Mask
abbrev s67StockWords : List Nat := projectDAGStock s67Mask sBase [0, 1, 6, 7, 8, 9, 3]
def s67Fact : (Nat × List Nat × Nat × Nat) := (s67Mask, s67StockWords, 5, s67Goal)
def s67Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9f08b9ac5a928298e418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Stock : Lower s67Mask s67StockWords s67Goal 5 := by
  apply lowerRelabelMasked s67Rows s62Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s68Mask : Nat := 0xf781e
abbrev s68Goal : Nat := sGoal &&& s68Mask
abbrev s68StockWords : List Nat := projectDAGStock s68Mask sBase [0, 2, 6, 7, 8, 9, 3]
def s68Fact : (Nat × List Nat × Nat × Nat) := (s68Mask, s68StockWords, 7, s68Goal)
def s68Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9f08b9aa5b128398a418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68Stock : Lower s68Mask s68StockWords s68Goal 7 := by
  apply lowerRelabelMasked s68Rows s63Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s69Mask : Nat := 0x1398273
abbrev s69Goal : Nat := sGoal &&& s69Mask
abbrev s69StockWords : List Nat := projectDAGStock s69Mask sBase [0, 1, 3, 5, 6, 9, 4]
def s69Fact : (Nat × List Nat × Nat × Nat) := (s69Mask, s69StockWords, 5, s69Goal)
def s69Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b4a2e355b00b16a41d381cc85a09e0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Stock : Lower s69Mask s69StockWords s69Goal 5 := by
  apply lowerRelabelMasked s69Rows s62Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s70Mask : Nat := 0x139cc13
abbrev s70Goal : Nat := sGoal &&& s70Mask
abbrev s70StockWords : List Nat := projectDAGStock s70Mask sBase [0, 2, 3, 5, 6, 9, 4]
def s70Fact : (Nat × List Nat × Nat × Nat) := (s70Mask, s70StockWords, 7, s70Goal)
def s70Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b4a2d0d590582897a90731464c0a6e 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70Stock : Lower s70Mask s70StockWords s70Goal 7 := by
  apply lowerRelabelMasked s70Rows s63Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s71Mask : Nat := 0x139ce60
abbrev s71Goal : Nat := sGoal &&& s71Mask
abbrev s71StockWords : List Nat := projectDAGStock s71Mask sBase [1, 2, 3, 5, 6, 9, 4]
def s71Fact : (Nat × List Nat × Nat × Nat) := (s71Mask, s71StockWords, 7, s71Goal)
def s71Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b4a2d35590596887a8e418829c026e 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71Stock : Lower s71Mask s71StockWords s71Goal 7 := by
  apply lowerRelabelMasked s71Rows s63Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s72Mask : Nat := 0x1605ad6
abbrev s72Goal : Nat := sGoal &&& s72Mask
abbrev s72StockWords : List Nat := projectDAGStock s72Mask sBase [0, 1, 2, 6, 7, 9, 4]
def s72Fact : (Nat × List Nat × Nat × Nat) := (s72Mask, s72StockWords, 6, s72Goal)
def s72Witnesses := unpackWitnesses s72StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72Stock : Lower s72Mask s72StockWords s72Goal 6 := by
  apply essentialLift (witnesses := s72Witnesses) (cut := s48Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s48StockWords) (by decide +kernel)
  · exact s48Stock
  · decide +kernel
def s73Mask : Nat := 0x16b02d6
abbrev s73Goal : Nat := sGoal &&& s73Mask
abbrev s73StockWords : List Nat := projectDAGStock s73Mask sBase [0, 1, 3, 6, 7, 9, 4]
def s73Fact : (Nat × List Nat × Nat × Nat) := (s73Mask, s73StockWords, 5, s73Goal)
def s73Witnesses := unpackWitnesses s73StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73Stock : Lower s73Mask s73StockWords s73Goal 5 := by
  apply essentialLift (witnesses := s73Witnesses) (cut := s29Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s29StockWords) (by decide +kernel)
  · exact s29Stock
  · decide +kernel
def s74Mask : Nat := 0x16b5816
abbrev s74Goal : Nat := sGoal &&& s74Mask
abbrev s74StockWords : List Nat := projectDAGStock s74Mask sBase [0, 2, 3, 6, 7, 9, 4]
def s74Fact : (Nat × List Nat × Nat × Nat) := (s74Mask, s74StockWords, 7, s74Goal)
def s74Cuts : List (Nat × List Nat × Nat × Nat) := [s47Fact, s30Fact, s49Fact, s16Fact, s17Fact, s19Fact, s3Fact]
def s74Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 11, 16, 12, 17, 19, 24, 1, 1, 1, 1, 1, 2, 4, 14, 21, 22, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s74Sample : (Nat × Nat) := (0xb0602a180706008180704c08130b04404110a8402a0c07030040c0b02c1c0b0102c2c01020040401, 18)
def s74Witnesses := unpackWitnesses s74StockWords []
def s74Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xa4c00a04009c400986248460100000001e269191604000000058951000000000041400000f1000e11640010404 0x426507cc70e80e219343f268764d11620203283c63870070b9941631c2f258598a4d61c1993530c6c54c7061940b31c206383c04020080c92c16c5228c503015090120c020100709e1c1293522c6c38c98698e8831c0e628140d8180901c38360f6501cc10358005b 10 4 12 6 1 4
def s74Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x3101c93484ca1c9347cc71c93474071c07b030e15935558d9592c598a5631c541cc0c380e4d436360cc70f0103cc98331d0e4b0962924c50901224c7033140c04060360c07040120c1ac0c380416c0 i
def s74Tags := dagTraceTags s74Mask 18 (dagTagBases s74StockWords 0x3c000fc0000dc0008fc3e00007e00007 0x30b243c24a0c6d40c00000028240544b 18) 6 s74Data
def s74States := dagTrace s74Mask s74StockWords 6 s74Data
def s74MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s74Moves := dagMoves s74MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Autos : DagMovesOK s74Mask s74Goal 25 s74Moves := dagMovesOfCheck (by decide +kernel)
def s74Check := dagCheckNode s74Mask s74Goal s74Chart (dagKnownCloses s74Goal s74Cuts) 35 s74States s74Moves s74Links s74Sample s74Tags
def s74RootAt (token : Nat) : Bool :=
  let s := rootState s74StockWords 6 token
  !dagAllowedRoot s74Witnesses s.2.1 || dagLocal s74Mask s74Goal s74Chart (dagKnownCloses s74Goal s74Cuts) s ||
  dagRef 35 s74States s74Moves s74Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74RootBlock0 : treeBlock 0 64 s74RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74RootBlock64 : treeBlock 64 64 s74RootAt = true := by decide +kernel
theorem s74RootVerified : treeBlock 0 128 s74RootAt = true := (@treeBlock_merge 0 64 64 s74RootAt s74RootBlock0 s74RootBlock64)
theorem s74Roots : dagCheckRoots s74Mask s74Goal s74Chart (dagKnownCloses s74Goal s74Cuts) s74Witnesses (dagRef 35 s74States s74Moves s74Links 0) s74StockWords 6 = true := s74RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Block0 : treeBlock 0 16 s74Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Block16 : treeBlock 16 16 s74Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Block32 : treeBlock 32 3 s74Check = true := by decide +kernel
theorem s74Verified : treeBlock 0 35 s74Check = true := (@treeBlock_merge 0 16 19 s74Check s74Block0 (@treeBlock_merge 16 16 3 s74Check s74Block16 s74Block32))
theorem s74Blocks : treeBlock 0 35 s74Check = true := s74Verified
theorem s74Known : Known s74Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s19Stock) s17Stock) s16Stock) s49Stock) s30Stock) s47Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Stock : Lower s74Mask s74StockWords s74Goal 7 := by
  apply lowerDag _ _ _ _ s74Autos _ _ _ s74Known _ s74Roots s74Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s74StockWords; decide +kernel
  · decide +kernel
  · simp only [s74Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s75Mask : Nat := 0x16b5ac0
abbrev s75Goal : Nat := sGoal &&& s75Mask
abbrev s75StockWords : List Nat := projectDAGStock s75Mask sBase [1, 2, 3, 6, 7, 9, 4]
def s75Fact : (Nat × List Nat × Nat × Nat) := (s75Mask, s75StockWords, 7, s75Goal)
def s75Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a90520c4909cc0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75Stock : Lower s75Mask s75StockWords s75Goal 7 := by
  apply lowerRelabelMasked s75Rows s74Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s76Mask : Nat := 0x17002f7
abbrev s76Goal : Nat := sGoal &&& s76Mask
abbrev s76StockWords : List Nat := projectDAGStock s76Mask sBase [0, 1, 5, 6, 7, 9, 4]
def s76Fact : (Nat × List Nat × Nat × Nat) := (s76Mask, s76StockWords, 5, s76Goal)
def s76Cuts : List (Nat × List Nat × Nat × Nat) := [s42Fact, s46Fact]
def s76Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 6, 20, 24, 1, 1, 1, 1, 1, 1, 1, 1, 0, 5, 2, 7, 4, 9, 21, 22, 0, 0, 0, 0], rfl⟩
def s76Sample : (Nat × Nat) := (0x0, 0)
def s76Witnesses := unpackWitnesses s76StockWords []
def s76Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s76Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s76Tags := dagTraceTags s76Mask 0 (dagTagBases s76StockWords 0x0 0x0 0) 4 s76Data
def s76States := dagTrace s76Mask s76StockWords 4 s76Data
def s76MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s76Moves := dagMoves s76MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76Autos : DagMovesOK s76Mask s76Goal 25 s76Moves := dagMovesOfCheck (by decide +kernel)
def s76Check := dagCheckNode s76Mask s76Goal s76Chart (dagKnownCloses s76Goal s76Cuts) 0 s76States s76Moves s76Links s76Sample s76Tags
def s76RootAt (token : Nat) : Bool :=
  let s := rootState s76StockWords 4 token
  !dagAllowedRoot s76Witnesses s.2.1 || dagLocal s76Mask s76Goal s76Chart (dagKnownCloses s76Goal s76Cuts) s ||
  dagRef 0 s76States s76Moves s76Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76RootBlock0 : treeBlock 0 64 s76RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76RootBlock64 : treeBlock 64 64 s76RootAt = true := by decide +kernel
theorem s76RootVerified : treeBlock 0 128 s76RootAt = true := (@treeBlock_merge 0 64 64 s76RootAt s76RootBlock0 s76RootBlock64)
theorem s76Roots : dagCheckRoots s76Mask s76Goal s76Chart (dagKnownCloses s76Goal s76Cuts) s76Witnesses (dagRef 0 s76States s76Moves s76Links 0) s76StockWords 4 = true := s76RootVerified
theorem s76Blocks : treeBlock 0 0 s76Check = true := rfl
theorem s76Known : Known s76Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s46Stock) s42Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76Stock : Lower s76Mask s76StockWords s76Goal 5 := by
  apply lowerDag _ _ _ _ s76Autos _ _ _ s76Known _ s76Roots s76Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s76StockWords; decide +kernel
  · decide +kernel
  · simp only [s76Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s77Mask : Nat := 0x1705c17
abbrev s77Goal : Nat := sGoal &&& s77Mask
abbrev s77StockWords : List Nat := projectDAGStock s77Mask sBase [0, 2, 5, 6, 7, 9, 4]
def s77Fact : (Nat × List Nat × Nat × Nat) := (s77Mask, s77StockWords, 7, s77Goal)
def s77Cuts : List (Nat × List Nat × Nat × Nat) := [s43Fact, s47Fact]
def s77Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 1, 11, 12, 20, 24, 10, 10, 10, 10, 10, 10, 0, 2, 4, 14, 21, 22, 0, 0, 0, 0, 0, 0], rfl⟩
def s77Sample : (Nat × Nat) := (0x0, 0)
def s77Witnesses := unpackWitnesses s77StockWords []
def s77Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s77Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s77Tags := dagTraceTags s77Mask 0 (dagTagBases s77StockWords 0x0 0x0 0) 6 s77Data
def s77States := dagTrace s77Mask s77StockWords 6 s77Data
def s77MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s77Moves := dagMoves s77MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Autos : DagMovesOK s77Mask s77Goal 25 s77Moves := dagMovesOfCheck (by decide +kernel)
def s77Check := dagCheckNode s77Mask s77Goal s77Chart (dagKnownCloses s77Goal s77Cuts) 0 s77States s77Moves s77Links s77Sample s77Tags
def s77RootAt (token : Nat) : Bool :=
  let s := rootState s77StockWords 6 token
  !dagAllowedRoot s77Witnesses s.2.1 || dagLocal s77Mask s77Goal s77Chart (dagKnownCloses s77Goal s77Cuts) s ||
  dagRef 0 s77States s77Moves s77Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RootBlock0 : treeBlock 0 64 s77RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RootBlock64 : treeBlock 64 64 s77RootAt = true := by decide +kernel
theorem s77RootVerified : treeBlock 0 128 s77RootAt = true := (@treeBlock_merge 0 64 64 s77RootAt s77RootBlock0 s77RootBlock64)
theorem s77Roots : dagCheckRoots s77Mask s77Goal s77Chart (dagKnownCloses s77Goal s77Cuts) s77Witnesses (dagRef 0 s77States s77Moves s77Links 0) s77StockWords 6 = true := s77RootVerified
theorem s77Blocks : treeBlock 0 0 s77Check = true := rfl
theorem s77Known : Known s77Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s47Stock) s43Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Stock : Lower s77Mask s77StockWords s77Goal 7 := by
  apply lowerDag _ _ _ _ s77Autos _ _ _ s77Known _ s77Roots s77Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s77StockWords; decide +kernel
  · decide +kernel
  · simp only [s77Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s78Mask : Nat := 0x1705ee0
abbrev s78Goal : Nat := sGoal &&& s78Mask
abbrev s78StockWords : List Nat := projectDAGStock s78Mask sBase [1, 2, 5, 6, 7, 9, 4]
def s78Fact : (Nat × List Nat × Nat × Nat) := (s78Mask, s78StockWords, 7, s78Goal)
def s78Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a9041882901cc5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78Stock : Lower s78Mask s78StockWords s78Goal 7 := by
  apply lowerRelabelMasked s78Rows s77Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s79Mask : Nat := 0x17b8017
abbrev s79Goal : Nat := sGoal &&& s79Mask
abbrev s79StockWords : List Nat := projectDAGStock s79Mask sBase [0, 3, 5, 6, 7, 9, 4]
def s79Fact : (Nat × List Nat × Nat × Nat) := (s79Mask, s79StockWords, 5, s79Goal)
def s79Witnesses := unpackWitnesses s79StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79Stock : Lower s79Mask s79StockWords s79Goal 5 := by
  apply essentialLift (witnesses := s79Witnesses) (cut := s44Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s44StockWords) (by decide +kernel)
  · exact s44Stock
  · decide +kernel
def s80Mask : Nat := 0x17b82e0
abbrev s80Goal : Nat := sGoal &&& s80Mask
abbrev s80StockWords : List Nat := projectDAGStock s80Mask sBase [1, 3, 5, 6, 7, 9, 4]
def s80Fact : (Nat × List Nat × Nat × Nat) := (s80Mask, s80StockWords, 5, s80Goal)
def s80Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a9041882901cc5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80Stock : Lower s80Mask s80StockWords s80Goal 5 := by
  apply lowerRelabelMasked s80Rows s79Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s81Mask : Nat := 0x19c8339
abbrev s81Goal : Nat := sGoal &&& s81Mask
abbrev s81StockWords : List Nat := projectDAGStock s81Mask sBase [0, 1, 3, 5, 8, 9, 4]
def s81Fact : (Nat × List Nat × Nat × Nat) := (s81Mask, s81StockWords, 5, s81Goal)
def s81Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16ac60e449b71b16a399331608578680 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81Stock : Lower s81Mask s81StockWords s81Goal 5 := by
  apply lowerRelabelMasked s81Rows s62Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s82Mask : Nat := 0x19ce419
abbrev s82Goal : Nat := sGoal &&& s82Mask
abbrev s82StockWords : List Nat := projectDAGStock s82Mask sBase [0, 2, 3, 5, 8, 9, 4]
def s82Fact : (Nat × List Nat × Nat × Nat) := (s82Mask, s82StockWords, 7, s82Goal)
def s82Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16ac60c1c977681e9a2907314449870e 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Stock : Lower s82Mask s82StockWords s82Goal 7 := by
  apply lowerRelabelMasked s82Rows s63Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s83Mask : Nat := 0x1ad035a
abbrev s83Goal : Nat := sGoal &&& s83Mask
abbrev s83StockWords : List Nat := projectDAGStock s83Mask sBase [0, 1, 3, 6, 8, 9, 4]
def s83Fact : (Nat × List Nat × Nat × Nat) := (s83Mask, s83StockWords, 6, s83Goal)
def s83Witnesses := unpackWitnesses s83StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Stock : Lower s83Mask s83StockWords s83Goal 6 := by
  apply essentialLift (witnesses := s83Witnesses) (cut := s52Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s52StockWords) (by decide +kernel)
  · exact s52Stock
  · decide +kernel
def s84Mask : Nat := 0x1ad6b40
abbrev s84Goal : Nat := sGoal &&& s84Mask
abbrev s84StockWords : List Nat := projectDAGStock s84Mask sBase [1, 2, 3, 6, 8, 9, 4]
def s84Fact : (Nat × List Nat × Nat × Nat) := (s84Mask, s84StockWords, 6, s84Goal)
def s84Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b147291cd1ac49404c0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Stock : Lower s84Mask s84StockWords s84Goal 6 := by
  apply lowerRelabelMasked s84Rows s83Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s85Mask : Nat := 0x1b0037b
abbrev s85Goal : Nat := sGoal &&& s85Mask
abbrev s85StockWords : List Nat := projectDAGStock s85Mask sBase [0, 1, 5, 6, 8, 9, 4]
def s85Fact : (Nat × List Nat × Nat × Nat) := (s85Mask, s85StockWords, 5, s85Goal)
def s85Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x169ca30c55f7a39ac5a9263a0a408860 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85Stock : Lower s85Mask s85StockWords s85Goal 5 := by
  apply lowerRelabelMasked s85Rows s62Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s86Mask : Nat := 0x1b06c1b
abbrev s86Goal : Nat := sGoal &&& s86Mask
abbrev s86StockWords : List Nat := projectDAGStock s86Mask sBase [0, 2, 5, 6, 8, 9, 4]
def s86Fact : (Nat × List Nat × Nat × Nat) := (s86Mask, s86StockWords, 7, s86Goal)
def s86Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x169ca30c55f7a396c6a928398a408860 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86Stock : Lower s86Mask s86StockWords s86Goal 7 := by
  apply lowerRelabelMasked s86Rows s63Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s87Mask : Nat := 0x1bd8360
abbrev s87Goal : Nat := sGoal &&& s87Mask
abbrev s87StockWords : List Nat := projectDAGStock s87Mask sBase [1, 3, 5, 6, 8, 9, 4]
def s87Fact : (Nat × List Nat × Nat × Nat) := (s87Mask, s87StockWords, 6, s87Goal)
def s87Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x8bda51355d06b16a391381cc45a05e0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87Stock : Lower s87Mask s87StockWords s87Goal 6 := by
  apply lowerRelabelMasked s87Rows s83Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s88Mask : Nat := 0x1bdec00
abbrev s88Goal : Nat := sGoal &&& s88Mask
abbrev s88StockWords : List Nat := projectDAGStock s88Mask sBase [2, 3, 5, 6, 8, 9, 4]
def s88Witnesses := unpackWitnesses s88StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88Stock : Lower s88Mask s88StockWords s88Goal 6 := by
  apply essentialLift (witnesses := s88Witnesses) (cut := s53Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s53StockWords) (by decide +kernel)
  · exact s53Stock
  · decide +kernel
def s89Mask : Nat := 0x1ce039c
abbrev s89Goal : Nat := sGoal &&& s89Mask
abbrev s89StockWords : List Nat := projectDAGStock s89Mask sBase [0, 1, 3, 7, 8, 9, 4]
def s89Fact : (Nat × List Nat × Nat × Nat) := (s89Mask, s89StockWords, 6, s89Goal)
def s89Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x15a41ee8c9ac9daeb560e83152218404 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s89Stock : Lower s89Mask s89StockWords s89Goal 6 := by
  apply lowerRelabelMasked s89Rows s60Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s90Mask : Nat := 0x1ce701c
abbrev s90Goal : Nat := sGoal &&& s90Mask
abbrev s90StockWords : List Nat := projectDAGStock s90Mask sBase [0, 2, 3, 7, 8, 9, 4]
def s90Fact : (Nat × List Nat × Nat × Nat) := (s90Mask, s90StockWords, 7, s90Goal)
def s90Cuts : List (Nat × List Nat × Nat × Nat) := [s54Fact, s55Fact]
def s90Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[12, 17, 3, 13, 19, 23, 24, 12, 12, 12, 12, 12, 2, 18, 4, 14, 22, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s90Sample : (Nat × Nat) := (0x0, 0)
def s90Witnesses := unpackWitnesses s90StockWords []
def s90Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s90Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s90Tags := dagTraceTags s90Mask 0 (dagTagBases s90StockWords 0x0 0x0 0) 6 s90Data
def s90States := dagTrace s90Mask s90StockWords 6 s90Data
def s90MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s90Moves := dagMoves s90MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90Autos : DagMovesOK s90Mask s90Goal 25 s90Moves := dagMovesOfCheck (by decide +kernel)
def s90Check := dagCheckNode s90Mask s90Goal s90Chart (dagKnownCloses s90Goal s90Cuts) 0 s90States s90Moves s90Links s90Sample s90Tags
def s90RootAt (token : Nat) : Bool :=
  let s := rootState s90StockWords 6 token
  !dagAllowedRoot s90Witnesses s.2.1 || dagLocal s90Mask s90Goal s90Chart (dagKnownCloses s90Goal s90Cuts) s ||
  dagRef 0 s90States s90Moves s90Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90RootBlock0 : treeBlock 0 64 s90RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90RootBlock64 : treeBlock 64 64 s90RootAt = true := by decide +kernel
theorem s90RootVerified : treeBlock 0 128 s90RootAt = true := (@treeBlock_merge 0 64 64 s90RootAt s90RootBlock0 s90RootBlock64)
theorem s90Roots : dagCheckRoots s90Mask s90Goal s90Chart (dagKnownCloses s90Goal s90Cuts) s90Witnesses (dagRef 0 s90States s90Moves s90Links 0) s90StockWords 6 = true := s90RootVerified
theorem s90Blocks : treeBlock 0 0 s90Check = true := rfl
theorem s90Known : Known s90Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s55Stock) s54Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90Stock : Lower s90Mask s90StockWords s90Goal 7 := by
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
def s91Mask : Nat := 0x1ce7380
abbrev s91Goal : Nat := sGoal &&& s91Mask
abbrev s91StockWords : List Nat := projectDAGStock s91Mask sBase [1, 2, 3, 7, 8, 9, 4]
def s91Fact : (Nat × List Nat × Nat × Nat) := (s91Mask, s91StockWords, 7, s91Goal)
def s91Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8c520c4941c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91Stock : Lower s91Mask s91StockWords s91Goal 7 := by
  apply lowerRelabelMasked s91Rows s90Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s92Mask : Nat := 0x1d0741d
abbrev s92Goal : Nat := sGoal &&& s92Mask
abbrev s92StockWords : List Nat := projectDAGStock s92Mask sBase [0, 2, 5, 7, 8, 9, 4]
def s92Cuts : List (Nat × List Nat × Nat × Nat) := [s45Fact, s23Fact]
def s92Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 12, 3, 13, 20, 23, 24, 10, 10, 10, 10, 10, 0, 2, 4, 14, 22, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s92Sample : (Nat × Nat) := (0xb0601c18020602c170205c00170b050080d01034000d070280003, 12)
def s92Witnesses := unpackWitnesses s92StockWords []
def s92Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x1 0x6e 2 1 7 1 1 1
def s92Data : (Nat → Nat × Nat) := fun i => decodeNode 1 8 0xdc i
def s92Tags := dagTraceTags s92Mask 12 (dagTagBases s92StockWords 0xfe0e001dd00002201e001 0x9206920009280454022dd 12) 5 s92Data
def s92States := dagTrace s92Mask s92StockWords 5 s92Data
def s92MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s92Moves := dagMoves s92MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92Autos : DagMovesOK s92Mask s92Goal 25 s92Moves := dagMovesOfCheck (by decide +kernel)
def s92Check := dagCheckNode s92Mask s92Goal s92Chart (dagKnownCloses s92Goal s92Cuts) 1 s92States s92Moves s92Links s92Sample s92Tags
def s92RootAt (token : Nat) : Bool :=
  let s := rootState s92StockWords 5 token
  !dagAllowedRoot s92Witnesses s.2.1 || dagLocal s92Mask s92Goal s92Chart (dagKnownCloses s92Goal s92Cuts) s ||
  dagRef 1 s92States s92Moves s92Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92RootBlock0 : treeBlock 0 64 s92RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92RootBlock64 : treeBlock 64 64 s92RootAt = true := by decide +kernel
theorem s92RootVerified : treeBlock 0 128 s92RootAt = true := (@treeBlock_merge 0 64 64 s92RootAt s92RootBlock0 s92RootBlock64)
theorem s92Roots : dagCheckRoots s92Mask s92Goal s92Chart (dagKnownCloses s92Goal s92Cuts) s92Witnesses (dagRef 1 s92States s92Moves s92Links 0) s92StockWords 5 = true := s92RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92Block0 : treeBlock 0 1 s92Check = true := by decide +kernel
theorem s92Blocks : treeBlock 0 1 s92Check = true := s92Block0
theorem s92Known : Known s92Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s23Stock) s45Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92Stock : Lower s92Mask s92StockWords s92Goal 6 := by
  apply lowerDag _ _ _ _ s92Autos _ _ _ s92Known _ s92Roots s92Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s92StockWords; decide +kernel
  · decide +kernel
  · simp only [s92Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s93Mask : Nat := 0x1d077a0
abbrev s93Goal : Nat := sGoal &&& s93Mask
abbrev s93StockWords : List Nat := projectDAGStock s93Mask sBase [1, 2, 5, 7, 8, 9, 4]
def s93Fact : (Nat × List Nat × Nat × Nat) := (s93Mask, s93StockWords, 6, s93Goal)
def s93Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8c41882941c05 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s93Stock : Lower s93Mask s93StockWords s93Goal 6 := by
  apply lowerRelabelMasked s93Rows s92Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s94Mask : Nat := 0x1def400
abbrev s94Goal : Nat := sGoal &&& s94Mask
abbrev s94StockWords : List Nat := projectDAGStock s94Mask sBase [2, 3, 5, 7, 8, 9, 4]
def s94Fact : (Nat × List Nat × Nat × Nat) := (s94Mask, s94StockWords, 6, s94Goal)
def s94Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6d49ca117b9ab62928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s94Stock : Lower s94Mask s94StockWords s94Goal 6 := by
  apply lowerRelabelMasked s94Rows s88Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s95Mask : Nat := 0x1e003de
abbrev s95Goal : Nat := sGoal &&& s95Mask
abbrev s95StockWords : List Nat := projectDAGStock s95Mask sBase [0, 1, 6, 7, 8, 9, 4]
def s95Fact : (Nat × List Nat × Nat × Nat) := (s95Mask, s95StockWords, 5, s95Goal)
def s95Witnesses := unpackWitnesses s95StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95Stock : Lower s95Mask s95StockWords s95Goal 5 := by
  apply essentialLift (witnesses := s95Witnesses) (cut := s50Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s50StockWords) (by decide +kernel)
  · exact s50Stock
  · decide +kernel
def s96Mask : Nat := 0x1e0781e
abbrev s96Goal : Nat := sGoal &&& s96Mask
abbrev s96StockWords : List Nat := projectDAGStock s96Mask sBase [0, 2, 6, 7, 8, 9, 4]
def s96Fact : (Nat × List Nat × Nat × Nat) := (s96Mask, s96StockWords, 7, s96Goal)
def s96Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a11d3bc86d8d6015bd4941cd628980 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96Stock : Lower s96Mask s96StockWords s96Goal 7 := by
  apply lowerRelabelMasked s96Rows s74Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s97Mask : Nat := 0x1e07bc0
abbrev s97Goal : Nat := sGoal &&& s97Mask
abbrev s97StockWords : List Nat := projectDAGStock s97Mask sBase [1, 2, 6, 7, 8, 9, 4]
def s97Fact : (Nat × List Nat × Nat × Nat) := (s97Mask, s97StockWords, 7, s97Goal)
def s97Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a25d3bc90d8d6065bd4520c5609d80 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97Stock : Lower s97Mask s97StockWords s97Goal 7 := by
  apply lowerRelabelMasked s97Rows s74Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s98Mask : Nat := 0x1ef001e
abbrev s98Goal : Nat := sGoal &&& s98Mask
abbrev s98StockWords : List Nat := projectDAGStock s98Mask sBase [0, 3, 6, 7, 8, 9, 4]
def s98Fact : (Nat × List Nat × Nat × Nat) := (s98Mask, s98StockWords, 7, s98Goal)
def s98Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189928fbc86e6d60162d4941cd6888a0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s98Stock : Lower s98Mask s98StockWords s98Goal 7 := by
  apply lowerRelabelMasked s98Rows s90Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s99Mask : Nat := 0x1ef03c0
abbrev s99Goal : Nat := sGoal &&& s99Mask
abbrev s99StockWords : List Nat := projectDAGStock s99Mask sBase [1, 3, 6, 7, 8, 9, 4]
def s99Fact : (Nat × List Nat × Nat × Nat) := (s99Mask, s99StockWords, 7, s99Goal)
def s99Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189a68fbc90e6d60662d4520c5689c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s99Stock : Lower s99Mask s99StockWords s99Goal 7 := by
  apply lowerRelabelMasked s99Rows s90Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s100Mask : Nat := 0x1ef7800
abbrev s100Goal : Nat := sGoal &&& s100Mask
abbrev s100StockWords : List Nat := projectDAGStock s100Mask sBase [2, 3, 6, 7, 8, 9, 4]
def s100Fact : (Nat × List Nat × Nat × Nat) := (s100Mask, s100StockWords, 6, s100Goal)
def s100Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189d1cfbc94d4a0e6292d11b05580560 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s100Stock : Lower s100Mask s100StockWords s100Goal 6 := by
  apply lowerRelabelMasked s100Rows s83Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s101Mask : Nat := 0xf83ff
abbrev s101Goal : Nat := sGoal &&& s101Mask
abbrev s101StockWords : List Nat := projectDAGStock s101Mask sBase [0, 1, 5, 6, 7, 8, 9, 3]
def s101Fact : (Nat × List Nat × Nat × Nat) := (s101Mask, s101StockWords, 5, s101Goal)
def s101Witnesses := unpackWitnesses s101StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s101Stock : Lower s101Mask s101StockWords s101Goal 5 := by
  apply essentialLift (witnesses := s101Witnesses) (cut := s67Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s67StockWords) (by decide +kernel)
  · exact s67Stock
  · decide +kernel
def s102Mask : Nat := 0xffc1f
abbrev s102Goal : Nat := sGoal &&& s102Mask
abbrev s102StockWords : List Nat := projectDAGStock s102Mask sBase [0, 2, 5, 6, 7, 8, 9, 3]
def s102Witnesses := unpackWitnesses s102StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s102Stock : Lower s102Mask s102StockWords s102Goal 7 := by
  apply essentialLift (witnesses := s102Witnesses) (cut := s68Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s68StockWords) (by decide +kernel)
  · exact s68Stock
  · decide +kernel
def s103Mask : Nat := 0xfffe0
abbrev s103Goal : Nat := sGoal &&& s103Mask
abbrev s103StockWords : List Nat := projectDAGStock s103Mask sBase [1, 2, 5, 6, 7, 8, 9, 3]
def s103Fact : (Nat × List Nat × Nat × Nat) := (s103Mask, s103StockWords, 7, s103Goal)
def s103Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8831040941cc5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103Stock : Lower s103Mask s103StockWords s103Goal 7 := by
  apply lowerRelabelMasked s103Rows s102Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s104Mask : Nat := 0x139ce73
abbrev s104Goal : Nat := sGoal &&& s104Mask
abbrev s104StockWords : List Nat := projectDAGStock s104Mask sBase [0, 1, 2, 3, 5, 6, 9, 4]
def s104Fact : (Nat × List Nat × Nat × Nat) := (s104Mask, s104StockWords, 7, s104Goal)
def s104Witnesses := unpackWitnesses s104StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s104Stock : Lower s104Mask s104StockWords s104Goal 7 := by
  apply essentialLift (witnesses := s104Witnesses) (cut := s71Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s71StockWords) (by decide +kernel)
  · exact s71Stock
  · decide +kernel
def s105Mask : Nat := 0x16b5ad6
abbrev s105Goal : Nat := sGoal &&& s105Mask
abbrev s105StockWords : List Nat := projectDAGStock s105Mask sBase [0, 1, 2, 3, 6, 7, 9, 4]
def s105Fact : (Nat × List Nat × Nat × Nat) := (s105Mask, s105StockWords, 7, s105Goal)
def s105Witnesses := unpackWitnesses s105StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105Stock : Lower s105Mask s105StockWords s105Goal 7 := by
  apply essentialLift (witnesses := s105Witnesses) (cut := s75Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s75StockWords) (by decide +kernel)
  · exact s75Stock
  · decide +kernel
def s106Mask : Nat := 0x1ad6b5a
abbrev s106Goal : Nat := sGoal &&& s106Mask
abbrev s106StockWords : List Nat := projectDAGStock s106Mask sBase [0, 1, 2, 3, 6, 8, 9, 4]
def s106Fact : (Nat × List Nat × Nat × Nat) := (s106Mask, s106StockWords, 6, s106Goal)
def s106Witnesses := unpackWitnesses s106StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s106Stock : Lower s106Mask s106StockWords s106Goal 6 := by
  apply essentialLift (witnesses := s106Witnesses) (cut := s84Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s84StockWords) (by decide +kernel)
  · exact s84Stock
  · decide +kernel
def s107Mask : Nat := 0x1ce739c
abbrev s107Goal : Nat := sGoal &&& s107Mask
abbrev s107StockWords : List Nat := projectDAGStock s107Mask sBase [0, 1, 2, 3, 7, 8, 9, 4]
def s107Fact : (Nat × List Nat × Nat × Nat) := (s107Mask, s107StockWords, 7, s107Goal)
def s107Witnesses := unpackWitnesses s107StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107Stock : Lower s107Mask s107StockWords s107Goal 7 := by
  apply essentialLift (witnesses := s107Witnesses) (cut := s91Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s91StockWords) (by decide +kernel)
  · exact s91Stock
  · decide +kernel
def s108Mask : Nat := 0x1f003ff
abbrev s108Goal : Nat := sGoal &&& s108Mask
abbrev s108StockWords : List Nat := projectDAGStock s108Mask sBase [0, 1, 5, 6, 7, 8, 9, 4]
def s108Fact : (Nat × List Nat × Nat × Nat) := (s108Mask, s108StockWords, 6, s108Goal)
def s108Cuts : List (Nat × List Nat × Nat × Nat) := [s85Fact, s95Fact]
def s108Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 6, 3, 8, 20, 23, 24, 1, 1, 1, 1, 1, 0, 5, 2, 7, 4, 9, 21, 22, 0, 0, 0, 0], rfl⟩
def s108Sample : (Nat × Nat) := (0x0, 0)
def s108Witnesses := unpackWitnesses s108StockWords []
def s108Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s108Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s108Tags := dagTraceTags s108Mask 0 (dagTagBases s108StockWords 0x0 0x0 0) 5 s108Data
def s108States := dagTrace s108Mask s108StockWords 5 s108Data
def s108MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s108Moves := dagMoves s108MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108Autos : DagMovesOK s108Mask s108Goal 25 s108Moves := dagMovesOfCheck (by decide +kernel)
def s108Check := dagCheckNode s108Mask s108Goal s108Chart (dagKnownCloses s108Goal s108Cuts) 0 s108States s108Moves s108Links s108Sample s108Tags
def s108RootAt (token : Nat) : Bool :=
  let s := rootState s108StockWords 5 token
  !dagAllowedRoot s108Witnesses s.2.1 || dagLocal s108Mask s108Goal s108Chart (dagKnownCloses s108Goal s108Cuts) s ||
  dagRef 0 s108States s108Moves s108Links 0 token s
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
theorem s108Roots : dagCheckRoots s108Mask s108Goal s108Chart (dagKnownCloses s108Goal s108Cuts) s108Witnesses (dagRef 0 s108States s108Moves s108Links 0) s108StockWords 5 = true := s108RootVerified
theorem s108Blocks : treeBlock 0 0 s108Check = true := rfl
theorem s108Known : Known s108Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s95Stock) s85Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108Stock : Lower s108Mask s108StockWords s108Goal 6 := by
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
    rcases h with rfl | rfl <;> decide +kernel
def s109Mask : Nat := 0x1f07c1f
abbrev s109Goal : Nat := sGoal &&& s109Mask
abbrev s109StockWords : List Nat := projectDAGStock s109Mask sBase [0, 2, 5, 6, 7, 8, 9, 4]
def s109Cuts : List (Nat × List Nat × Nat × Nat) := [s86Fact, s96Fact]
def s109Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 1, 11, 12, 3, 13, 20, 23, 24, 10, 10, 10, 0, 2, 4, 14, 21, 22, 0, 0, 0, 0, 0, 0], rfl⟩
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
theorem s109Known : Known s109Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s96Stock) s86Stock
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
    rcases h with rfl | rfl <;> decide +kernel
def s110Mask : Nat := 0x1f07fe0
abbrev s110Goal : Nat := sGoal &&& s110Mask
abbrev s110StockWords : List Nat := projectDAGStock s110Mask sBase [1, 2, 5, 6, 7, 8, 9, 4]
def s110Fact : (Nat × List Nat × Nat × Nat) := (s110Mask, s110StockWords, 8, s110Goal)
def s110Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8831040941cc5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s110Stock : Lower s110Mask s110StockWords s110Goal 8 := by
  apply lowerRelabelMasked s110Rows s109Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s111Mask : Nat := 0x1fffc00
abbrev s111Goal : Nat := sGoal &&& s111Mask
abbrev s111StockWords : List Nat := projectDAGStock s111Mask sBase [2, 3, 5, 6, 7, 8, 9, 4]
def s111Fact : (Nat × List Nat × Nat × Nat) := (s111Mask, s111StockWords, 7, s111Goal)
def s111Cuts : List (Nat × List Nat × Nat × Nat) := [s94Fact, s100Fact]
def s111Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 15, 11, 16, 12, 17, 13, 19, 20, 23, 24, 10, 18, 14, 21, 22, 18, 18, 18, 18, 18, 18, 18, 18], rfl⟩
def s111Sample : (Nat × Nat) := (0x0, 0)
def s111Witnesses := unpackWitnesses s111StockWords []
def s111Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s111Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s111Tags := dagTraceTags s111Mask 0 (dagTagBases s111StockWords 0x0 0x0 0) 6 s111Data
def s111States := dagTrace s111Mask s111StockWords 6 s111Data
def s111MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s111Moves := dagMoves s111MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s111Autos : DagMovesOK s111Mask s111Goal 25 s111Moves := dagMovesOfCheck (by decide +kernel)
def s111Check := dagCheckNode s111Mask s111Goal s111Chart (dagKnownCloses s111Goal s111Cuts) 0 s111States s111Moves s111Links s111Sample s111Tags
def s111RootAt (token : Nat) : Bool :=
  let s := rootState s111StockWords 6 token
  !dagAllowedRoot s111Witnesses s.2.1 || dagLocal s111Mask s111Goal s111Chart (dagKnownCloses s111Goal s111Cuts) s ||
  dagRef 0 s111States s111Moves s111Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s111RootBlock0 : treeBlock 0 64 s111RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s111RootBlock64 : treeBlock 64 64 s111RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s111RootBlock128 : treeBlock 128 64 s111RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s111RootBlock192 : treeBlock 192 64 s111RootAt = true := by decide +kernel
theorem s111RootVerified : treeBlock 0 256 s111RootAt = true := (@treeBlock_merge 0 128 128 s111RootAt (@treeBlock_merge 0 64 64 s111RootAt s111RootBlock0 s111RootBlock64) (@treeBlock_merge 128 64 64 s111RootAt s111RootBlock128 s111RootBlock192))
theorem s111Roots : dagCheckRoots s111Mask s111Goal s111Chart (dagKnownCloses s111Goal s111Cuts) s111Witnesses (dagRef 0 s111States s111Moves s111Links 0) s111StockWords 6 = true := s111RootVerified
theorem s111Blocks : treeBlock 0 0 s111Check = true := rfl
theorem s111Known : Known s111Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s100Stock) s94Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s111Stock : Lower s111Mask s111StockWords s111Goal 7 := by
  apply lowerDag _ _ _ _ s111Autos _ _ _ s111Known _ s111Roots s111Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s111StockWords; decide +kernel
  · decide +kernel
  · simp only [s111Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s112Mask : Nat := 0xdef7b
abbrev s112Goal : Nat := sGoal &&& s112Mask
abbrev s112StockWords : List Nat := projectDAGStock s112Mask sBase [0, 1, 2, 5, 6, 8, 9, 3]
def s112Fact : (Nat × List Nat × Nat × Nat) := (s112Mask, s112StockWords, 7, s112Goal)
def s112Witnesses := unpackWitnesses s112StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s112Stock : Lower s112Mask s112StockWords s112Goal 7 := by
  apply essentialLift (witnesses := s112Witnesses) (cut := s64Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s64StockWords) (by decide +kernel)
  · exact s64Stock
  · decide +kernel
def s113Mask : Nat := 0xef7bd
abbrev s113Goal : Nat := sGoal &&& s113Mask
abbrev s113StockWords : List Nat := projectDAGStock s113Mask sBase [0, 1, 2, 5, 7, 8, 9, 3]
def s113Witnesses := unpackWitnesses s113StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s113Stock : Lower s113Mask s113StockWords s113Goal 6 := by
  apply essentialLift (witnesses := s113Witnesses) (cut := s66Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s66StockWords) (by decide +kernel)
  · exact s66Stock
  · decide +kernel
def s114Mask : Nat := 0xf7bde
abbrev s114Goal : Nat := sGoal &&& s114Mask
abbrev s114StockWords : List Nat := projectDAGStock s114Mask sBase [0, 1, 2, 6, 7, 8, 9, 3]
def s114Fact : (Nat × List Nat × Nat × Nat) := (s114Mask, s114StockWords, 7, s114Goal)
def s114Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9f08b9aa5b128298e418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s114Stock : Lower s114Mask s114StockWords s114Goal 7 := by
  apply lowerRelabelMasked s114Rows s112Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s115Mask : Nat := 0x17b82f7
abbrev s115Goal : Nat := sGoal &&& s115Mask
abbrev s115StockWords : List Nat := projectDAGStock s115Mask sBase [0, 1, 3, 5, 6, 7, 9, 4]
def s115Fact : (Nat × List Nat × Nat × Nat) := (s115Mask, s115StockWords, 6, s115Goal)
def s115Cuts : List (Nat × List Nat × Nat × Nat) := [s76Fact, s79Fact, s80Fact]
def s115Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[15, 1, 6, 16, 17, 19, 20, 24, 15, 15, 15, 15, 0, 5, 2, 7, 4, 9, 21, 22, 0, 0, 0, 0], rfl⟩
def s115Sample : (Nat × Nat) := (0x0, 0)
def s115Witnesses := unpackWitnesses s115StockWords []
def s115Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s115Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s115Tags := dagTraceTags s115Mask 0 (dagTagBases s115StockWords 0x0 0x0 0) 5 s115Data
def s115States := dagTrace s115Mask s115StockWords 5 s115Data
def s115MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s115Moves := dagMoves s115MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s115Autos : DagMovesOK s115Mask s115Goal 25 s115Moves := dagMovesOfCheck (by decide +kernel)
def s115Check := dagCheckNode s115Mask s115Goal s115Chart (dagKnownCloses s115Goal s115Cuts) 0 s115States s115Moves s115Links s115Sample s115Tags
def s115RootAt (token : Nat) : Bool :=
  let s := rootState s115StockWords 5 token
  !dagAllowedRoot s115Witnesses s.2.1 || dagLocal s115Mask s115Goal s115Chart (dagKnownCloses s115Goal s115Cuts) s ||
  dagRef 0 s115States s115Moves s115Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s115RootBlock0 : treeBlock 0 64 s115RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s115RootBlock64 : treeBlock 64 64 s115RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s115RootBlock128 : treeBlock 128 64 s115RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s115RootBlock192 : treeBlock 192 64 s115RootAt = true := by decide +kernel
theorem s115RootVerified : treeBlock 0 256 s115RootAt = true := (@treeBlock_merge 0 128 128 s115RootAt (@treeBlock_merge 0 64 64 s115RootAt s115RootBlock0 s115RootBlock64) (@treeBlock_merge 128 64 64 s115RootAt s115RootBlock128 s115RootBlock192))
theorem s115Roots : dagCheckRoots s115Mask s115Goal s115Chart (dagKnownCloses s115Goal s115Cuts) s115Witnesses (dagRef 0 s115States s115Moves s115Links 0) s115StockWords 5 = true := s115RootVerified
theorem s115Blocks : treeBlock 0 0 s115Check = true := rfl
theorem s115Known : Known s115Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s80Stock) s79Stock) s76Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s115Stock : Lower s115Mask s115StockWords s115Goal 6 := by
  apply lowerDag _ _ _ _ s115Autos _ _ _ s115Known _ s115Roots s115Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s115StockWords; decide +kernel
  · decide +kernel
  · simp only [s115Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s116Mask : Nat := 0x17bdc17
abbrev s116Goal : Nat := sGoal &&& s116Mask
abbrev s116StockWords : List Nat := projectDAGStock s116Mask sBase [0, 2, 3, 5, 6, 7, 9, 4]
def s116Cuts : List (Nat × List Nat × Nat × Nat) := [s70Fact, s74Fact, s77Fact]
def s116Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 15, 1, 11, 16, 12, 17, 19, 20, 24, 10, 10, 0, 2, 4, 14, 21, 22, 0, 0, 0, 0, 0, 0], rfl⟩
def s116Sample : (Nat × Nat) := (0x0, 0)
def s116Witnesses := unpackWitnesses s116StockWords []
def s116Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s116Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s116Tags := dagTraceTags s116Mask 0 (dagTagBases s116StockWords 0x0 0x0 0) 7 s116Data
def s116States := dagTrace s116Mask s116StockWords 7 s116Data
def s116MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s116Moves := dagMoves s116MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116Autos : DagMovesOK s116Mask s116Goal 25 s116Moves := dagMovesOfCheck (by decide +kernel)
def s116Check := dagCheckNode s116Mask s116Goal s116Chart (dagKnownCloses s116Goal s116Cuts) 0 s116States s116Moves s116Links s116Sample s116Tags
def s116RootAt (token : Nat) : Bool :=
  let s := rootState s116StockWords 7 token
  !dagAllowedRoot s116Witnesses s.2.1 || dagLocal s116Mask s116Goal s116Chart (dagKnownCloses s116Goal s116Cuts) s ||
  dagRef 0 s116States s116Moves s116Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116RootBlock0 : treeBlock 0 64 s116RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116RootBlock64 : treeBlock 64 64 s116RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116RootBlock128 : treeBlock 128 64 s116RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116RootBlock192 : treeBlock 192 64 s116RootAt = true := by decide +kernel
theorem s116RootVerified : treeBlock 0 256 s116RootAt = true := (@treeBlock_merge 0 128 128 s116RootAt (@treeBlock_merge 0 64 64 s116RootAt s116RootBlock0 s116RootBlock64) (@treeBlock_merge 128 64 64 s116RootAt s116RootBlock128 s116RootBlock192))
theorem s116Roots : dagCheckRoots s116Mask s116Goal s116Chart (dagKnownCloses s116Goal s116Cuts) s116Witnesses (dagRef 0 s116States s116Moves s116Links 0) s116StockWords 7 = true := s116RootVerified
theorem s116Blocks : treeBlock 0 0 s116Check = true := rfl
theorem s116Known : Known s116Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s77Stock) s74Stock) s70Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116Stock : Lower s116Mask s116StockWords s116Goal 8 := by
  apply lowerDag _ _ _ _ s116Autos _ _ _ s116Known _ s116Roots s116Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s116StockWords; decide +kernel
  · decide +kernel
  · simp only [s116Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s117Mask : Nat := 0x17bdee0
abbrev s117Goal : Nat := sGoal &&& s117Mask
abbrev s117StockWords : List Nat := projectDAGStock s117Mask sBase [1, 2, 3, 5, 6, 7, 9, 4]
def s117Fact : (Nat × List Nat × Nat × Nat) := (s117Mask, s117StockWords, 8, s117Goal)
def s117Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a9041882901cc5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s117Stock : Lower s117Mask s117StockWords s117Goal 8 := by
  apply lowerRelabelMasked s117Rows s116Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s118Mask : Nat := 0x1bd837b
abbrev s118Goal : Nat := sGoal &&& s118Mask
abbrev s118StockWords : List Nat := projectDAGStock s118Mask sBase [0, 1, 3, 5, 6, 8, 9, 4]
def s118Fact : (Nat × List Nat × Nat × Nat) := (s118Mask, s118StockWords, 6, s118Goal)
def s118Witnesses := unpackWitnesses s118StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118Stock : Lower s118Mask s118StockWords s118Goal 6 := by
  apply essentialLift (witnesses := s118Witnesses) (cut := s87Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s87StockWords) (by decide +kernel)
  · exact s87Stock
  · decide +kernel
def s119Mask : Nat := 0x1bdec1b
abbrev s119Goal : Nat := sGoal &&& s119Mask
abbrev s119StockWords : List Nat := projectDAGStock s119Mask sBase [0, 2, 3, 5, 6, 8, 9, 4]
def s119Cuts : List (Nat × List Nat × Nat × Nat) := [s70Fact, s82Fact, s86Fact]
def s119Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 15, 1, 11, 16, 3, 13, 19, 20, 23, 24, 10, 0, 18, 4, 14, 21, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s119Sample : (Nat × Nat) := (0x0, 0)
def s119Witnesses := unpackWitnesses s119StockWords []
def s119Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s119Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s119Tags := dagTraceTags s119Mask 0 (dagTagBases s119StockWords 0x0 0x0 0) 7 s119Data
def s119States := dagTrace s119Mask s119StockWords 7 s119Data
def s119MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s119Moves := dagMoves s119MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119Autos : DagMovesOK s119Mask s119Goal 25 s119Moves := dagMovesOfCheck (by decide +kernel)
def s119Check := dagCheckNode s119Mask s119Goal s119Chart (dagKnownCloses s119Goal s119Cuts) 0 s119States s119Moves s119Links s119Sample s119Tags
def s119RootAt (token : Nat) : Bool :=
  let s := rootState s119StockWords 7 token
  !dagAllowedRoot s119Witnesses s.2.1 || dagLocal s119Mask s119Goal s119Chart (dagKnownCloses s119Goal s119Cuts) s ||
  dagRef 0 s119States s119Moves s119Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootBlock0 : treeBlock 0 64 s119RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootBlock64 : treeBlock 64 64 s119RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootBlock128 : treeBlock 128 64 s119RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootBlock192 : treeBlock 192 64 s119RootAt = true := by decide +kernel
theorem s119RootVerified : treeBlock 0 256 s119RootAt = true := (@treeBlock_merge 0 128 128 s119RootAt (@treeBlock_merge 0 64 64 s119RootAt s119RootBlock0 s119RootBlock64) (@treeBlock_merge 128 64 64 s119RootAt s119RootBlock128 s119RootBlock192))
theorem s119Roots : dagCheckRoots s119Mask s119Goal s119Chart (dagKnownCloses s119Goal s119Cuts) s119Witnesses (dagRef 0 s119States s119Moves s119Links 0) s119StockWords 7 = true := s119RootVerified
theorem s119Blocks : treeBlock 0 0 s119Check = true := rfl
theorem s119Known : Known s119Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s86Stock) s82Stock) s70Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119Stock : Lower s119Mask s119StockWords s119Goal 8 := by
  apply lowerDag _ _ _ _ s119Autos _ _ _ s119Known _ s119Roots s119Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s119StockWords; decide +kernel
  · decide +kernel
  · simp only [s119Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s120Mask : Nat := 0x1bdef60
abbrev s120Goal : Nat := sGoal &&& s120Mask
abbrev s120StockWords : List Nat := projectDAGStock s120Mask sBase [1, 2, 3, 5, 6, 8, 9, 4]
def s120Fact : (Nat × List Nat × Nat × Nat) := (s120Mask, s120StockWords, 8, s120Goal)
def s120Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8e418829400c5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s120Stock : Lower s120Mask s120StockWords s120Goal 8 := by
  apply lowerRelabelMasked s120Rows s119Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s121Mask : Nat := 0x1d077bd
abbrev s121Goal : Nat := sGoal &&& s121Mask
abbrev s121StockWords : List Nat := projectDAGStock s121Mask sBase [0, 1, 2, 5, 7, 8, 9, 4]
def s121Fact : (Nat × List Nat × Nat × Nat) := (s121Mask, s121StockWords, 6, s121Goal)
def s121Witnesses := unpackWitnesses s121StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s121Stock : Lower s121Mask s121StockWords s121Goal 6 := by
  apply essentialLift (witnesses := s121Witnesses) (cut := s93Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s93StockWords) (by decide +kernel)
  · exact s93Stock
  · decide +kernel
def s122Mask : Nat := 0x1de83bd
abbrev s122Goal : Nat := sGoal &&& s122Mask
abbrev s122StockWords : List Nat := projectDAGStock s122Mask sBase [0, 1, 3, 5, 7, 8, 9, 4]
def s122Fact : (Nat × List Nat × Nat × Nat) := (s122Mask, s122StockWords, 6, s122Goal)
def s122Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x15839ac8ca6b7daf8550e8498a219020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s122Stock : Lower s122Mask s122StockWords s122Goal 6 := by
  apply lowerRelabelMasked s122Rows s113Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s123Mask : Nat := 0x1def41d
abbrev s123Goal : Nat := sGoal &&& s123Mask
abbrev s123StockWords : List Nat := projectDAGStock s123Mask sBase [0, 2, 3, 5, 7, 8, 9, 4]
def s123Fact : (Nat × List Nat × Nat × Nat) := (s123Mask, s123StockWords, 8, s123Goal)
def s123Cuts : List (Nat × List Nat × Nat × Nat) := [s82Fact, s90Fact]
def s123Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 15, 12, 17, 3, 13, 19, 20, 23, 24, 10, 10, 0, 2, 18, 4, 14, 22, 0, 0, 0, 0, 0, 0], rfl⟩
def s123Sample : (Nat × Nat) := (0x0, 0)
def s123Witnesses := unpackWitnesses s123StockWords []
def s123Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s123Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s123Tags := dagTraceTags s123Mask 0 (dagTagBases s123StockWords 0x0 0x0 0) 7 s123Data
def s123States := dagTrace s123Mask s123StockWords 7 s123Data
def s123MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s123Moves := dagMoves s123MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s123Autos : DagMovesOK s123Mask s123Goal 25 s123Moves := dagMovesOfCheck (by decide +kernel)
def s123Check := dagCheckNode s123Mask s123Goal s123Chart (dagKnownCloses s123Goal s123Cuts) 0 s123States s123Moves s123Links s123Sample s123Tags
def s123RootAt (token : Nat) : Bool :=
  let s := rootState s123StockWords 7 token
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
theorem s123RootVerified : treeBlock 0 256 s123RootAt = true := (@treeBlock_merge 0 128 128 s123RootAt (@treeBlock_merge 0 64 64 s123RootAt s123RootBlock0 s123RootBlock64) (@treeBlock_merge 128 64 64 s123RootAt s123RootBlock128 s123RootBlock192))
theorem s123Roots : dagCheckRoots s123Mask s123Goal s123Chart (dagKnownCloses s123Goal s123Cuts) s123Witnesses (dagRef 0 s123States s123Moves s123Links 0) s123StockWords 7 = true := s123RootVerified
theorem s123Blocks : treeBlock 0 0 s123Check = true := rfl
theorem s123Known : Known s123Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s90Stock) s82Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s123Stock : Lower s123Mask s123StockWords s123Goal 8 := by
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
    rcases h with rfl | rfl <;> decide +kernel
def s124Mask : Nat := 0x1def7a0
abbrev s124Goal : Nat := sGoal &&& s124Mask
abbrev s124StockWords : List Nat := projectDAGStock s124Mask sBase [1, 2, 3, 5, 7, 8, 9, 4]
def s124Fact : (Nat × List Nat × Nat × Nat) := (s124Mask, s124StockWords, 8, s124Goal)
def s124Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8c41882941c05 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s124Stock : Lower s124Mask s124StockWords s124Goal 8 := by
  apply lowerRelabelMasked s124Rows s123Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s125Mask : Nat := 0x1e07bde
abbrev s125Goal : Nat := sGoal &&& s125Mask
abbrev s125StockWords : List Nat := projectDAGStock s125Mask sBase [0, 1, 2, 6, 7, 8, 9, 4]
def s125Fact : (Nat × List Nat × Nat × Nat) := (s125Mask, s125StockWords, 7, s125Goal)
def s125Witnesses := unpackWitnesses s125StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s125Stock : Lower s125Mask s125StockWords s125Goal 7 := by
  apply essentialLift (witnesses := s125Witnesses) (cut := s97Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s97StockWords) (by decide +kernel)
  · exact s97Stock
  · decide +kernel
def s126Mask : Nat := 0x1ef03de
abbrev s126Goal : Nat := sGoal &&& s126Mask
abbrev s126StockWords : List Nat := projectDAGStock s126Mask sBase [0, 1, 3, 6, 7, 8, 9, 4]
def s126Fact : (Nat × List Nat × Nat × Nat) := (s126Mask, s126StockWords, 7, s126Goal)
def s126Witnesses := unpackWitnesses s126StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s126Stock : Lower s126Mask s126StockWords s126Goal 7 := by
  apply essentialLift (witnesses := s126Witnesses) (cut := s99Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s99StockWords) (by decide +kernel)
  · exact s99Stock
  · decide +kernel
def s127Mask : Nat := 0x1ef781e
abbrev s127Goal : Nat := sGoal &&& s127Mask
abbrev s127StockWords : List Nat := projectDAGStock s127Mask sBase [0, 2, 3, 6, 7, 8, 9, 4]
def s127Fact : (Nat × List Nat × Nat × Nat) := (s127Mask, s127StockWords, 8, s127Goal)
def s127Cuts : List (Nat × List Nat × Nat × Nat) := [s96Fact, s98Fact]
def s127Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 11, 16, 12, 17, 3, 13, 19, 23, 24, 1, 1, 2, 18, 4, 14, 21, 22, 2, 2, 2, 2, 2, 2], rfl⟩
def s127Sample : (Nat × Nat) := (0x0, 0)
def s127Witnesses := unpackWitnesses s127StockWords []
def s127Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s127Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s127Tags := dagTraceTags s127Mask 0 (dagTagBases s127StockWords 0x0 0x0 0) 7 s127Data
def s127States := dagTrace s127Mask s127StockWords 7 s127Data
def s127MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s127Moves := dagMoves s127MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127Autos : DagMovesOK s127Mask s127Goal 25 s127Moves := dagMovesOfCheck (by decide +kernel)
def s127Check := dagCheckNode s127Mask s127Goal s127Chart (dagKnownCloses s127Goal s127Cuts) 0 s127States s127Moves s127Links s127Sample s127Tags
def s127RootAt (token : Nat) : Bool :=
  let s := rootState s127StockWords 7 token
  !dagAllowedRoot s127Witnesses s.2.1 || dagLocal s127Mask s127Goal s127Chart (dagKnownCloses s127Goal s127Cuts) s ||
  dagRef 0 s127States s127Moves s127Links 0 token s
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
theorem s127RootVerified : treeBlock 0 256 s127RootAt = true := (@treeBlock_merge 0 128 128 s127RootAt (@treeBlock_merge 0 64 64 s127RootAt s127RootBlock0 s127RootBlock64) (@treeBlock_merge 128 64 64 s127RootAt s127RootBlock128 s127RootBlock192))
theorem s127Roots : dagCheckRoots s127Mask s127Goal s127Chart (dagKnownCloses s127Goal s127Cuts) s127Witnesses (dagRef 0 s127States s127Moves s127Links 0) s127StockWords 7 = true := s127RootVerified
theorem s127Blocks : treeBlock 0 0 s127Check = true := rfl
theorem s127Known : Known s127Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s98Stock) s96Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127Stock : Lower s127Mask s127StockWords s127Goal 8 := by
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
    rcases h with rfl | rfl <;> decide +kernel
def s128Mask : Nat := 0x1ef7bc0
abbrev s128Goal : Nat := sGoal &&& s128Mask
abbrev s128StockWords : List Nat := projectDAGStock s128Mask sBase [1, 2, 3, 6, 7, 8, 9, 4]
def s128Fact : (Nat × List Nat × Nat × Nat) := (s128Mask, s128StockWords, 8, s128Goal)
def s128Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8a41882941cc0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s128Stock : Lower s128Mask s128StockWords s128Goal 8 := by
  apply lowerRelabelMasked s128Rows s127Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s129Mask : Nat := 0xfffff
abbrev s129Goal : Nat := sGoal &&& s129Mask
abbrev s129StockWords : List Nat := projectDAGStock s129Mask sBase [0, 1, 2, 5, 6, 7, 8, 9, 3]
def s129Fact : (Nat × List Nat × Nat × Nat) := (s129Mask, s129StockWords, 7, s129Goal)
def s129Witnesses := unpackWitnesses s129StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129Stock : Lower s129Mask s129StockWords s129Goal 7 := by
  apply essentialLift (witnesses := s129Witnesses) (cut := s114Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s114StockWords) (by decide +kernel)
  · exact s114Stock
  · decide +kernel
def s130Mask : Nat := 0x17bdef7
abbrev s130Goal : Nat := sGoal &&& s130Mask
abbrev s130StockWords : List Nat := projectDAGStock s130Mask sBase [0, 1, 2, 3, 5, 6, 7, 9, 4]
def s130Fact : (Nat × List Nat × Nat × Nat) := (s130Mask, s130StockWords, 8, s130Goal)
def s130Witnesses := unpackWitnesses s130StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s130Stock : Lower s130Mask s130StockWords s130Goal 8 := by
  apply essentialLift (witnesses := s130Witnesses) (cut := s117Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s117StockWords) (by decide +kernel)
  · exact s117Stock
  · decide +kernel
def s131Mask : Nat := 0x1bdef7b
abbrev s131Goal : Nat := sGoal &&& s131Mask
abbrev s131StockWords : List Nat := projectDAGStock s131Mask sBase [0, 1, 2, 3, 5, 6, 8, 9, 4]
def s131Fact : (Nat × List Nat × Nat × Nat) := (s131Mask, s131StockWords, 8, s131Goal)
def s131Witnesses := unpackWitnesses s131StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s131Stock : Lower s131Mask s131StockWords s131Goal 8 := by
  apply essentialLift (witnesses := s131Witnesses) (cut := s120Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s120StockWords) (by decide +kernel)
  · exact s120Stock
  · decide +kernel
def s132Mask : Nat := 0x1def7bd
abbrev s132Goal : Nat := sGoal &&& s132Mask
abbrev s132StockWords : List Nat := projectDAGStock s132Mask sBase [0, 1, 2, 3, 5, 7, 8, 9, 4]
def s132Fact : (Nat × List Nat × Nat × Nat) := (s132Mask, s132StockWords, 8, s132Goal)
def s132Witnesses := unpackWitnesses s132StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s132Stock : Lower s132Mask s132StockWords s132Goal 8 := by
  apply essentialLift (witnesses := s132Witnesses) (cut := s124Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s124StockWords) (by decide +kernel)
  · exact s124Stock
  · decide +kernel
def s133Mask : Nat := 0x1ef7bde
abbrev s133Goal : Nat := sGoal &&& s133Mask
abbrev s133StockWords : List Nat := projectDAGStock s133Mask sBase [0, 1, 2, 3, 6, 7, 8, 9, 4]
def s133Fact : (Nat × List Nat × Nat × Nat) := (s133Mask, s133StockWords, 9, s133Goal)
def s133Cuts : List (Nat × List Nat × Nat × Nat) := [s127Fact, s128Fact, s105Fact, s107Fact, s114Fact, s125Fact, s126Fact, s48Fact, s55Fact, s72Fact, s83Fact, s89Fact, s100Fact, s106Fact, s29Fact, s32Fact, s34Fact, s38Fact, s58Fact, s59Fact, s61Fact, s67Fact, s73Fact, s5Fact, s13Fact, s14Fact, s19Fact, s23Fact]
def s133Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 6, 11, 16, 12, 17, 3, 8, 13, 19, 23, 24, 2, 7, 18, 4, 9, 14, 21, 22, 2, 2, 2, 2], rfl⟩
def s133Sample : (Nat × Nat) := (0x2c180a8601c18048602c170a85c24170904c1c130484c2c110a84424110104424100a834240d070342c0c0a8301c0c038302c0b0a82c240b0702c2408048202a06048180e06, 31)
def s133Witnesses := unpackWitnesses s133StockWords []
def s133Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x9819359038f18b40008560008418227f37e10007d17b27567410000007317036f10006e10006d16b26830000006620006515d85b25920000000005630000005425044c44934814710004610004513f63e13d10000000003a33730000000000000003250000003022a62820000002620002512232111f21e10000001c20001750001431130f20000e10000d10a3073052005 0x5a0105c9365931c5f0424f0364a0344e03649034430285831c5c94c5731c420284001c5862a5631d5a0364d02a48028540125864047028530105694046034520105301c53634549405201c59940576365531d4c03645034510124d0104d6404f94c4e64c4c01048010470114763448634460114a94049640450104364042636406365ec4c5d94c5b9425031c4b04244040410343f01c3b02a3701c3902a3601c3b3403a3363932a373343632a3d6403c63638036350283131c29040230281d01c3031c220281c01c270342d0122601e2d92c3192d3092c2f3152e3142502a2c01228010270102892c27620260082ac382992c250102392d2292c21635206201f31e1d92d1c92c33c3932c382b31c240361e0281b01c1702a1501c186361762a1562a19936160361401c0c0100b31c120360a31c0f3280e0101032b0d3270931d0c02a070120a32a06012040100993405012030100601d0401c0693404628079340501d0301c0b9340831d0201211c400131c3e1fc341ec1a1dc131bc0017c 12 4 12 7 1 4
def s133Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x42bf898fe531fca65c9427e06d6a5028b2058636a328158c768ca052634a60394804a898e3f94c98c993190268084c0427f281159022b1a466348e0231804228203f64084c6d080d1fb1b4001c7e3f801901ab1b353407266ce4ca9c81b353346c654d80a1a8f600c39378706e4b564962c31558628b24b168092c31c37870964b12c96266204c01098041281b1b92d3f2587d8d4fb101f31e3e0506e4b4e4961c01c363b8024d8a31b1762a2e06c518a8a80e141bc0006c4b10009958c3281c02038c9c60150c934046542a4d0498e8293407268180741b140401c0602408c7008be00 i
def s133Tags := dagTraceTags s133Mask 31 (dagTagBases s133StockWords 0x7f000000f1c000001c03806000f0f00000101e701fe00000003ff80000000f80000000 0x6618998430c04854061501422090980a2088884030a80a041009080410010580020000 31) 8 s133Data
def s133States := dagTrace s133Mask s133StockWords 8 s133Data
def s133MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s133Moves := dagMoves s133MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Autos : DagMovesOK s133Mask s133Goal 25 s133Moves := dagMovesOfCheck (by decide +kernel)
def s133Check := dagCheckNode s133Mask s133Goal s133Chart (dagKnownCloses s133Goal s133Cuts) 96 s133States s133Moves s133Links s133Sample s133Tags
def s133RootAt (token : Nat) : Bool :=
  let s := rootState s133StockWords 8 token
  !dagAllowedRoot s133Witnesses s.2.1 || dagLocal s133Mask s133Goal s133Chart (dagKnownCloses s133Goal s133Cuts) s ||
  dagRef 96 s133States s133Moves s133Links 0 token s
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
theorem s133RootVerified : treeBlock 0 512 s133RootAt = true := (@treeBlock_merge 0 256 256 s133RootAt (@treeBlock_merge 0 128 128 s133RootAt (@treeBlock_merge 0 64 64 s133RootAt s133RootBlock0 s133RootBlock64) (@treeBlock_merge 128 64 64 s133RootAt s133RootBlock128 s133RootBlock192)) (@treeBlock_merge 256 128 128 s133RootAt (@treeBlock_merge 256 64 64 s133RootAt s133RootBlock256 s133RootBlock320) (@treeBlock_merge 384 64 64 s133RootAt s133RootBlock384 s133RootBlock448)))
theorem s133Roots : dagCheckRoots s133Mask s133Goal s133Chart (dagKnownCloses s133Goal s133Cuts) s133Witnesses (dagRef 96 s133States s133Moves s133Links 0) s133StockWords 8 = true := s133RootVerified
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
theorem s133Verified : treeBlock 0 96 s133Check = true := (@treeBlock_merge 0 48 48 s133Check (@treeBlock_merge 0 16 32 s133Check s133Block0 (@treeBlock_merge 16 16 16 s133Check s133Block16 s133Block32)) (@treeBlock_merge 48 16 32 s133Check s133Block48 (@treeBlock_merge 64 16 16 s133Check s133Block64 s133Block80)))
theorem s133Blocks : treeBlock 0 96 s133Check = true := s133Verified
theorem s133Known : Known s133Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s23Stock) s19Stock) s14Stock) s13Stock) s5Stock) s73Stock) s67Stock) s61Stock) s59Stock) s58Stock) s38Stock) s34Stock) s32Stock) s29Stock) s106Stock) s100Stock) s89Stock) s83Stock) s72Stock) s55Stock) s48Stock) s126Stock) s125Stock) s114Stock) s107Stock) s105Stock) s128Stock) s127Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Stock : Lower s133Mask s133StockWords s133Goal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s134Mask : Nat := 0x1f07fff
abbrev s134Goal : Nat := sGoal &&& s134Mask
abbrev s134StockWords : List Nat := projectDAGStock s134Mask sBase [0, 1, 2, 5, 6, 7, 8, 9, 4]
def s134Fact : (Nat × List Nat × Nat × Nat) := (s134Mask, s134StockWords, 8, s134Goal)
def s134Witnesses := unpackWitnesses s134StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s134Stock : Lower s134Mask s134StockWords s134Goal 8 := by
  apply essentialLift (witnesses := s134Witnesses) (cut := s110Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s110StockWords) (by decide +kernel)
  · exact s110Stock
  · decide +kernel
def s135Mask : Nat := 0x1ff83ff
abbrev s135Goal : Nat := sGoal &&& s135Mask
abbrev s135StockWords : List Nat := projectDAGStock s135Mask sBase [0, 1, 3, 5, 6, 7, 8, 9, 4]
def s135Fact : (Nat × List Nat × Nat × Nat) := (s135Mask, s135StockWords, 7, s135Goal)
def s135Witnesses := unpackWitnesses s135StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s135Stock : Lower s135Mask s135StockWords s135Goal 7 := by
  apply essentialLift (witnesses := s135Witnesses) (cut := s126Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s126StockWords) (by decide +kernel)
  · exact s126Stock
  · decide +kernel
def s136Mask : Nat := 0x1fffc1f
abbrev s136Goal : Nat := sGoal &&& s136Mask
abbrev s136StockWords : List Nat := projectDAGStock s136Mask sBase [0, 2, 3, 5, 6, 7, 8, 9, 4]
def s136Fact : (Nat × List Nat × Nat × Nat) := (s136Mask, s136StockWords, 9, s136Goal)
def s136Cuts : List (Nat × List Nat × Nat × Nat) := [s123Fact, s127Fact]
def s136Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 15, 1, 11, 16, 12, 17, 3, 13, 19, 20, 23, 0, 2, 18, 4, 14, 21, 22, 0, 0, 0, 0, 0], rfl⟩
def s136Sample : (Nat × Nat) := (0x0, 0)
def s136Witnesses := unpackWitnesses s136StockWords []
def s136Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s136Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s136Tags := dagTraceTags s136Mask 0 (dagTagBases s136StockWords 0x0 0x0 0) 8 s136Data
def s136States := dagTrace s136Mask s136StockWords 8 s136Data
def s136MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s136Moves := dagMoves s136MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s136Autos : DagMovesOK s136Mask s136Goal 25 s136Moves := dagMovesOfCheck (by decide +kernel)
def s136Check := dagCheckNode s136Mask s136Goal s136Chart (dagKnownCloses s136Goal s136Cuts) 0 s136States s136Moves s136Links s136Sample s136Tags
def s136RootAt (token : Nat) : Bool :=
  let s := rootState s136StockWords 8 token
  !dagAllowedRoot s136Witnesses s.2.1 || dagLocal s136Mask s136Goal s136Chart (dagKnownCloses s136Goal s136Cuts) s ||
  dagRef 0 s136States s136Moves s136Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s136RootBlock0 : treeBlock 0 64 s136RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s136RootBlock64 : treeBlock 64 64 s136RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s136RootBlock128 : treeBlock 128 64 s136RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s136RootBlock192 : treeBlock 192 64 s136RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s136RootBlock256 : treeBlock 256 64 s136RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s136RootBlock320 : treeBlock 320 64 s136RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s136RootBlock384 : treeBlock 384 64 s136RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s136RootBlock448 : treeBlock 448 64 s136RootAt = true := by decide +kernel
theorem s136RootVerified : treeBlock 0 512 s136RootAt = true := (@treeBlock_merge 0 256 256 s136RootAt (@treeBlock_merge 0 128 128 s136RootAt (@treeBlock_merge 0 64 64 s136RootAt s136RootBlock0 s136RootBlock64) (@treeBlock_merge 128 64 64 s136RootAt s136RootBlock128 s136RootBlock192)) (@treeBlock_merge 256 128 128 s136RootAt (@treeBlock_merge 256 64 64 s136RootAt s136RootBlock256 s136RootBlock320) (@treeBlock_merge 384 64 64 s136RootAt s136RootBlock384 s136RootBlock448)))
theorem s136Roots : dagCheckRoots s136Mask s136Goal s136Chart (dagKnownCloses s136Goal s136Cuts) s136Witnesses (dagRef 0 s136States s136Moves s136Links 0) s136StockWords 8 = true := s136RootVerified
theorem s136Blocks : treeBlock 0 0 s136Check = true := rfl
theorem s136Known : Known s136Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s127Stock) s123Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s136Stock : Lower s136Mask s136StockWords s136Goal 9 := by
  apply lowerDag _ _ _ _ s136Autos _ _ _ s136Known _ s136Roots s136Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s136StockWords; decide +kernel
  · decide +kernel
  · simp only [s136Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s137Mask : Nat := 0x1ffffe0
abbrev s137Goal : Nat := sGoal &&& s137Mask
abbrev s137StockWords : List Nat := projectDAGStock s137Mask sBase [1, 2, 3, 5, 6, 7, 8, 9, 4]
def s137Fact : (Nat × List Nat × Nat × Nat) := (s137Mask, s137StockWords, 9, s137Goal)
def s137Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8831040941cc5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s137Stock : Lower s137Mask s137StockWords s137Goal 9 := by
  apply lowerRelabelMasked s137Rows s136Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s138Mask : Nat := 0x1ffffff
abbrev s138Goal : Nat := sGoal &&& s138Mask
abbrev s138StockWords : List Nat := projectDAGStock s138Mask sBase [0, 1, 2, 3, 5, 6, 7, 8, 9, 4]
def s138Cuts : List (Nat × List Nat × Nat × Nat) := [s133Fact, s136Fact, s137Fact, s110Fact, s130Fact, s131Fact, s132Fact, s134Fact, s78Fact, s103Fact, s104Fact, s105Fact, s107Fact, s111Fact, s112Fact, s129Fact, s135Fact, s66Fact, s72Fact, s83Fact, s89Fact, s106Fact, s108Fact, s115Fact, s118Fact, s121Fact, s122Fact, s29Fact, s31Fact, s32Fact, s58Fact, s59Fact, s62Fact, s69Fact, s81Fact, s101Fact, s26Fact, s33Fact, s57Fact]
def s138Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 15, 1, 6, 11, 16, 12, 17, 3, 8, 13, 19, 0, 5, 2, 7, 18, 4, 9, 14, 21, 22, 0, 0], rfl⟩
def s138Sample : (Nat × Nat) := (0xb0602a180706012180b05c2a170905c2c140a85024130704c12130384c2c11090440e1109040240f0b0342a0d090341c0d0b0301c0c038302a0b0902c1c0b07028120a028282408028200e06028182a01, 36)
def s138Witnesses := unpackWitnesses s138StockWords []
def s138Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x910d20123f0c7a28f031b1a2c545238a03130a231c44188430f0e0f7c16482830486080bfca7c98f78deb200007a820001e433b2b75c40001d60ba257402000000039846ea4dc8400000000000d7a9a5534626882d085a00800067c20001955318962c200018a080000000c19c00030415e90bb8c0002ec15c88b8080002dc25b42b4900002d0159c200000002ca258c4af91507a9845284a485480a8654f8a9d1138126844b8c96092a1252149c49305250a3e647828e091b0a32246028b8400022c1000000010f38000438200010d08000430200010b0a0873f8c7e08fb09ec53d420000f219e213bc4741ce70800000000000e419c4238426f88d839ae100006b04d50800000000000d121a010000000000019a3318e618cbd317622dc85b04af380002b440000ac080002a840000a909428280200009f093a22702000000013422604489c8f11164214c410c7d28f811e8400007908f011d4600007408e231a8e34840000000194800000000c43000030080000be1000000005d10ac7150428104b2892211480000431080300001f843c180000ec21d0438100000dc21b0434100000cc2188800006010b84141827084a2088610841f1000007820d10000032100000c0400002e104c8080c0178001 0x1df8b0e794c7098e270130de0683901c76626380c70dc0683801c6f98e3798a1e8668dd6287761c370c713606c4801d15008840021dbe88e6c426db143c8cd5e26689a0423081a91c0a45203a0f00872ca0368c7130080d931c6c3143b8cd1dbe88d731c75021354c71a8020ea92c7231534c041e7e8af0f4477e1cbb30e1c726cd231c75821ba410902082a10374b81b1800a48c03a2801107004396531a26386b0281b80e3418a19e638ce010737a23964b19a638e40424002097c0d5280544501d13808834021cf870e394c6618e29c134bc082930363f8149a00a08803a3601c13008830021b5298d16404882035e5019663ac23145a80937cca1b3258c1314480152d00484a0220b0086c61c3424d994c52c06206e994b70ca11e06c5d0295980f09007414010cf6344681a364ca1b1870c931d5f98a3500d964024c631c6a310338c798a022be0086f61cb6f0e1b525ad792c66b15358cdd8863abd3146a81bb4c0d8fc06aa002b4601517007572026b1012118088240219ec80d0c3867b102f0c519c06c7d0352d814a240796002422011040043464b19ac80bb314530209680d5100547c01d578090840440e010c9940570082b407158020c73346399232b0e193258c86326319b3140d90e0545901d5c008aac0400c010cbc38624a02941050c06c7b0292c00eadc04554020050085fb20304c7181870bf6205e18f2f80d90a03c57011020042f0d0185258bd6405d995290105080547a01d2b00880c020b2c50b83282a8142e250173898586285b9941500a165280ae01c569942d00a158038b3c38594962c18a956038b06405631a2b64b158c40ae92c55b1a2d70e163280af6365500e3870e5c1870d29406631b30cc7574628a30414f81ba0c0d8f20525301d5b009aa40484002202008404a6298c70f00501f0103eb201dc070ec0507501c3f4a02998d94a63aa43143a0142071314f284a331c3981a078040bf280a031c2901410c070b6c685101c504a6169900e40505001c50e2c17a5313e638710342781410807133298920104c4a6244041200208f31c4d8142380411a0209af444ce1c2624b12cc6c9462a4600822c0412cc988a01044808251931100208e64046b202400711f8708e92c46b1022cca91263c870114280422cd011268087640429a024b0e1232588c6404519b220ca90c022840084efa22730e12f2989564249b1b20c0410126c7e31c3e98e202530f86387804c27020104070fac547d6403b8201340d0ec08075040260081fa500f8c6c7b31d3d18a1d0100e406c4b01c3b8081dcca8ec022750083c31b1d00409a6684e64039008207130ff2847931c398261c4108940504001c35b201a98d8d2c546b92c353209a5880cc63c6431c3319b194ca8c86386fc393761c1b6504d92586863633b1518cca8bac503f0280e80e187d10bf26c5c31c2901b0f8070380205b31c1e80e17e530b46384e0281e00e06c070bb8705b62a2c98e95cc50a2054550120d00816d9009a038599402bb20130070ab2805c9402d31b160c74ac6285003625814150048320205101028b2014a530a00204d010269951300209cc6c4b0103062617a508a66384f0422501a0ec070300202531c0b8080918a0906683f0340b00e11fd108b26c2331c2181b0f80a02a0202231c1e81a0500408b2982131c1e0201040a0260203d63421ca60f190082c6c1b31c1fe1c0f58a8340203d6401f4a00f18d83202046c4c224a1080c7084084400341d8140480406ec803792c1a98e8c0c505c024356361a3150c8c70646502d010181950b98d85a03839c391c61c0d98d8666523131d1798a0b00484a6381701c123140a8cd03a0681602814fa209e4d8466381c0280a80e088c70280382794c1098e07c13026038253280d8140930e044c541a01c1132008e50042c6c1901c0fb1b06cc703b8701a0100dc960698d039280190100b81405b0e028c54146400aca004d8d851898269421018e078130300501201c05808028c70200500fc3806b15024040100200d6400380802c070152580831e0300881002010668066340219a0258d00e654050110180403a50018c6c020107b7a2bd7d11d1898e29425418e2881353c086820423801a9880d0920523a01d1580e04404402010003ec 15 5 12 8 1 5
def s138Data : (Nat → Nat × Nat) := fun i => decodeNode 8 20 0xf4501f4401334f4f45e9335f1334f1f44e9c39e9334eef44edc38e9043e992cea042e9c4c01c38e3f44e492ce4042e494ce394201c39a9c38a9328dfc39d3329dc328dcc38d392dd3328d9c38d892cd3337d3037d3620d4036d3940a992ccdc38ce620ce036ce640cd636a9c38c4c38c592cc5632c5324c7336c5036c5940c431da992cbb31cc1c38be620be036be640bb340bc32abb314a9c4cb7940b8328b7013a9c38aa028b4c38b292cb2940aa640b0636aa92cab92cac620ac634ab01caa012a931c01942a3636a431da4314a431ca304d01c589f94ca031c9f04301f4483c38830289bf4498c389892c9894c8364c966428364c9463683c388492c8401c90c388d92c8d6208d640843408b336843408932a84640870118434085008840108304201c4c7194c80942719407a6407d6367a31d7a3147a31c716367432a7501175008750107404c71010720427103501c3963c38639416392c6392c6964169620696366362a633366432a6431c6432a6303401f4461c4c4a94c5f9424ac385d940546405b636549405931d546405731454940550125431c4a94c5064051010500424a6364b32a4c0084c0104b0344a0290133448f4447c4c3b94c459423b94c430423b636410343bc383f9403c6403d6363c0283b01d01c392cc382c92c376362c6363462a343292c3283231d2c32a303142c6362d01c2d0122c01c013342af4429c4c1294c279421232825c382494021640226362131c126361f04c12c381d9401992c1b6341a010190281202817c381694013640146361301c120110102810c380f940026400d6360201c0b92c0a634033340832a036340601103334040080301002008013ec00 i
def s138Tags := dagTraceTags s138Mask 36 (dagTagBases s138StockWords 0xff8000000f078000000e003c0180007038000000807070180400e0007fc000000003ffe000000001e000000001 0xcd84324013030051c00242c8210890d2280444801040100000002a0242c821020200518010190086e000000000 36) 9 s138Data
def s138States := dagTrace s138Mask s138StockWords 9 s138Data
def s138MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s138Moves := dagMoves s138MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Autos : DagMovesOK s138Mask s138Goal 25 s138Moves := dagMovesOfCheck (by decide +kernel)
def s138Check := dagCheckNode s138Mask s138Goal s138Chart (dagKnownCloses s138Goal s138Cuts) 247 s138States s138Moves s138Links s138Sample s138Tags
def s138RootAt (token : Nat) : Bool :=
  let s := rootState s138StockWords 9 token
  !dagAllowedRoot s138Witnesses s.2.1 || dagLocal s138Mask s138Goal s138Chart (dagKnownCloses s138Goal s138Cuts) s ||
  dagRef 247 s138States s138Moves s138Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RootBlock0 : treeBlock 0 64 s138RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RootBlock64 : treeBlock 64 64 s138RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RootBlock128 : treeBlock 128 64 s138RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RootBlock192 : treeBlock 192 64 s138RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RootBlock256 : treeBlock 256 64 s138RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RootBlock320 : treeBlock 320 64 s138RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RootBlock384 : treeBlock 384 64 s138RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RootBlock448 : treeBlock 448 64 s138RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RootBlock512 : treeBlock 512 64 s138RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RootBlock576 : treeBlock 576 64 s138RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RootBlock640 : treeBlock 640 64 s138RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RootBlock704 : treeBlock 704 64 s138RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RootBlock768 : treeBlock 768 64 s138RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RootBlock832 : treeBlock 832 64 s138RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RootBlock896 : treeBlock 896 64 s138RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138RootBlock960 : treeBlock 960 64 s138RootAt = true := by decide +kernel
theorem s138RootVerified : treeBlock 0 1024 s138RootAt = true := (@treeBlock_merge 0 512 512 s138RootAt (@treeBlock_merge 0 256 256 s138RootAt (@treeBlock_merge 0 128 128 s138RootAt (@treeBlock_merge 0 64 64 s138RootAt s138RootBlock0 s138RootBlock64) (@treeBlock_merge 128 64 64 s138RootAt s138RootBlock128 s138RootBlock192)) (@treeBlock_merge 256 128 128 s138RootAt (@treeBlock_merge 256 64 64 s138RootAt s138RootBlock256 s138RootBlock320) (@treeBlock_merge 384 64 64 s138RootAt s138RootBlock384 s138RootBlock448))) (@treeBlock_merge 512 256 256 s138RootAt (@treeBlock_merge 512 128 128 s138RootAt (@treeBlock_merge 512 64 64 s138RootAt s138RootBlock512 s138RootBlock576) (@treeBlock_merge 640 64 64 s138RootAt s138RootBlock640 s138RootBlock704)) (@treeBlock_merge 768 128 128 s138RootAt (@treeBlock_merge 768 64 64 s138RootAt s138RootBlock768 s138RootBlock832) (@treeBlock_merge 896 64 64 s138RootAt s138RootBlock896 s138RootBlock960))))
theorem s138Roots : dagCheckRoots s138Mask s138Goal s138Chart (dagKnownCloses s138Goal s138Cuts) s138Witnesses (dagRef 247 s138States s138Moves s138Links 0) s138StockWords 9 = true := s138RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Block0 : treeBlock 0 16 s138Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Block16 : treeBlock 16 16 s138Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Block32 : treeBlock 32 16 s138Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Block48 : treeBlock 48 16 s138Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Block64 : treeBlock 64 16 s138Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Block80 : treeBlock 80 16 s138Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Block96 : treeBlock 96 16 s138Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Block112 : treeBlock 112 16 s138Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Block128 : treeBlock 128 16 s138Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Block144 : treeBlock 144 16 s138Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Block160 : treeBlock 160 16 s138Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Block176 : treeBlock 176 16 s138Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Block192 : treeBlock 192 16 s138Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Block208 : treeBlock 208 16 s138Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Block224 : treeBlock 224 16 s138Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Block240 : treeBlock 240 7 s138Check = true := by decide +kernel
theorem s138Verified : treeBlock 0 247 s138Check = true := (@treeBlock_merge 0 128 119 s138Check (@treeBlock_merge 0 64 64 s138Check (@treeBlock_merge 0 32 32 s138Check (@treeBlock_merge 0 16 16 s138Check s138Block0 s138Block16) (@treeBlock_merge 32 16 16 s138Check s138Block32 s138Block48)) (@treeBlock_merge 64 32 32 s138Check (@treeBlock_merge 64 16 16 s138Check s138Block64 s138Block80) (@treeBlock_merge 96 16 16 s138Check s138Block96 s138Block112))) (@treeBlock_merge 128 64 55 s138Check (@treeBlock_merge 128 32 32 s138Check (@treeBlock_merge 128 16 16 s138Check s138Block128 s138Block144) (@treeBlock_merge 160 16 16 s138Check s138Block160 s138Block176)) (@treeBlock_merge 192 32 23 s138Check (@treeBlock_merge 192 16 16 s138Check s138Block192 s138Block208) (@treeBlock_merge 224 16 7 s138Check s138Block224 s138Block240))))
theorem s138Blocks : treeBlock 0 247 s138Check = true := s138Verified
theorem s138Known : Known s138Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s57Stock) s33Stock) s26Stock) s101Stock) s81Stock) s69Stock) s62Stock) s59Stock) s58Stock) s32Stock) s31Stock) s29Stock) s122Stock) s121Stock) s118Stock) s115Stock) s108Stock) s106Stock) s89Stock) s83Stock) s72Stock) s66Stock) s135Stock) s129Stock) s112Stock) s111Stock) s107Stock) s105Stock) s104Stock) s103Stock) s78Stock) s134Stock) s132Stock) s131Stock) s130Stock) s110Stock) s137Stock) s136Stock) s133Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s138Stock : Lower s138Mask s138StockWords s138Goal 10 := by
  apply lowerDag _ _ _ _ s138Autos _ _ _ s138Known _ s138Roots s138Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s138StockWords; decide +kernel
  · decide +kernel
  · simp only [s138Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [17, 18]⟩], 19⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witnessFan : PEqualNP.MetaComplexity.FanInTwo witnessCircuit := by
  intro g hg
  simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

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
    C.size ≤ 10 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983754 (5 * i.val + j.val)) C := by
  refine ⟨witnessCircuit, witnessFan, witnessReadsBack, by decide, ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C →
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983754 (5 * i.val + j.val)) C →
    10 ≤ C.size := by
  intro C hfan _ hrep
  by_contra hlt
  have hle : C.size ≤ 9 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
  let raw : List (BitVec (5 * 5)) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec (5 * 5) := 0x19bbd4a
  let stock : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000]
  have checked : Lower (fullMask (5 * 5)) stock target.toNat 10 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s138Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  exact promiseLower raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel)
    ⟨C, hfan, hle, hrep⟩

end PEqualNP.Outside.V_meta_124050__k10_aux

open PEqualNP.Outside.V_meta_124050__k10_aux in
theorem PEqualNP.Outside.V_meta_124050__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983754 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983754 (5 * i.val + j.val)) C →
  10 ≤ C.size) := by
  exact ⟨upper, lower⟩
