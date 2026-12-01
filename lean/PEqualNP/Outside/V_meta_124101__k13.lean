import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/- Value unit L-meta-124101: the six-by-six table 617361569, one active row and one active column, needs exactly 13 AND/OR
gates of fan-in at most two (Monotone2, ReadsBack 12, Represents on the 36 promised inputs).
* At most 13: the circuit `circ` below, found by an exhaustive search for least AND/OR circuits on the 36 promised
  inputs and checked here on all of them by decide.
* At least 13: no AND/OR circuit of at most 12 gates is right on 24 chosen cells of the table (12 true slots, 12 false
  slots), by the AND/OR refutation engine of the merged file PEqualNP.Outside.L_meta_64185 by odinfree: every
  definition and theorem of that file from `unpack` to `repLowerOnRows` is reused verbatim under this namespace, with
  credit to its author. The per-table data (the cells, levels, memo and hints from `c0b0Stock` on) come from our own
  planner. -/

namespace PEqualNP.Outside.V_meta_124101__k13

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

def Dominates (mask target better worse : Nat) : Prop :=
  ∀ i, mask.testBit i = true →
    worse.testBit i = target.testBit i → better.testBit i = target.testBit i

def dominanceB (mask target better worse : Nat) : Bool :=
  (((worse ^^^ target) ^^^ mask) &&& (better ^^^ target) &&& mask) == 0

theorem dominanceB_spec {mask target better worse : Nat} :
    dominanceB mask target better worse = true ↔ Dominates mask target better worse := by
  rw [show dominanceB mask target better worse = true ↔
       (((worse ^^^ target) ^^^ mask) &&& (better ^^^ target) &&& mask) = 0 by simp [dominanceB]]
  constructor
  · intro hz i mi wi
    have bit := congrArg (fun n : Nat => n.testBit i) hz
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit] at bit
    cases ti : target.testBit i <;> cases bi : better.testBit i <;> simp_all
  · intro dom
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
    cases mi : mask.testBit i
    · simp
    cases wi : worse.testBit i <;> cases ti : target.testBit i <;>
      cases bi : better.testBit i <;> simp_all [Dominates]

theorem dominanceRefl (mask target word : Nat) : Dominates mask target word word :=
  fun _ _ h => h

theorem dominanceTrans {mask target a b c : Nat}
    (ab : Dominates mask target a b) (bc : Dominates mask target b c) :
    Dominates mask target a c :=
  fun i hi hc => ab i hi (bc i hi hc)

theorem dominanceBin {mask target a b c d : Nat} (op : Bool)
    (ac : Dominates mask target a c) (bd : Dominates mask target b d) :
    Dominates mask target (binWord op a b) (binWord op c d) := by
  intro i mi matchBit
  have h₁ := ac i mi
  have h₂ := bd i mi
  cases op <;> simp only [binWord, Bool.false_eq_true, ite_true, ite_false,
    Nat.testBit_and, Nat.testBit_or] at matchBit ⊢ <;>
    cases ht : target.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;>
    cases hc : c.testBit i <;> cases hd : d.testBit i <;> simp_all

theorem dominanceTarget {mask target word : Nat} (gw : Masked mask word)
    (gt : Masked mask target) (h : Dominates mask target word target) :
    word = target := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hm : mask.testBit i = true
  · exact h i hm rfl
  · have hw := congrArg (fun n : Nat => n.testBit i) gw
    have ht := congrArg (fun n : Nat => n.testBit i) gt
    simp_all [Nat.testBit_and]

def MonoGate (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)

def MonoBuilds (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => MonoGate mask bank w ∧ MonoBuilds mask (w :: bank) ws

def MonoLower (mask : Nat) (bank : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, MonoBuilds mask bank values →
    AvailableWord mask (values ++ bank) target → minimum ≤ values.length

def DomPool (mask target : Nat) (bank source : List Nat) : Prop :=
  ∀ w, AvailableWord mask source w →
    ∃ d, AvailableWord mask bank d ∧ Dominates mask target d w

theorem domPoolCons {mask target w d : Nat} {bank source : List Nat}
    (supply : DomPool mask target bank source)
    (av : AvailableWord mask bank d) (dom : Dominates mask target d w) :
    DomPool mask target bank (w :: source) := by
  intro v hv
  rcases hv with eq | eq | hv
  · subst v; exact ⟨0, Or.inl rfl, dominanceRefl mask target 0⟩
  · subst v; exact ⟨mask, Or.inr (Or.inl rfl), dominanceRefl mask target mask⟩
  · rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨d, av, dom⟩
    · exact supply _ (Or.inr (Or.inr hv))

theorem dominanceSkip {mask target w d : Nat} {bank : List Nat}
    (av : AvailableWord mask bank d) (dom : Dominates mask target d w) :
    DomPool mask target bank (w :: bank) :=
  domPoolCons (fun _ h => ⟨_, h, dominanceRefl mask target _⟩) av dom

def DomBuilds (mask target : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => MonoGate mask bank w ∧
    (∀ d, AvailableWord mask bank d → ¬ Dominates mask target d w) ∧
    DomBuilds mask target (w :: bank) ws

theorem normalizeDominance {mask target : Nat} (gt : Masked mask target)
    {original bank values : List Nat} (build : MonoBuilds mask original values)
    (supply : DomPool mask target bank original)
    (bounded : ∀ w ∈ bank, Masked mask w)
    (hit : AvailableWord mask (values ++ original) target) :
    ∃ normalized, normalized.length ≤ values.length ∧
      DomBuilds mask target bank normalized ∧ AvailableWord mask (normalized ++ bank) target := by
  classical
  induction values generalizing original bank with
  | nil =>
    obtain ⟨d, av, dominates⟩ := supply target hit
    have eq := dominanceTarget (maskedAvailable bounded av) gt dominates
    exact ⟨[], Nat.le_refl _, trivial, eq ▸ av⟩
  | cons w ws ih =>
    have hit' : AvailableWord mask (ws ++ w :: original) target := by
      simpa [AvailableWord, List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hit
    obtain ⟨a, b, ha, hb, gate⟩ := build.1
    obtain ⟨a', avA, domA⟩ := supply a ha
    obtain ⟨b', avB, domB⟩ := supply b hb
    have simulate (op : Bool) (wEq : w = binWord op a b) :
        ∃ normalized, normalized.length ≤ (w :: ws).length ∧
          DomBuilds mask target bank normalized ∧ AvailableWord mask (normalized ++ bank) target := by
      let v := binWord op a' b'
      have vd : Dominates mask target v w := wEq ▸ dominanceBin op domA domB
      have vg : MonoGate mask bank v := ⟨a', b', avA, avB, by cases op <;> simp [v, binWord]⟩
      by_cases redundant : ∃ d, AvailableWord mask bank d ∧ Dominates mask target d v
      · obtain ⟨d, av, dv⟩ := redundant
        obtain ⟨ys, len, good, out⟩ := ih build.2 (domPoolCons supply av (dominanceTrans dv vd)) bounded hit'
        exact ⟨ys, by simp only [List.length_cons]; omega, good, out⟩
      · have grow : DomPool mask target (v :: bank) original := by
          intro x hx
          obtain ⟨d, av, dx⟩ := supply x hx
          exact ⟨d, availableWeaken (fun _ hm => Or.inr (Or.inr (List.mem_cons_of_mem _ hm))) av, dx⟩
        have mb : ∀ x ∈ v :: bank, Masked mask x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact maskedGate bounded (Or.inr vg)
          · exact bounded _ hx
        obtain ⟨ys, len, good, out⟩ :=
          ih build.2 (domPoolCons grow (Or.inr (Or.inr List.mem_cons_self)) vd) mb hit'
        refine ⟨v :: ys, by simp [len], ⟨vg, fun d av dv => redundant ⟨d, av, dv⟩, good⟩, ?_⟩
        simpa [AvailableWord, List.mem_append, List.mem_cons, or_assoc, or_left_comm] using out
    rcases gate with h | h
    · exact simulate false h
    · exact simulate true h

def DominanceRule (enabled : Bool) (mask target : Nat) (stock : List Nat)
    (S : Finset Nat) (w : Nat) : Prop :=
  enabled = true → ∀ x, (x ∈ S ∨ AvailableWord mask stock x) → ¬ Dominates mask target x w

def MonoPlan (enabled : Bool) (mask target : Nat) (stock : List Nat) :
    Nat → Finset Nat → Prop
  | 0, S => S = {target} ∧ properWord mask target
  | k + 1, S => ∃ (U : Finset Nat) (a b : Nat) (op : Bool),
      S = insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord op a b ∉ S ∧ binWord op a b ∉ stock ∧ DominanceRule enabled mask target stock S (binWord op a b) ∧
      MonoPlan enabled mask target stock k (insert (binWord op a b) U)

theorem monoPlanLive {enabled : Bool} {stock : List Nat} {k : Nat} {S : Finset Nat}
    (run : MonoPlan enabled mask target stock k S) : LiveWord mask target k 0 S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := run
    exact LiveWord.stop hp
  | succ k ih =>
    obtain ⟨U, a, b, op, rfl, pa, pb, ab, fresh, _, _, tail⟩ := run
    exact LiveWord.binary pa pb ab fresh (ih tail)

def AdmissibleBuilds (enabled : Bool) (mask target : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => MonoGate mask bank w ∧
    (enabled = true → ∀ d, AvailableWord mask bank d → ¬ Dominates mask target d w) ∧
    AdmissibleBuilds enabled mask target (w :: bank) ws

theorem monoAdmissible {mask : Nat} {bank values : List Nat}
    (build : MonoBuilds mask bank values) : AdmissibleBuilds false mask target bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons w ws ih => exact ⟨build.1, by simp, ih build.2⟩

theorem domAdmissible {mask : Nat} {bank values : List Nat}
    (build : DomBuilds mask target bank values) : AdmissibleBuilds true mask target bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons w ws ih => exact ⟨build.1, fun _ => build.2.1, ih build.2.2⟩

theorem extractMonoPlan {enabled : Bool} {stock bank values : List Nat}
    (stockSub : ∀ w ∈ stock, w ∈ bank)
    (masked : ∀ w ∈ bank, Masked mask w)
    (build : AdmissibleBuilds enabled mask target bank values)
    (hit : AvailableWord mask (values ++ bank) target) (goal : properWord mask target) :
    ∃ k S, k ≤ values.length ∧ MonoPlan enabled mask target stock k S ∧ ∀ w ∈ S, w ∈ bank := by
  have mem := (hit.resolve_left goal.1).resolve_left goal.2
  induction values generalizing bank with
  | nil => exact ⟨0, {target}, Nat.zero_le _, ⟨rfl, goal⟩, by simpa using mem⟩
  | cons w ws ih =>
    have sub : ∀ v ∈ stock, v ∈ w :: bank := fun v hv => List.mem_cons_of_mem _ (stockSub v hv)
    have masked' : ∀ v ∈ w :: bank, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate masked (Or.inr build.1)
      · exact masked _ hv
    have mem' : target ∈ ws ++ w :: bank := by
      simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using mem
    obtain ⟨k, S, hk, plan, hs⟩ := ih sub masked' build.2.2 (Or.inr (Or.inr mem')) mem'
    have dropped (h : w ∉ S ∨ w ∈ bank) : ∀ v ∈ S, v ∈ bank := by
      intro v hv
      rcases List.mem_cons.mp (hs v hv) with rfl | hv'
      · exact h.resolve_left (fun hn => hn hv)
      · exact hv'
    by_cases used : w ∈ S
    swap
    · exact ⟨k, S, by simp only [List.length_cons]; omega, plan, dropped (Or.inl used)⟩
    by_cases old : w ∈ bank
    · exact ⟨k, S, by simp only [List.length_cons]; omega, plan, dropped (Or.inr old)⟩
    have proper := liveWordProper (monoPlanLive plan) w used
    have binary : binaryWitness mask bank w := by
      obtain ⟨a, b, ha, hb, h | h⟩ := build.1
      · rw [h]
        refine (classifyBinary masked false ha hb).resolve_left ?_
        intro hr
        exact ((hr.resolve_left (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using old)) (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using proper))
      · rw [h]
        refine (classifyBinary masked true ha hb).resolve_left ?_
        intro hr
        exact ((hr.resolve_left (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using old)) (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using proper))
    obtain ⟨op, a, b, ha, hb, pa, pb, ab, rfl⟩ := binary
    let v := binWord op a b
    let U := S.erase v
    have bankU : ∀ x ∈ U, x ∈ bank := by
      intro x hx
      obtain ⟨ne, hx⟩ := Finset.mem_erase.mp hx
      exact (List.mem_cons.mp (hs x hx)).resolve_left ne
    have bankNew : ∀ x ∈ insert a (insert b U), x ∈ bank := by simpa using And.intro ha (And.intro hb bankU)
    have rule : DominanceRule enabled mask target stock (insert a (insert b U)) v := by
      intro on d hd
      apply build.2.1 on d
      rcases hd with hd | hd
      · exact Or.inr (Or.inr (bankNew d hd))
      · exact availableWeaken (fun y hy => Or.inr (Or.inr (stockSub y hy))) hd
    refine ⟨k+1, _, by simp only [List.length_cons]; omega,
      ⟨U,a,b,op,rfl,pa,pb,ab,fun h => old (bankNew _ h),fun h => old (stockSub _ h),rule,?_⟩, bankNew⟩
    simpa [U, v, Finset.insert_erase used] using plan

theorem keepFilterEq {S U : Finset Nat} {a b : Nat} (ab : a ≠ b)
    (eq : S = insert a (insert b U)) :
    S.filter (fun x => (decide (a ∈ U) = true ∨ x ≠ a) ∧
      (decide (b ∈ U) = true ∨ x ≠ b)) = U := by
  ext x
  rw [Finset.mem_filter, eq]
  by_cases ha : x = a
  · subst x; simp [ab]
  by_cases hb : x = b
  · subst x; simp [ab.symm]
  simp [ha, hb]

theorem monoPlanWeaken {enabled : Bool} {stock : List Nat} {k : Nat} {S : Finset Nat}
    (h : MonoPlan enabled mask target stock k S) :
    MonoPlan false mask target stock k S := by
  induction k generalizing S with
  | zero => exact h
  | succ k ih =>
    obtain ⟨U,a,b,op,eq,pa,pb,ab,fresh,old,_,tail⟩ := h
    exact ⟨U,a,b,op,eq,pa,pb,ab,fresh,old,by simp [DominanceRule],ih tail⟩

theorem monoLowerWeaken {mask target minimum : Nat} {old new : List Nat}
    (lower : MonoLower mask old target minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    MonoLower mask new target minimum := by
  intro values build hit
  apply lower values
  · clear hit lower
    induction values generalizing new old with
    | nil => trivial
    | cons v vs ih =>
      obtain ⟨a,b,ha,hb,g⟩ := build.1
      refine ⟨⟨a,b,availableWeaken supply ha,availableWeaken supply hb,g⟩, ih ?_ build.2⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
  · apply availableWeaken _ hit
    intro w hw
    rcases List.mem_append.mp hw with hv | hn
    · exact Or.inr (Or.inr (List.mem_append_left _ hv))
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_append_right _ hx))) (supply _ hn)

namespace PackedRect

def domN (w d : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.land w 4095) (Nat.sub 16777215 d)) 0 &&
  Nat.beq (Nat.land (Nat.land d (Nat.sub 16777215 w)) 16773120) 0

def blk (m : Bool) (w d : ℕ) : Bool := cond m (domN w d) (Nat.beq w d)

def base10 : List ℕ :=
  [113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968]

def base12 : List ℕ := 0 :: 16777215 :: base10

theorem land_compl (w : ℕ) : w &&& (16777215 - w) = 0 := by
  rcases lt_or_ge w (2 ^ 24) with h | h
  · apply Nat.eq_of_testBit_eq
    intro i
    have e : 16777215 - w = 2 ^ 24 - (w + 1) := by omega
    rw [e, Nat.testBit_and, Nat.testBit_two_pow_sub_succ h]
    cases w.testBit i <;> simp
  · have e : 16777215 - w = 0 := by omega
    simp [e]

theorem domN_refl (w : ℕ) : domN w w = true := by
  have h := land_compl w
  have h1 : Nat.land (Nat.land w 4095) (Nat.sub 16777215 w) = 0 := by
    show (w &&& 4095) &&& (16777215 - w) = 0
    rw [Nat.and_right_comm, h]; simp
  have h2 : Nat.land (Nat.land w (Nat.sub 16777215 w)) 16773120 = 0 := by
    show (w &&& (16777215 - w)) &&& 16773120 = 0
    rw [h]; simp
  unfold domN
  rw [h1, h2]
  rfl

theorem blk_refl (m : Bool) (w : ℕ) : blk m w w = true := by
  cases m
  · simp [blk]
  · simp [blk, domN_refl]

def Reach (m : Bool) : Finset Nat → Nat → Prop
  | D, 0 => D = {4095}
  | D, k + 1 => D = {4095} ∨ ∃ (u v w : Nat) (ka kb : Bool),
    u ∈ D ∧ v ∈ D ∧ (w = u &&& v ∨ w = u ||| v) ∧
    (∀ d ∈ D, blk m w d = false) ∧ True ∧
    Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k

theorem Reach.ind {m : Bool} {P : ∀ D k, Reach m D k → Prop}
    (done : ∀ k, P {4095} k (by cases k <;> first | rfl | exact Or.inl rfl))
    (step : ∀ D k u v w (ka kb : Bool) (hu : u ∈ D) (hv : v ∈ D)
      (hw : w = u &&& v ∨ w = u ||| v) (hd : ∀ d ∈ D, blk m w d = false), True →
      (tail : Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k) →
      P (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k tail →
      P D (k + 1) (Or.inr ⟨u,v,w,ka,kb,hu,hv,hw,hd,trivial,tail⟩))
    {D k} (h : Reach m D k) : P D k h := by
  induction k generalizing D with
  | zero =>
    change D = {4095} at h
    subst D
    exact done 0
  | succ k ih =>
    rcases h with he | ⟨u, v, w, ka, kb, hu, hv, gate, hd, hb, tail⟩
    · subst D
      exact done (k + 1)
    · exact step D k u v w ka kb hu hv gate hd hb tail (ih tail)

theorem Reach.card {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) : D.card ≤ k + 1 := by
  induction h using Reach.ind with
  | done k => simp
  | step D k u v w ka kb hu hv hw hd hb _ ih =>
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hwF] at ih
    have hsub : D ⊆ insert u (insert v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) := by
      intro x hx
      by_cases h1 : x = u
      · simp [h1]
      by_cases h2 : x = v
      · simp [h2]
      simp [hx, h1, h2]
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_insert_le u (insert v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))))
    have h4 := Finset.card_insert_le v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    omega

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

theorem Reach.sep {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) (e i : ℕ) (he : e < 12)
    (hi : 12 ≤ i) : ∃ w ∈ D, w.testBit e = true ∧ w.testBit i = false := by
  induction h using Reach.ind with
  | done k =>
    refine ⟨4095, by simp, ?_, ?_⟩
    · rw [tb4095]; simpa using he
    · rw [tb4095]; simpa using hi
  | step D k u v w ka kb hu hv hw hd hb _ ih =>
    obtain ⟨x, hx, h1, h2⟩ := ih
    rcases Finset.mem_insert.mp hx with hxw | hx
    · subst hxw
      rcases hw with hw | hw
      · subst hw
        rw [Nat.testBit_and] at h1 h2
        cases hum : u.testBit i
        · exact ⟨u, hu, by simp_all, hum⟩
        · exact ⟨v, hv, by simp_all, by simp_all⟩
      · subst hw
        rw [Nat.testBit_or] at h1 h2
        cases hue : u.testBit e
        · exact ⟨v, hv, by simp_all, by simp_all⟩
        · exact ⟨u, hu, hue, by simp_all⟩
    · exact ⟨x, Finset.mem_of_mem_filter _ hx, h1, h2⟩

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

theorem sep_bit {m : Bool} {D : Finset ℕ} {k : ℕ} (hR : Reach m D k) (p : ℕ) (hp : p < 144) :
    ∃ x ∈ D, (rectW x).testBit p = true := by
  obtain ⟨x, hx, h1, h2⟩ := hR.sep (p / 12) (12 + p % 12) (by omega) (by omega)
  refine ⟨x, hx, ?_⟩
  have := rectW_tb x (p / 12) (p % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h1 h2
  rwa [Nat.div_add_mod] at this

def full : ℕ := 22300745198530623141535718272648361505980415

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

def covR (c : ℕ) : Bool := Nat.beq (Nat.land c full) full

theorem covR_of (c : ℕ) (h : ∀ p, p < 144 → c.testBit p = true) : covR c = true := by
  have e : Nat.land c full = full := by
    show c &&& full = full
    rw [full_eq]
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hp : p < 144
    · simp [hp, h p hp]
    · simp [hp]
  unfold covR
  rw [e]
  exact Nat.beq_refl _

def orR : List ℕ → ℕ
  | [] => 0
  | x :: l => Nat.lor (rectW x) (orR l)

theorem orR_tb (p : ℕ) : ∀ l : List ℕ, ∀ x ∈ l, (rectW x).testBit p = true →
    (orR l).testBit p = true := by
  intro l
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    intro x hx h
    show (rectW a ||| orR l).testBit p = true
    rw [Nat.testBit_or]
    rcases List.mem_cons.mp hx with hxa | hx
    · rw [← hxa, h]; rfl
    · rw [ih x hx h]; simp

theorem cover_sound {m : Bool} {l : List ℕ} {k : ℕ} (h : covR (orR l) = false) :
    ¬ Reach m l.toFinset k := by
  intro hR
  have : covR (orR l) = true := by
    apply covR_of
    intro p hp
    obtain ⟨x, hx, hb⟩ := sep_bit hR p hp
    exact orR_tb p l x (List.mem_toFinset.mp hx) hb
  rw [h] at this
  exact Bool.noConfusion this
def bor (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b true a
def band (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a
def bnot (a : Bool) : Bool := @Bool.rec (fun _ => Bool) true false a

theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl
theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl
theorem bnot_eq (a : Bool) : bnot a = !a := by cases a <;> rfl
def tb' (w e : ℕ) : Bool := bnot (Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb'_eq (w e : ℕ) : tb' w e = tb w e := by
  unfold tb' tb; rw [bnot_eq]

def rect' (x J n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0
    (fun e ih => Nat.lor (@Bool.rec (fun _ => ℕ) 0 (Nat.shiftLeft J (Nat.mul 12 e)) (tb' x e)) ih) n

theorem rect'_eq (x J n : ℕ) : rect' x J n = rect x J n := by
  induction n with
  | zero => rfl
  | succ e ih =>
    show Nat.lor (@Bool.rec (fun _ => ℕ) 0 (Nat.shiftLeft J (Nat.mul 12 e)) (tb' x e)) (rect' x J e) =
      Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)
    rw [ih, tb'_eq]
    cases tb x e <;> rfl

theorem rectTest (x J n q : Nat) (bounded : J < 4096) :
    (rect x J n).testBit q =
      (decide (q / 12 < n) && x.testBit (q / 12) && J.testBit (q % 12)) := by
  induction n with
  | zero => simp [rect]
  | succ n ih =>
    change ((cond (tb x n) (J <<< (12*n)) 0) ||| rect x J n).testBit q = _
    rw [Nat.testBit_or, ih, tb_eq]
    by_cases before : q / 12 < n
    · have start : ¬ 12*n ≤ q := by omega
      have next : q/12 < n+1 := by omega
      cases x.testBit n <;> simp [Nat.testBit_shiftLeft, start, before, next]
    by_cases lane : q / 12 = n
    · have start : 12*n ≤ q := by omega
      have off : q-12*n = q % 12 := by omega
      have next : q/12 < n+1 := by omega
      cases enabled : x.testBit n <;> simp [Nat.testBit_shiftLeft, start, off, before, next, lane, enabled]
    · have next : ¬ q/12 < n+1 := by omega
      have off : 12 ≤ q-12*n := by omega
      have beyond : J.testBit (q-12*n) = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le bounded (Nat.pow_le_pow_right (by decide : 0 < 2) off)
      cases x.testBit n <;> simp [Nat.testBit_shiftLeft, before, next, beyond]

def rectScan (p : Nat → Bool) : Nat → Nat → Bool :=
  Nat.rec p (fun k prev s => prev s && prev (s + 2^k))

theorem rectScanAt {p : Nat → Bool} {k s i : Nat}
    (h : rectScan p k s = true) (lo : s ≤ i) (hi : i < s + 2^k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have eq : i = s := by omega
    simpa [eq, rectScan] using h
  | succ k ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    by_cases half : i < s + 2^k
    · exact ih left lo half
    · apply ih right (by omega)
      rw [Nat.pow_succ] at hi
      omega

def rectRowMask (p : Nat) : Nat :=
  let table := 0xfffffffffffffffffffff000ffffff000fffffffff000000fff000fffffffff000fff000fff000000ffffff000000000000fffffffff000ffffff000000fff000fff000fff000000000000ffffff000000fff000000000000fff000000000000
  (unpack table 48 (p &&& 15)) |||
    ((unpack table 48 ((p >>> 4) &&& 15)) <<< 48) |||
    ((unpack table 48 ((p >>> 8) &&& 15)) <<< 96)

def rectRepeat (J : Nat) : Nat := J * 0x1001001001001001001001001001001001

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rectArithmeticCheck :
    rectScan (fun v => Nat.beq (rectRowMask v) (rect' v 4095 12) &&
      Nat.beq (rectRepeat v) (rect' 4095 v 12)) 12 0 = true := by
  decide +kernel

theorem rectArithmeticAt {i : Nat} (h : i < 4096) :
    rectRowMask i = rect i 4095 12 ∧ rectRepeat i = rect 4095 i 12 := by
  have line := rectScanAt rectArithmeticCheck (i := i) (Nat.zero_le _) (by simpa using h)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp line
  exact ⟨(Nat.beq_eq.mp a).trans (rect'_eq ..), (Nat.beq_eq.mp b).trans (rect'_eq ..)⟩

def rectW' (x : Nat) : Nat :=
  let J := (x >>> 12) ^^^ 4095
  if Nat.blt J 4096 then rectRowMask (x % 4096) &&& rectRepeat J
  else rect' x J 12

theorem rectW'_eq (x : Nat) : rectW' x = rectW x := by
  unfold rectW' rectW
  let J := (x >>> 12) ^^^ 4095
  change (if Nat.blt J 4096 then rectRowMask (x % 4096) &&& rectRepeat J
    else rect' x J 12) = rect x J 12
  split
  · next good =>
    have small := Nat.blt_eq.mp good
    have modSmall : x % 4096 < 4096 := Nat.mod_lt _ (by decide)
    rw [(rectArithmeticAt modSmall).1, (rectArithmeticAt small).2]
    apply Nat.eq_of_testBit_eq
    intro q
    rw [Nat.testBit_and, rectTest _ _ _ _ (by decide), rectTest _ _ _ _ small,
      rectTest _ _ _ _ small, tb4095, tb4095]
    change (_ && (x % 2^12).testBit (q/12) && _ && _) = _
    rw [Nat.testBit_mod_two_pow]
    have modLt : q % 12 < 12 := Nat.mod_lt _ (by decide)
    simp only [modLt, decide_true, Bool.and_true]
    cases decide (q/12 < 12) <;> rfl
  · exact rect'_eq ..

theorem ite_p {c : Prop} [Decidable c] (a b : ℕ) (h : c) : (if c then a else b) = a := by
  split
  · rfl
  · contradiction

theorem ite_n {c : Prop} [Decidable c] (a b : ℕ) (h : ¬ c) : (if c then a else b) = b := by
  split
  · contradiction
  · rfl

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

theorem kw_step (D D' : Finset ℕ) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, e < 12 → 12 ≤ i →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, e < 12 → 12 ≤ i →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, e < 12 → 12 ≤ i → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_p _ _ (h)]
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
    · rw [ite_n _ _ (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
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
        rw [ite_p _ _ (h3), ite_p _ _ (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_n _ _ (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_n _ _ (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_n _ _ h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_n _ _ h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_n _ _ (h3n)]
        exact h3

theorem size_lb2 (D : Finset ℕ) (u v : ℕ) (ka kb : Bool) :
    D.card ≤ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card +
      (cond ka 0 1 + cond kb 0 1) := by
  have hsub : D ⊆ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ∪
      ((cond ka ∅ {u}) ∪ (cond kb ∅ {v})) := by
    intro x hx
    by_cases h1 : x = u <;> by_cases h2 : x = v <;> cases ka <;> cases kb <;> simp_all
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    ((cond ka ∅ {u}) ∪ (cond kb ∅ {v}))
  have h3 := Finset.card_union_le (cond ka (∅ : Finset ℕ) {u}) (cond kb ∅ {v})
  have h4 : (cond ka (∅ : Finset ℕ) {u}).card = cond ka 0 1 := by cases ka <;> simp
  have h5 : (cond kb (∅ : Finset ℕ) {v}).card = cond kb 0 1 := by cases kb <;> simp
  omega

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

theorem Reach.kw {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) (ht : D.card = k + 1) :
    ∃ f : ℕ → ℕ → ℕ,
      (∀ e i, e < 12 → 12 ≤ i →
        f e i ∈ D ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
      (∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → f e i = f e' i' → f e i' = f e i) := by
  induction h using Reach.ind with
  | done k =>
    refine ⟨fun _ _ => 4095, ?_, ?_⟩
    · intro e i he hi
      refine ⟨by simp, ?_, ?_⟩
      · rw [tb4095]; simpa using he
      · rw [tb4095]; simpa using hi
    · intros; rfl
  | step D k u v w ka kb hu hv hw hd hb hR ih =>
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwu : w ≠ u := fun h => hwD (h ▸ hu)
    have hwv : w ≠ v := fun h => hwD (h ▸ hv)
    have huv : u ≠ v := by
      rintro rfl
      rcases hw with hw | hw
      · rw [Nat.and_self] at hw; exact hwu hw
      · rw [Nat.or_self] at hw; exact hwu hw
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    have hkk : ka = false ∧ kb = false := by
      have h1 := hR.card
      rw [Finset.card_insert_of_notMem hwF] at h1
      have h2 := size_lb2 D u v ka kb
      generalize (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card = c at h1 h2
      cases ka <;> cases kb
      · exact ⟨rfl, rfl⟩
      · exfalso
        have h2' : D.card ≤ c + (1 + 0) := h2
        omega
      · exfalso
        have h2' : D.card ≤ c + (0 + 1) := h2
        omega
      · exfalso
        have h2' : D.card ≤ c + (0 + 0) := h2
        omega
    obtain ⟨rfl, rfl⟩ := hkk
    have h1 := hR.card
    rw [Finset.card_insert_of_notMem hwF] at h1
    have h2 : D.card ≤ (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))).card + (1 + 1) :=
      size_lb2 D u v false false
    have hc : (insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v)))).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hwF]; omega
    obtain ⟨f, hf, hr⟩ := ih hc
    have huD : u ∉ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwu h.symm
      · have := (Finset.mem_filter.mp h).2.1
        simp at this
    have hvD : v ∉ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwv h.symm
      · have := (Finset.mem_filter.mp h).2.2
        simp at this
    have hsub : ∀ x ∈ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))), x ≠ w → x ∈ D := by
      intro x hx hxw
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxw
      · exact Finset.mem_of_mem_filter _ h
    rcases hw with rfl | rfl
    · exact kw_step D _ u v (u &&& v) (fun _ i => !(u.testBit i)) f hu hv huv huD hvD hsub hf hr
        (fun e i h1 h2 h3 => and_cu u v e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv u v e i h1 h2 h3)
        (fun e i e' i' h => h.symm)
    · exact kw_step D _ u v (u ||| v) (fun e _ => u.testBit e) f hu hv huv huD hvD hsub hf hr
        (fun e i h1 h2 h3 => or_cu u v e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv u v e i h1 h2 h3)
        (fun e i e' i' _ => rfl)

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

theorem orL_tb' (q : ℕ) : ∀ as : List ℕ, ∀ a ∈ as, a.testBit q = true →
    (orL as).testBit q = true := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons b l ih =>
    intro a ha h
    show (Nat.lor b (orL l)).testBit q = true
    rw [tb_lor]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [h]; rfl
    · rw [ih a ha h]; simp

theorem Part.covR {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    covR (orL (zs.map Prod.snd)) = true := by
  apply covR_of
  intro q hq
  obtain ⟨z, hz, hzq⟩ := hP.cov q hq
  exact orL_tb' q _ z.2 (List.mem_map.mpr ⟨z, hz, rfl⟩) (hP.sub z hz q hzq)

theorem part_of_reach {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hR : Reach m l.toFinset k) :
    ∃ zs : List ((ℕ → Prop) × ℕ), zs.map Prod.snd = l.map rectW ∧ Part zs := by
  have hc : l.toFinset.card = k + 1 := by rw [List.toFinset_card_of_nodup hnd, hlen]
  obtain ⟨f, hf, hr⟩ := hR.kw hc
  refine ⟨l.map (fun w => ((fun q => q < 144 ∧ f (q / 12) (12 + q % 12) = w), rectW w)), ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      intro e i e' i' he hi he' hi' h1 h2
      have h1' : f ((12 * e + i) / 12) (12 + (12 * e + i) % 12) = w := h1.2
      have h2' : f ((12 * e' + i') / 12) (12 + (12 * e' + i') % 12) = w := h2.2
      have e1 : (12 * e + i) / 12 = e := by omega
      have e2 : (12 * e + i) % 12 = i := by omega
      have e3 : (12 * e' + i') / 12 = e' := by omega
      have e4 : (12 * e' + i') % 12 = i' := by omega
      have e5 : (12 * e + i') / 12 = e := by omega
      have e6 : (12 * e + i') % 12 = i' := by omega
      rw [e1, e2] at h1'
      rw [e3, e4] at h2'
      show 12 * e + i' < 144 ∧ f ((12 * e + i') / 12) (12 + (12 * e + i') % 12) = w
      rw [e5, e6]
      exact ⟨by omega, (hr e (12 + i) e' (12 + i') he he' (by omega) (by omega)
        (h1'.trans h2'.symm)).trans h1'⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) hnd
    · intro q hq
      have h := (hf (q / 12) (12 + q % 12) (by omega) (by omega)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp h, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      have hq1 : q < 144 := hq.1
      have hq2 : f (q / 12) (12 + q % 12) = w := hq.2
      have h := hf (q / 12) (12 + q % 12) (by omega) (by omega)
      rw [hq2] at h
      have h3 := rectW_tb w (q / 12) (q % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h.2.1 h.2.2
      rwa [Nat.div_add_mod] at h3

theorem rectOK1_sound {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hR : Reach m l.toFinset k) : rectOK1 l = true := by
  obtain ⟨zs, he, hP⟩ := part_of_reach hnd hlen hR
  unfold rectOK1
  rw [← he]
  exact avOK1_sound hP

def rectP1 (l : List ℕ) (k : ℕ) : Bool := !(Nat.beq l.length (Nat.succ k)) || rectOK1 l
def tw' (l : List ℕ) : ℕ → ℕ → ℕ :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ) (fun _ t => t)
    (fun a _ ih o t => ih (Nat.lor o a) (Nat.lor t (Nat.land o a))) l

theorem tw'_eq (l : List ℕ) : ∀ o t : ℕ, tw' l o t = tw l o t := by
  induction l with
  | nil => intro o t; rfl
  | cons a l ih =>
    intro o t
    show tw' l (Nat.lor o a) (Nat.lor t (Nat.land o a)) = tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))
    exact ih _ _

def hullsOK' (t : ℕ) (l : List ℕ) : ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → Bool) (fun _ => true)
    (fun a _ ih acc => (fun h => band (Nat.beq (Nat.land h a) h)
      (band (Nat.beq (Nat.land acc h) 0) (ih (Nat.lor acc h)))) (priv t a)) l

theorem hullsOK'_eq (t : ℕ) (l : List ℕ) : ∀ acc : ℕ, hullsOK' t l acc = hullsOK t l acc := by
  induction l with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    show band (Nat.beq (Nat.land (priv t a) a) (priv t a))
      (band (Nat.beq (Nat.land acc (priv t a)) 0) (hullsOK' t l (Nat.lor acc (priv t a)))) =
      (Nat.beq (Nat.land (priv t a) a) (priv t a) &&
        (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a))))
    rw [ih, band_eq, band_eq]

def mapW' (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih => rectW' x :: ih) l

theorem mapW'_eq (l : List ℕ) : mapW' l = l.map rectW := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show rectW' x :: mapW' l = rectW x :: l.map rectW
    rw [ih, rectW'_eq]
def Pc (x e i : ℕ) : Prop := x.testBit e = true ∧ x.testBit i = false

def IsRect2 (S : ℕ → ℕ → Prop) : Prop := ∀ e i e' i' : ℕ, S e i → S e' i' → S e i'

theorem pc_rect (x : ℕ) : IsRect2 (Pc x) := fun _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩

def KS (D : Finset ℕ) (j : ℕ) (f : ℕ → ℕ → ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ)
    (Pi : ℕ → ℕ → ℕ → Prop) : Prop :=
  (∀ e i, e < 12 → 12 ≤ i → f e i ∈ D ∧ env (f e i) e i) ∧
  (∀ x ∈ D, IsRect2 (env x)) ∧
  (∀ x ∈ D, ∀ e i, env x e i → Pc x e i) ∧
  (∀ x ∈ D, ∀ y ∈ D, x ≠ y → c x = c y → ∀ e i, env x e i → env y e i → False) ∧
  (∀ x ∈ D, 1 ≤ c x → ∀ e i, env x e i → Pi (c x) e i) ∧
  (∀ n, IsRect2 (Pi n)) ∧
  (∀ n e i, 1 ≤ n → Pi n e i → ∃ y ∈ D, 1 ≤ c y ∧ c y ≤ n ∧ Pc y e i) ∧
  (∀ x ∈ D, c x ≤ j)

theorem KS.own {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ e i, e < 12 → 12 ≤ i → f e i ∈ D ∧ env (f e i) e i := h.1

theorem KS.envR {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, IsRect2 (env x) := h.2.1

theorem KS.envP {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, ∀ e i, env x e i → Pc x e i := h.2.2.1

theorem KS.s1 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, ∀ y ∈ D, x ≠ y → c x = c y → ∀ e i, env x e i → env y e i → False := h.2.2.2.1

theorem KS.s2 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, 1 ≤ c x → ∀ e i, env x e i → Pi (c x) e i := h.2.2.2.2.1

theorem KS.piR {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ n, IsRect2 (Pi n) := h.2.2.2.2.2.1

theorem KS.s3 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ n e i, 1 ≤ n → Pi n e i → ∃ y ∈ D, 1 ≤ c y ∧ c y ≤ n ∧ Pc y e i := h.2.2.2.2.2.2.1

theorem KS.lab {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, c x ≤ j := h.2.2.2.2.2.2.2

theorem ks_done : KS {4095} 0 (fun _ _ => 4095) (fun _ e i => Pc 4095 e i) (fun _ => 0)
    (fun _ _ _ => False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    refine ⟨by simp, ?_, ?_⟩
    · rw [tb4095]; simpa using he
    · rw [tb4095]; simpa using hi
  · intro x _; exact pc_rect 4095
  · intro x hx e i h
    rw [Finset.mem_singleton.mp hx]; exact h
  · intro x hx y hy hxy
    exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy
  · intro x _ h; simp at h
  · intro n e i e' i' h; exact h.elim
  · intro n e i _ h; exact h.elim
  · intro x _; exact le_rfl

def shiftL (c : ℕ → ℕ) (x y : ℕ) : ℕ := if y = x then 1 else if c y = 0 then 0 else c y + 1

theorem shiftL_self (c : ℕ → ℕ) (x : ℕ) : shiftL c x x = 1 := by
  unfold shiftL; exact ite_p _ _ rfl

theorem shiftL_ne (c : ℕ → ℕ) (x y : ℕ) (h : y ≠ x) :
    (c y = 0 ∧ shiftL c x y = 0) ∨ (1 ≤ c y ∧ shiftL c x y = c y + 1) := by
  unfold shiftL
  rw [ite_n _ _ h]
  by_cases h0 : c y = 0
  · rw [ite_p _ _ h0]; exact Or.inl ⟨h0, rfl⟩
  · rw [ite_n _ _ h0]; exact Or.inr ⟨by omega, rfl⟩

theorem KS.promote {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) (x : ℕ) (hxD : x ∈ D) :
    KS D (j + 1) f (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x)
      (fun n e i => (n = 1 ∧ Pc x e i) ∨ (2 ≤ n ∧ Pi (n - 1) e i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2⟩ := h.own e i he hi
    refine ⟨h1, ?_⟩
    by_cases hx : f e i = x
    · exact Or.inl ⟨hx, hx ▸ h.envP _ h1 e i h2⟩
    · exact Or.inr ⟨hx, h2⟩
  · intro y hy e i e' i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2⟩
    · exact Or.inl ⟨hx, pc_rect x e i e' i' h1 h2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · exact Or.inr ⟨hx, h.envR y hy e i e' i' h1 h2⟩
  · intro y hy e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx]; exact h1
    · exact h.envP y hy e i h1
  · intro y hy z hz hyz hc e i h1 h2
    by_cases hyx : y = x
    · have hzx : z ≠ x := fun hh => hyz (hyx.trans hh.symm)
      rw [hyx, shiftL_self] at hc
      rcases shiftL_ne c x z hzx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
    · by_cases hzx : z = x
      · rw [hzx, shiftL_self] at hc
        rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
      · have hcc : c y = c z := by
          rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;>
            rcases shiftL_ne c x z hzx with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
        rcases h1 with ⟨hx, _⟩ | ⟨_, h1⟩
        · exact hyx hx
        · rcases h2 with ⟨hx, _⟩ | ⟨_, h2⟩
          · exact hzx hx
          · exact h.s1 y hy z hz hyz hcc e i h1 h2
  · intro y hy hc e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx, shiftL_self]; exact Or.inl ⟨rfl, h1⟩
    · rcases shiftL_ne c x y hx with ⟨_, h3⟩ | ⟨h4, h3⟩
      · omega
      · rw [h3]
        refine Or.inr ⟨by omega, ?_⟩
        rw [Nat.add_sub_cancel]
        exact h.s2 y hy h4 e i h1
  · intro n e i e' i' h1 h2
    rcases h1 with ⟨hn, h1⟩ | ⟨hn, h1⟩ <;> rcases h2 with ⟨hn', h2⟩ | ⟨hn', h2⟩
    · exact Or.inl ⟨hn, pc_rect x e i e' i' h1 h2⟩
    · omega
    · omega
    · exact Or.inr ⟨hn, h.piR _ e i e' i' h1 h2⟩
  · intro n e i hn h1
    rcases h1 with ⟨hn1, h1⟩ | ⟨hn2, h1⟩
    · exact ⟨x, hxD, by rw [shiftL_self], by rw [shiftL_self]; omega, h1⟩
    · obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 (n - 1) e i (by omega) h1
      by_cases hyx : y = x
      · exact ⟨y, hy, by rw [hyx, shiftL_self], by rw [hyx, shiftL_self]; omega, h5⟩
      · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩
        · omega
        · exact ⟨y, hy, by omega, by omega, h5⟩
  · intro y hy
    have := h.lab y hy
    by_cases hyx : y = x
    · rw [hyx, shiftL_self]; omega
    · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega

def Prom (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x : ℕ) : Prop :=
  (∀ e i, Pc x e i → env x e i) ∧ 1 ≤ c x ∧ (1 ≤ c w → c x ≤ c w)

theorem prom_self (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x : ℕ) :
    Prom (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x) w x := by
  refine ⟨fun e i h => Or.inl ⟨rfl, h⟩, by rw [shiftL_self], fun h => by rw [shiftL_self]; exact h⟩

theorem prom_other (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x y : ℕ) (hyx : y ≠ x) (hwx : w ≠ x)
    (h : Prom env c w y) :
    Prom (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x) w y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun e i hp => Or.inr ⟨hyx, h1 e i hp⟩, ?_, ?_⟩
  · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega
  · intro hw
    rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;>
      rcases shiftL_ne c x w hwx with ⟨_, h7⟩ | ⟨_, h7⟩ <;> omega

theorem ks_prom {D' : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (hK : KS D' j f env c Pi) (u v w : ℕ) (_huw : u ≠ w) (hvw : v ≠ w)
    (huv : u ≠ v) (ka kb : Bool) (hua : u ∈ D' ↔ ka = true) (hvb : v ∈ D' ↔ kb = true) :
    ∃ (j2 : ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ) (Pi2 : ℕ → ℕ → ℕ → Prop),
      KS D' j2 f env2 c2 Pi2 ∧ j2 = j + (cond ka 1 0 + cond kb 1 0) ∧
      (u ∈ D' → Prom env2 c2 w u) ∧ (v ∈ D' → Prom env2 c2 w v) := by
  cases ka <;> cases kb
  · exact ⟨j, env, c, Pi, hK, rfl, fun h => Bool.noConfusion (hua.mp h),
      fun h => Bool.noConfusion (hvb.mp h)⟩
  · exact ⟨_, _, _, _, hK.promote v (hvb.mpr rfl), rfl, fun h => Bool.noConfusion (hua.mp h),
      fun _ => prom_self env c w v⟩
  · exact ⟨_, _, _, _, hK.promote u (hua.mpr rfl), rfl, fun _ => prom_self env c w u,
      fun h => Bool.noConfusion (hvb.mp h)⟩
  · exact ⟨_, _, _, _, (hK.promote u (hua.mpr rfl)).promote v (hvb.mpr rfl), rfl,
      fun _ => prom_other _ _ w v u huv (Ne.symm hvw) (prom_self env c w u),
      fun _ => prom_self _ _ w v⟩

theorem KS.step {D D' : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D' j f env c Pi) (u v w : ℕ) (hu : u ∈ D) (hv : v ∈ D)
    (huv : u ≠ v) (hwD : w ∉ D) (hw : w ∈ D') (hD' : ∀ x ∈ D', x ≠ w → x ∈ D)
    (cc : ℕ → ℕ → Bool)
    (hcu : ∀ e i, Pc w e i → cc e i = true → Pc u e i)
    (hcv : ∀ e i, Pc w e i → cc e i = false → Pc v e i)
    (hcr : ∀ (b : Bool) (e i e' i' : ℕ), cc e i = b → cc e' i' = b → cc e i' = b)
    (hku : u ∈ D' → Prom env c w u) (hkv : v ∈ D' → Prom env c w v) :
    ∃ (f2 : ℕ → ℕ → ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ), KS D j f2 env2 c2 Pi := by
  have hc2a : ∀ x, x ∈ D' → (if x ∈ D' then c x else c w) = c x := fun x hx => ite_p _ _ hx
  have hc2b : ∀ x, x ∉ D' → (if x ∈ D' then c x else c w) = c w := fun x hx => ite_n _ _ hx
  refine ⟨fun e i => if f e i = w then cond (cc e i) u v else f e i,
    fun x e i => (x ∈ D' ∧ env x e i) ∨
      (x ∉ D' ∧ env w e i ∧ ((x = u ∧ cc e i = true) ∨ (x = v ∧ cc e i = false))),
    fun x => if x ∈ D' then c x else c w, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2⟩ := h.own e i he hi
    show (if f e i = w then cond (cc e i) u v else f e i) ∈ D ∧
      (((if f e i = w then cond (cc e i) u v else f e i) ∈ D' ∧
        env (if f e i = w then cond (cc e i) u v else f e i) e i) ∨
      ((if f e i = w then cond (cc e i) u v else f e i) ∉ D' ∧ env w e i ∧
        (((if f e i = w then cond (cc e i) u v else f e i) = u ∧ cc e i = true) ∨
         ((if f e i = w then cond (cc e i) u v else f e i) = v ∧ cc e i = false))))
    by_cases hfw : f e i = w
    · rw [ite_p _ _ hfw]
      rw [hfw] at h2
      have hpw := h.envP w hw e i h2
      cases hcc : cc e i
      · refine ⟨hv, ?_⟩
        by_cases hvD : v ∈ D'
        · exact Or.inl ⟨hvD, (hkv hvD).1 e i (hcv e i hpw hcc)⟩
        · exact Or.inr ⟨hvD, h2, Or.inr ⟨rfl, rfl⟩⟩
      · refine ⟨hu, ?_⟩
        by_cases huD : u ∈ D'
        · exact Or.inl ⟨huD, (hku huD).1 e i (hcu e i hpw hcc)⟩
        · exact Or.inr ⟨huD, h2, Or.inl ⟨rfl, rfl⟩⟩
    · rw [ite_n _ _ hfw]
      exact ⟨hD' _ h1 hfw, Or.inl ⟨h1, h2⟩⟩
  · intro x _ e i e' i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1, h1c⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2, h2c⟩
    · exact Or.inl ⟨hx, h.envR x hx e i e' i' h1 h2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · refine Or.inr ⟨hx, h.envR w hw e i e' i' h1 h2, ?_⟩
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hxu', hc2⟩ | ⟨hxv', hc2⟩
      · exact Or.inl ⟨hxu, hcr true e i e' i' hc1 hc2⟩
      · exact absurd (hxu.symm.trans hxv') huv
      · exact absurd (hxu'.symm.trans hxv) huv
      · exact Or.inr ⟨hxv, hcr false e i e' i' hc1 hc2⟩
  · intro x _ e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨_, h1, h1c⟩
    · exact h.envP x hx e i h1
    · have hpw := h.envP w hw e i h1
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩
      · rw [hxu]; exact hcu e i hpw hc1
      · rw [hxv]; exact hcv e i hpw hc1
  · intro x hx y hy hxy hc e i h1 h2
    have hxw : x ≠ w := fun hh => hwD (hh ▸ hx)
    have hyw : y ≠ w := fun hh => hwD (hh ▸ hy)
    have hc' : (if x ∈ D' then c x else c w) = (if y ∈ D' then c y else c w) := hc
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, h1c⟩ <;> rcases h2 with ⟨hy', h2⟩ | ⟨hy', h2, h2c⟩
    · rw [hc2a x hx', hc2a y hy'] at hc'
      exact h.s1 x hx' y hy' hxy hc' e i h1 h2
    · rw [hc2a x hx', hc2b y hy'] at hc'
      exact h.s1 x hx' w hw hxw hc' e i h1 h2
    · rw [hc2b x hx', hc2a y hy'] at hc'
      exact h.s1 w hw y hy' (Ne.symm hyw) hc' e i h1 h2
    · rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hyu, hc2⟩ | ⟨hyv, hc2⟩
      · exact hxy (hxu.trans hyu.symm)
      · rw [hc1] at hc2; exact Bool.noConfusion hc2
      · rw [hc1] at hc2; exact Bool.noConfusion hc2
      · exact hxy (hxv.trans hyv.symm)
  · intro x _ hc e i h1
    have hc' : 1 ≤ (if x ∈ D' then c x else c w) := hc
    show Pi (if x ∈ D' then c x else c w) e i
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, _⟩
    · rw [hc2a x hx'] at hc' ⊢
      exact h.s2 x hx' hc' e i h1
    · rw [hc2b x hx'] at hc' ⊢
      exact h.s2 w hw hc' e i h1
  · exact h.piR
  · intro n e i hn h1
    obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n e i hn h1
    show ∃ y ∈ D, 1 ≤ (if y ∈ D' then c y else c w) ∧ (if y ∈ D' then c y else c w) ≤ n ∧ Pc y e i
    by_cases hyw : y = w
    · rw [hyw] at h3 h4 h5
      cases hcc : cc e i
      · refine ⟨v, hv, ?_, ?_, hcv e i h5 hcc⟩
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]; exact (hkv hvD).2.1
          · rw [hc2b v hvD]; exact h3
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]; exact le_trans ((hkv hvD).2.2 h3) h4
          · rw [hc2b v hvD]; exact h4
      · refine ⟨u, hu, ?_, ?_, hcu e i h5 hcc⟩
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]; exact (hku huD).2.1
          · rw [hc2b u huD]; exact h3
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]; exact le_trans ((hku huD).2.2 h3) h4
          · rw [hc2b u huD]; exact h4
    · exact ⟨y, hD' y hy hyw, by rw [hc2a y hy]; exact h3, by rw [hc2a y hy]; exact h4, h5⟩
  · intro x _
    show (if x ∈ D' then c x else c w) ≤ j
    by_cases hx' : x ∈ D'
    · rw [hc2a x hx']; exact h.lab x hx'
    · rw [hc2b x hx']; exact h.lab w hw

theorem cond_sum (b : Bool) : (cond b 1 0 : ℕ) + cond b 0 1 = 1 := by cases b <;> rfl

theorem Reach.ks {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) :
    ∃ (j : ℕ) (f : ℕ → ℕ → ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (Pi : ℕ → ℕ → ℕ → Prop),
      KS D j f env c Pi ∧ j + D.card ≤ k + 1 := by
  induction h using Reach.ind with
  | done k => exact ⟨0, _, _, _, _, ks_done, by simp⟩
  | step D k u v w ka kb hu hv hw hd hb hR ih =>
    obtain ⟨j, f, env, c, Pi, hK, hj⟩ := ih
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwu : w ≠ u := fun h => hwD (h ▸ hu)
    have hwv : w ≠ v := fun h => hwD (h ▸ hv)
    have huv : u ≠ v := by
      rintro rfl
      rcases hw with hw | hw
      · rw [Nat.and_self] at hw; exact hwu hw
      · rw [Nat.or_self] at hw; exact hwu hw
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hwF] at hj
    have hsz := size_lb2 D u v ka kb
    generalize (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card = size at hj hsz
    have hua : u ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ↔
        ka = true := by
      rw [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨_, h, _⟩)
        · exact absurd h.symm hwu
        · exact h.resolve_right (fun hh => hh rfl)
      · intro h
        exact Or.inr ⟨hu, Or.inl h, Or.inr huv⟩
    have hvb : v ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ↔
        kb = true := by
      rw [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨_, _, h⟩)
        · exact absurd h.symm hwv
        · exact h.resolve_right (fun hh => hh rfl)
      · intro h
        exact Or.inr ⟨hv, Or.inr (Ne.symm huv), Or.inl h⟩
    obtain ⟨j2, env2, c2, Pi2, hK2, hj2, hpu, hpv⟩ :=
      ks_prom hK u v w (Ne.symm hwu) (Ne.symm hwv) huv ka kb hua hvb
    have hD' : ∀ x ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))),
        x ≠ w → x ∈ D := by
      intro x hx hxw
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxw
      · exact Finset.mem_of_mem_filter _ h
    have hfin : ∃ (f2 : ℕ → ℕ → ℕ) (env3 : ℕ → ℕ → ℕ → Prop) (c3 : ℕ → ℕ),
        KS D j2 f2 env3 c3 Pi2 := by
      rcases hw with rfl | rfl
      · exact hK2.step u v (u &&& v) hu hv huv hwD (Finset.mem_insert_self _ _) hD'
          (fun _ i => !(u.testBit i))
          (fun e i h1 h3 => and_cu u v e i h1.1 h1.2 h3)
          (fun e i h1 h3 => and_cv u v e i h1.1 h1.2 h3)
          (fun b e i e' i' _ h2 => h2) hpu hpv
      · exact hK2.step u v (u ||| v) hu hv huv hwD (Finset.mem_insert_self _ _) hD'
          (fun e _ => u.testBit e)
          (fun e i h1 h3 => or_cu u v e i h1.1 h1.2 h3)
          (fun e i h1 h3 => or_cv u v e i h1.1 h1.2 h3)
          (fun b e i e' i' h1 _ => h1) hpu hpv
    obtain ⟨f2, env3, c3, hK3⟩ := hfin
    refine ⟨j2, f2, env3, c3, Pi2, hK3, ?_⟩
    have e1 := cond_sum ka
    have e2 := cond_sum kb
    omega

def MS (l : List ℕ) (j : ℕ) (Env : ℕ → ℕ → Prop) (c : ℕ → ℕ) (PiM : ℕ → ℕ → Prop) : Prop :=
  (∀ q, q < 144 → ∃ x ∈ l, Env x q) ∧
  (∀ x ∈ l, IsRect (Env x)) ∧
  (∀ x ∈ l, ∀ q, Env x q → q < 144 ∧ (rectW x).testBit q = true) ∧
  (∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y → ∀ q, Env x q → Env y q → False) ∧
  (∀ x ∈ l, 1 ≤ c x → ∀ q, Env x q → PiM (c x) q) ∧
  (∀ n, IsRect (PiM n)) ∧
  (∀ n q, 1 ≤ n → PiM n q → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ n ∧ (rectW y).testBit q = true) ∧
  (∀ x ∈ l, c x ≤ j)

theorem MS.own {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ q, q < 144 → ∃ x ∈ l, Env x q := h.1

theorem MS.envR {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, IsRect (Env x) := h.2.1

theorem MS.envB {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, ∀ q, Env x q → q < 144 ∧ (rectW x).testBit q = true := h.2.2.1

theorem MS.s1 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y → ∀ q, Env x q → Env y q → False := h.2.2.2.1

theorem MS.s2 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, 1 ≤ c x → ∀ q, Env x q → PiM (c x) q := h.2.2.2.2.1

theorem MS.piR {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ n, IsRect (PiM n) := h.2.2.2.2.2.1

theorem MS.s3 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ n q, 1 ≤ n → PiM n q → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ n ∧ (rectW y).testBit q = true := h.2.2.2.2.2.2.1

theorem MS.lab {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, c x ≤ j := h.2.2.2.2.2.2.2

theorem rect_conv (S : ℕ → ℕ → Prop) (hS : IsRect2 S) :
    IsRect (fun q => q < 144 ∧ S (q / 12) (12 + q % 12)) := by
  intro e i e' i' he hi he' hi' h1 h2
  have h1' : S ((12 * e + i) / 12) (12 + (12 * e + i) % 12) := h1.2
  have h2' : S ((12 * e' + i') / 12) (12 + (12 * e' + i') % 12) := h2.2
  have e1 : (12 * e + i) / 12 = e := by omega
  have e2 : (12 * e + i) % 12 = i := by omega
  have e3 : (12 * e' + i') / 12 = e' := by omega
  have e4 : (12 * e' + i') % 12 = i' := by omega
  have e5 : (12 * e + i') / 12 = e := by omega
  have e6 : (12 * e + i') % 12 = i' := by omega
  rw [e1, e2] at h1'
  rw [e3, e4] at h2'
  show 12 * e + i' < 144 ∧ S ((12 * e + i') / 12) (12 + (12 * e + i') % 12)
  rw [e5, e6]
  exact ⟨by omega, hS _ _ _ _ h1' h2'⟩

theorem pc_bit (x q : ℕ) (hq : q < 144) (h : Pc x (q / 12) (12 + q % 12)) :
    (rectW x).testBit q = true := by
  have h3 := rectW_tb x (q / 12) (q % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h.1 h.2
  rwa [Nat.div_add_mod] at h3

theorem KS.toMS {l : List ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS l.toFinset j f env c Pi) :
    MS l j (fun x q => q < 144 ∧ env x (q / 12) (12 + q % 12)) c
      (fun n q => q < 144 ∧ Pi n (q / 12) (12 + q % 12)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := h.own (q / 12) (12 + q % 12) (by omega) (by omega)
    exact ⟨_, List.mem_toFinset.mp h1, hq, h2⟩
  · intro x hx
    exact rect_conv _ (h.envR x (List.mem_toFinset.mpr hx))
  · intro x hx q hq
    exact ⟨hq.1, pc_bit x q hq.1 (h.envP x (List.mem_toFinset.mpr hx) _ _ hq.2)⟩
  · intro x hx y hy hxy hc q h1 h2
    exact h.s1 x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hxy hc _ _ h1.2 h2.2
  · intro x hx hc q h1
    exact ⟨h1.1, h.s2 x (List.mem_toFinset.mpr hx) hc _ _ h1.2⟩
  · intro n
    exact rect_conv _ (h.piR n)
  · intro n q hn h1
    obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n _ _ hn h1.2
    exact ⟨y, List.mem_toFinset.mp hy, h3, h4, pc_bit y q h1.1 h5⟩
  · intro x hx
    exact h.lab x (List.mem_toFinset.mpr hx)

theorem MS.priv_env {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) : ∀ y ∈ l, ∀ q,
    (priv (tw (l.map rectW) 0 0) (rectW y)).testBit q = true → Env y q := by
  intro y hy q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land (rectW y) (Nat.xor (tw (l.map rectW) 0 0) full)).testBit x = true → Env y x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (l.map rectW) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z, hz, hzq⟩ := hM.own x hx
    by_cases hzz : z = y
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) l hpw z hz y hy hzz
        ⟨(hM.envB z hz x hzq).2, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hM.envR y hy (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

def ValidLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ x ∈ l, c x ≤ K) ∧
  (∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y →
    Nat.land (priv (tw (l.map rectW) 0 0) (rectW x)) (priv (tw (l.map rectW) 0 0) (rectW y)) = 0) ∧
  (∀ i U : ℕ, 1 ≤ i →
    (∀ q, U.testBit q = true →
      ∃ x ∈ l, c x = i ∧ (priv (tw (l.map rectW) 0 0) (rectW x)).testBit q = true) →
    ∀ q, (hull U).testBit q = true → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ i ∧ (rectW y).testBit q = true) ∧
  (∀ x ∈ l, ∀ q, (priv (tw (l.map rectW) 0 0) (rectW x)).testBit q = true →
    (rectW x).testBit q = true)

theorem MS.validLab {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) (K : ℕ) (hK : j ≤ K) : ValidLab l K c := by
  refine ⟨fun x hx => le_trans (hM.lab x hx) hK, ?_, ?_, ?_⟩
  · intro x hx y hy hxy hc
    exact land_disj _ _ (fun q h1 h2 =>
      hM.s1 x hx y hy hxy hc q (hM.priv_env x hx q h1) (hM.priv_env y hy q h2))
  · intro i U hi hU q hq
    obtain ⟨_, a, e', ha, he', h1, h2⟩ := hull_spec _ q hq
    obtain ⟨x1, hx1, hc1, hb1⟩ := hU _ h1
    obtain ⟨x2, hx2, hc2, hb2⟩ := hU _ h2
    have hp1 := hM.s2 x1 hx1 (by omega) _ (hM.priv_env x1 hx1 _ hb1)
    have hp2 := hM.s2 x2 hx2 (by omega) _ (hM.priv_env x2 hx2 _ hb2)
    rw [hc1] at hp1
    rw [hc2] at hp2
    have h3 := hM.piR i (q / 12) a e' (q % 12) (by omega) ha he' (Nat.mod_lt _ (by norm_num))
      hp1 hp2
    rw [Nat.div_add_mod] at h3
    exact hM.s3 i q hi h3
  · intro x hx q hq
    exact (hM.envB x hx q (hM.priv_env x hx q hq)).2

theorem reach_validLab {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hR : Reach m l.toFinset k) :
    ∃ c : ℕ → ℕ, ValidLab l (Nat.sub (Nat.succ k) l.length) c := by
  obtain ⟨j, f, env, c, Pi, hK, hj⟩ := hR.ks
  rw [List.toFinset_card_of_nodup hnd] at hj
  exact ⟨c, hK.toMS.validLab _ (by
    show j ≤ (k + 1) - l.length
    omega)⟩

def fld (x i : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul 144 i)) full

def put (x i v : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft v (Nat.mul 144 i))

def subM (h c : ℕ) : Bool := Nat.beq (Nat.land h c) h

def chkA (bc hs cs K : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, pre =>
    subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))) &&
    chkA bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n)))

def tryL (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 =>
    (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0 &&
      (chkA bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
          (put cs (Nat.sub K n) a) K K 0 &&
        cont (put us (Nat.sub K n) h)
          (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
          (put cs (Nat.sub K n) a))) ||
    tryL K bc a h cont us hs cs n

def orA : List ℕ → ℕ
  | [] => 0
  | it :: r => Nat.lor (fld it 0) (orA r)

def go (K base : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [] => fun _ _ _ => true
  | it :: rest => fun us hs cs =>
    tryL K (Nat.lor base (orA rest)) (fld it 0) (fld it 1) (go K base rest) us hs cs (Nat.succ K)

def vs (t t2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => cond (Nat.beq (Nat.land (priv t a) t2) 0) (vs t t2 l)
      (put (Nat.land a full) 1 (priv t a) :: vs t t2 l)

def fcov (t t2 : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => cond (Nat.beq (Nat.land (priv t a) t2) 0) (Nat.lor a (fcov t t2 l)) (fcov t t2 l)

def degI (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l => cond (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) (degI x l) (Nat.succ (degI x l))

def insD (all : List ℕ) (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: l => cond (Nat.blt (degI y all) (degI x all)) (x :: y :: l) (y :: insD all x l)

def sortD (all : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: l => insD all x (sortD all l)

theorem insD_perm (all : List ℕ) (x : ℕ) : ∀ l : List ℕ, (insD all x l).Perm (x :: l) := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons y l ih =>
    unfold insD
    cases Nat.blt (degI y all) (degI x all)
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y l)
    · exact List.Perm.refl _

theorem sortD_perm (all : List ℕ) : ∀ l : List ℕ, (sortD all l).Perm l := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons x l ih => exact (insD_perm all x _).trans (List.Perm.cons x ih)

def classP3 (K t t2 : ℕ) (as : List ℕ) : Bool :=
  go K (fcov t t2 as)
    (cond (Nat.blt 1 K) (sortD (vs t t2 as) (vs t t2 as)) (vs t t2 as)) 0 0 0

def classP2 (K : ℕ) (as : List ℕ) (t : ℕ) : Bool := classP3 K t (tw (as.map (priv t)) 0 0) as

def classP (l : List ℕ) (k : ℕ) : Bool :=
  classP2 (Nat.sub (Nat.succ k) l.length) (l.map rectW) (tw (l.map rectW) 0 0)
def chkA' (bc hs cs K n : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (fun _ => true)
    (fun n ih pre => band (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))))
      (ih (Nat.lor pre (fld cs (Nat.sub K n))))) n

theorem chkA'_eq (bc hs cs K n : ℕ) : ∀ pre : ℕ, chkA' bc hs cs K n pre = chkA bc hs cs K n pre := by
  induction n with
  | zero => intro pre; rfl
  | succ n ih =>
    intro pre
    show band (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))))
      (chkA' bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n)))) =
      (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))) &&
        chkA bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n))))
    rw [ih, band_eq]

def tryL' (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) false
    (fun n ih => bor
      (band (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0)
        (band (chkA' bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a) K K 0)
          (cont (put us (Nat.sub K n) h)
            (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a))))
      ih) n

theorem tryL'_eq (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) :
    tryL' K bc a h cont us hs cs n = tryL K bc a h cont us hs cs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show bor
      (band (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0)
        (band (chkA' bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a) K K 0)
          (cont (put us (Nat.sub K n) h)
            (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a))))
      (tryL' K bc a h cont us hs cs n) = tryL K bc a h cont us hs cs (n + 1)
    rw [ih, bor_eq, band_eq, band_eq, chkA'_eq]
    rfl

def orA' (l : List ℕ) : ℕ := @List.rec ℕ (fun _ => ℕ) 0 (fun it _ ih => Nat.lor (fld it 0) ih) l

theorem orA'_eq (l : List ℕ) : orA' l = orA l := by
  induction l with
  | nil => rfl
  | cons it r ih => show Nat.lor (fld it 0) (orA' r) = Nat.lor (fld it 0) (orA r); rw [ih]

def go' (K base : ℕ) (l : List ℕ) : ℕ → ℕ → ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun it rest ih us hs cs =>
      tryL' K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) ih us hs cs (Nat.succ K)) l

theorem go'_eq (K base : ℕ) (l : List ℕ) : go' K base l = go K base l := by
  induction l with
  | nil => rfl
  | cons it rest ih =>
    funext us hs cs
    show tryL' K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) (go' K base rest) us hs cs
      (Nat.succ K) = tryL K (Nat.lor base (orA rest)) (fld it 0) (fld it 1) (go K base rest) us hs cs
      (Nat.succ K)
    rw [ih, orA'_eq, tryL'_eq]

def vs' (t t2 : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) []
    (fun a _ ih => @Bool.rec (fun _ => List ℕ) (put (Nat.land a full) 1 (priv t a) :: ih) ih
      (Nat.beq (Nat.land (priv t a) t2) 0)) l

theorem vs'_eq (t t2 : ℕ) (l : List ℕ) : vs' t t2 l = vs t t2 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => List ℕ) (put (Nat.land a full) 1 (priv t a) :: vs' t t2 l) (vs' t t2 l)
      (Nat.beq (Nat.land (priv t a) t2) 0) =
      cond (Nat.beq (Nat.land (priv t a) t2) 0) (vs t t2 l)
        (put (Nat.land a full) 1 (priv t a) :: vs t t2 l)
    rw [ih]
    cases Nat.beq (Nat.land (priv t a) t2) 0 <;> rfl

def fcov' (t t2 : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0
    (fun a _ ih => @Bool.rec (fun _ => ℕ) ih (Nat.lor a ih) (Nat.beq (Nat.land (priv t a) t2) 0)) l

theorem fcov'_eq (t t2 : ℕ) (l : List ℕ) : fcov' t t2 l = fcov t t2 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => ℕ) (fcov' t t2 l) (Nat.lor a (fcov' t t2 l))
      (Nat.beq (Nat.land (priv t a) t2) 0) =
      cond (Nat.beq (Nat.land (priv t a) t2) 0) (Nat.lor a (fcov t t2 l)) (fcov t t2 l)
    rw [ih]
    cases Nat.beq (Nat.land (priv t a) t2) 0 <;> rfl

def degI' (x : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0
    (fun y _ ih => @Bool.rec (fun _ => ℕ) (Nat.succ ih) ih
      (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0)) l

theorem degI'_eq (x : ℕ) (l : List ℕ) : degI' x l = degI x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show @Bool.rec (fun _ => ℕ) (Nat.succ (degI' x l)) (degI' x l)
      (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) =
      cond (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) (degI x l) (Nat.succ (degI x l))
    rw [ih]
    cases Nat.beq (Nat.land (fld y 1) (fld x 1)) 0 <;> rfl

def insD' (all : List ℕ) (x : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [x]
    (fun y t ih => @Bool.rec (fun _ => List ℕ) (y :: ih) (x :: y :: t)
      (Nat.blt (degI' y all) (degI' x all))) l

theorem insD'_eq (all : List ℕ) (x : ℕ) (l : List ℕ) : insD' all x l = insD all x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show @Bool.rec (fun _ => List ℕ) (y :: insD' all x l) (x :: y :: l)
      (Nat.blt (degI' y all) (degI' x all)) =
      cond (Nat.blt (degI y all) (degI x all)) (x :: y :: l) (y :: insD all x l)
    rw [ih, degI'_eq, degI'_eq]
    cases Nat.blt (degI y all) (degI x all) <;> rfl

def sortD' (all : List ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih => insD' all x ih) l

theorem sortD'_eq (all : List ℕ) (l : List ℕ) : sortD' all l = sortD all l := by
  induction l with
  | nil => rfl
  | cons x l ih => show insD' all x (sortD' all l) = insD all x (sortD all l); rw [ih, insD'_eq]

def mapP' (t : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun a _ ih => priv t a :: ih) l

theorem mapP'_eq (t : ℕ) (l : List ℕ) : mapP' t l = l.map (priv t) := by
  induction l with
  | nil => rfl
  | cons a l ih => show priv t a :: mapP' t l = priv t a :: l.map (priv t); rw [ih]

def classQ (K : ℕ) (as : List ℕ) : Bool :=
  (fun t => (fun t2 => (fun items =>
      go' K (fcov' t t2 as)
        (@Bool.rec (fun _ => List ℕ) items (sortD' items items) (Nat.blt 1 K)) 0 0 0)
    (vs' t t2 as)) (tw' (mapP' t as) 0 0)) (tw' as 0 0)

def classP' (l : List ℕ) (k : ℕ) : Bool := classQ (Nat.sub (Nat.succ k) (l.length)) (mapW' l)

theorem classP'_eq (l : List ℕ) (k : ℕ) : classP' l k = classP l k := by
  show go' _ (fcov' _ _ (mapW' l))
    (@Bool.rec (fun _ => List ℕ) (vs' _ _ (mapW' l)) (sortD' (vs' _ _ (mapW' l)) (vs' _ _ (mapW' l)))
      (Nat.blt 1 (Nat.sub (Nat.succ k) (l.length)))) 0 0 0 = classP l k
  rw [mapW'_eq, tw'_eq, mapP'_eq, tw'_eq, go'_eq, fcov'_eq, vs'_eq, sortD'_eq]
  unfold classP classP2 classP3
  cases Nat.blt 1 (Nat.sub (Nat.succ k) l.length) <;> rfl

def privH (l : List ℕ) (x : ℕ) : ℕ := priv (tw (l.map rectW) 0 0) (rectW x)

def t2Of (l : List ℕ) : ℕ := tw ((l.map rectW).map (priv (tw (l.map rectW) 0 0))) 0 0

def isConf (l : List ℕ) (x : ℕ) : Prop := Nat.land (privH l x) (t2Of l) ≠ 0

def ClassLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ x ∈ l, isConf l x → c x ≤ K) ∧
  (l.Pairwise (fun x y => isConf l x → isConf l y → c x = c y →
        Nat.land (privH l x) (privH l y) = 0)) ∧
  (∀ i U : ℕ, 1 ≤ i → i ≤ K →
        (∀ r, U.testBit r = true →
          ∃ x ∈ l, isConf l x ∧ c x = i ∧ (privH l x).testBit r = true) →
        ∀ q, (hull U).testBit q = true →
        ∃ y ∈ l, (rectW y).testBit q = true ∧ (isConf l y → 1 ≤ c y ∧ c y ≤ i))

theorem ClassLab.le {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    ∀ x ∈ l, isConf l x → c x ≤ K := h.1

theorem ClassLab.ne {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    l.Pairwise (fun x y => isConf l x → isConf l y → c x = c y →
        Nat.land (privH l x) (privH l y) = 0) := h.2.1

theorem ClassLab.cov {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    ∀ i U : ℕ, 1 ≤ i → i ≤ K →
        (∀ r, U.testBit r = true →
          ∃ x ∈ l, isConf l x ∧ c x = i ∧ (privH l x).testBit r = true) →
        ∀ q, (hull U).testBit q = true →
        ∃ y ∈ l, (rectW y).testBit q = true ∧ (isConf l y → 1 ≤ c y ∧ c y ≤ i) := h.2.2

theorem ValidLab.classLab {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (hnd : l.Nodup)
    (h : ValidLab l K c) : ClassLab l K c := by
  obtain ⟨h1, h2, h3, _⟩ := h
  refine ⟨fun x hx _ => h1 x hx, ?_, ?_⟩
  · have hnd' : l.Pairwise (fun x y => x ≠ y) := hnd
    exact List.Pairwise.imp_of_mem (fun hx hy hxy _ _ hc => h2 _ hx _ hy hxy hc) hnd'
  · intro i U hi1 _ hU q hq
    obtain ⟨y, hy, hc1, hc2, hb⟩ :=
      h3 i U hi1 (fun r hr => (hU r hr).imp (fun x hx => ⟨hx.1, hx.2.2⟩)) q hq
    exact ⟨y, hy, hb, fun _ => ⟨hc1, hc2⟩⟩

theorem fld_tb (x i q : ℕ) :
    (fld x i).testBit q = (x.testBit (144 * i + q) && decide (q < 144)) := by
  unfold fld
  rw [tb_land, full_tb]
  show ((x >>> (144 * i)).testBit q && decide (q < 144)) = _
  rw [Nat.testBit_shiftRight]

theorem put_tb (x i v r : ℕ) :
    (put x i v).testBit r = (x.testBit r || (decide (144 * i ≤ r) && v.testBit (r - 144 * i))) := by
  unfold put
  rw [tb_lor]
  show (x.testBit r || (v <<< (144 * i)).testBit r) = _
  rw [Nat.testBit_shiftLeft]

theorem fld_lt (x i q : ℕ) (h : (fld x i).testBit q = true) : q < 144 := by
  rw [fld_tb, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem fld_zero (j q : ℕ) : (fld 0 j).testBit q = false := by
  rw [fld_tb, Nat.zero_testBit]
  rfl

theorem fld_put_same (x i v q : ℕ) (hv : ∀ r, v.testBit r = true → r < 144) :
    (fld (put x i v) i).testBit q = ((fld x i).testBit q || v.testBit q) := by
  rw [fld_tb, put_tb, fld_tb]
  have e : 144 * i + q - 144 * i = q := by omega
  have e2 : decide (144 * i ≤ 144 * i + q) = true := decide_eq_true (by omega)
  rw [e, e2]
  cases h : v.testBit q
  · simp
  · have e3 : decide (q < 144) = true := decide_eq_true (hv q h)
    rw [e3]
    simp

theorem fld_put_ne (x i j v q : ℕ) (hv : ∀ r, v.testBit r = true → r < 144) (hij : j ≠ i) :
    (fld (put x i v) j).testBit q = (fld x j).testBit q := by
  rw [fld_tb, put_tb, fld_tb]
  by_cases hq : q < 144
  · have e : (decide (144 * i ≤ 144 * j + q) && v.testBit (144 * j + q - 144 * i)) = false := by
      by_cases hle : 144 * i ≤ 144 * j + q
      · have hb : v.testBit (144 * j + q - 144 * i) = false := by
          cases hc : v.testBit (144 * j + q - 144 * i)
          · rfl
          · have := hv _ hc
            omega
        rw [hb]
        exact Bool.and_false _
      · rw [decide_eq_false hle]
        rfl
    rw [e, Bool.or_false]
  · rw [decide_eq_false hq, Bool.and_false, Bool.and_false]

theorem land_zero_tb (a b q : ℕ) (h : Nat.land a b = 0) (ha : a.testBit q = true)
    (hb : b.testBit q = true) : False := by
  have e := tb_land a b q
  rw [h, ha, hb, Nat.zero_testBit] at e
  exact Bool.noConfusion e

theorem chkA_true (bc hs cs K : ℕ)
    (G : ∀ i, 1 ≤ i → i ≤ K → ∀ q, (fld hs i).testBit q = true →
      bc.testBit q = true ∨ ∃ j, 1 ≤ j ∧ j ≤ i ∧ (fld cs j).testBit q = true) :
    ∀ n pre : ℕ, n ≤ K →
      (∀ j, 1 ≤ j → j + n ≤ K → ∀ q, (fld cs j).testBit q = true → pre.testBit q = true) →
      chkA bc hs cs K n pre = true := by
  intro n
  induction n with
  | zero => intro pre _ _; rfl
  | succ n ih =>
    intro pre hn hpre
    show (subM (fld hs (K - n)) (Nat.lor bc (Nat.lor pre (fld cs (K - n)))) &&
      chkA bc hs cs K n (Nat.lor pre (fld cs (K - n)))) = true
    rw [Bool.and_eq_true]
    constructor
    · have e : Nat.land (fld hs (K - n)) (Nat.lor bc (Nat.lor pre (fld cs (K - n)))) =
          fld hs (K - n) := by
        apply land_sub
        intro q hq
        rw [tb_lor, tb_lor]
        rcases G (K - n) (by omega) (by omega) q hq with h | ⟨j, hj1, hj2, hj⟩
        · rw [h]; rfl
        · by_cases hj' : j = K - n
          · subst hj'; rw [hj]; simp
          · rw [hpre j hj1 (by omega) q hj]; simp
      unfold subM
      rw [e]
      exact Nat.beq_refl _
    · apply ih _ (by omega)
      intro j hj1 hj2 q hq
      rw [tb_lor]
      by_cases hj' : j = K - n
      · subst hj'; rw [hq]; simp
      · rw [hpre j hj1 (by omega) q hq]; simp

theorem tryL_true (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs j : ℕ)
    (h1 : Nat.land (fld us j) h = 0)
    (h2 : chkA bc (put hs j (hull (Nat.lor (fld us j) h))) (put cs j a) K K 0 = true)
    (h3 : cont (put us j h) (put hs j (hull (Nat.lor (fld us j) h))) (put cs j a) = true) :
    ∀ n : ℕ, j ≤ K → K - j < n → tryL K bc a h cont us hs cs n = true := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro hj hn
    show ((Nat.beq (Nat.land (fld us (K - n)) h) 0 &&
      (chkA bc (put hs (K - n) (hull (Nat.lor (fld us (K - n)) h)))
          (put cs (K - n) a) K K 0 &&
        cont (put us (K - n) h)
          (put hs (K - n) (hull (Nat.lor (fld us (K - n)) h)))
          (put cs (K - n) a))) ||
      tryL K bc a h cont us hs cs n) = true
    by_cases e : K - j = n
    · have e2 : K - n = j := by omega
      rw [e2, h1, h2, h3]
      rfl
    · rw [ih hj (by omega)]
      exact Bool.or_true _

theorem orA_tb (q : ℕ) : ∀ (rest : List (ℕ × ℕ)), ∀ p ∈ rest, (fld p.1 0).testBit q = true →
    (orA (rest.map Prod.fst)).testBit q = true := by
  intro rest
  induction rest with
  | nil => intro p hp; simp at hp
  | cons r rest ih =>
    intro p hp hb
    show (Nat.lor (fld r.1 0) (orA (rest.map Prod.fst))).testBit q = true
    rw [tb_lor]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [hb]; rfl
    · rw [ih p hp hb]; exact Bool.or_true _

theorem go_inv (K base : ℕ) (M : ℕ × ℕ → Prop)
    (h2 : ∀ i, 1 ≤ i → i ≤ K → ∀ q,
      (∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = i ∧ (fld p.1 1).testBit r = true) ∧
        (hull U).testBit q = true) →
      base.testBit q = true ∨ ∃ p, M p ∧ 1 ≤ p.2 ∧ p.2 ≤ i ∧ (fld p.1 0).testBit q = true) :
    ∀ (rest : List (ℕ × ℕ)) (us hs cs : ℕ),
      (∀ p ∈ rest, M p) → (∀ p ∈ rest, p.2 ≤ K) →
      rest.Pairwise (fun p r => p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0) →
      (∀ r ∈ rest, ∀ q, (fld us r.2).testBit q = true → (fld r.1 1).testBit q = true → False) →
      (∀ j q, (fld us j).testBit q = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit q = true) →
      (∀ j q, (fld hs j).testBit q = true →
        ∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit r = true) ∧
          (hull U).testBit q = true) →
      (∀ p, M p → p ∈ rest ∨ ∀ q, (fld p.1 0).testBit q = true → (fld cs p.2).testBit q = true) →
      go K base (rest.map Prod.fst) us hs cs = true := by
  intro rest
  induction rest with
  | nil => intro us hs cs _ _ _ _ _ _ _; rfl
  | cons it rest ih =>
    intro us hs cs hM hK hP Ius Ius2 Ihs Ics
    show tryL K (Nat.lor base (orA (rest.map Prod.fst))) (fld it.1 0) (fld it.1 1)
      (go K base (rest.map Prod.fst)) us hs cs (Nat.succ K) = true
    have hit : it ∈ it :: rest := List.mem_cons_self
    have bh : ∀ r, (fld it.1 1).testBit r = true → r < 144 := fun r => fld_lt _ _ r
    have ba : ∀ r, (fld it.1 0).testBit r = true → r < 144 := fun r => fld_lt _ _ r
    have bH : ∀ r, (hull (Nat.lor (fld us it.2) (fld it.1 1))).testBit r = true → r < 144 :=
      fun r hr => (hull_spec _ r hr).1
    have Fus : ∀ j q, (fld (put us it.2 (fld it.1 1)) j).testBit q = true →
        ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit q = true := by
      intro j q hq
      by_cases hj : j = it.2
      · subst hj
        rw [fld_put_same _ _ _ _ bh, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact Ius2 _ q hq
        · exact ⟨it, hM it hit, rfl, hq⟩
      · rw [fld_put_ne _ _ _ _ _ bh hj] at hq
        exact Ius2 j q hq
    have Fhs : ∀ j q,
        (fld (put hs it.2 (hull (Nat.lor (fld us it.2) (fld it.1 1)))) j).testBit q = true →
        ∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit r = true) ∧
          (hull U).testBit q = true := by
      intro j q hq
      by_cases hj : j = it.2
      · subst hj
        rw [fld_put_same _ _ _ _ bH, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact Ihs _ q hq
        · refine ⟨Nat.lor (fld us it.2) (fld it.1 1), ?_, hq⟩
          intro r hr
          rw [tb_lor, Bool.or_eq_true] at hr
          rcases hr with hr | hr
          · exact Ius2 _ r hr
          · exact ⟨it, hM it hit, rfl, hr⟩
      · rw [fld_put_ne _ _ _ _ _ bH hj] at hq
        exact Ihs j q hq
    have Fcs : ∀ p, M p → p ∈ rest ∨
        ∀ q, (fld p.1 0).testBit q = true →
          (fld (put cs it.2 (fld it.1 0)) p.2).testBit q = true := by
      intro p hp
      have key : (∀ q, (fld p.1 0).testBit q = true → (fld cs p.2).testBit q = true) →
          ∀ q, (fld p.1 0).testBit q = true →
            (fld (put cs it.2 (fld it.1 0)) p.2).testBit q = true := by
        intro hold q hq
        by_cases hj : p.2 = it.2
        · rw [hj, fld_put_same _ _ _ _ ba, ← hj, hold q hq]
          rfl
        · rw [fld_put_ne _ _ _ _ _ ba hj]
          exact hold q hq
      rcases Ics p hp with hin | hold
      · rcases List.mem_cons.mp hin with rfl | hin
        · right
          intro q hq
          rw [fld_put_same _ _ _ _ ba, hq]
          exact Bool.or_true _
        · exact Or.inl hin
      · exact Or.inr (key hold)
    have hP' := List.pairwise_cons.mp hP
    apply tryL_true K _ _ _ _ us hs cs it.2 ?_ ?_ ?_ (Nat.succ K) (hK it hit)
      (Nat.lt_succ_of_le (Nat.sub_le _ _))
    · exact land_disj _ _ (Ius it hit)
    · apply chkA_true _ _ _ _ ?_ K 0 (Nat.le_refl _)
      · intro j hj1 hj2; omega
      · intro i hi1 hi2 q hq
        rcases h2 i hi1 hi2 q (Fhs i q hq) with hb | ⟨p, hp, hp1, hp2, hpq⟩
        · left
          rw [tb_lor, hb]
          rfl
        · rcases Fcs p hp with hin | hc
          · left
            rw [tb_lor, orA_tb q rest p hin hpq]
            exact Bool.or_true _
          · exact Or.inr ⟨p.2, hp1, hp2, hc q hpq⟩
    · apply ih _ _ _ (fun p hp => hM p (List.mem_cons_of_mem _ hp))
        (fun p hp => hK p (List.mem_cons_of_mem _ hp)) hP'.2 ?_ Fus Fhs Fcs
      intro r hr q hq hrq
      by_cases hj : r.2 = it.2
      · rw [hj, fld_put_same _ _ _ _ bh, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · rw [← hj] at hq
          exact Ius r (List.mem_cons_of_mem _ hr) q hq hrq
        · exact land_zero_tb _ _ q (hP'.1 r hr hj.symm) hq hrq
      · rw [fld_put_ne _ _ _ _ _ bh hj] at hq
        exact Ius r (List.mem_cons_of_mem _ hr) q hq hrq

theorem perm_map_lift {α β : Type} (f : α → β) {l1 l2 : List β} (h : l1.Perm l2) :
    ∀ ps : List α, ps.map f = l1 → ∃ ps' : List α, ps'.Perm ps ∧ ps'.map f = l2 := by
  induction h with
  | nil => intro ps hps; exact ⟨ps, List.Perm.refl _, hps⟩
  | cons x _ ih =>
    intro ps hps
    rcases ps with _ | ⟨p, ps⟩
    · simp at hps
    · rw [List.map_cons, List.cons.injEq] at hps
      obtain ⟨qs, hq1, hq2⟩ := ih ps hps.2
      refine ⟨p :: qs, List.Perm.cons p hq1, ?_⟩
      rw [List.map_cons, hq2, hps.1]
  | swap x y l =>
    intro ps hps
    rcases ps with _ | ⟨p, _ | ⟨q, r⟩⟩
    · simp at hps
    · rw [List.map_cons, List.cons.injEq] at hps
      simp at hps
    · rw [List.map_cons, List.map_cons, List.cons.injEq, List.cons.injEq] at hps
      refine ⟨q :: p :: r, List.Perm.swap _ _ _, ?_⟩
      rw [List.map_cons, List.map_cons, hps.1, hps.2.1, hps.2.2]
  | trans _ _ ih1 ih2 =>
    intro ps hps
    obtain ⟨qs, a, b⟩ := ih1 ps hps
    obtain ⟨rs, c, d⟩ := ih2 qs b
    exact ⟨rs, c.trans a, d⟩

theorem go_complete (K base : ℕ) (all : List (ℕ × ℕ)) (its : List ℕ)
    (hperm : its.Perm (all.map Prod.fst))
    (hK : ∀ p ∈ all, p.2 ≤ K)
    (h1 : all.Pairwise (fun p r => p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0))
    (h2 : ∀ i, 1 ≤ i → i ≤ K → ∀ q,
      (∃ U : ℕ, (∀ r, U.testBit r = true →
          ∃ p, p ∈ all ∧ p.2 = i ∧ (fld p.1 1).testBit r = true) ∧
        (hull U).testBit q = true) →
      base.testBit q = true ∨
        ∃ p, p ∈ all ∧ 1 ≤ p.2 ∧ p.2 ≤ i ∧ (fld p.1 0).testBit q = true) :
    go K base its 0 0 0 = true := by
  obtain ⟨ps, hps, hmap⟩ := perm_map_lift Prod.fst hperm.symm all rfl
  rw [← hmap]
  have hsym : ∀ {p r : ℕ × ℕ}, (p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0) →
      (r.2 = p.2 → Nat.land (fld r.1 1) (fld p.1 1) = 0) := by
    intro p r h e
    have h' := h e.symm
    apply land_disj
    intro q ha hb
    exact land_zero_tb _ _ q h' hb ha
  apply go_inv K base (fun p => p ∈ all) h2 ps 0 0 0
  · exact fun p hp => hps.mem_iff.mp hp
  · exact fun p hp => hK p (hps.mem_iff.mp hp)
  · exact (hps.pairwise_iff hsym).mpr h1
  · intro r _ q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · intro j q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · intro j q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · exact fun p hp => Or.inl (hps.mem_iff.mpr hp)

theorem vs_eq (t t2 : ℕ) : ∀ l : List ℕ, vs t t2 (l.map rectW) =
    (l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
      (fun x => put (Nat.land (rectW x) full) 1 (priv t (rectW x))) := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    show cond (Nat.beq (Nat.land (priv t (rectW x)) t2) 0) (vs t t2 (l.map rectW))
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)) :: vs t t2 (l.map rectW)) = _
    rw [ih]
    cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
    · rw [List.filter_cons_of_pos (by rw [hb]; rfl)]
      rfl
    · rw [List.filter_cons_of_neg (by rw [hb]; exact Bool.noConfusion)]
      rfl

theorem fcov_tb (t t2 q : ℕ) : ∀ as : List ℕ, ∀ a ∈ as,
    Nat.beq (Nat.land (priv t a) t2) 0 = true → a.testBit q = true →
    (fcov t t2 as).testBit q = true := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons b as ih =>
    intro a ha hb hq
    show (cond (Nat.beq (Nat.land (priv t b) t2) 0) (Nat.lor b (fcov t t2 as))
      (fcov t t2 as)).testBit q = true
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [hb]
      show (Nat.lor a (fcov t t2 as)).testBit q = true
      rw [tb_lor, hq]
      rfl
    · have := ih a ha hb hq
      cases Nat.beq (Nat.land (priv t b) t2) 0
      · exact this
      · show (Nat.lor b (fcov t t2 as)).testBit q = true
        rw [tb_lor, this]
        exact Bool.or_true _

theorem item_tb1 (a h q : ℕ) (hh : (fld (put (Nat.land a full) 1 h) 1).testBit q = true) :
    h.testBit q = true := by
  rw [fld_tb, put_tb, tb_land, full_tb] at hh
  have e : 144 * 1 + q - 144 * 1 = q := by omega
  have e1 : decide (144 * 1 + q < 144) = false := decide_eq_false (by omega)
  rw [e, e1, Bool.and_false, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at hh
  exact hh.1.2

theorem item_tb0 (a h q : ℕ) (hq : q < 144) (ha : a.testBit q = true) :
    (fld (put (Nat.land a full) 1 h) 0).testBit q = true := by
  rw [fld_tb, put_tb, tb_land, full_tb]
  have e : 144 * 0 + q = q := by omega
  rw [e, ha, decide_eq_true hq]
  rfl

theorem beq0_false {n : ℕ} (h : Nat.beq n 0 = false) : n ≠ 0 := by
  intro e
  rw [e] at h
  exact Bool.noConfusion h

theorem classP3_of_lab (K t t2 : ℕ) (l : List ℕ) (c : ℕ → ℕ)
    (hle : ∀ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 → c x ≤ K)
    (hne : l.Pairwise (fun x y => Nat.land (priv t (rectW x)) t2 ≠ 0 →
      Nat.land (priv t (rectW y)) t2 ≠ 0 → c x = c y →
      Nat.land (priv t (rectW x)) (priv t (rectW y)) = 0))
    (hcov : ∀ i U : ℕ, 1 ≤ i → i ≤ K →
      (∀ r, U.testBit r = true → ∃ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 ∧ c x = i ∧
        (priv t (rectW x)).testBit r = true) →
      ∀ q, (hull U).testBit q = true → ∃ y ∈ l, (rectW y).testBit q = true ∧
        (Nat.land (priv t (rectW y)) t2 ≠ 0 → 1 ≤ c y ∧ c y ≤ i)) :
    classP3 K t t2 (l.map rectW) = true := by
  have hmem : ∀ p : ℕ × ℕ,
      p ∈ (l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
        (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) →
      ∃ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 ∧
        p = (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    refine ⟨x, hx1, ?_, rfl⟩
    apply beq0_false
    cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
    · rfl
    · rw [hb] at hx2
      exact Bool.noConfusion hx2
  unfold classP3
  apply go_complete K _
    ((l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
      (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)))
  · have e : ((l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
        (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x))).map Prod.fst =
        vs t t2 (l.map rectW) := by
      rw [vs_eq, List.map_map]
      rfl
    rw [e]
    cases Nat.blt 1 K
    · exact List.Perm.refl _
    · exact sortD_perm _ _
  · intro p hp
    obtain ⟨x, hx, hc, rfl⟩ := hmem p hp
    exact hle x hx hc
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.filter _ hne)
    intro x y hx hy hxy hc
    have hx' := hmem _ (List.mem_map_of_mem (f := fun x =>
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) hx)
    have hy' := hmem _ (List.mem_map_of_mem (f := fun x =>
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) hy)
    obtain ⟨x', _, hcx, ex⟩ := hx'
    obtain ⟨y', _, hcy, ey⟩ := hy'
    have ex1 := congrArg Prod.fst ex
    have ey1 := congrArg Prod.fst ey
    have ex2 := congrArg Prod.snd ex
    have ey2 := congrArg Prod.snd ey
    have hcx' : Nat.land (priv t (rectW x)) t2 ≠ 0 := by
      have hx2 := (List.mem_filter.mp hx).2
      apply beq0_false
      cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
      · rfl
      · rw [hb] at hx2
        exact Bool.noConfusion hx2
    have hcy' : Nat.land (priv t (rectW y)) t2 ≠ 0 := by
      have hy2 := (List.mem_filter.mp hy).2
      apply beq0_false
      cases hb : Nat.beq (Nat.land (priv t (rectW y)) t2) 0
      · rfl
      · rw [hb] at hy2
        exact Bool.noConfusion hy2
    have h0 := hxy hcx' hcy' hc
    apply land_disj
    intro q ha hb
    exact land_zero_tb _ _ q h0 (item_tb1 _ _ q ha) (item_tb1 _ _ q hb)
  · intro i hi1 hi2 q hq
    obtain ⟨U, hU, hUq⟩ := hq
    have hq144 : q < 144 := (hull_spec U q hUq).1
    obtain ⟨y, hy, hyq, hyc⟩ := hcov i U hi1 hi2 (by
      intro r hr
      obtain ⟨p, hp, hpi, hpr⟩ := hU r hr
      obtain ⟨x, hx, hc, rfl⟩ := hmem p hp
      exact ⟨x, hx, hc, hpi, item_tb1 _ _ r hpr⟩) q hUq
    cases hb : Nat.beq (Nat.land (priv t (rectW y)) t2) 0
    · right
      have hc := hyc (beq0_false hb)
      refine ⟨(put (Nat.land (rectW y) full) 1 (priv t (rectW y)), c y), ?_, hc.1, hc.2,
        item_tb0 _ _ q hq144 hyq⟩
      apply List.mem_map_of_mem
      apply List.mem_filter.mpr
      refine ⟨hy, ?_⟩
      rw [hb]
      rfl
    · left
      exact fcov_tb t t2 q _ (rectW y) (List.mem_map_of_mem hy) hb hyq

theorem classP_of_classLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ)
    (h : ClassLab l (Nat.sub (Nat.succ k) l.length) c) : classP l k = true :=
  classP3_of_lab _ _ _ l c h.le h.ne h.cov

theorem classP_of_validLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ) (hnd : l.Nodup)
    (h : ValidLab l (Nat.sub (Nat.succ k) l.length) c) : classP l k = true :=
  classP_of_classLab l k c (h.classLab hnd)

theorem classP'_of_validLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ) (hnd : l.Nodup)
    (h : ValidLab l (Nat.sub (Nat.succ k) l.length) c) : classP' l k = true := by
  rw [classP'_eq]
  exact classP_of_validLab l k c hnd h

theorem reachMore {m : Bool} {S : Finset Nat} {k : Nat} (h : Reach m S k) : Reach m S (k+1) := by
  induction h using Reach.ind with
  | done k => exact Or.inl rfl
  | step D k u v w ka kb hu hv gate hd hb tail ih =>
    exact Or.inr ⟨u,v,w,ka,kb,hu,hv,gate,hd,hb,ih⟩

theorem reachPad {m : Bool} {S : Finset Nat} {k cap : Nat}
    (le : k ≤ cap) (h : Reach m S k) : Reach m S cap := by
  induction le with
  | refl => exact h
  | step _ ih => exact reachMore ih

def forceWord (w : Nat) (k : Nat → Bool) : Bool :=
  Nat.rec (k 0) (fun n _ => k (n + 1)) w

theorem forceWordEq (w : Nat) (k : Nat → Bool) : forceWord w k = k w := by
  cases w <;> rfl

def forceColumns (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun f => f [])
    (fun a _ next f => forceWord a (fun w => next (fun tail => f (w :: tail)))) ws) k

theorem forceColumnsEq (ws : List Nat) (k : List Nat → Bool) : forceColumns ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons a ws ih =>
    change forceWord a (fun w => forceColumns ws (fun tail => k (w :: tail))) = _
    rw [forceWordEq, ih]

def tryFast (K base a h : Nat) (cont : Nat → Nat → Nat → Bool)
    (us hs cs n : Nat) : Bool :=
  Nat.rec false (fun i more =>
    let j := K - i
    forceWord (fld us j) (fun old =>
      if Nat.beq (old &&& h) 0 then
        forceWord (hull (old ||| h)) (fun box =>
          forceWord (put hs j box) (fun boxes =>
            forceWord (put cs j a) (fun covered =>
              (chkA' base boxes covered K K 0 && cont (put us j h) boxes covered) || more)))
      else more)) n

theorem tryFastEq (K base a h : Nat) (cont : Nat → Nat → Nat → Bool)
    (us hs cs n : Nat) : tryFast K base a h cont us hs cs n = tryL' K base a h cont us hs cs n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    let j := K-i
    let old := fld us j
    let box := hull (old ||| h)
    let boxes := put hs j box
    let covered := put cs j a
    change forceWord old (fun prev => if Nat.beq (prev &&& h) 0 then
      forceWord (hull (prev ||| h)) (fun shape =>
        forceWord (put hs j shape) (fun saved =>
          forceWord covered (fun bank =>
            (chkA' base saved bank K K 0 && cont (put us j h) saved bank) ||
              tryFast K base a h cont us hs cs i))) else tryFast K base a h cont us hs cs i)
      = bor (band (Nat.beq (old &&& h) 0)
        (band (chkA' base boxes covered K K 0) (cont (put us j h) boxes covered)))
        (tryL' K base a h cont us hs cs i)
    simp only [forceWordEq, ih, bor_eq, band_eq]
    cases Nat.beq (old &&& h) 0 <;> rfl

def goFast (K base : Nat) (items : List Nat) : Nat → Nat → Nat → Bool :=
  List.rec (fun _ _ _ => true)
    (fun item rest run us hs cs =>
      forceWord (base ||| orA' rest) (fun cover =>
        tryFast K cover (fld item 0) (fld item 1) run us hs cs (K+1))) items

theorem goFastEq (K base : Nat) (items : List Nat) : goFast K base items = go' K base items := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    funext us hs cs
    change forceWord (base ||| orA' rest) (fun cover =>
      tryFast K cover (fld item 0) (fld item 1) (goFast K base rest) us hs cs (K+1)) =
      tryL' K (base ||| orA' rest) (fld item 0) (fld item 1) (go' K base rest) us hs cs (K+1)
    rw [forceWordEq, tryFastEq, ih]

def classQFast (K : Nat) (as : List Nat) : Bool :=
  forceWord (tw' as 0 0) fun t =>
    forceColumns (mapP' t as) fun ps =>
      forceWord (tw' ps 0 0) fun t2 =>
        forceColumns (vs' t t2 as) fun items =>
          forceWord (fcov' t t2 as) fun cover =>
            goFast K cover (cond (Nat.blt 1 K) (sortD' items items) items) 0 0 0

theorem classQFastEq (K : Nat) (as : List Nat) : classQFast K as = classQ K as := by
  simp only [classQFast, forceWordEq, forceColumnsEq, goFastEq, classQ]
  cases Nat.blt 1 K <;> rfl

def forceClass (ws : List Nat) (fuel : Nat) : Bool :=
  forceColumns (mapW' ws) (classQFast (fuel + 1 - ws.length))

theorem forceClassEq (ws : List Nat) (fuel : Nat) : forceClass ws fuel = classP' ws fuel := by
  simp only [forceClass, forceColumnsEq, classQFastEq, classP']
  rfl

noncomputable def packedClassTerm : {f : List Nat → Nat → Bool // f = forceClass} := by
  refine ⟨?f, ?proof⟩
  case proof =>
    delta forceClass classQFast forceColumns forceWord goFast tryFast chkA' fld put subM hull hullC rowsOf colsOf orS orSL rowM full
      band bor bnot vs' fcov' priv tw' mapP' mapW' rectW' rectRowMask rectRepeat rect' tb' orA' sortD' insD' degI'
    beta_reduce
    exact rfl

noncomputable def packedClass : List Nat → Nat → Bool := packedClassTerm.1

theorem packedClassEq : packedClass = classP' := by
  unfold packedClass
  rw [packedClassTerm.2]
  funext ws fuel
  exact forceClassEq ws fuel

def orFast (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ acc => rectW' w ||| acc) ws

theorem orFastEq (ws : List Nat) : orFast ws = orR ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change rectW' w ||| orFast ws = rectW w ||| orR ws
    rw [rectW'_eq, ih]

def fastRectColumn (ws : List Nat) : Bool :=
  forceColumns (mapW' ws) fun rs =>
    forceWord (tw' rs 0 0) fun twice => hullsOK' twice rs 0

theorem fastRectColumnEq (ws : List Nat) : fastRectColumn ws = rectOK1 ws := by
  simp only [fastRectColumn, forceColumnsEq, forceWordEq, mapW'_eq, hullsOK'_eq, tw'_eq, rectOK1, avOK1]

noncomputable def fastRectTerm : {f : List Nat → Bool // f = fastRectColumn} := by
  refine ⟨?algorithm, ?proof⟩
  case proof =>
    delta fastRectColumn forceColumns forceWord mapW' hullsOK' tw' priv hull hullC rowsOf colsOf orS orSL rowM full rectW'
      rect' tb' band bor bnot
    beta_reduce
    exact rfl

noncomputable def fastRect := fastRectTerm.1

theorem fastRectEq (ws : List Nat) : fastRect ws = rectOK1 ws :=
  congrFun fastRectTerm.2 ws |>.trans (fastRectColumnEq ws)

end PackedRect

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

def MonoAuto (target : Nat) (stock : List Nat) (map : Fin rows → Fin rows) : Prop :=
  Function.Surjective map ∧ relabel map target = target ∧
    stock.toFinset.image (relabel map) = stock.toFinset

theorem monoImage {map : Fin rows → Fin rows} {target : Nat} {stock : List Nat}
    (auto : MonoAuto target stock map) (stockMasked : ∀ w ∈ stock, Masked (fullMask rows) w)
    {k : Nat} {S : Finset Nat}
    (stateMasked : ∀ w ∈ S, Masked (fullMask rows) w)
    (run : MonoPlan false (fullMask rows) target stock k S) :
    MonoPlan false (fullMask rows) target stock k (S.image (relabel map)) := by
  let f := relabel map
  have inj {a b : Nat} (ha : Masked (fullMask rows) a) (hb : Masked (fullMask rows) b) :
      f a = f b → a = b := relabelInj map auto.1 ha hb
  have maskConst : Masked (fullMask rows) (fullMask rows) := by simp [Masked]
  have zeroConst : Masked (fullMask rows) 0 := by simp [Masked]
  have proper {w : Nat} (hm : Masked (fullMask rows) w) (hp : properWord (fullMask rows) w) :
      properWord (fullMask rows) (f w) := by
    refine ⟨fun h => hp.1 (inj hm zeroConst (h.trans (relabelZero map).symm)),
      fun h => hp.2 (inj hm maskConst (h.trans (relabelMask map).symm))⟩
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := run
    change (Finset.image f {target}) = {target} ∧ _
    rw [Finset.image_singleton, show f target = target from auto.2.1]
    exact ⟨rfl, hp⟩
  | succ k ih =>
    obtain ⟨U,a,b,op,rfl,pa,pb,ab,fresh,old,_,tail⟩ := run
    let v := binWord op a b
    have ma := stateMasked a (Finset.mem_insert_self ..)
    have mb := stateMasked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked (fullMask rows) v := by
      have av : ∀ w ∈ [a,b], Masked (fullMask rows) w := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl) <;> assumption
      apply maskedGate av
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have childMasked : ∀ w ∈ insert v U, Masked (fullMask rows) w := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hU
      · exact mv
      · exact stateMasked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have mapV : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have freshMap : f v ∉ (insert a (insert b U)).image f := by
      intro hh
      obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp hh
      have eq := inj (stateMasked _ hw) mv hEq
      change v ∉ _ at fresh
      exact fresh (eq ▸ hw)
    have oldMap : f v ∉ stock := by
      intro hm
      have he : f v ∈ stock.toFinset.image f := by
        rw [auto.2.2]
        exact List.mem_toFinset.mpr hm
      obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp he
      have wm := List.mem_toFinset.mp hw
      have heq := inj (stockMasked _ wm) mv eq
      change v ∉ stock at old
      exact old (heq ▸ wm)
    have next := ih childMasked tail
    change MonoPlan false (fullMask rows) target stock (k+1) ((insert a (insert b U)).image f)
    refine ⟨U.image f,f a,f b,op,by simp only [Finset.image_insert],proper ma pa,proper mb pb,
      fun h => ab (inj ma mb h),?_,?_,by simp [DominanceRule],?_⟩
    · rwa [← mapV]
    · rwa [← mapV]
    · rw [Finset.image_insert] at next
      change MonoPlan false (fullMask rows) target stock k (insert (f v) (U.image f)) at next
      rw [mapV] at next
      exact next

def KWAuto (target : Nat) (stock : List Nat) (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) : Prop :=
  MonoAuto target stock move.2 ∧
    ∀ w, Masked (fullMask 24) w → mixMove move.1 w = relabel move.2 w

def imageWords (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove move.1 w) next) ws

theorem imageWordsSet (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (ws : List Nat)
    (agree : ∀ w ∈ ws, mixMove move.1 w = relabel move.2 w) :
    (imageWords move ws).toFinset = ws.toFinset.image (relabel move.2) := by
  induction ws with
  | nil => simp [imageWords]
  | cons w ws ih =>
    change (insertWord (mixMove move.1 w) (imageWords move ws)).toFinset = _
    rw [insertWordSet, ih (fun w h => agree w (List.mem_cons_of_mem _ h)),
      agree w (by simp), List.toFinset_cons, Finset.image_insert]

def kwMove (fuel : Nat) (ws : List Nat) (x y w : Nat) (keep : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel - 1, insertWord w (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)), [(w,x,y)])

theorem binaryTransition {mask fuel : Nat} {x y : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hf : fuel ≠ 0)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (p : properWord mask (binWord d x y)) :
    ∃ a b keep child, a < b ∧ b < ws.length ∧ keep < 4 ∧
      childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) = some child ∧
      ws.getD a 0 = x ∧ ws.getD b 0 = y ∧ child.2.1 = (kwMove fuel ws x y (binWord d x y) keep).2.1 ∧
      child.1 = fuel - 1 ∧ child.2.2.head?.map Prod.fst = some (binWord d x y) ∧ child.2.1.Nodup ∧ child.2.1.toFinset = insert (binWord d x y) U := by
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
  refine ⟨a, b, keep, child, hab, hb, keepLt, ?_, ?_⟩
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) hf keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨hx, hy, by simp [child, kwMove, rest, v, bx, by'], rfl, rfl, insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), ?_⟩
    change (insertWord v rest).toFinset = insert v U
    rw [insertWordSet, keepPairSet nd xy he]

theorem monoPlanPacked {enabled : Bool} {stock : List Nat} {k : Nat} {S : Finset Nat}
    (h : MonoPlan enabled 16777215 4095 stock k S) :
    PackedRect.Reach false S k := by
  induction k generalizing S with
  | zero => exact h.1
  | succ k ih =>
    obtain ⟨U,a,b,op,eq,pa,pb,ab,fresh,old,rule,tail⟩ := h
    have allowed : ∀ d ∈ S, PackedRect.blk false (binWord op a b) d = false := by
      intro d hd
      apply Bool.eq_false_iff.mpr
      intro h
      have e : binWord op a b = d := by simpa [PackedRect.blk] using h
      exact fresh (e.symm ▸ hd)
    have ha : a ∈ S := by rw [eq]; simp
    have hb : b ∈ S := by rw [eq]; simp
    have opEq : binWord op a b = a &&& b ∨ binWord op a b = a ||| b := by
      cases op <;> simp [binWord]
    apply Or.inr
    refine ⟨a,b,binWord op a b,decide (a ∈ U),decide (b ∈ U),ha,hb,opEq,allowed,trivial,?_⟩
    rw [keepFilterEq ab eq]
    exact ih tail

theorem packedValidClass {enabled : Bool} {stock ws : List Nat} {k fuel : Nat}
    (nd : ws.Nodup) (cap : k ≤ fuel)
    (plan : MonoPlan enabled 16777215 4095 stock k ws.toFinset) :
    PackedRect.covR (PackedRect.orR ws) = true ∧
      (if ws.length == fuel + 1 then PackedRect.rectOK1 ws else PackedRect.classP' ws fuel) = true := by
  have packed := monoPlanPacked plan
  have grow : PackedRect.Reach false ws.toFinset fuel := by
    exact PackedRect.reachPad cap packed
  have cover : PackedRect.covR (PackedRect.orR ws) = true := by
    cases h : PackedRect.covR (PackedRect.orR ws)
    · exact False.elim (PackedRect.cover_sound h grow)
    · rfl
  refine ⟨cover, ?_⟩
  by_cases hlen : ws.length = fuel + 1
  · simp [hlen, PackedRect.rectOK1_sound nd hlen grow]
  · obtain ⟨c, hc⟩ := PackedRect.reach_validLab nd grow
    simp [hlen, PackedRect.classP'_of_validLab _ _ c nd hc]

def MonoViable (enabled : Bool) (mask target : Nat) (stock : List Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ (∀ w ∈ state.2.1, Masked mask w) ∧
    ∃ k, k ≤ state.1 ∧ MonoPlan enabled mask target stock k state.2.1.toFinset

def monoBlocked (dom : Bool) (mask target : Nat) (stock : List Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match child.2.2.head? with
  | none => true
  | some (w, _, _) =>
    stock.contains w || (dom && (dominanceB mask target 0 w || dominanceB mask target mask w ||
      (state.2.1 ++ stock).any (fun d => dominanceB mask target d w)))

theorem monoBlockedClear {dom : Bool} {stock : List Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    {w : Nat} (value : child.2.2.head?.map Prod.fst = some w) (fresh : w ∉ stock)
    (rule : DominanceRule dom mask target stock state.2.1.toFinset w) :
    monoBlocked dom mask target stock state child = false := by
  cases eq : child.2.2.head? with
  | none => simp [eq] at value
  | some recipe =>
    unfold monoBlocked
    rw [eq]
    obtain ⟨v,a,b⟩ := recipe
    have ev : v = w := by simpa [eq] using value
    subst v
    have absent : stock.contains w = false := by simpa using fresh
    change (stock.contains w || _) = false
    rw [absent, Bool.false_or]
    cases enabled : dom
    · rfl
    have zero : dominanceB mask target 0 w = false :=
      Bool.eq_false_iff.mpr (fun h => rule enabled _ (Or.inr (Or.inl rfl)) (dominanceB_spec.mp h))
    have one : dominanceB mask target mask w = false :=
      Bool.eq_false_iff.mpr (fun h => rule enabled _ (Or.inr (Or.inr (Or.inl rfl))) (dominanceB_spec.mp h))
    have bank : (state.2.1 ++ stock).any (fun d => dominanceB mask target d w) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨d, hd, dc⟩ := List.any_eq_true.mp h
      rcases List.mem_append.mp hd with hl | hs
      · exact rule enabled d (Or.inl (List.mem_toFinset.mpr hl)) (dominanceB_spec.mp dc)
      · exact rule enabled d (Or.inr (Or.inr (Or.inr hs))) (dominanceB_spec.mp dc)
    simp [enabled, zero, one, bank]

theorem monoProgress {dom : Bool} {stock : List Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : MonoViable dom mask target stock state) :
    target ∈ state.2.1 ∨ ∃ a b op keep child, a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4 ∧
      childState mask (gateToken a b op keep) state = some child ∧
      monoBlocked dom mask target stock state child = false ∧
      let x := state.2.1.getD a 0
      let y := state.2.1.getD b 0
      let w := if op == 0 then x &&& y else x ||| y
      properWord mask w ∧ w ∉ state.2.1 ∧ w ∉ stock ∧
      child.2.1 = (kwMove state.1 state.2.1 x y w keep).2.1 ∧
      child.1 = state.1 - 1 ∧ MonoViable dom mask target stock child := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨nd, masked, k, cap, plan⟩ := h
  cases k with
  | zero =>
    exact Or.inl (List.mem_toFinset.mp (by rw [plan.1]; simp))
  | succ k =>
    right
    obtain ⟨U,x,y,d,he,px,py,xy,fresh,old,rule,tail⟩ := plan
    have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
    have ne : ws.idxOf x ≠ ws.idxOf y := by
      intro h
      apply xy
      rw [← getWord xm, h, getWord ym]
    have advance {x y : Nat} (eq : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
        (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ ws.toFinset)
        (old : binWord d x y ∉ stock) (rule : DominanceRule dom mask target stock ws.toFinset (binWord d x y))
        (tail : MonoPlan dom mask target stock k (insert (binWord d x y) U)) :
        ∃ a b op keep child, a < b ∧ b < ws.length ∧ op < 2 ∧ keep < 4 ∧
          childState mask (gateToken a b op keep) (fuel, ws, history) = some child ∧
          monoBlocked dom mask target stock (fuel, ws, history) child = false ∧
          let left := ws.getD a 0
          let right := ws.getD b 0
          let w := if op == 0 then left &&& right else left ||| right
          properWord mask w ∧ w ∉ ws ∧ w ∉ stock ∧
          child.2.1 = (kwMove fuel ws left right w keep).2.1 ∧
          child.1 = fuel - 1 ∧ MonoViable dom mask target stock child := by
      have pf := liveWordProper (monoPlanLive tail) _ (Finset.mem_insert_self ..)
      have hf : fuel ≠ 0 := by change k + 1 ≤ fuel at cap; omega
      obtain ⟨a,b,keep,child,hab,hb,hk,eval,hx,hy,words,budget,val,nodup,childSet⟩ :=
        binaryTransition (fuel := fuel) (history := history) nd width hf eq xy ordered (by simpa only [← eq] using fresh) pf
      refine ⟨a,b,if d then 1 else 0,keep,child,hab,hb,by cases d <;> decide,hk,eval,
        monoBlockedClear val old rule,?_,?_,?_,?_,budget,nodup,?_,k,?_,?_⟩
      · simp only [hx,hy]; cases d <;> exact pf
      · simp only [hx,hy,← List.mem_toFinset]; cases d <;> exact fresh
      · simp only [hx,hy]; cases d <;> exact old
      · simp only [hx,hy]; cases d <;> exact words
      · intro w hw
        have hm := List.mem_toFinset.mpr hw
        rw [childSet] at hm
        rcases Finset.mem_insert.mp hm with rfl | hU
        · have av : ∀ w ∈ ws, Masked mask w := masked
          apply maskedGate av
          have hx : x ∈ ws := by rw [← List.mem_toFinset,eq]; simp
          have hy : y ∈ ws := by rw [← List.mem_toFinset,eq]; simp
          exact Or.inr ⟨x,y,Or.inr (Or.inr hx),Or.inr (Or.inr hy),by cases d <;> simp [binWord]⟩
        · apply masked
          rw [← List.mem_toFinset, eq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU)
      · rw [budget]
        change k + 1 ≤ fuel at cap
        omega
      · rwa [childSet]
    by_cases order : ws.idxOf x < ws.idxOf y
    · exact advance he xy order fresh old rule tail
    · apply advance (x := y) (y := x)
      · rw [he, Finset.insert_comm]
      · exact xy.symm
      · omega
      · simpa only [binWord_comm d y x] using fresh
      · simpa only [binWord_comm d y x] using old
      · simpa only [binWord_comm d y x] using rule
      · simpa only [binWord_comm d y x] using tail

def kwTableSize (table : (Nat × Nat × (Nat → List Nat))) : Nat := table.1

def unpackKW (dictionary fieldBits width word : Nat) : List Nat :=
  (Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun i next data =>
      let slot := unpack data fieldBits i
      if slot == 0 then [] else unpack dictionary 24 (slot-1) :: next data) width) word

def packKW (width : Nat) (ws : List Nat) : Nat :=
  let packed := (List.rec (motive := fun _ => Nat → Nat) id
    (fun w _ next acc => next ((acc <<< 24) ||| w)) ws) 0
  packed <<< (24 * (width - ws.length))

def kwLookup (table : (Nat × Nat × (Nat → List Nat))) (i : Nat) : Option (List Nat) :=
  if i < kwTableSize table then some (table.2.2 i) else none

theorem kwLookupInside {table : (Nat × Nat × (Nat → List Nat))} {i : Nat} {ws : List Nat}
    (lookup : kwLookup table i = some ws) : i < kwTableSize table := by
  by_contra! h
  simp [kwLookup, Nat.not_lt.mpr h] at lookup

def kwWordsEq (a b : List Nat) : Bool :=
  (List.rec (motive := fun _ => List Nat → Bool)
    (fun ys => List.rec true (fun _ _ _ => false) ys)
    (fun x _ next ys => List.rec false (fun y tail _ => Nat.beq x y && next tail) ys) a) b

theorem kwWordsEqSpec {a b : List Nat} (h : kwWordsEq a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [kwWordsEq]
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      change (Nat.beq x y && kwWordsEq xs ys) = true at h
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
      rw [Nat.beq_eq.mp head, ih tail]

def kwSearch (entries : (Nat × Nat × (Nat → List Nat))) (key : List Nat) (limit lo hi : Nat) : Bool :=
  let packed := packKW entries.2.1 key
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo + hi) / 2
        let stored := packKW entries.2.1 (entries.2.2 mid)
        if Nat.beq packed stored then
          match kwLookup entries mid with
          | none => false
          | some ws => kwWordsEq key ws
        else if Nat.blt packed stored then next lo mid else next (mid + 1) hi
      else false) limit) lo hi

def kwFind (entries : (Nat × Nat × (Nat → List Nat))) (key : List Nat) : Bool :=
  kwSearch entries key (entries.1.log2 + 2) 0 entries.1

theorem kwSearchSpec {entries : (Nat × Nat × (Nat → List Nat))} {key : List Nat} {limit lo hi : Nat}
    (ok : kwSearch entries key limit lo hi = true) : ∃ i : Nat, kwLookup entries i = some key := by
  induction limit generalizing lo hi with
  | zero => contradiction
  | succ limit ih =>
    let mid := (lo + hi) / 2
    let stored := packKW entries.2.1 (entries.2.2 mid)
    let packed := packKW entries.2.1 key
    change (if Nat.blt lo hi then
        if Nat.beq packed stored then
          match kwLookup entries mid with
          | none => false
          | some ws => kwWordsEq key ws
        else if Nat.blt packed stored then kwSearch entries key limit lo mid
          else kwSearch entries key limit (mid + 1) hi
      else false) = true at ok
    split at ok
    · split at ok
      · split at ok
        · contradiction
        next ws entry =>
          have eq : key = ws := kwWordsEqSpec ok
          exact ⟨mid, by rwa [eq]⟩
      · split at ok <;> exact ih ok
    · contradiction

theorem kwFindSpec {entries : (Nat × Nat × (Nat → List Nat))} {key : List Nat} (ok : kwFind entries key = true) :
    ∃ i : Nat, kwLookup entries i = some key := kwSearchSpec ok

def kwReferences (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (entries memo : (Nat × Nat × (Nat → List Nat))) (ws : List Nat) : Bool :=
  (kwFind entries ws || kwFind memo ws) ||
    maps.any (fun f => let image := imageWords f ws; kwFind entries image || kwFind memo image)

def kwHintFind (packed budget lo hi token : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ next first endAt =>
      if Nat.blt first endAt then
        let mid := (first + endAt) / 2
        let entry := (packed >>> (34 * mid)) &&& ((1 <<< 34) - 1)
        let code := entry >>> 18
        if Nat.beq code token then entry &&& ((1 <<< 18) - 1)
        else if Nat.blt token code then next first mid else next (mid + 1) endAt
      else 0) budget) lo hi

def kwHintLookup (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (entries memo : (Nat × Nat × (Nat → List Nat)))
    (ws : List Nat) (hint : Nat) : Bool :=
  if hint == 0 then false
  else
    let code := hint - 1
    let table := if (code / 16) % 2 == 0 then entries else memo
    match kwLookup table (code / 32) with
    | none => false
    | some stored =>
      let transform := code % 16
      if transform == 0 then kwWordsEq ws stored
      else
        match maps[transform - 1]? with
        | none => false
        | some f => kwWordsEq (imageWords f ws) stored

theorem kwHintSpec {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))} {entries memo : (Nat × Nat × (Nat → List Nat))}
    {ws : List Nat} {hint : Nat} (ok : kwHintLookup maps entries memo ws hint = true) :
    ∃ key i, (kwLookup entries i = some key ∨ kwLookup memo i = some key) ∧
      (key = ws ∨ ∃ f ∈ maps, key = imageWords f ws) := by
  unfold kwHintLookup at ok
  split at ok
  · contradiction
  next good =>
    let index := (hint - 1) / 32
    let table := if (hint - 1) / 16 % 2 == 0 then entries else memo
    change (match kwLookup table index with
      | none => false
      | some stored =>
        if (hint - 1) % 16 == 0 then kwWordsEq ws stored
        else match maps[(hint - 1) % 16 - 1]? with
             | none => false
             | some f => kwWordsEq (imageWords f ws) stored) = true at ok
    split at ok
    · contradiction
    next stored found =>
      have member : kwLookup entries index = some stored ∨ kwLookup memo index = some stored := by
        unfold table at found
        split at found
        · exact Or.inl found
        · exact Or.inr found
      refine ⟨stored,index,member,?_⟩
      split at ok
      · exact Or.inl (kwWordsEqSpec ok).symm
      · split at ok
        · contradiction
        next f hf =>
          exact Or.inr ⟨f,List.mem_of_getElem? hf,(kwWordsEqSpec ok).symm⟩

def kwReferenceCheck (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (entries memo : (Nat × Nat × (Nat → List Nat)))
    (ws : List Nat) (hint : Option Nat) : Bool :=
  match hint with
  | none => kwReferences maps entries memo ws
  | some code => kwHintLookup maps entries memo ws code

theorem kwReferenceSpec {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))} {entries memo : (Nat × Nat × (Nat → List Nat))}
    {ws : List Nat} {hint : Option Nat}
    (ok : kwReferenceCheck maps entries memo ws hint = true) :
    ∃ key i, (kwLookup entries i = some key ∨ kwLookup memo i = some key) ∧
      (key = ws ∨ ∃ f ∈ maps, key = imageWords f ws) := by
  cases hint with
  | some code => exact kwHintSpec ok
  | none =>
    have ref {key : List Nat} (lookup : (kwFind entries key || kwFind memo key) = true) :
        ∃ i, kwLookup entries i = some key ∨ kwLookup memo i = some key := by
      rcases Bool.or_eq_true_iff.mp lookup with he | hm
      · obtain ⟨i,hi⟩ := kwFindSpec he; exact ⟨i,Or.inl hi⟩
      · obtain ⟨i,hi⟩ := kwFindSpec hm; exact ⟨i,Or.inr hi⟩
    rcases Bool.or_eq_true_iff.mp ok with base | image
    · obtain ⟨i,hi⟩ := ref base
      exact ⟨ws,i,hi,Or.inl rfl⟩
    · obtain ⟨f,hf,hm⟩ := List.any_eq_true.mp image
      obtain ⟨i,hi⟩ := ref hm
      exact ⟨_,i,hi,Or.inr ⟨f,hf,rfl⟩⟩

noncomputable def kwColor (fuel : Nat) (ws : List Nat) : Bool :=
  if ws.length == fuel + 1 then PackedRect.fastRect ws else PackedRect.packedClass ws fuel

noncomputable def kwPruned (fuel : Nat) (ws : List Nat) : Bool :=
  ws.length > fuel + 1 || !kwColor fuel ws || !PackedRect.covR (PackedRect.orFast ws)

noncomputable def kwClosed (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (entries memo : (Nat × Nat × (Nat → List Nat))) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (hint : Option Nat := none) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 || !PackedRect.covR (PackedRect.orFast ws) ||
    (!ws.contains 4095 && (fuel == 0 || kwReferenceCheck maps entries memo ws hint || !kwColor fuel ws))

def kwSortedAfter (previous : Nat) (ws : List Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w _ next prior => Nat.blt prior w && next w) ws) previous

theorem kwSortedSpec {previous : Nat} {ws : List Nat} (valid : kwSortedAfter previous ws = true) :
    (previous :: ws).Pairwise (· < ·) := by
  induction ws generalizing previous with
  | nil => simp
  | cons w tail ih =>
    change (Nat.blt previous w && kwSortedAfter w tail) = true at valid
    obtain ⟨less, sorted⟩ := Bool.and_eq_true_iff.mp valid
    exact List.Pairwise.cons_cons_of_trans (Nat.blt_eq.mp less) (ih sorted)

def kwStateValid (ws : List Nat) : Bool :=
  kwSortedAfter 0 ws && (ws.all fun w => w &&& 16777215 == w)

theorem kwStateValidSpec {ws : List Nat} (valid : kwStateValid ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked 16777215 w := by
  simp only [kwStateValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Masked] at valid
  refine ⟨?_, valid.2⟩
  exact (List.pairwise_cons.mp (kwSortedSpec valid.1)).2.imp (fun h => Nat.ne_of_lt h)

noncomputable def kwAfterCover (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (next memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  ws.length > fuel + 1 ||
    (!ws.contains 4095 && (fuel == 0 || kwReferenceCheck maps next memo ws (some hint) || !kwColor fuel ws))

def kwCoverRest (ws : List Nat) (x y : Nat) : Nat :=
  List.rec 0 (fun w _ next => if w == x || w == y then next else PackedRect.rectW' w ||| next) ws

def kwCoverAdd (rest x y out : Nat) (keep : Nat) : Nat :=
  let left := if keep.testBit 0 then PackedRect.rectW' x else 0
  let right := if keep.testBit 1 then PackedRect.rectW' y else 0
  (rest ||| PackedRect.rectW' out) ||| (left ||| right)

def kwForceWord (word : Nat) (cont : Nat → Bool) : Bool :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem kwForceWordEq (word : Nat) (cont : Nat → Bool) :
    kwForceWord word cont = cont word := by cases word <;> rfl

def kwForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => kwForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem kwForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    kwForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change kwForceWord w (fun v => kwForceWords ws (fun rest => cont (v :: rest))) = _
    rw [kwForceWordEq, ih]

def kwRetainedCount (size keep : Nat) : Nat :=
  (size + 1 - (if keep.testBit 0 then 0 else 1)) - (if keep.testBit 1 then 0 else 1)

def kwCachedRest (ws cols : List Nat) (x y : Nat) : Nat :=
  (List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun w _ more cs => List.rec 0 (fun c tail _ =>
      if Nat.beq w x || Nat.beq w y then more tail else Nat.lor c (more tail)) cs) ws) cols

theorem kwCachedRestEq (ws : List Nat) (x y : Nat) :
    kwCachedRest ws (PackedRect.mapW' ws) x y = kwCoverRest ws x y := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (if Nat.beq w x || Nat.beq w y then kwCachedRest ws (PackedRect.mapW' ws) x y
      else PackedRect.rectW' w ||| kwCachedRest ws (PackedRect.mapW' ws) x y) = _
    rw [ih]
    rfl

def kwCachedAdd (rest x y out : Nat) (keep : Nat) : Nat :=
  (rest ||| out) ||| ((if keep.testBit 0 then x else 0) ||| (if keep.testBit 1 then y else 0))

theorem kwCachedAddEq {ws : List Nat} {a b : Nat} (ha : a < ws.length) (hb : b < ws.length)
    (rest out keep : Nat) :
    kwCachedAdd rest ((PackedRect.mapW' ws).getD a 0) ((PackedRect.mapW' ws).getD b 0)
      (PackedRect.rectW' out) keep = kwCoverAdd rest (ws.getD a 0) (ws.getD b 0) out keep := by
  rw [PackedRect.mapW'_eq]
  simp only [kwCachedAdd, kwCoverAdd, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.map_some,
    Option.getD_some, PackedRect.rectW'_eq]

def kwScanWords (check : Nat → Nat → Bool) (ws : List Nat) (start : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w _ rest i => check i w && rest (i+1)) ws) start

theorem kwScanAt {check : Nat → Nat → Bool} {ws : List Nat} {start i : Nat}
    (ok : kwScanWords check ws start = true) (inside : i < ws.length) :
    check (start+i) (ws.getD i 0) = true := by
  induction ws generalizing start i with
  | nil => simp at inside
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => exact head
    | succ i =>
      have e : start+i.succ = (start+1)+i := by omega
      rw [e]
      exact ih tail (by simpa using inside)

def kwScanPairs (check : Nat → Nat → Nat → Nat → Bool) (ws : List Nat) (start : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w tail rest i => kwScanWords (check i w) tail (i+1) && rest (i+1)) ws) start

theorem kwScanPairAt {check : Nat → Nat → Nat → Nat → Bool} {ws : List Nat} {start a b : Nat}
    (ok : kwScanPairs check ws start = true) (lt : a < b) (inside : b < ws.length) :
    check (start+a) (ws.getD a 0) (start+b) (ws.getD b 0) = true := by
  induction ws generalizing start a b with
  | nil => simp at inside
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases b with
    | zero => omega
    | succ b =>
      have eb : start+b.succ = (start+1)+b := by omega
      rw [eb]
      cases a with
      | zero => exact kwScanAt head (by simpa using inside)
      | succ a =>
        have ea : start+a.succ = (start+1)+a := by omega
        rw [ea]
        exact ih tail (by omega) (by simpa using inside)

noncomputable def kwCheckState (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (next memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) (ws : List Nat) (hints : Nat → Nat) : Bool :=
  let n := ws.length
  kwStateValid ws && (n ≤ 64) && !ws.contains 4095 &&
    kwForceWords (PackedRect.mapW' ws) (fun columns =>
      kwScanPairs (fun a x b y =>
          kwForceWord (kwCachedRest ws columns x y) (fun rest =>
            treeBlock 0 2 (fun op =>
              let z := if op == 0 then x &&& y else x ||| y
              (z == 0 || z == 16777215 || stock.contains z || ws.contains z) ||
                kwForceWord (PackedRect.rectW' z) (fun out =>
                  treeBlock 0 4 (fun keep =>
                    (kwRetainedCount n keep > (fuel-1)+1) ||
                    !PackedRect.covR (kwCachedAdd rest (columns.getD a 0) (columns.getD b 0) out keep) ||
                    kwForceWords (kwMove fuel ws x y z keep).2.1
                      (fun child => kwAfterCover maps next memo (fuel-1) child (hints (gateToken a b op keep)))))))) ws 0)

noncomputable def kwFastStateTerm :
    {f : Bool → List Nat → List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) → (Nat × Nat × (Nat → List Nat)) → (Nat × Nat × (Nat → List Nat)) →
      Nat → List Nat → (Nat → Nat) → Bool // f = kwCheckState} := by
  refine ⟨?algorithm, ?proof⟩
  case proof =>
    delta kwCheckState treeBlock kwScanPairs kwScanWords kwCachedRest kwCachedAdd PackedRect.mapW' PackedRect.rectW' PackedRect.rectRowMask PackedRect.rectRepeat kwAfterCover kwReferenceCheck kwHintLookup
      kwMove keepWord insertWord kwWordsEq imageWords mixMove mixStep kwForceWords kwForceWord kwColor kwLookup kwTableSize packKW unpackKW
    beta_reduce
    exact rfl

noncomputable def kwFastState := kwFastStateTerm.1

theorem kwFastStateEq : kwFastState = kwCheckState := kwFastStateTerm.2

noncomputable def kwCheckNodeIn (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (here next memo : (Nat × Nat × (Nat → List Nat))) (hints : Nat → Nat → Nat) (fuel i : Nat) : Bool :=
  match kwLookup here i with
  | none => false
  | some ws => kwForceWords ws (fun known => kwFastState dom stock maps next memo fuel known (hints i))

noncomputable def kwCheckNode (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))) (hints : (Nat → Nat → Nat → Nat)) (fuel i : Nat) : Bool :=
  kwCheckNodeIn dom stock maps (levels fuel) (levels (fuel-1)) (memo (fuel-1)) (hints fuel) fuel i

noncomputable def kwCheckRoots (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (entries memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) fun token =>
    kwClosed maps entries memo (rootState stock fuel token)

theorem kwLocal {stock ws : List Nat} {k fuel : Nat}
    (nd : ws.Nodup) (cap : k ≤ fuel)
    (plan : MonoPlan false 16777215 4095 stock k ws.toFinset) :
    ¬ ws.length > fuel + 1 ∧ PackedRect.covR (PackedRect.orFast ws) = true ∧ kwColor fuel ws = true := by
  obtain ⟨cover, coloring⟩ := packedValidClass nd cap plan
  have card := (liveWordSize (monoPlanLive plan)).2
  rw [List.toFinset_card_of_nodup nd] at card
  exact ⟨by omega, by simpa only [PackedRect.orFastEq] using cover,
    by simpa only [kwColor, PackedRect.fastRectEq, PackedRect.packedClassEq] using coloring⟩

noncomputable def kwCheckMemoIn (table : (Nat × Nat × (Nat → List Nat))) (fuel i : Nat) : Bool :=
  match kwLookup table i with
  | none => false
  | some ws => kwForceWords ws (fun known => kwStateValid known && kwPruned fuel known)

noncomputable def kwCheckMemo (memo : (Nat → (Nat × Nat × (Nat → List Nat)))) (fuel i : Nat) : Bool :=
  kwCheckMemoIn (memo fuel) fuel i

theorem kwMemoSound {stock : List Nat} {memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {fuel : Nat}
    (certified : treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    ∀ (i : Nat) (ws : List Nat), kwLookup (memo fuel) i = some ws → ∀ k ≤ fuel,
      ¬ MonoPlan false 16777215 4095 stock k ws.toFinset := by
  intro i ws hm k cap plan
  have inside := kwLookupInside hm
  have checked := treeBlock_at certified (Nat.zero_le i) (by simpa using inside)
  simp only [kwCheckMemo, kwCheckMemoIn, hm, kwForceWordsEq, Bool.and_eq_true] at checked
  have ⟨card, cover, color⟩ := kwLocal (kwStateValidSpec checked.1).1 cap plan
  simp [kwPruned, card, cover, color] at checked

theorem kwClosedSound {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    (autos : ∀ f ∈ maps, KWAuto 4095 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 16777215 w)
    {entries memo : (Nat × Nat × (Nat → List Nat))} {state : (Nat × List Nat × List (Nat × Nat × Nat))} {hint : Option Nat}
    (refutes : ∀ (i : Nat) (ws : List Nat), kwLookup entries i = some ws → ∀ k ≤ state.1,
      ¬ MonoPlan false 16777215 4095 stock k ws.toFinset)
    (refuteMemo : ∀ (i : Nat) (ws : List Nat), kwLookup memo i = some ws → ∀ k ≤ state.1,
      ¬ MonoPlan false 16777215 4095 stock k ws.toFinset)
    (closed : kwClosed maps entries memo state hint = true)
    (viable : MonoViable false 16777215 4095 stock state) : False := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨nd, masked, k, cap, plan⟩ := viable
  change k ≤ fuel at cap
  obtain ⟨card, cover, color⟩ := kwLocal nd cap plan
  simp only [kwClosed, card, decide_false, cover, color, Bool.not_true, Bool.false_or,
    Bool.or_false, Bool.and_eq_true] at closed
  rcases Bool.or_eq_true_iff.mp closed.2 with hz | refs
  · have h0 : k = 0 := by rw [beq_iff_eq] at hz; omega
    subst k
    have mem : 4095 ∈ ws.toFinset := by rw [plan.1]; simp
    have absent : 4095 ∉ ws := by simpa using closed.1
    exact absent (List.mem_toFinset.mp mem)
  · obtain ⟨key,i,lookup,equiv⟩ := kwReferenceSpec refs
    have possible : MonoPlan false 16777215 4095 stock k key.toFinset := by
      rcases equiv with rfl | ⟨f,hf,rfl⟩
      · exact plan
      · rw [imageWordsSet f ws (fun w hw => (autos f hf).2 w (masked w hw))]
        exact monoImage (autos f hf).1 stockMasked (fun w hw => masked w (List.mem_toFinset.mp hw)) plan
    rcases lookup with hi | hi
    · exact refutes i key hi k cap possible
    · exact refuteMemo i key hi k cap possible

theorem kwUnionBit (ws : List Nat) (i : Nat) :
    (PackedRect.orFast ws).testBit i = true ↔ ∃ w ∈ ws, (PackedRect.rectW' w).testBit i = true := by
  induction ws with
  | nil => simp [PackedRect.orFast]
  | cons w ws ih =>
    change (PackedRect.rectW' w ||| PackedRect.orFast ws).testBit i = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨v,hv,ht⟩)
      · exact ⟨w, Or.inl rfl, h⟩
      · exact ⟨v, Or.inr hv, ht⟩
    · rintro ⟨v,rfl | hv, ht⟩
      · exact Or.inl ht
      · exact Or.inr ⟨v,hv,ht⟩

theorem kwRestBit (ws : List Nat) (x y : Nat) (i : Nat) :
    (kwCoverRest ws x y).testBit i = true ↔
      ∃ w ∈ ws, w ≠ x ∧ w ≠ y ∧ (PackedRect.rectW' w).testBit i = true := by
  induction ws with
  | nil => simp [kwCoverRest]
  | cons w ws ih =>
    change (if w == x || w == y then kwCoverRest ws x y
        else PackedRect.rectW' w ||| kwCoverRest ws x y).testBit i = true ↔ _
    by_cases hx : w = x <;> by_cases hy : w = y <;>
      simp only [hx, hy, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true, or_true, true_or,
        or_false, false_or, ↓reduceIte, Nat.testBit_or, ih, List.mem_cons]
    all_goals grind

theorem kwCoverChild {ws : List Nat} {x y w : Nat} {keep fuel : Nat}
    (nd : ws.Nodup) (xy : x ≠ y) (hx : x ∈ ws) (hy : y ∈ ws) :
    kwCoverAdd (kwCoverRest ws x y) x y w keep =
      PackedRect.orFast (kwMove fuel ws x y w keep).2.1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  unfold kwMove
  simp only [kwCoverAdd, kwUnionBit, insertWordMem, Bool.or_eq_true, Nat.testBit_or, kwRestBit]
  cases left : keep.testBit 0 <;> cases right : keep.testBit 1 <;>
    simp only [left, right, keepWord, Bool.false_eq_true, ite_true, ite_false, Nat.zero_testBit,
      or_false, false_or, nd.mem_erase_iff, (nd.erase x).mem_erase_iff] <;> grind

theorem insertWordLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change (if w ≤ x then w :: x :: xs else x :: insertWord w xs).length = _
    split <;> simp [ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem kwChildLength {ws : List Nat} {x y w : Nat} {keep fuel : Nat}
    (xy : x ≠ y) (hx : x ∈ ws) (hy : y ∈ ws) :
    kwRetainedCount ws.length keep = (kwMove fuel ws x y w keep).2.1.length := by
  have hy' : y ∈ ws.erase x := (List.mem_erase_of_ne xy.symm).mpr hy
  have lb : 0 < (ws.erase x).length := List.length_pos_of_mem hy'
  rw [List.length_erase_of_mem hx] at lb
  change (ws.length + 1 - (if keep.testBit 0 then 0 else 1)) -
    (if keep.testBit 1 then 0 else 1) =
      (insertWord w (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws))).length
  simp only [insertWordLength]
  cases left : keep.testBit 0 <;> cases right : keep.testBit 1 <;>
    simp only [left, right, Bool.false_eq_true, ite_true, ite_false, keepWord,
      List.length_erase_of_mem hx, List.length_erase_of_mem hy, List.length_erase_of_mem hy',
      Nat.sub_zero] <;> omega

theorem kwChildFrontier {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    {next memo : (Nat × Nat × (Nat → List Nat))} {hints : Nat → Nat} {fuel a b op keep : Nat} {ws : List Nat} {child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (checked : kwCheckState false stock maps next memo fuel ws hints = true)
    (ab : a < b) (hb : b < ws.length) (hop : op < 2) (hk : keep < 4)
    (out : Nat) (outEq : out = if op == 0 then ws.getD a 0 &&& ws.getD b 0 else ws.getD a 0 ||| ws.getD b 0)
    (proper : properWord 16777215 out) (fresh : out ∉ ws) (new : out ∉ stock)
    (childFuel : child.1 = fuel - 1)
    (childWords : child.2.1 = (kwMove fuel ws (ws.getD a 0) (ws.getD b 0) out keep).2.1) :
    kwClosed maps next memo child (some (hints (gateToken a b op keep))) = true := by
  simp only [kwCheckState, kwForceWordsEq, Bool.and_eq_true, decide_eq_true_eq] at checked
  have nd := (kwStateValidSpec checked.1.1.1).1
  have pair := kwScanPairAt checked.2 ab hb
  have hv := pair
  simp only [Nat.zero_add] at hv
  rw [kwForceWordEq] at hv
  have opv := treeBlock_at hv (i := op) (Nat.zero_le _) (by omega)
  let x := ws.getD a 0
  let y := ws.getD b 0
  have hx : x ∈ ws := by
    simpa [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a < ws.length by omega)]
      using List.getElem_mem (l := ws) (show a < ws.length by omega)
  have hy : y ∈ ws := by
    simpa [y, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb] using List.getElem_mem (l := ws) hb
  have xy : x ≠ y := by
    intro e
    simp [x,y,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,List.getElem?_eq_getElem (show a < ws.length by omega)] at e
    exact (Nat.ne_of_lt ab) (nd.getElem_inj_iff.mp e)
  rw [← outEq, kwForceWordEq] at opv
  have ok := treeBlock_at (by
    simpa [proper.1, proper.2, fresh, new] using opv) (i := keep) (Nat.zero_le _) (by simpa using hk)
  have addEq (rest w keep : Nat) := kwCachedAddEq (Nat.lt_trans ab hb) hb rest w keep
  simp only [List.getD_eq_getElem?_getD] at addEq
  rw [kwCachedRestEq, addEq] at ok
  change (decide (kwRetainedCount ws.length keep > (fuel-1)+1) ||
    !PackedRect.covR (kwCoverAdd (kwCoverRest ws x y) x y out keep) ||
    kwAfterCover maps next memo (fuel-1) (kwMove fuel ws x y out keep).2.1
      (hints (gateToken a b op keep))) = true at ok
  rw [kwChildLength (w := out) (fuel := fuel) xy hx hy,
    kwCoverChild (fuel := fuel) nd xy hx hy, ← childWords] at ok
  rcases Bool.or_eq_true_iff.mp ok with quick | rest
  · rcases Bool.or_eq_true_iff.mp quick with card | cut
    · rcases child with ⟨f,words,history⟩
      have cap : f = fuel - 1 := childFuel
      subst f
      unfold kwClosed
      exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl card)))
    · rcases child with ⟨f,words,history⟩
      simp [kwClosed, cut]
  · rcases child with ⟨f,words,history⟩
    change f = fuel - 1 at childFuel
    change words = _ at childWords
    change kwAfterCover maps next memo (fuel-1) words (hints (gateToken a b op keep)) = true at rest
    unfold kwAfterCover at rest
    rcases Bool.or_eq_true_iff.mp rest with tooMany | closed
    · simp [kwClosed, childFuel, tooMany]
    · unfold kwClosed
      rw [childFuel]
      exact Bool.or_eq_true_iff.mpr (Or.inr closed)

theorem kwLevelSound {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    {levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {hints : (Nat → Nat → Nat → Nat)} {budget : Nat}
    (autos : ∀ f ∈ maps, KWAuto 4095 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 16777215 w)
    (certified : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (levels fuel))
      (kwCheckNode false stock maps levels memo hints fuel) = true)
    (certMemo : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    ∀ fuel ≤ budget, ∀ (i : Nat) (ws : List Nat), kwLookup (levels fuel) i = some ws →
      ∀ k ≤ fuel, ¬ MonoPlan false 16777215 4095 stock k ws.toFinset := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro bf i ws fromLevel k cap plan
    have inside := kwLookupInside fromLevel
    have checked := treeBlock_at (certified fuel bf) (Nat.zero_le i) (by simpa using inside)
    have ok : kwCheckState false stock maps (levels (fuel-1)) (memo (fuel-1)) fuel ws (hints fuel i) = true := by
      simpa only [kwCheckNode, kwCheckNodeIn, kwFastStateEq, kwForceWordsEq, fromLevel] using checked
    have components := ok
    simp only [kwCheckState, Bool.and_eq_true, decide_eq_true_eq] at components
    obtain ⟨nd, masked⟩ := kwStateValidSpec components.1.1.1
    have width := components.1.1.2
    have absent : 4095 ∉ ws := by simpa using components.1.2
    have v : MonoViable false 16777215 4095 stock (fuel, ws, []) := ⟨nd,masked,k,cap,plan⟩
    have fuelPos : 0 < fuel := by
      by_contra! empty
      have kz : k = 0 := by omega
      subst k
      exact absent (List.mem_toFinset.mp (by rw [plan.1]; simp))
    rcases monoProgress width v with hit | ⟨a,b,op,keep,child,ab,hb,hop,hk,eval,allow,hproper,hfresh,hnew,childWords,childFuel,childOK⟩
    · exact absent hit
    have childClosed := kwChildFrontier ok ab hb hop hk _ rfl hproper hfresh hnew childFuel childWords
    apply kwClosedSound autos stockMasked _ _ childClosed childOK
    · intro j ys found k' bound
      change child.1 = fuel - 1 at childFuel
      rw [childFuel] at bound
      exact ih (fuel-1) (by omega) (by omega) j ys found k' bound
    · intro j ys found k' bound
      change child.1 = fuel - 1 at childFuel
      rw [childFuel] at bound
      exact kwMemoSound (certMemo (fuel-1) (by omega)) j ys found k' bound

theorem lowerKW {roots stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))} {levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {hints : (Nat → Nat → Nat → Nat)}
    {budget : Nat}
    (autos : ∀ f ∈ maps, KWAuto 4095 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 16777215 w)
    (rootMasked : ∀ w ∈ roots, Masked 16777215 w)
    (stockNd : stock.Nodup) (stockSub : ∀ w ∈ stock, w ∈ roots)
    (cover : ∀ w ∈ roots, properWord 16777215 w → w ∈ stock)
    (rootCheck : kwCheckRoots stock maps (levels budget) (memo budget) budget = true)
    (certified : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (levels fuel))
      (kwCheckNode false stock maps levels memo hints fuel) = true)
    (certMemo : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    MonoLower 16777215 roots 4095 (budget + 1) := by
  intro values build hit
  by_contra! short
  obtain ⟨k,S,hk,plan,sub⟩ := extractMonoPlan stockSub rootMasked (monoAdmissible build) hit
    (by unfold properWord; decide : properWord 16777215 4095)
  have stockCovers : S ⊆ stock.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (cover w (sub w hw) (liveWordProper (monoPlanLive plan) w hw))
  obtain ⟨token, ht, eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr stockCovers] at eq
  have ok := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using ht)
  apply kwClosedSound (state := rootState stock budget token) (memo := memo budget) autos stockMasked
    (kwLevelSound autos stockMasked certified certMemo budget (Nat.le_refl _))
    (kwMemoSound (certMemo budget (Nat.le_refl _))) ok
  have sublist := rootWordSublist stock token
  refine ⟨sublist.nodup stockNd, fun w hw => stockMasked w (sublist.subset hw), k, ?_, ?_⟩
  · change k ≤ budget
    omega
  · change MonoPlan false 16777215 4095 stock k (rootWords stock token).toFinset
    rwa [eq]

theorem monoBuildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : MonoBuilds mask small values) :
    MonoBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨a,b,ha,hb,g⟩ := build.1
    refine ⟨⟨a,b,availableWeaken supply ha,availableWeaken supply hb,g⟩, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem monoBuildsIndex {mask : Nat} (bank values : List Nat)
    (legal : ∀ i, i < values.length →
      MonoGate mask (bank ++ values.take i) (values.getD i 0)) :
    MonoBuilds mask bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons v vs ih =>
    have first := legal 0 (by simp)
    have tail : ∀ i, i < vs.length →
        MonoGate mask ((bank ++ [v]) ++ vs.take i) (vs.getD i 0) := by
      intro i hi
      simpa [List.take_succ_cons, List.append_assoc] using legal (i + 1) (by simpa using hi)
    refine ⟨by simpa using first, monoBuildsWeaken ?_ (ih (bank ++ [v]) tail)⟩
    intro w mem
    exact Or.inr (Or.inr (by simpa [or_comm] using mem))

theorem monoPrefixLower (values : List (BitVec rows)) (baseCount : Nat)
    (goal : BitVec rows) (minimum : Nat)
    (h : MonoLower (fullMask rows) ((values.take baseCount).map BitVec.toNat) goal.toNat minimum)
    (cap : values.length - baseCount < minimum)
    (legal : ∀ i, baseCount ≤ i → i < values.length →
      MonoGate (fullMask rows) ((values.take i).map BitVec.toNat) (values.getD i 0).toNat) :
    goal ∉ values := by
  intro hit
  let bank := (values.take baseCount).map BitVec.toNat
  let vals := (values.drop baseCount).map BitVec.toNat
  have builds : MonoBuilds (fullMask rows) bank vals := by
    apply monoBuildsIndex
    intro i hi
    have hb : baseCount + i < values.length := by
      have hi' : i < values.length - baseCount := by simpa [vals] using hi
      omega
    have step := legal (baseCount + i) (Nat.le_add_right ..) hb
    have pool : bank ++ vals.take i = (values.take (baseCount + i)).map BitVec.toNat := by
      simp only [bank, vals, ← List.map_take, ← List.map_append]
      rw [List.take_add]
    have value : vals.getD i 0 = (values.getD (baseCount + i) 0).toNat := by
      have eq := List.getD_map (l := values.drop baseCount) (f := BitVec.toNat) (n := i) (d := (0 : BitVec rows))
      simpa [vals, List.getD_eq_getElem?_getD, List.getElem?_drop] using eq
    rw [pool, value]
    exact step
  apply Nat.not_le_of_lt cap
  have av : AvailableWord (fullMask rows) (vals ++ bank) goal.toNat := by
    have hm : goal.toNat ∈ bank ++ vals := by
      have all : bank ++ vals = values.map BitVec.toNat := by simp [bank, vals, ← List.map_append]
      rw [all]
      exact List.mem_map_of_mem hit
    exact Or.inr (Or.inr (by simpa [List.mem_append, or_comm] using hm))
  simpa [vals] using h vals builds av

theorem monoIndexedConst {bank : List (BitVec rows)} {w : BitVec rows}
    (eq : w = BitVec.allOnes rows) :
    MonoGate (fullMask rows) (bank.map BitVec.toNat) w.toNat := by
  exact ⟨fullMask rows, 0, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (by simp [eq, fullMask])⟩

theorem monoIndexedPair {bank : List (BitVec rows)} {w a b : BitVec rows}
    (ha : a ∈ bank) (hb : b ∈ bank) (gate : w = a &&& b ∨ w = a ||| b) :
    MonoGate (fullMask rows) (bank.map BitVec.toNat) w.toNat := by
  refine ⟨a.toNat, b.toNat, Or.inr (Or.inr (List.mem_map_of_mem ha)),
    Or.inr (Or.inr (List.mem_map_of_mem hb)), ?_⟩
  rcases gate with rfl | rfl
  · exact Or.inl (BitVec.toNat_and ..)
  · exact Or.inr (BitVec.toNat_or ..)

def repGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | _ => 0

def repStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [repGateVal bank g]

theorem repGetDBit {rows : Nat} (bank : List (BitVec rows)) (i k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem repAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem repOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem repGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (repGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl
  · simp only [repGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, repAndBit, List.map_map]
    congr 1; apply List.map_congr_left; intro k _; exact repGetDBit bank i.val k
  · simp only [repGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, repOrBit, List.map_map]
    congr 1; apply List.map_congr_left; intro k _; exact repGetDBit bank i.val k

theorem repFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hmon : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl repStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (repStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [repStep, List.map_append, List.map_cons, List.map_nil,
        repGateBit bank i g (hmon g List.mem_cons_self).1]
    rw [ih (repStep bank g) (fun g' hg' => hmon g' (List.mem_cons_of_mem _ hg')), hstep]

theorem repMonoOfAv {mask : Nat} {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : MonoGate mask bank w :=
  ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem repGateMono {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    MonoGate (fullMask rows) (bank.map BitVec.toNat) (repGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact repMonoOfAv (by simpa [repGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact repMonoOfAv (by simpa [repGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [repGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact repMonoOfAv (by simpa [repGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact repMonoOfAv (by simpa [repGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [repGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen

theorem repMonoBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hmon : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ MonoBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl repStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := repGateVal bank g
    have hg := hmon g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (repStep bank g) (fun g' hg' => hmon g' (List.mem_cons_of_mem _ hg'))
    have eq : (repStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [repStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨repGateMono bank g hg.1 hg.2, monoBuildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

theorem repLowerOnRows {n m q : Nat} (rows : Fin q → Fin n × Fin m)
    (raw : List (BitVec q)) (goal : BitVec q) (minimum : Nat)
    (A : Fin n → Fin m → Bool)
    (inputs : ∀ i : Fin q, raw.map (fun w => w.getLsbD i.val) =
      PEqualNP.Represents.oneEach (rows i).1 (rows i).2)
    (output : ∀ i : Fin q, goal.getLsbD i.val = A (rows i).1 (rows i).2)
    (lower : MonoLower (fullMask q) (raw.map BitVec.toNat) goal.toNat minimum)
    (k : Nat) (h : PEqualNP.Represents.RepSizeAtMost A k) : minimum ≤ k := by
  obtain ⟨C, monotone, size, represents⟩ := h
  obtain ⟨values, length, builds, subset⟩ := repMonoBuilds raw C.gates monotone
  let bank := C.gates.foldl repStep raw
  have equal : bank.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let i : Fin q := ⟨j, hj⟩
    have hbits := repFoldBits raw i C.gates monotone
    have eval : (C.wires (PEqualNP.Represents.oneEach (rows i).1 (rows i).2)).getD C.output false =
        A (rows i).1 (rows i).2 := represents _ _
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun l => w.getD l false)])
      (PEqualNP.Represents.oneEach (rows i).1 (rows i).2)).getD C.output false = _ at eval
    rw [← inputs i, ← hbits] at eval
    change (bank.getD C.output 0).getLsbD i.val = goal.getLsbD i.val
    rw [output i, ← eval, ← repGetDBit]
  have available : AvailableWord (fullMask q) (values ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← equal, List.getD_eq_getElem?_getD]
    cases member : bank[C.output]? with
    | none => exact Or.inl rfl
    | some w => exact Or.inr (Or.inr (subset w (List.mem_of_getElem? member)))
  have bound := lower values builds available
  have gateCount : C.gates.length ≤ k := size
  omega

def c0b0Stock : List Nat := [30723, 98308, 591106, 917528, 1049056, 1188352, 2132009, 4198484, 8667264, 14681600]

def c0b0Map0Rows (i : Fin 24) : Fin 24 := ([11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)).getD i.val 0

def c0b0Map0 : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) := ([([(0xfff7fe, 0), (0x1, 11)], [(0x800, 11)])], c0b0Map0Rows)

def c0b0Maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) := [c0b0Map0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Autos : ∀ f ∈ c0b0Maps, KWAuto 4095 c0b0Stock f := by
  simp only [c0b0Maps, List.mem_cons, List.not_mem_nil, or_false]
  intro f h
  rcases h with rfl
  · change MonoAuto 4095 c0b0Stock c0b0Map0Rows ∧ _
    refine ⟨by unfold MonoAuto Function.Surjective; decide +kernel, ?_⟩
    intro w h
    exact wordMoveAgreement (by unfold Masked; decide +kernel) (by decide +kernel) h

def c0b0Dictionary : Nat := 0xef8f3be98f2be4defde4d8fde4cea9e456d4e44680e09e7de08e29e01654e00600cf55decd55d6c478d7c450d4adcdafadcdaba5c8ada4c8a98fc59e8f459a8e40988dc5868d458285c08484788384408061f87f61987d60f87f60987d5079f74f155e4915564078574010543189ed3089e92f8d3f2f8d3b298d2f298d2b21882d2088291fa71e1fa21c1f27fa1f271a1f05fa1e23f81e22181e01f81ba7061b270213a3e413a204127be3127a031223e01222001181e41079e31001e00f851e0f801c0f7d1b0f051a0e0018098506090502018004007803000600000204000200000080000004

def c0b0LevelsRead12 (i : Nat) : List Nat :=
  unpackKW c0b0Dictionary 7 10 (unpack 0x307102879244a99c3 70 (i - 0))

def c0b0LevelsAt12 : (Nat × Nat × (Nat → List Nat)) := (1, 10, c0b0LevelsRead12)

def c0b0LevelsRead11 (i : Nat) : List Nat :=
  if Nat.ble i 23 then
    unpackKW c0b0Dictionary 7 11 (unpack 0xc2050f224912a670c006102450f24895338600307163c92254ce18000183881e6d12a670c0000c1c40f246912a670c0060e2058f2489533860030710289a254ce1800018388143cc2254ce1800c1c40a1e5112a670c0060e2050f26895338600307102879254ce2800018388143c92267100000c1c40a1e4912b670c0060e2050f248953f8600307102879244a9dc30018388143c92254da1800c1c40a1e4912a690c0060e2050f24895338a00307102879244a99c40018388143c92254bd9c30c1c40a1e4912a58ce1860e2050f248942a670c307102879244915338618388143c81244a99c3 77 (i - 0))
  else
    unpackKW c0b0Dictionary 7 11 (unpack 0xe2050f28895338600007102879244ad9c30000388143c92254ad9c3001c40a1e4092254ce1800c2450f24895338600006102879644a99c30000308143c92354ce180001840a1e4912354ce180 77 (i - 24))

def c0b0LevelsAt11 : (Nat × Nat × (Nat → List Nat)) := (32, 11, c0b0LevelsRead11)

def c0b0LevelsRead10 (i : Nat) : List Nat :=
  if Nat.ble i 119 then
    if Nat.ble i 47 then
      if Nat.ble i 23 then
        unpackKW c0b0Dictionary 7 11 (unpack 0xc1c40a1e4913f88000060e2050f2489dc40000307102879244da2000018388143c92269100000c1c40a1e4913389180060e2050f24897b38800307102879244b19c40018388143c92258bd9c30c1c40a1e4912a87280060e2050f24895418600307102879244a9fc50018388143c92254f61800c1c40a1e4912a77100060e2050f24895368a00307102879244a9b440018388143c92254ce3000c1c40a1e4912a5eda1860e2050f248952c770c307102879244a96338a18388143c92248ce2000c1c40a1e4912454fe1860e2050f248922a6710307102879024a99c50018388143c81244ce200 77 (i - 0))
      else
        unpackKW c0b0Dictionary 7 11 (unpack 0xc1c40a1e6112a770c0060e2050f30895338a00307102879844a99c40018388143cc2254bd9c30c1c40a1e5512a670c0060e2050f28a99c50000307102879354ce2800018388143c9a267100000c1c40a1e4d12b670c0060e2050f268953b8600307102879344a9a430018388143c9a254ce2800c1c40a1e495b38a000060e2050f24aa2c90000307102879254fe2800018388143c92a77140000c1c40a1e495348a000060e2050f24a99c59800307102879254ce2c60018388143c92854ee1800c1c40a1e4942a67140060e2050f24915338a00307102879248a97b38618388143c9228920000 77 (i - 24))
    else
      if Nat.ble i 71 then
        unpackKW c0b0Dictionary 7 11 (unpack 0xc1c40f368953388000060e2079b44a97b38600307103cda254b19c300183881e6d12454ce1800c1c40b268953386000060e2058f24a99c50000307102c79244ce2000018388163c92254fe1800c1c40b1e4912a770c0060e2058f24895338a00307102c79244a99c40018388163c92254bd9c30c1c40a26a99c500000060e2051344ce200000030710289a254fe1800018388144d12a770c0000c1c40a268953686000060e2051344a9633860030710289a250a99c30018388144d12454ce1800c1c40a204d12a670c0060e2050f30a99c50000307102879844ce2000018388143cc2254fe180 77 (i - 48))
      else
        if Nat.ble i 95 then
          unpackKW c0b0Dictionary 7 11 (unpack 0xc1c58f248953b86000060e2c79244a9cc30000307163c92254da180001838b1e4912a690c0000c1c58f24895338a000060e2c79244a99c40000307163c92254bd9c3001838b1e4912a5ace1800c1c58f248942a670c0060e2c79244995338600307163c92248a99c3001838b1e48ea254ce1800c1c58f204912a670c0060e2c60f24895338600307143cc2254da180001838a1e6112454ce1800c1c50f248922a58ce1860e2079e44a99c30000307103cdaa671400000183881e6d13388000000c1c40f368953f86000060e2079b44a9dc30000307103cda254da18000183881e6d12a6714000 77 (i - 72))
        else
          unpackKW c0b0Dictionary 7 11 (unpack 0xc2050f225112a670c006102879124a99c50000308143c89244ce200001840a1e4492256ce1800c2050f224912a770c006102879124895348600308143c89244a99c5001840a1e40b2254ce1800c2048f36895338600006102451344a99c30000308122879254ce2800018409143c92267100000c2048a1e4912a7f0c006102450f248953b8600308122879244a99c50018409143c92254ce2000c2048a1e4912a5ece1860e2c79e44a99c30000307163ca2254ce180001838b1e4d12a670c0000c1c58f24a99c500000060e2c79244ce2000000307163c92256ce180001838b1e4912a7f0c000 77 (i - 96))
  else
    if Nat.ble i 167 then
      if Nat.ble i 143 then
        unpackKW c0b0Dictionary 7 11 (unpack 0xc2050f2c8953b8600006102879644a9b430000308143cb2254d2180001840a1e5912a67100000c2050f2c8952f670c006102879644a96338600308143cb2250a99c3001840a1e5912454ce1800c2050f26891aa670c006102879246a9fc30000308143c92354f2180001840a1e491aa770c0000c2050f248d5368600006102879246a99c50000308143c92354ce200001840a1e491aa62ce1800c2050f248d52f670c006102879246955338600308143c92252a99c3001840a1e4912554ce1800c2050f24891aa7f0c0061028792448d5368600308143c92246a99c4001840a1e4912354b19c3 77 (i - 120))
      else
        unpackKW c0b0Dictionary 7 11 (unpack 0xc2458f2489533860000612289a254ce1800000309143cca254ce180001848a1e4913388000000c2450f248953f8600006122879244a9dc30000309143c92254de180001848a1e4912a6d0c0000c2450f24895338800006122879244a97b38600309143c92254b19c3001848a1e4912554ce1800c2450f248922a670c006103cda246a99c30000308163cb2254ce180001840b1e4912354ce1800c2051126895338600006102881124895338600308143cca254ce180001840a1e611aa670c0000c2050f30891aa670c006102879744a99c30000308143cb226710000001840a1e5912a7f0c000 77 (i - 144))
    else
      if Nat.ble i 191 then
        unpackKW c0b0Dictionary 7 11 (unpack 0xe2050f24895b38a00007102879244ad9c40000388143c92256c19c3001c40a1e4912b5ece1800e2050f24895ae670c007102879244a95bb8600388143c92254adb43001c40a1e4912a56ce2800e2050f248942b670c007102879244915b38600388143c92248a95b3861c40a1e40aa254ce1800e2050f205112a670c007102879024a99c50000388143c81244ce200001c40a1e4092256ce1800e2050f204912a770c007102879024895348600388143c81244a99c5001858f2c8953386000000c2c792448d5338600006163c89244a99c3000030b1c3c92254ce180001848f36895338600000 77 (i - 168))
      else
        if Nat.ble i 215 then
          unpackKW c0b0Dictionary 7 11 (unpack 0x102879024891aa670c008122879444a99c30000409143c92256ce180002048a1e4912a56ce1800e2c79244ad9c30000007163c92254ad9c3000038b1e4092254ce180001c40f368952b670c0000e2058f28895338600007102c79244ad9c30000388163c92254ad9c3001c40a204d12a670c0000e20510248942a670c007102879844a95b38600388143ca2a6714000001c40a1e5112b670c0000e2050f288953f8600007102879444a9a430000388143c9a256ce180001c40a1e4912b810c0000e2050f24895bf8600007102879244addc30000388143c92256da180001c40a1e4912b690c000 77 (i - 192))
        else
          unpackKW c0b0Dictionary 7 11 (unpack 0x48a1e4912b670c000002450f248952b670c000102881124895338600008143cb2254ad9c3000040a1e491ab670c000002050f248d52b670c0001028792448d5b38600008143c92246a95b3860040a1e4492256ce180002050f205912a670c000 77 (i - 216))

def c0b0LevelsAt10 : (Nat × Nat × (Nat → List Nat)) := (226, 11, c0b0LevelsRead10)

def c0b0LevelsRead9 (i : Nat) : List Nat :=
  if Nat.ble i 287 then
    if Nat.ble i 143 then
      if Nat.ble i 71 then
        if Nat.ble i 23 then
          unpackKW c0b0Dictionary 7 10 (unpack 0xc1c40a1e555338a00307102879356ce2800c1c40a1e4d5459200307102879354d22800c1c40a1e4d13b8800307102879344d22000c1c40a1e495459600307102879254fe2cc0c1c40a1e495338d30307102879248ce2460c1c40a1e4922f6710307102879248a9fc50c1c40a1e4922a6718307102879245125800c1c40a1e491449400307102879245062000c1c40a1e491368918307102879244bdb440c1c40a1e4912c7710307102879244b19c60c1c40a1e4912a8314307102879244a9b460c1c40a1e49124892030710287924491fc4 70 (i - 0))
        else
          if Nat.ble i 47 then
            unpackKW c0b0Dictionary 7 10 (unpack 0xc1c40a26a9fc5000030710289aa67166000c1c40a26a99c58c0030710289a854ee1800c1c40a26a15338a0030710289a289200000c1c40a2689dc4000030710289a26d100000c1c40a26899c48c0030710289a255061800c1c40a26892338800307102881344ce2000c1c40a1e615459200307102879854fe2800c1c40a1e6153b8a00307102879854ce2c60c1c40a1e611449000307102879844fe2000c1c40a1e6113b8800307102879844ce2460c1c40a1e6112f6710307102879844a9fc50c1c40a1e6112a7710307102879844a99c6 70 (i - 24))
          else
            unpackKW c0b0Dictionary 7 10 (unpack 0xc1c40f36895338c00307103cda254bdb430c1c40f368952c770c307103cda254b19c50c1c40f36892338800307103cda248a9fc30c1c40f368922a6710307102c9aa67140000c1c40b26899c40000307102c9a254fe1800c1c40b268953b8600307102c79255164800c1c40b1e4953f8a00307102c79254ee2800c1c40b1e495338b18307102c79245124000c1c40b1e4913f8800307102c79244ee2000c1c40b1e491338918307102c79244bd9c40c1c40b1e4912a7f14307102c79244a9dc40c1c40b1e4912a671830710289aa8b24000 70 (i - 48))
      else
        if Nat.ble i 95 then
          unpackKW c0b0Dictionary 7 10 (unpack 0xc1c40f3c8953b8600307103cf2254ce2800c1c40f3c895338800307103cf2254bd9c30c1c40f36aa2c90000307103cdaa7f140000c1c40f36a9dc50000307103cdaa67166000c1c40f36a99c58c00307103cda454ce2800c1c40f369152f670c307103cda289200000c1c40f3689fc40000307103cda277100000c1c40f3689b440000307103cda267123000c1c40f36896338800307103cda258bd9c30c1c40f36895418600307103cda254fe2800c1c40f368953d8600307103cda254ee2000c1c40f36895368a00307103cda254da200 70 (i - 72))
        else
          if Nat.ble i 119 then
            unpackKW c0b0Dictionary 7 10 (unpack 0xc1c58f24755338a00307163c91d44ce2000c1c58f247512b670c307163c91d44a9a430c1c58f247512a6714307163c81e44a99c30c1c58f20495338a00307163c81244ce2000c1c58f204912a730c307163079344a99c30c1c58c1e495338a00307143cc2a67166000c1c50f30915338a00307143cc2254f61800c1c50f30895368a00307143cc2248ce2000c1c50f308922a7f0c307143cc2248a99c40c1c50f249162f670c307143c92454b19c50c1c50f248922c6710307103cf2a67140000c1c40f3c899c40000307103cf2254fe180 70 (i - 96))
          else
            unpackKW c0b0Dictionary 7 10 (unpack 0xc1c58f248a2480000307163c9227f100000c1c58f2489cc40000307163c92269100000c1c58f24899c48c00307163c9225ece2000c1c58f24896b38800307163c9225abd9c30c1c58f24895b98600307163c922550a1800c1c58f248953f8a00307163c92254e62800c1c58f24895398800307163c92254da2800c1c58f24895338c00307163c92254bdcc30c1c58f248952d6714307163c92250a9cc30c1c58f24893338800307163c9224ca9fc30c1c58f248932a6710307163c92248ce2000c1c58f248922a7f0c307163c92248a99c4 70 (i - 120))
    else
      if Nat.ble i 215 then
        if Nat.ble i 167 then
          unpackKW c0b0Dictionary 7 10 (unpack 0xc1c58f3c895338a00307163cf2254ce2000c1c58f3c8952f670c307163cf2250a99c30c1c58f28a99c50000307163ca1d44a99c30c1c58f26a99c50000307163c9a267100000c1c58f26895398600307163c9a254d21800c1c58f26895338a00307163c9a24ca99c30c1c58f24ad9c50000307163c92a7f140000c1c58f24a9dc50000307163c92a67166800c1c58f24a99c59800307163c92a67163000c1c58f24a15338a00307163c92654ce2800c1c58f249952f670c307163c92650a99c30c1c58f24915338a00307163c92454bd9c3 70 (i - 144))
        else
          if Nat.ble i 191 then
            unpackKW c0b0Dictionary 7 10 (unpack 0xc2048a1e4912a7f14308122879244a9dc40c2048a1e4912a67183071e7912a730c0000c1c79e44a9b4300003071e7912654ce1800c1c79e449153386003071e6d12454b19c30c1c792449952d670c3071e48ea254e61800c1c7923a8932a670c307183c91d44a99c30c1c59344a9b430000307164d12854ce1800c1c593449153386003071648ea250a99c30c1c59026895338600307164091d44a99c30c1c58f3e895338600307163cf2a67140000c1c58f3c899c40000307163cf2254fe1800c1c58f3c8953b8600307163cf2254d2180 70 (i - 168))
          else
            unpackKW c0b0Dictionary 7 10 (unpack 0xc2050f22495459200308143c89244ee2000c2050f22491348800308143c81644ce2000c2048f36a99c50000308123cda267100000c2048f368953f8600308123cda254ee1800c2048f36895338a00308123cda254ce2000c2048f368952f670c30812289aa67140000c2048a26899c4000030812289a254fe1800c2048a268953b8600308122879255164800c2048a1e4953f8a00308122879254ee2800c2048a1e495338b18308122879245124000c2048a1e4913f8800308122879244ee2000c2048a1e491338918308122879244bd9c4 70 (i - 192))
      else
        if Nat.ble i 239 then
          unpackKW c0b0Dictionary 7 10 (unpack 0xc2050f2c8922a7f0c308143cb2248a99c40c2050f268d5338a00308143c92554ce2800c2050f2495531670c308143c92554bd9c30c2050f248d62f670c308143c92354fe2800c2050f248d53e8600308143c92354f22000c2050f248d53b8800308143c92354da2800c2050f248d5368800308143c92354ce3000c2050f248d5316d0c308143c92354bdb430c2050f248d52c6714308143c9234aa9fc30c2050f248d2aa6710308143c9224aa9fc30c2050f24892aa6710308143c92246b19c40c2050f24891aa830c308143c92246a9b44 70 (i - 216))
        else
          if Nat.ble i 263 then
            unpackKW c0b0Dictionary 7 10 (unpack 0xc2050f308d531670c308143cc2354bd9c30c2050f30891aa7f0c308143cc2246a99c40c2050f2e899c40000308143cba254ee1800c2050f2ca153b8600308143cb2454bd9c30c2050f2c8a2480000308143cb227f100000c2050f2c89dc40000308143cb226d100000c2050f2c89a440000308143cb2267123000c2050f2c897b38800308143cb2258bd9c30c2050f2c895439400308143cb2255061800c2050f2c8953d8600308143cb2254ee2000c2050f2c895368800308143cb2254bdb430c2050f2c8952c770c308143cb2248ce200 70 (i - 240))
          else
            unpackKW c0b0Dictionary 7 10 (unpack 0xc2079b448d53686003081e6d12354ce2000c2079b448d52c670c308163cb2267100000c2058f2c8953f8600308163cb2254ee1800c2058f2c895338800308163cb2254bd9c30c2058f248d5338a00308163c92354bd9c30c2058f24891aa7f0c308163c92246a99c40c2051126a99c500003081440ba254ce1800c2051022491338800308143cca267100000c2050f328953f8600308143cca254ee1800c2050f32895338800308143cca254bd9c30c2050f308d53f8600308143cc2354f21800c2050f308d5338a00308143cc2354ce200 70 (i - 264))
  else
    if Nat.ble i 431 then
      if Nat.ble i 359 then
        if Nat.ble i 311 then
          unpackKW c0b0Dictionary 7 10 (unpack 0xc2450f24897b38800309143c92258ce2000c2450f248962f670c309143c92255061800c2450f248953e8600309143c92254f61800c2450f248953b8800309143c92254de2000c2450f24895368800309143c92254bdbc30c2450f248952f6d0c309143c92254b1dc30c2450f248952c6714309143c9224ace2000c2450f24892aa7f0c309143c9224aa99c40c2450f24892338800309143c92248a9fc30c2450f248922a67103081e7912354ce1800c2079b46a99c500003081e6d1aa5ece1800c2079b449553386003081e6d12354fe180 70 (i - 288))
        else
          if Nat.ble i 335 then
            unpackKW c0b0Dictionary 7 10 (unpack 0xc2458f24899c40000309163c92254fe1800c2458f248953b8600309163c92254ce2800c2458f24895338800309163c92254bd9c30c2451344ce2000000309144d12a770c0000c2451344a9bc30000309144d12a6d0c0000c2451344a96338600309144d12554ce1800c2451344915338600309143cca267100000c2450f328953f8600309143cca254ee1800c2450f32895338800309143cca254bd9c30c2450f249552f670c309143c92454bd9c30c2450f248a2480000309143c92277100000c2450f2489bc40000309143c9226712300 70 (i - 312))
          else
            unpackKW c0b0Dictionary 7 10 (unpack 0xc2c70f248953b860030b1c3c92254d21800c2c70f24895338a0030b1c3c92254ce2000c2c70f248952f670c30b1c3c92250a99c30c2c70f204912a670c30a1e6512a6f0c0000c2879944a9b43000030a1e6512554ce1800c287994491533860030a1e611aa6d0c0000c287984695533860030a1e6112354da1800c28796449152c670c30a1e4912554b19c30c2479b44ce20000003091e6d12a770c0000c2479b44a9bc300003091e6d12a6d0c0000c2479b44a963386003091e6d12554ce1800c2479b44915338600309163c92a6714000 70 (i - 336))
      else
        if Nat.ble i 383 then
          unpackKW c0b0Dictionary 7 10 (unpack 0xc2c793448d533860030b1e491aa67140000c2c79246a97b3860030b1e4912754ce1800c2c7924495533860030b1e4912354fe1800c2c792448d539860030b1e4912354da1800c2c792448d533880030b1e4912354b59c30c2c7923a891aa670c30b1e44f2254ce1800c2c79124a99c5000030b1e4492267100000c2c7912489539860030b1e4492254ce2800c2c791248932a670c30b1e40b2254ce1800c2c70f2889533860030b1c3c9a254ce1800c2c70f24a99c5000030b1c3c92267100000c2c70f24895b3860030b1c3c92254fe180 70 (i - 360))
        else
          if Nat.ble i 407 then
            unpackKW c0b0Dictionary 7 10 (unpack 0xe2050f20495459200388143c81254d22800e2050f204913b880030e1e7912a670c0000c3879244a9cc3000030e1e4912a5ace1800c387923a89533860030c1c3c92254ce1800c2c7a144a99c3000030b1e7912354ce1800c2c79744a99c3000030b1e5913388000000c2c79644a9fc3000030b1e5912a770c0000c2c79644a9cc3000030b1e5912a6d0c0000c2c79644a9a43000030b1e5912a67100000c2c79644a97b3860030b1e5912a5ace1800c2c79644a1533860030b1e5912654ce1800c2c7964491533860030b1e58ea254ce180 70 (i - 384))
          else
            unpackKW c0b0Dictionary 7 10 (unpack 0xe2050f28a99c59800388143ca2a67163000e2050f26895c08600388143c9a256d21800e2050f26895b38a00388143c92856ce2800e2050f24915b0670c388143c92456bd9c30e2050f249152b6714388143c9225d021800e2050f24895c08a00388143c92256fe2800e2050f24895bb8800388143c92256da2800e2050f24895b68800388143c92256ce3000e2050f24895b06d0c388143c92256bdb430e2050f248952b6d14388143c92248ae0430e2050f248922b6710388143c81554ce2800e2050f20515338a00388143c81256ce280 70 (i - 408))
    else
      if Nat.ble i 503 then
        if Nat.ble i 455 then
          unpackKW c0b0Dictionary 7 10 (unpack 0xe2079b44a95b38a003881e6d12454ad9c30e2058f28a99c50000388163ca2254fe1800e2058f24895c08600388163c92256ce2800e2058f24895b38800388163c92256c19c30e2058f24895af670c388163c92254addc30e2058f248952b6714388144d12856ce1800e2051026899c4000038814409a254ee1800e2050f30895b38800388143cc2256bd9c30e2050f308952b770c388143cc2254ad9c50e2050f2a895b38600388143caa254d21800e2050f28ad9c50000388143ca2a8b240000e2050f28a9fc50000388143ca2a6914000 70 (i - 432))
        else
          if Nat.ble i 479 then
            unpackKW c0b0Dictionary 7 10 (unpack 0xe2c79244a95b38a0038b1e4912856ce1800e2c79244995b3860038b1e4912654ad9c30e2c792449152b670c38b1e48ea256ce1800e2c7903c89533860038b1e40aa254ce1800e2c7902889533860038b1e4092a67140000e2c79024899c4000038b1e4092256ce1800e2c7902489539860038b1e4092254d21800e2c79024895338a0038b1e409224ca99c30e2c60f24895b3860038b183c81244a99c30e28798449152b670c3881e7912a56ce1800e2079b44ad9c400003881e6d12b5ece1800e2079b44a95bb86003881e6d12a56da180 70 (i - 456))
          else
            unpackKW c0b0Dictionary 7 10 (unpack 0x102450f24895b0670c409143c92256bd9c3102450f248952b770c409143c92254ad9c50e2c81344a99c3000038b204912854ce1800e2c8123a89533860038b1e7912b670c0000e2c79e44a95b3860038b1e5112b670c0000e2c79344ad9c3000038b1e4912b810c0000e2c79244adfc3000038b1e4912b770c0000e2c79244adcc3000038b1e4912b6d0c0000e2c79244ada43000038b1e4912b67140000e2c79244ad9c4000038b1e4912b60ce1800e2c79244ad7b3860038b1e4912b5cce1800e2c79244ad6b3860038b1e4912a56e6180 70 (i - 480))
      else
        if Nat.ble i 551 then
          if Nat.ble i 527 then
            unpackKW c0b0Dictionary 7 10 (unpack 0x102879246955b3860040a1e491a554ad9c3102879244a55b3860040a1e4912556ce1801028792449552b670c40a1e4912357021801028792448d5bf860040a1e4912356da1801028792448d5b3880040a1e4912354adb43102879128895b3860040a1e44a2254d2180102879124895c0860040a1e4492256d2180102879124895b38a0040a1e40b22671000010287902c8953b860040a1e4092354ce280102479b44a95b38600409143ca2a6714000102450f288953f8600409143c9225702180102450f24895b38a00409143c92256ce200 70 (i - 504))
          else
            unpackKW c0b0Dictionary 7 10 (unpack 0x10288112489534860040a204492254ce280102879944a95b3860040a1e611aa56ce1801028798448d52b670c40a1e5912b7f0c000102879644ad9c4000040a1e5912a56ee180102879644a95b6860040a1e5912454ad9c31028793448d5b3860040a1e491ab810c000102879246addc3000040a1e491ab6d0c000102879246ad9c5000040a1e491ab6710000102879246ad933860040a1e491ab62ce180102879246ad833860040a1e491ab5ece180102879246a95bc860040a1e491aa56ee180102879246a95b6860040a1e491aa56ce280 70 (i - 528))
        else
          if Nat.ble i 575 then
            unpackKW c0b0Dictionary 7 10 (unpack 0x122879244adb43000048a1e4912b6710000122879244ad833860048a1e4912b5ece180122879244a95bb860048a1e4912a56de180122879244a95b6860048a1e4912556ce1801228792449552b670c48a1e4912454ad9c3103cda246a95b3860040b1e5912a56ce180102c792448d5b3860040b1e4912354ad9c3102889244ad733860040a205d12a670c000102881644a1533860040a204912954ce18010288112a89533860040a2044a2254ce180102881124a99c5000040a20449226710000102881124895b3860040a204492254ee180 70 (i - 552))
          else
            unpackKW c0b0Dictionary 7 10 (unpack 0x590224912a670c000163cb2254ad9c3000058f24891ab670c000163c92246a95b3860058f224912b670c000163c81644a99c3000058f204912354ce180163879244ad9c3000058e1e4912a56ce18016387902489533860048b1e4912b670c000122c79244a95b3860048a1e6512a56ce180122879244ae043000048a1e4912b6f0c000 70 (i - 576))

def c0b0LevelsAt9 : (Nat × Nat × (Nat → List Nat)) := (591, 10, c0b0LevelsRead9)

def c0b0LevelsRead8 (i : Nat) : List Nat :=
  if Nat.ble i 311 then
    if Nat.ble i 143 then
      if Nat.ble i 71 then
        if Nat.ble i 23 then
          unpackKW c0b0Dictionary 7 9 (unpack 0xc1c40f369153f8a183881e6d22a6718307103cda2892c0060e2079b45062000c1c40f3689b448c183881e6d12c7710307103cda258ce3060e2079b44aa0c50c1c40f36895368c183881e6d1248920307103cda248fe2060e2059355164800c1c40b26a9fc50018388164d5338b18307102c9a289200060e2059344ee2000c1c40b26899c48c18388144d545960030710289aa7f166060e2051354ce34c0c1c40a26919c48c18388144d144960030710289a26d123060e205134492248 63 (i - 0))
        else
          if Nat.ble i 47 then
            unpackKW c0b0Dictionary 7 9 (unpack 0xc1c58f20795338a1838b1e40f226710307163c81244e62060e2c60f26a99c50c1c50f30a9fc5981838a1e6122a7f14307143cc2249124060e287984491fc40c1c50f24916338c183881e795459200307103cf2a7f140060e2079e54ee2800c1c40f3ca99c58c183881e791449000307103cf227f100060e2079e44ee2000c1c40f3c899c48c183881e7912a7f14307103cf2254ee2060e2079e44a99c60c1c40f36aa2cb00183881e6d53f8b30307103cdaa671a6060e2079b48ce246 63 (i - 24))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0xc1c58f26895398a1838b1e4953f8b34307163c92a7f166060e2c79254ce34d0c1c58f24a99c6981838b1e4942a7314307163c92667123060e2c7924ca9fc50c1c58f24995338c1838b1e492338918307163c92454fe2860e2c79248a99c60c1c58f248a144001838b1e491398918307163c9225ee62060e2c79244b59c60c1c58f24895428a1838b1e4912a7318307163c9224d124060e2c7924499fc40c1c58f2489244901838b1e491247f10307163c91d56ce2860e2c7923a89a44 63 (i - 48))
      else
        if Nat.ble i 95 then
          unpackKW c0b0Dictionary 7 9 (unpack 0xc1c5923aa15338a1838b207d12a670c30716409a267100060e2c81344a9cc30c1c59024755338a1838b2048ea26710307163cfaa67140060e2c79f44ce2000c1c58f3e895338a1838b1e7953f8a00307163cf2a77140060e2c79e54ce2c60c1c58f3ca15338a1838b1e791449000307163cf227f100060e2c79e44d22000c1c58f3c899c48c1838b1e7912f6710307163cf2254fe2860e2c79e44a99c60c1c58f28755338a1838b1e4d32a6714307163c9a273100060e2c79344d2200 63 (i - 72))
        else
          if Nat.ble i 119 then
            unpackKW c0b0Dictionary 7 9 (unpack 0xc1c79e44999c4001838f3c8932a7f0c3071e7912654ce2060e3cf2248ce2000c1c79e449153f861838f3c8922a67103071e6d22c5ece1860e3cda454b19c50c1c79b4491633881838f24996af670c3071e4932a5ace2860e3c9224cb59c40c1c7923a995338a1838f247513988003071e48ea256e61860e3c91d44a9cc50c1c7903c89539861838c1e48eaa6714307167d12854ce1860e2c9aa67166000c1c59350a99c5001838b269942a670c307164d12854e61860e2c9a248ce200 63 (i - 96))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0xc2048f3689fc400184091e6d13b8800308123cda26712306102479b44a9fc50c2048f368953b88184091e6d12a671830812289aa8b24006102451354fe2800c2048a26a99c58c18409144d144900030812289a27710006102451344ce2460c1c91d4ca15338618390247512a730c3071e7d12a730c0060e3cfa24ca99c30c1c79e54ce2cd001838f3ca99c598003071e7932a67140060e3cf2650a99c30c1c79e48a99c5001838f3c89cc400003071e7912a73140060e3cf2254da280 63 (i - 120))
    else
      if Nat.ble i 215 then
        if Nat.ble i 167 then
          unpackKW c0b0Dictionary 7 9 (unpack 0xc2050f32899c48c1840a1e6512f6710308143cca254ee206102879846a9fc50c2050f308d53c881840a1e611aa6718308143cba27710006102879648ce2460c2050f2c917b3881840a1e591449600308143cb228928006102879644da2460c2050f2c897b6881840a1e591248920308143c92554fe28610287924aa99c60c2050f248d6338c1840a1e491aa8314308143c92354da306102479b55164800c2048f36a9fc500184091e6d53b8a00308123cdaa6716306102479b4512400 63 (i - 144))
        else
          if Nat.ble i 191 then
            unpackKW c0b0Dictionary 7 9 (unpack 0xc2079b4aa99c5001840f369552f670c3081e6d1ac5ece186103cda354fe2800c2079b46a9b45001840f368d5338c003081e6d1aa5eda186103cda354b19c50c2079b449553f861840f36892aa67103081e6d12358ce206103cda246aa0c30c2079b448d536881840b1e591449000308163cb227710006102c79644ce2460c2058f2c897b3881840b1e5912a7710308163c92354fe286102c79246a99c60c2051126aa2c9001840a205d1338800308143cca28920006102879944ee200 63 (i - 168))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0xc2451344ce246001848a26895418600309144d125671000612289a248ce2000c2450f328a248001848a1e6513b8800309143cca26712306122879944bd9c40c2450f328953b881848a1e492b38918309143c9255ece206122879248ce2460c2450f24917b3881848a1e491418800309143c9226f12306122879244bdbc40c2450f248963b881848a1e4912c6718309143c9224b12406122879244922480c2079e46a99c5001840f3c8d52f670c3081e7912354fe186103cf2246a99c4 63 (i - 192))
      else
        if Nat.ble i 263 then
          if Nat.ble i 239 then
            unpackKW c0b0Dictionary 7 9 (unpack 0xc2479b44b19c4001848f368962f670c3091e6d12a830c006123cda254da2000c2479b44a97b6861848f368952c770c3091e6d12a58ce286123cda24ace2000c2479b44919c4001848b1e495459200309163c92a7f14006122c79254ee2800c2458f24a99c58c1848b1e491449000309163c9227f10006122c79244ee2000c2458f24899c48c1848b1e4912f6710309163c92254fe286122c79244a9dc40c2458f24895338c1848a268a2480000309144d13b880000612289a26f10000 63 (i - 216))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0xc2c70f24897b3881858e1e4912a7f1430b1c3c92254ce306163879024a99c50c2c70f2049133881850f328953e860030a1e6512a7b0c006143cca24ace2000c28799449553f861850f32892aa671030a1e651246710006143cca248a9fc30c287994491533881850f308d53e860030a1e611aa6d14006143cc234aa9fc30c287984695533881850f249562f670c30a1e492aa58ce286143c9224ab19c40c2479b4512400001848f3689dc400003091e6d1378800006123cda26712300 63 (i - 240))
        else
          if Nat.ble i 287 then
            unpackKW c0b0Dictionary 7 9 (unpack 0xc2c7913ca99c5001858f2279133880030b1e44f2254ce286163c8924ca99c50c2c7912489cc4001858f224912a731430b1e40b226710006163c81644a9cc30c2c71344a1533861858e204d12a670c30b1c3ca2a6714006163879354ce2800c2c70f26899c4001858e1e4d12a690c30b1c3c9a254ce286163879256ce2800c2c70f24a9fc5001858e1e4953b8a0030b1c3c92a6716306163879250a99c50c2c70f248a248001858e1e4913f880030b1c3c9226910006163879244ce246 63 (i - 264))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0xc2c7963a899c4001858f2c7512a690c30b1e4d1aa6714006163c9a24ea99c30c2c793448d539861858f249d5338a0030b1e493aa5ece186163c92554ce2800c2c7924aa97b3861858f248d6af670c30b1e491aa7f14006163c92354e62800c2c79246a9b45001858f248d5338c0030b1e491aa5ee6186163c92354b59c50c2c792449d53f861858f24893aa671030b1e4912554fe186163c9224aa99c40c2c792448d6b3881858f24891aa850c30b1e4912354e6206163c91d46a99c5 63 (i - 288))
  else
    if Nat.ble i 455 then
      if Nat.ble i 383 then
        if Nat.ble i 335 then
          unpackKW c0b0Dictionary 7 9 (unpack 0xc2cb1d44a153386185902c7512a670c30b1e851338800006163cfa246a99c30c2c79e46a99c5001858f3c8d52f670c30b1e7912354fe186163cf2246a99c40c2c79744ce200001858f2e89539860030b1e591449000006163cb227f100000c2c79644e6200001858f2c89a44000030b1e591338918006163cb225ece2000c2c79644b59c4001858f2c896af670c30b1e5912a850c006163cb2254e62000c2c79644a97b9861858f2c8942a730c30b1e591266710006163cb2248ce200 63 (i - 312))
        else
          if Nat.ble i 359 then
            unpackKW c0b0Dictionary 7 9 (unpack 0xe2050f30895b38c1c40a1e555b38a00388143caaa6914007102879455165800e2050f28a9fc5981c40a1e515338d30388143c92456ce307102879244adb460c3cf2246a9cc3001879e448d536860030f36892aa58ce1861e58ea254e61800c3c9224ea96b386187923a891aa730c30f227912a730c0061e44f224ca99c30c3879f44a99c3001870f2689539860030e1e4912d67100061c3c9225abd9c30c3879244a96b38a1870f248942a730c30c1c3c9a254ce186183879254ce280 63 (i - 336))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0xe2c60f24ad9c5001c58c1e4092a671438a1e6112456ce207103cf2256ce2000e2079e44ad7b3861c40f3c8952b770c3881e7912a56ce287103cda456bd9c30e2079b48a95b38a1c40f36895bb88003881e6d12b6d10007103cda256ce3000e2079b44ad7b6861c40f368952b6d143881e6d12456ce207102c79455164800e2058f28a9fc5001c40b1e515338b18388163c9225702287102c79244addc40e2058f24895b38c1c40a26a15b38a0038814409a27710007102879844addc4 63 (i - 360))
      else
        if Nat.ble i 407 then
          unpackKW c0b0Dictionary 7 9 (unpack 0xe2c79244ad839861c58f24895af730c38b1e4912b5ce6187163c92256b59c50e2c79244a95b98a1c58f248942b730c38b1e491265702187163c9224cadfc30e2c79244995b3881c58f248922b671038b1e48ea25702187163c91d44ada430e2c7923a895b38a1c58f20795338a0038b1e40f226710007163c81e44a9a430e2c7903c895338a1c58f20555338a0038b1e40a2a6714007163c81256ce2800e2c79024995338a1c58f2049139880038b1e4092256e6187163c81244a9cc5 63 (i - 384))
        else
          if Nat.ble i 431 then
            unpackKW c0b0Dictionary 7 9 (unpack 0xe2c79e44ad9c4001c58f3c895af670c38b1e7912b5cce187163cf2254ad9c50e2c79456ce280001c58f28a99c5980038b1e50ea256ce187163c9a257021800e2c79344adcc3001c58f24a15b38a0038b1e4932b6714007163c92656c19c30e2c7924cad7b3861c58f249952b671438b1e4932856ce187163c92456bd9c30e2c79248a95b38a1c58f2489740860038b1e4912b850c007163c92257022800e2c79244adfc5001c58f24895b98a0038b1e4912b7310007163c92256ce300 63 (i - 408))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0xe3c9224cad6b3861c7923a895b9860038f247512656ce1871e40f2254e61800e3c81e4499533861c610247512a670c38c1e48ea256ce1871648ea256b99c30e2c91d44a15b3861c5903e89533860038b207912854ce1871640a9d44a99c30e2c8143a89533861c59026899c4000038b204d12a730c00716409a24ca99c30e2c81244a1539861c59024755338a0038b2048ea26710007164091d44ad9c30e2c8123a89534861c590247512a671438b1e7912b810c007163cf2256fe180 63 (i - 432))
    else
      if Nat.ble i 527 then
        if Nat.ble i 479 then
          unpackKW c0b0Dictionary 7 9 (unpack 0x102879246ad8b6862050f248d5b06d0c40a1e491ab5eda188143c92354adb45102879246955c0862050f248d2ab671040a1e491255702188143c9224aad9c41028792448d5b6882050f205913b88004091e6d12b6710008123cda256bd9c3102479b44a95bb862048f368952b6714409143ca2a8b24008122879454fe280102450f28a99c58c2048a1e4912b8114409143c92256ee208122879244ad9c60e4091d44a9cc3001c79e44adcc3000038f3c8932a56ce1871e7912454ad9c3 63 (i - 456))
        else
          if Nat.ble i 503 then
            unpackKW c0b0Dictionary 7 9 (unpack 0x102879944a95bb862050f308d5b3880040a1e611ab62ce188143cc2356bd9c3102879846a95bc862050f308d52b671440a1e6112356ce208143cb2256ee200102879644adb44002050f2c8922b671040a1e4d1ab6714008143c92556c99c310287924aad8b3862050f24955b0670c40a1e492ab5ece188143c92554ad9c5102879246ae045002050f248d5bf8a0040a1e491ab7910008143c92356ee200102879246adb45002050f248d5b6880040a1e491ab6718008143c92356c9b43 63 (i - 480))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0x122879244adbc4002450f24895b6880048a1e4912b60de189143c92256bdbc3122879244ad7b6862450f24892ab810c48a1e4912556ce209143c92248ad9c4103cf2246a95b3862079b46ad7b3860040f368d52b67140081e6d12554ad9c3103cda246ad9c4002079b448d52b6d0c40b1e5912b6710008163cb2254addc3102c79246ad833862058f248d5af670c40b1e491aa56ce288163c92246ae043102c792448d5b388205102e899c4000040a2044aaa6714008143cca256ce200 63 (i - 504))
      else
        if Nat.ble i 575 then
          if Nat.ble i 551 then
            unpackKW c0b0Dictionary 7 9 (unpack 0x163879244a15b3862c70f205512a670c58e1e40a2254ce18b1c3c81254ce280163879024899c4002c70f204912b670c58e1e4092254d218b1c3c81244a99c5143cca24aa95b38628799449152b670c50f308d2aa56ce1891e6d12a56da180122c79244ae043002458f24895b3880048b1e4912b60ce189163c92256bd9c3122c79244a95bb862458f248952b671448a1e6512b6710009143cca256bd9c3122879944a95bb862450f24955b0670c48a1e492ab5ece189143c92256ee200 63 (i - 528))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0x163c91d448d5b3862c79124895b9860058f224912b671400b1e449224cad9c3163c81e448d533862c7902c899c4000058f205912a730c00b1e4092354ce280163c812449d533862c79024891aa730c58e204d12a670c00b1c4092250a99c3163879444ad9c3002c70f26895b3860058e1e4912b810c00b1c3c92256fe180163879244addc3002c70f24895b4860058e1e4912b671400b1c3c92256ce200163879244ad833862c70f24895af670c58e1e4912b5cce18b1c3c92254ad9c5 63 (i - 552))
        else
          if Nat.ble i 599 then
            unpackKW c0b0Dictionary 7 9 (unpack 0x164089e44a99c3002c8112a89533860059022495338a0000b20449226710000164089244a9cc3002c81124895338a00590224912654ce18b1e7912354ad9c3163cb2256fe180002c79644ad9c4000058f2c8952b730c00b1e491ab6714000163c92356c19c3002c79246ad7b3860058f248d52b671400b1e4912756ce180163c9224ea95b3862c792449552b670c58f24891ab810c00b1e4912356fe180163c92246adcc3002c792448d5b3880058f24891ab5ace18b1e4912354adcc3 63 (i - 576))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0xe1e4912b5ace1801c3c91d44ad9c300387902489539860060e1e4912b670c00c1c3c81244a99c31640ba254ce180002c81644a153386005902c7512a670c00b2048ea246a99c3 63 (i - 600))

def c0b0LevelsAt8 : (Nat × Nat × (Nat → List Nat)) := (609, 9, c0b0LevelsRead8)

def c0b0LevelsRead7 (i : Nat) : List Nat :=
  if Nat.ble i 95 then
    if Nat.ble i 47 then
      if Nat.ble i 23 then
        unpackKW c0b0Dictionary 7 8 (unpack 0xc2079b46aa0c50c2079b46a9b460c1cfa650a99c30c1c81f44a9cc30c1c8123a89cc40c1c79f4ca99c50c1c79f44e62000c1c79e54fe2cd0c1c79e54fe2cc0c1c79e4ca9fc50c1c79e48a9fc50c1c79e449a2480c1c79e4499fc40c1c79e44922480c1c79e4491fc40c1c79b48b19c60c1c7924cb59c60c1c7903c89cc40c1c59f50a99c50c1c59354fe2cc0c1c59350a9cc50c1c59344922480c1c5903e899c40c1c5902689cc4 56 (i - 0))
      else
        unpackKW c0b0Dictionary 7 8 (unpack 0xc2c71350a99c50c2c71026899c40c2c70f2689a440c2879944962480c2879944922480c287924ab19c60c2479b4ace2460c2479b48ce2460c2479b45062000c2479b44de2460c2479b44b1dc40c2479b44b19c60c2479b44962480c2479b44922480c245134ace2460c2451348ce2460c2451344de2460c2451344962480c2451344922480c2079e46a9fc50c2079e46a99c60c2079b4aa9fc50c2079b4aa99c60c2079b46b19c6 56 (i - 24))
    else
      if Nat.ble i 71 then
        unpackKW c0b0Dictionary 7 8 (unpack 0xc3070f26a99c50c2c8163a899c40c2c79f46a99c50c2c79e46a9fc50c2c79e46a99c60c2c79744e62000c2c7964cce2460c2c79648ce2460c2c796450a2000c2c79644e62460c2c79644bdcc40c2c796449a2480c2c79644922480c2c7963a89a440c2c7934ea99c50c2c79346a9cc50c2c7924ea9fc50c2c7924ea99c60c2c7924aa9fc50c2c7924aa99c60c2c79246b59c60c2c79246aa1450c2c79246a9cc60c2c7902c89cc4 56 (i - 48))
      else
        unpackKW c0b0Dictionary 7 8 (unpack 0xe2c7924cadfc50e2c7924cad9c60e2c79248ad9c60e2c79244ae1450e2c79244adcc60e2079e44addc40e2079e44ad9c60e2079b48ad9c60e2079b44adb460c40b1d44a9cc30c3cf2354e62800c3cf2354da2800c3cda558bd9c30c3cda554b19c50c3cda24ab19c40c3cb1d44e62000c3c9275abd9c30c3c92754b59c50c3c9224eb59c40c3c91d46a9cc50c3c89e4ca99c50c3c89e44e62000c389a250a9cc30c3879244b59c6 56 (i - 72))
  else
    if Nat.ble i 143 then
      if Nat.ble i 119 then
        unpackKW c0b0Dictionary 7 8 (unpack 0xe40fa254e61800e4091d44e62000e4091d44a9cc50e3cf224cadfc30e3cf224cad9c40e3cf2248ad9c40e3c92656b59c50e3c91d44adcc50e3c81e4ca99c50e3c81e44e62000e308123aa99c50e2c91d44ba0430e2c81f44ce2000e2c8153aa99c50e2c8143aa99c50e2c81344e62000e2c79e44ba0430e2c79e44adfc50e2c79e44ad9c60e2c79454fe2cc0e2c79454ce34c0e2c7943aad9c50e2c79250adcc50e2c7924cae045 56 (i - 96))
      else
        unpackKW c0b0Dictionary 7 8 (unpack 0x123cda256bdb43122c79244addc4122c79244ad9c6122879944addc4103cf2356bd9c3103cf2354ad9c5103cf2246ad9c4103cda556bd9c3103cda554ad9c5103cda356ce300103cda356bdb43103cda354adb45103cda24aad9c4103cda246adb44102c79644addc4102c79246ad9c6102879944addc4102879846ade44102879846ad9c610287924aad9c6102879246adb46102479b44addc4102479b44ad9c60e48ea650ad9c3 56 (i - 120))
    else
      if Nat.ble i 167 then
        unpackKW c0b0Dictionary 7 8 (unpack 0x163c92246ae143163c92246adcc4163c91d46ad9c5163c8924cad9c5163c89244adcc5163c81e46a99c5163c81644e6200163c8124ea99c5163c81246a9cc5163881344ce200163879456ce280163879344ae043163879250ad9c5163879244ba043163879244ae045163879244adfc5163879244ad9c616387902aa99c5163879028a99c5163879024ad9c5143cca24aad9c4143cca248ad9c4143cc234aad9c4123cda256da200 56 (i - 144))
      else
        if Nat.ble i 191 then
          unpackKW c0b0Dictionary 7 8 (unpack 0x164089244a9cc5163cf2356bd9c3163cf2354ad9c5163cf2246adfc3163cf2246ad9c4163cb2256e6200163c92756ce280163c92756c19c3163c92756bd9c3163c92754ad9c5163c92556bd9c3163c92554ad9c5163c9235702280163c92356fe280163c92356e6280163c92356ce300163c92356c1cc3163c92356bdcc3163c92356b59c5163c92354adcc5163c9224eae043163c9224eadfc3163c9224ead9c4163c9224aad9c4 56 (i - 168))
        else
          unpackKW c0b0Dictionary 7 8 (unpack 0x2058ea254e61802048ea246a9cc32044f2254e61802044f224ca99c31e4912756b59c31e48ea246adcc31c4092250a9cc31c3c92256b59c51c3c91d44ae043183879256ce280183879024a99c51640ba267100001640ba254e61801640b2250a9cc31640b1d44ce200164091d46a99c5164089e54ce280164089e44ce200164089e44a99c5164089554ce28016408924ca99c5164089244e6200 56 (i - 192))

def c0b0LevelsAt7 : (Nat × Nat × (Nat → List Nat)) := (214, 8, c0b0LevelsRead7)

def c0b0LevelsRead6 (i : Nat) : List Nat :=
  unpackKW c0b0Dictionary 7 7 (unpack 0x102c7513988008123a8d5398a4089e4ca99c52044f22731000f249d5ad67147923a8d5b98a2c81744e6200163cf2356fe28b1e791ab671858f249d5c08a2c7924eadfc5163c92756ce30b1e492ab671858f248d5c28a2c79246adcc6103cf2356ce3081e6d2ab671840f368d5b68c1c81f44e62000c40b1d44e62061e6d2ac671830f249d6b38c183903e89cc4 49 (i - 0))

def c0b0LevelsAt6 : (Nat × Nat × (Nat → List Nat)) := (23, 7, c0b0LevelsRead6)

def c0b0Levels : (Nat → (Nat × Nat × (Nat → List Nat)))
  | 12 => c0b0LevelsAt12
  | 11 => c0b0LevelsAt11
  | 10 => c0b0LevelsAt10
  | 9 => c0b0LevelsAt9
  | 8 => c0b0LevelsAt8
  | 7 => c0b0LevelsAt7
  | 6 => c0b0LevelsAt6
  | _ => (0, 0, fun _ => [])

def c0b0MemoRead11 (i : Nat) : List Nat :=
  if Nat.ble i 23 then
    unpackKW c0b0Dictionary 7 10 (unpack 0xe2050f245112a670c308143c92254d61800c2050f24895336b0c308143c91644a99c30c2050d1e4912a670c307142c79244a99c30c1c48a1e4912a670c307103c92254e21800c1c40f2489533710c307103c91b44a99c30c1c40a244d12a670c307102879b44a99c30c1c40a1e5912a670c307102879254ce1c50c1c40a1e491aa670c307102879244ce1c40c1c40a1e4912a8e00307102879244aa1c70c1c40a1e4912a710c307102879244a9ac30c1c40a1e4912a671c1860e2050f44a99c30418388143c922550c086102879244a99c3 70 (i - 0))
  else
    unpackKW c0b0Dictionary 7 10 (unpack 0xe2050f24895348600388143c92254cda43 70 (i - 24))

def c0b0MemoAt11 : (Nat × Nat × (Nat → List Nat)) := (26, 10, c0b0MemoRead11)

def c0b0MemoRead10 (i : Nat) : List Nat :=
  if Nat.ble i 119 then
    if Nat.ble i 47 then
      if Nat.ble i 23 then
        unpackKW c0b0Dictionary 7 9 (unpack 0xa18388143d12a660c388143d12b670c18612287a254ce1830c2050f46a99c3061838b1e89533860c30710287aa67141860e2050f44ce2020e2050f2889543041c40a1e4912b8608309143c922550c106102879644aa1820c2050f248d543041838b1e4912a8608307103cda2550c1060e2051344aa1820c1c40a1e495450418388143c922880440a1e5112a670c088143c92256ce1810c2c79244a99c3021840f36895338604308144d12a670c086102879254ce2810c2050f24899c4 63 (i - 0))
      else
        unpackKW c0b0Dictionary 7 9 (unpack 0xc1c40a268d5338618388144d133871030710289a2551c0060e2051344aa1c70c1c40a26895358618388144d12a671c30710289a254ce2860e2051344a99c40c1c40a244d5338a1838814489a26710307102879b54ce2860e2050f36899c40c1c40a1e6112a8e18388143cb226710307102879344aa3860e2050f24a9c450c1c40a1e495368a18388143c92a6b14307102879246ce2060e2050f2489c440c1c40a1e491358818388143c922571c307102879244aa4860e2050f2489548 63 (i - 24))
    else
      if Nat.ble i 71 then
        unpackKW c0b0Dictionary 7 9 (unpack 0xc1c48a1e4913388183882689533710c307104ce2254ce1860e2099a44a99c30c1c40f388953386183881e6d5338714307103cda354ce1860e2079b44ce1c40c1c40f36895438e183881e6d12a6b0c307103cda254d21860e2079844a9c430c1c40f288953886183881e4d12a710c307103c92254e61860e2079244a9c450c1c40f248953888183881e48daa6714307103c91b44ce2060e2079234a99c50c1c40f246913388183881e48d22551c307102c79244aa3860e2051354ce1c5 63 (i - 48))
      else
        if Nat.ble i 95 then
          unpackKW c0b0Dictionary 7 9 (unpack 0xc2050f248d5338e1840a1e4912a790c308143c92254de186102879244a9ac50c2050f2489535881840a1e49123551c308143c91654ce28610287922c899c40c2050f224912a8e1840a1a4d12a670c308143479254ce286102868f24899c40c2048f24895388618409143c922551c307163cc2254ce1860e2c79644a99c30c1c58f24a99c38a1838b1e491338710307163c922550e3860e2c79244a9ac30c1c50b1e495338a1838a163c9226710307123cda254ce1860e2451344a99c3 63 (i - 72))
        else
          unpackKW c0b0Dictionary 7 9 (unpack 0xc2051344a99b5861840a26891aa670c308144cba254ce186102891346a99c30c2050f4089533861840a1e6d1aa670c308143cc2254d6186102879654ce1c50c2050f2c899c3881840a1e5912a8e00308143cb22550e386102879644a9c430c2050f2c895338e1840a1e511aa670c308143ca2254d6186102879346a99c30c2050f2689535861840a1e495358a00308143c92a66d6286102879246ad9c30c2050f248d547001840a1e491aa871c308143c92354e2186102879246a9a43 63 (i - 96))
  else
    if Nat.ble i 167 then
      if Nat.ble i 143 then
        unpackKW c0b0Dictionary 7 9 (unpack 0xc2450f2489547001848a1e4912a871c309143c92254e2186122879244a9a430c2450f24895338e18411246912a670c3081e6d1aa670c006103cda254d61800c2079b44a99b5861840f368112a670c3081e5912a710c006103cb2254cdc430c207963489533861840f248d53886003081e491aa66e2186103c92246a9c430c20792368d533861840f24691aa670c3081e48d2254d6186103c89b44a99c30c207912489538861840b1e4912a6b0c308144d1aa670c00610289a254d6180 63 (i - 120))
      else
        unpackKW c0b0Dictionary 7 9 (unpack 0xe2050f24895348a1c40a1e4912a6910388143c92254ae387102879228a99c50e2050f2451133881c40a1e40922551c30b1e4912a6b0c006163c92254cdac30c2c7922c89533861850e1e4912a670c30a163cb2254ce186142c79246a99c30c2479244a9c43001848f2489533710c3091e48da254ce186123c91a44a99c30c245122689533861848a1e6d12a670c309143cc2254ce186122879444a99c30c2450f2689533861848a1e495338714309143c922670e206122879244ad9c3 63 (i - 144))
    else
      if Nat.ble i 191 then
        unpackKW c0b0Dictionary 7 9 (unpack 0xe2050f36895b3861c40a1e6112b670c388143cc2254d2187102879644ad9c30e2050f2a89533861c40a1e515338714388143ca2354ce187102879444ce1c40e2050f28895438e1c40a1e5112a770c388143ca2254e2187102879444a9b430e2050f2889535861c40a1e5112a6714388143c9a254d2187102879246ad9c30e2050f2489a44001c40a1e491336910388143c922571c007102879244ae1c70e2050f24895b8861c40a1e4912b6b0c388143c92256ce387102879244aa043 63 (i - 168))
      else
        if Nat.ble i 215 then
          unpackKW c0b0Dictionary 7 9 (unpack 0x10287912489534862050f20491aa670c40a1e4092254d6188143479444a99c3102868f24895b3862048a1e4912a690c38a163c92256ce187122879444a99c30e2450f24895b3861c410246912a670c3881e6d12a690c007103cda254cda430e2079444a9c43001c40f2889533710c3881e50d2254ce187103c92254adc430e2079234895b3861c40f246912a690c3881e40da254ce187103c81244a9c430e2058f2489534861c40a2689533690c388144d12a56ce187102899544a99c3 63 (i - 192))
        else
          unpackKW c0b0Dictionary 7 9 (unpack 0x9143ca2254ce180122879244a9a43002450f2489533690c48a1e48a2254ce189143c81244a99c3102879644a9a43002050f2c89533690c40a1e511aa670c008143ca2254d6180102879444a99b5862050f28891aa670c40a1e491aa690c008143c92354cda43102879244a95b5862050f24891aa690c40a1e48a2354ce188143c89444a99c3 63 (i - 216))

def c0b0MemoAt10 : (Nat × Nat × (Nat → List Nat)) := (233, 9, c0b0MemoRead10)

def c0b0MemoRead9 (i : Nat) : List Nat :=
  if Nat.ble i 167 then
    if Nat.ble i 71 then
      if Nat.ble i 23 then
        unpackKW c0b0Dictionary 7 8 (unpack 0x61838b1e899c4042450f24895c3042050f248d5c3041c58f24895c3041c40a1e51545041858f2c89543041848f3689543041848a2689543041848a1e49144041840a1e59144041838b1e49545041838b1e4914404183881e6d54504183881e6d1440418388144d5450418388144d144022c79244ad9c3022050f28a99c5021858f24a99c5021858f24899c4021840f36a99c5021840f36899c4021840a26a99c5021840a26899c4 56 (i - 0))
      else
        if Nat.ble i 47 then
          unpackKW c0b0Dictionary 7 8 (unpack 0xc1c40f36a9b450c1c40f36a9ac50c1c40f36a9a450c1c40f368d9c40c1c40f3689ac40c1c40f3689a440c1c40b26895470c1c40a26a9dc50c1c40a26a9b450c1c40a26a9ac50c1c40a268d9c40c1c40a2689fc40c1c40a2689ac40c1c40a26895490c1c40a26895480a1848a1e895330a1840a1e8d5330a1838b1e89533081840a1e899c4062450f44ad9c3062050f46ad9c3061c58f44ad9c3061848a1e899c4061838b1ea99c5 56 (i - 24))
        else
          unpackKW c0b0Dictionary 7 8 (unpack 0xc2050d26899c40c2048a26895470c1c79844a9cc30c1c58f30a99c50c1c58f30899c40c1c58f2c899c40c1c58f24aa2c90c1c58f24a9cc50c1c58f24a9b450c1c58f24a9ac50c1c58f24a9a450c1c58f2489dc40c1c58f2489b440c1c58f2489ac40c1c50f30a9b450c1c50f3089b440c1c48f36899c40c1c48a26899c40c1c41338a99c50c1c41338899c40c1c41334a99c50c1c41334899c40c1c40f38a99c50c1c40f38899c4 56 (i - 48))
    else
      if Nat.ble i 119 then
        if Nat.ble i 95 then
          unpackKW c0b0Dictionary 7 8 (unpack 0xc2051346a9b430c2051346a99c50c2051346a99c40c2051344a9e430c2051344a9bc30c205132ea99c50c205132e899c40c2051126899c40c2051126895470c2050f40899c40c2050f32895470c2050f30a9ac50c2050f308d5470c2050f2e895470c2050f2c89c440c2050f2c895480c2050f28a9ac50c2050f26a9ac50c2050f24a9e450c2050f24a9bc50c2050f248dfc40c2050f248d5490c2050f248d5480c2050d26a99c5 56 (i - 72))
        else
          unpackKW c0b0Dictionary 7 8 (unpack 0xc2079b44a9e430c2079b44a9bc30c2079b44a9ac50c2079b44a9ac40c2079b40a99c50c2079b40899c40c2079944a9c430c2079846a9c430c2079744a9c430c2079644a9cc30c2079644a9c440c2079634899c40c2079246a9c450c2079246a9c440c2079136a99c50c2079136899c40c2059344a9ac30c2058f2c895470c2058f24a9ac50c2051354d62800c2051354cdac50c2051346a9fc30c2051346a9e430c2051346a9dc3 56 (i - 96))
      else
        if Nat.ble i 143 then
          unpackKW c0b0Dictionary 7 8 (unpack 0xc2450f36899c40c2450f32895470c2450f30a99c50c2450f30899c40c2450f26899c40c2450f24a9b450c2450f2489fc40c2450f2489c440c2450f2489b440c2450f2489a440c2450f24895480c20b9a44a99c30c2089c44a99c30c2089344a9c430c2089234a99c50c2089234899c40c2079e44a9ac30c2079b54d62800c2079b54cdac50c2079b46a9fc30c2079b46a9e430c2079b46a9dc30c2079b46a9b430c2079b46a99c4 56 (i - 120))
        else
          unpackKW c0b0Dictionary 7 8 (unpack 0xc2499c44a99c30c2479e44a99c30c2479c44a99c30c2479b54ce1c50c2479b44ce1c40c2479b44aa1c70c2479b44a9fc30c2479b44a9a430c2479b44a99c40c2479944a9c430c2479244a9cc30c2479244a9c440c2479236899c40c2479234899c40c2459344a99c30c2458f24895470c2451354ce1c50c2451344ce1c40c2451344aa3800c2451344aa1c70c2451344a9fc30c2451344a99c70c2451344a99c40c2451226899c4 56 (i - 144))
  else
    if Nat.ble i 263 then
      if Nat.ble i 215 then
        if Nat.ble i 191 then
          unpackKW c0b0Dictionary 7 8 (unpack 0xe2050f24895c90e2050f24895c80c2c89344a99c30c2c79e44a9ac30c2c79944a99c30c2c79654ce1c50c2c79644ce1c40c2c79644aa1c70c2c79444a9ac30c2c79344a9ac30c2c79254d62800c2c79254cdac50c2c79246a9dc30c2c79244a9e430c2c79244a9d430c2c79244a9bc30c2c79244a9ac50c2c79244a9ac40c2c7922ca99c50c2c7922c899c40c2879844a9bc30c2870f24899c40c2858f2c899c40c249a254cdc43 56 (i - 168))
        else
          unpackKW c0b0Dictionary 7 8 (unpack 0xe2079434a99c50e2079244adc440e2079036a99c50e2079036899c40e2058f2489a440e2058f24895c70e2051344cda440e2051344adfc30e2051344ad9c40e205132aa99c50e205132a899c40e2051026a99c50e2051026895470e2050f3089a440e2050f2aa99c50e2050f28a9dc50e2050f28a9c450e2050f28a9b450e2050f28a9ac50e2050f2689a440e2050f26895c70e2050f24addc50e2050f24ada450e2050f248a044 56 (i - 192))
      else
        if Nat.ble i 239 then
          unpackKW c0b0Dictionary 7 8 (unpack 0x102479b44a9a43102479444a9c43102450f2489a44102450f24895c70e2c79844ad9c30e2c79644ad9c30e2c79444a9b430e2c79444a9a430e2c79244ae1c70e2c79244adac30e2879844adb430e2099a44ad9c30e2081c44a99c30e2081344a9c430e2081234a99c50e2081234899c40e2079e44a9a430e2079b44d22000e2079b44cda440e2079b44adfc30e2079b44aa0430e2079b44a9a450e2079b44a9a440e2079444a9cc3 56 (i - 216))
        else
          unpackKW c0b0Dictionary 7 8 (unpack 0x102879446a9b43102879446a9a43102879446a99c5102879444a9bc3102879346ad9c3102879246ae380102879246ae1c7102879246adfc3102879246ade43102879246adc43102879246ada43102879246ad9c7102879246aa043102879246a9a45102879246a9a44102879246a95c7102879244adac41028792448d5c7102879128a99c510287912489a44102879124895c710287902c89547102879024a9ac5102868f28a99c5 56 (i - 240))
    else
      if Nat.ble i 311 then
        if Nat.ble i 287 then
          unpackKW c0b0Dictionary 7 8 (unpack 0x102c79444a9ac310289a354ad9c3102889544a99c3102889344ad9c3102889344a9a43102881346a99c3102881344a9ac310288112489547102879b46ad9c3102879944a9a43102879846ad9c3102879846a9a43102879744a9a43102879644d2200102879644cda44102879644aa043102879644a9a44102879644a95c7102879454d6280102879454cdac5102879446ad9c3102879446a9fc3102879446a9e43102879446a9dc3 56 (i - 264))
        else
          unpackKW c0b0Dictionary 7 8 (unpack 0x122879244ae380122879244ae1c7122879244adfc3122879244addc3122879244adc43122879244ada43122879244ad9c7122879244aa043122879244a9a44122879244a95c7122879228899c4122879024899c4104491a44ad9c31040b1a44a99c3104089b44a99c3104089244a9c43103cda354ad9c3103cda254adac3103cda246a9a43103cb2254adc43103c92354adc43103c91a46ad9c3103c81644a9c43102c79644a9a43 56 (i - 288))
      else
        if Nat.ble i 335 then
          unpackKW c0b0Dictionary 7 8 (unpack 0x123cda254cda43123cda254ad9c3123c92254adc43123c91a44ad9c3123c81b44a99c3122c79444a99c3122c79244a9a4312289a254cda4312289a254ad9c3122899544a99c3122881344a99c3122879b44ad9c3122879944ad9c3122879944a9a43122879844ad9c3122879444ad9c3122879444a9fc3122879444a9dc3122879444a9bc3122879444a9b43122879444a9a43122879344ad9c3122879244d2200122879244cda44 56 (i - 312))
        else
          unpackKW c0b0Dictionary 7 8 (unpack 0x163c92254adac3163c81244a9ac3143879244ad9c3142c79246ad9c3123cda254d2180 56 (i - 336))

def c0b0MemoAt9 : (Nat × Nat × (Nat → List Nat)) := (341, 8, c0b0MemoRead9)

def c0b0Memo : (Nat → (Nat × Nat × (Nat → List Nat)))
  | 11 => c0b0MemoAt11
  | 10 => c0b0MemoAt10
  | 9 => c0b0MemoAt9
  | _ => (0, 0, fun _ => [])

def c0b0Hints : (Nat → Nat → Nat → Nat)
  | 12, i, token =>
    let offset := unpack 0xe80 6 i
    let ending := unpack 0xe80 6 (i + 1)
    kwHintFind 0x18720034461c400711870003c455c8011115710028455c0018115650050449c8015112710030449c001a1126500484496c00810f6e00144318400310c4f00104310801b10c4100704310002210966007c4259400b1096400844250801d10941006442500028109360098419940101065b00184193c002106410080418a8025106290090418a002a1036600ac40d940091036400b440d580011034e00c040d340131034c00c840d0802910341005c40d000341033600b840ca80271031e00b040c740231031c00d840198031100650038401900331005a00e8401640161005800f04010802f1004100784010003e100370000400d80381 6 offset ending token
  | 11, i, token =>
    let offset := unpack 0x2d6aee9ba167293a2f839f778dcc69d865e1625052b48107394c12dca322c771ac530f02d0881a02800 10 i
    let ending := unpack 0x2d6aee9ba167293a2f839f778dcc69d865e1625052b48107394c12dca322c771ac530f02d0881a02800 10 (i + 1)
    kwHintFind 0x156605bc4499817111259063843d9817510f65059443d9019210f5905b4425540211093505dc419681951065905ac419601971062a064c40d641691031d0678401681bf10059059c401601c11004a0034401081bd1004105cc401001c31002a06c4400781a91001206b0400441a11001007444559815911565054c4559015b11259062043d9417e10f59061043d3c17a10c6200b44255401f1094f05d84250c16e109350628419641571063505fc418a818f10359060840d0c16c1033505f440c781a31031d067040c701a61005905544012800b1004206d8401041611004006e8400d41791002a06c8400781a71001206a84004419f100100708461c014b115640544449c017c11264061843dc417010f6505d043d3417810934060c4199019110634068040d941721034305a840cd41941031d066840c701a41006406dc4012000b1004206d0401001b81003406f0400481a8100100700461c0145115700588449c415a1127005904499415e10c4105a0431001771094e0658425001981066406244190018b10628067440c701a21006406ac401381ae1004c06b4401001b01002806f8400401c91156604744559411711564047c449981231126504f84499014811259051843d9812510f59051043d3c13c10c6200ac4255401d1093604bc424d41271093405304196813510659046c419601371063604cc418d412d106340540418a813110359050840d0c13810335052840c7813d1005a07344016411910058073c401381c01004d0484401301c210036072c400d4129100340744400a81c911566036c455940d7115640374449980df1126504604499012211259048043d980e110f59047843d3c11610955006c4250c112109350490419681091065903644196010b10635039c418a810710359047040d3c11410343044040cd412a1031e04ec40c741321031c0560401681c5100590468401601c71004e06f0400ac0e01002a06c0455980c51156502fc455900c71126504084496410c10f59042843d3c10010c6200a4425540191093603a4424d40d11093403cc4196810310659030c419601051063603fc418d40e510634044c418a80fd10359041840d0c0fc1033504a040c781391005a06e4401640c11005806ec401381b81004d0324401301ba1003606cc400d40d510034070c400a81ad1187002d4455c40f21156503d8449900bd10f70041043d9010810f5a03f8425340fa109350438424d00ed106640404418d01341036503d040d6c0f01034d03e040cd41261031d04c040c701561006406d4401681b41005806d8400d01bd1002a06b8461c00af1157003a8449c40e21127003b0449940e610c4e03e8431001241094004b8419900f71064003e4418a01151031c0550401940e41006406bc401640e81005806c8401040ee1004006c4400a412c1002806f8461c00a5115710340455c00d8115650358449c40d2112700368449940d41125b0338431000dc10964029c425000de1066402ec419380f81064004a840d901401035a04e840d381361034004ac40ca014e100640694401681a81005806a8401001ac11566026c4499809d1126502d0449900c411259030043d9809f10f6502d843d900c610f5902f843d3c0b210c62009c425540171094302b8424d40c81065902f04193c0b01064302b0418d40cc1062b02a040d6814110359026440d601431034a002440d081561033604fc40cd40a110334056040ca81541031e0548401640b81004e0690401340c21004c0698400d40ca1002b0298400a81a21001f02904559807f1126602044499408e1126402604496409610f66021443d9409010f64026843d6409410f4f02304255401510935021c419640921064f02284190c08810635027040d6810f1035901f440d601111034a001c40d0813410341020c40d0011310336043440ca80f91031e037840c740931031c0540401681991005901ec4016019b1004e0680400a818b118700194455c00671127001a44310008710934022440d900fb1034c03f440cd010710328045440c701311006406344016018f10034064c400a019d11870018c455c407a115700208455940801127101f0449c00841126501f84496c07810c40021842590073109400270419900ba1064e02a8419000a31036403d440d381301034004c840c7014e10064061c4016819a1005806704010019e1156601644559405511564016c4499805d112650144449900741125901c843d9806110f65014c43d9007610f5901c0431540131095a0234424d808b1065901b84193c06c1064301a0418a40861035a03bc40d640571035803c440d280051034203b440d0405f1034003cc40cd80eb1032a02b440c780dc1031d024440c7014c1005a061440138183100360604461c0047115710168455c0062115650180449c405c1127001904499405e1125b016043db002f1096401e44250009c106640288419380a010628028c40d900e31034e049840d301281034004a840c7012b1006405ec401681941005805f4449c005410c4101584259007710628032840d900d31034c035440cd80ee1031c04a44019018c100580640400d816611870010c455c0050112710120449c00521126501304318001310c4e01a84259007510940021c424d008910628032040d900cf1034e043840d300d110340049040cd012e1031c049c4019404a10064058c4016404e100580628401040561004005dc400d4066100340660455980441126700e84496404210f6200944315401110c42013c4310405210c4001d8425640411094201b44250404b109400268424d80691066700f04196403f106410190418a8097106290210418a00c61035a032c40d6403d10358033440d280031034202cc40cd80ec1032a02ac40c780da1005900f84013404610042052440104054100400648400dc002100360590455980301126700984496402c10f62008c4315400f10c4201344310405010c4001d0425640391094201ac42504049109400260424d80671065900a84193c008106410188418a8095106290208418a00c410362000440d640371034d00ec40d080b110341011440d001221033603a840ca80a91031e036040c7408f1031c05204016815d1005900a04016015f10042051c400dc000100360588461c00351127001184310404e10628030840d300c91033603a040c7012110064060040100190100360580461c00311157000b8449c401a1127001084499401e10c4001c8425000961066500704193c006106410180418a408010628030040d380f61034c043040d001201031e035840c7014610064054440160186100400638461c0033115710058455c002c115650078449c004010c4d00e04310404c10c4001c0425000941066500604196c00c106410178418a407e1062802f840d900bd1034c042040d0011e10336039840c780d41031c0510401681741005806104010016d100360578455c40121157000a84559401c112710050449c003f1126500604496c00e10c4001b842590073109400248419000a21062802e840d900bb1034e03d040d3010610340047040c701401005a05c8401601821004005a4455c00281127000f84310404a1094001ec418a00b81034c030440d0011a10336039040c701191005806004010018c100360570461c00331157100404559401a1126401004313403610c410120431000531096401c4425000901066500504196c00a1064d00d04190405c1062901f0418a00b61036402e440d3010410336038840c780d210064053c401681701005805f840100165100360568461c00311156400b8449c40101126500584496402410c4001444259006f109400238419940121065900884193c004106410168418a407a1062802d040d900b710354000440d380f21034c040840d001181031e034040c7013e1006405344016017c1187c0040461c001e1157c00904250008c106710038419640201064d00c8419040581062901e0418a00b21034c03f840d001161031e033840c7013c1005805e0461c001c1157c0088449f400a1127100304496402010c4001b04250008a1064e027840d380f010340045040c7013a1127c00d8449c003810c4001a8418a00ae1035803e840d001121006405b8400d01961187d0010461f0008118710018455c00181127c00d04499803210c4001a042500088106660278419000a01062802a840d600f810340044040c701361006605a84019016c1187c0000455f000210f4c01584313006610628029840d300e01033404b0401c015c100640580401301661 6 offset ending token
  | 10, i, token =>
    let offset := unpack 0x83e82e82281680b7fb7ef7e47d97d17c97c67c07b87ae79a78d77e77076a76275974e74b74273172b72672071670b7026fd6f66f06e56d36cc6c26bf6b76af6a56a169e69569268f68667e67a67667266f65b64c64262a61a6085f75ea5d45cb5c25b85ab59f59a59258857f57356755e55555054453853152851450a4fe4f54f34e74df4db4d84cf4cc4c34bb4b34aa49748c48847f47847646d46545c45244c44944243843543242e42b42841940f4053fa3ef3e53dc3d03c63b03a939838136d36535b35333f33532b31a30d3032fa2f02e02d62c52b92b32a82a029a28c27b26725b25024323722822021820d2041f91ee1e41dc1d21c81c01b019e19518d18618418017d17a17116715f15815014614013d13712b11f11c11811310f10a0ff0f60ed0e70e00d70d50d20ca0c10b70aa09e09709108607d07607006e06705e05a05004803f03502e02a02401c014009004000 12 i
    let ending := unpack 0x83e82e82281680b7fb7ef7e47d97d17c97c67c07b87ae79a78d77e77076a76275974e74b74273172b72672071670b7026fd6f66f06e56d36cc6c26bf6b76af6a56a169e69569268f68667e67a67667266f65b64c64262a61a6085f75ea5d45cb5c25b85ab59f59a59258857f57356755e55555054453853152851450a4fe4f54f34e74df4db4d84cf4cc4c34bb4b34aa49748c48847f47847646d46545c45244c44944243843543242e42b42841940f4053fa3ef3e53dc3d03c63b03a939838136d36535b35333f33532b31a30d3032fa2f02e02d62c52b92b32a82a029a28c27b26725b25024323722822021820d2041f91ee1e41dc1d21c81c01b019e19518d18618418017d17a17116715f15815014614013d13712b11f11c11811310f10a0ff0f60ed0e70e00d70d50d20ca0c10b70aa09e09709108607d07607006e06705e05a05004803f03502e02a02401c014009004000 12 (i + 1)
    kwHintFind 0x125a09b4449642631125809bc43d3448210c4d09a44310c47a1095600e44192402d1062909d440d34267103290a2440c782991004d1200400dc470100290a1c400482a51156409744496026110f6411f043d6026b10c5911d843104478106280a3c40d6029b103280a74401644741003711b8400a44841156408c44499045410f65113043d9045610f5911404250845c109341180418d445a1063408ec40d6025110334094c4004049c1156408744496022110f64110843d6044410c59110040d602491005910f8400dc43c10029112840044468100101268449682031125907e44496020510f4d10e0431341ff10c4310b8425580371064900ac418a42071034d07f440ca422f1031e091440134434100371078400a422b100120a8c455901f11125807dc43d9043010f5808044316442610c4110b0418a023d10358091c40ca024f100591088400dc41c100291120455901ed1125910504319043210c5810d84313842a106411068418a443a10059104040104418100111198400404981127010384499041210c7010804319042410c4c10a040ca046a1006510304010441610029111840044464100101258455901e711259101843d94402109421068419384621063408e440c70257100101250455901e511264100043d643fe106421178418d046010358090c40c7025510010124843dc03fc1064c117040040490112590fd843d903f810658077440d602091005809e440070295115640764449643f410f650fc843d3c3ee1034210604016047e100340a0c40070488112700fc043dc43e810f650fa843d343ec106340fe840d08416103341128401904721004211b0400704861125a073c43d343d810c590f30431343d410c430f20425580351064900a44190c3c4106370ef0418a43da1034d0f4840cdc3ba103290f8040c7c3b41004d0734400f800f100361260400a41d51001e12504004848e10f640f2843d603d610c650ef8431043c6103590f0040d043c2103370ee040ca43de100580aa4400f000f100361258400a049a100121230449903aa10f650e8843d903ac109350ec0419083e4106340f9840d643a6103430e8040cd43b21031d0f88401602a7100421240400d04921001c12704004848a1125806dc43d9039610f5806e44319438e10c590e4843104394103590e4040cdc38c103290e604016024d1003611a8400d024f100120fe84004029d112590e2043d9038a1065806c440d601d31005808fc400402951156406944496438610f650e1043d3c380103580f4040cd01d710042119840040488112700e0843dc437a10f650df043d3437e106340e6040d083b6100421190400d046810010121845590197112640dd843d9019910f590dd0419601c510634071c40c703e61005808cc401002351003411804004028b1031c0f904013045c100341178449c037210f710db043d9436e10f4d0dc0418d0398103420e6840108446100401120400d044a1125a0d9043d6c35c10f4d0d884252402710935064c4193418f1062a06bc40d6c35e1034d063440c7438a1004e08644013418b1004c086c400f800d1002a07ac400781e1100120fe043d90366109350da840c703dc10040085c400a840a100100a0443d903621031d0e2040100215100120fd84004027f10f640d80424d43681031c07444010020d1002a10204004027711564061c4496435a10f650d584250837810628072440c703da1004210e8401002071002808e44004027510f650d284253434c109350d6840d0c3381031d0e1840c703d8100421050401004381002a1018400483f41001012084559017d10f650d20424d01a11063406e440c703d6100421048401002011003411104004026b1156405fc43d901851031c0f50401004361001009a443d9434410f4f0cf840cd01cb1031c0f40401084101004010d04004047e10f64060c424d43581031c0f38401001fb1002a1010400402651156405fc4496434a10f58061442504354109350d5840d643441031d0e1040c703cc1004010c8400a8402100120fc84559017d11258060443d9434010f590d18424d019f1065806b4418d0396103590d0840d0c336103350dc840c743821031c0f28401601ef10042103840100430100341108400483f01001011f040d9433e103410d4840c743801031c0f204010042a100120fb84004047a115700d00418d0394103650cf040d04350103350dc040c7437e1031c0f1840100428100120fb040040478112640d3040c703c4100281188449c0346106340e4840cd436e1031d0df040100424100341100400483ea1001011d8449c034210f710ce843d3433c106340e404010840c100401088400d043e1001011c8449c0340112640d20418d038e103650ce840d0434e103350db040c7437a1031c0ef840100420100120fa043dc0354109340de040c703bc1004c10684559433810f5a0d48401304181157c0cd843df034e10f580d40418d038c103340e6840c703b61004c1058400d043c1001011b0449c03341031c0ec0400a045a112700cc840c703ae1002811604559832e10c410cd043100193109400664419001ab10628070c40c703ac10058078c400a0456112590ca8425003761064006a4418a01c11031c0ea84010040010028115040040259112700cc04310036a1031c0ea0400a0452115700ca842500374100400ff8400a0450112700cb0431003681031c0e90400a044e1031c0e88401303fc1002811304496817110f5a05cc43d6430c10f580c6043d3431610c5a05d44313431410c430c2841924025106370c18418a431a1034d0c4840d0c308103370c1040ca431e1031f0c004013430e1004212684007c2dc1001e1248449942ee112590bd043d6016510c640bf04316016710c4e0be8418a42fe103590bc840d3c2ec103410be040ca431c1031f0ba8401384961004c126040078490112640b9043d942e010f640b98424d031a1063405ec40d642e2103430b7840cd42e81004c12504007049c112650b20449902d4112590b4043d942ca10f640b5843d642ce10f4f0b184250c2c4109350b6041960163106420be0418d031e103580c9840d38324103340ca040ca8322100590b304013848c1004d0b484013048e100350b68400ac2c21002a1228400443201125a051443d6814710f5904fc43d602ae10f4d050c4316814910c4d0ab04192402310629052c40d342aa103370a904013829f1004d0504401302a1100420a74400782971156404c444994296112640a784496429c10f650a6043d902a010f590a6843d3c2941093404cc4196013b10634053440d60161103420bd840cd0177100580a4c401384861004c1220400d02951125a04a4449641251125804ac43d6812d10f59048c43d6029210f4d049c4316812f10c4d0a40425240211064e0544418a814f1034d0a3840cdc2881004e0a444010828f1002a0a344559011d1126509f844990284112590a0843d6428010f4f09f0431800411065804f440d602c0103420af0401602851004e1210401302871125a09d843d6c27010f4d09d04315803310949007c424d812110935045c424d02921064d0444418d813710635047c418d02ae1062a04d440d3427210343095040cd42841031e0554401382711004d04344013027310036096c400a825911564042c4499011310934049c418d014310343094840cd42821005809844013026b1003409fc449942621126409d0424d0290106340ab040d64266103350a00401384761004c09a4400d027d1126509804499027210f59099843d3c25c109340a38418d02aa103340b00401384741004c1200400d027b1126509784499010f1125909a043d9011510f59099043d3c25a109340a304196013b106340aa040cd02be1004e11c84013047e1003409e44559010b11258044c43d6426210f4d09b8424d01231065804e4418d013f10359098040d0c2501033509f84016025f1004c11f0449c026e10365097040d0427a1033509f0401304781156409a0449c026c10f71095843d9425810f4d09a8424d028a106340a9840d082b0115710940455c02541156509484499026610f5a09e8424d0288106340a9040cd02bc1005a11b840160470115710928455c024e1156509304499026410f5a09e0424d0286106340a8840cd02ba1005a11b04499423c11259090043d600ef10c640918431600f510c4e091040d6423e1034f08e840d042421032909204016024b1004e11a8455900cd1126508c8449902381125908d843d6423410f4f08c0419600dd103580c4040d083021033405dc401602411004e11a0455c42281156508a843dc022e10f5a08b0418d0248103640bc040d302f61005a1190401604661156402bc449900b110f6408984196010510634041c40c7017b1005808dc401302391003408ec455c022210c4008904019044e100581148401004581156402ac4499421a1126408804496421e10f59087043d3c21810658038c40d602be103420ae840c701771005808b44013844a11564029c4499421011259085843d6421410f4f08384318003f10658038440d602b8103420ad8401602291004e11204013022b1157108204559420a10f70084843d6820c10634092040d902b41005a1118455900a511264081843d6420410658037c418a01091031c0c6840160227100290890400a04601125a07f843d6c1f410f4d07e84315803b109490074424d42061064d028c418d40ad1062a036440d341f810343078040cd42201031e054c40c742381031c0c60401382231004d07d8401302251002b06a0400a8400115640284449901fc10f5907b840d641ec10343077840cd421e1031d08d840c70316100580884401304441126507a0449901fa1125907b84250420210935081040d641ea1034f078840cd421c1031d08d040c703141004e1100400a83fe112650798449901f81125907b043d641ea10f4f0790419600dd103340af840c703101004e10f8449901f61031c0c38455900a11125807f043d641e810f4d07c8419600db10359079840d0c1dc10335086840c742321031c0c304016021f1004c1108455901ee1127007c840d941e41034d07c040d0420010335086040c742301031c0c28455901ec10f65078843d341f0103420ac843d902021031c0c18400a045e115710770455c01e0115650778449901ea10f5a080040d682b2103340ae840c703021005a10f043dc01da1031c0bf84016043a11564024c44990097109340314418d00f91034306f040cd42161005807dc40130201100340854449941cc10934030c418d00f710359073840cd42141004e1098401301ff10034084c45590095112650728424d00c11063403d440c701671004e109040130436100340844449941c610f59073843d3c1c21093402fc418d00f3103340ae0401384221004c10d0400d020f115640254449941c411259074043d6009b109350768424d00bd10658035c418d024610359072040d3c1be10341076040cd42121031d08b840c702fc1005807d4401384201004c10c8400d020b1002a0ff04559009311258025c43d641cc1093402ec419600d51063403c440d641c61034306e840cd42101005807cc4013043010365070840d041d61033508384013042c115700710418d024410365070040d341d210341075040cd420c1031d08b040c702fa1004c10a0455c41ba1156506f0449901ce10f5a075840cd02b61005a10704016041e100581068400a045c1157106d8455941b810f70076043d681d410634090840d682b01031c0bd84016841610058106043dc01d010634090040d941b21034d06e040cd420a1031d08a840c702f4100581048455c41b01156506c843dc01c810f5a0700418d023e103340ad040c702f01005a10304016041010f70071043d901ca1063408f040d941b01035906d040d341b610335082040c742281031c0bb84016040e1187006c8455f01b410f7c06f843d601d21063408e840d302b01006410204016040a100281160455981ae109400898419000d310628040c40c702e61004007ac400a04561125906b0431002061094002c4419000d110628040440c702e41005906a8401601e9100290888400a04541006410104010040a100281148455c01ac10c400810400a04501157006a840160404100401020400a044e1031c0b8040160402100281130455c01a810940089040c702dc112650670449901a411259068843d9419e10f64069843d641a010f4f0668419600ed10642090840d602a81034e0a9840d082a2103340534401601df1004e0fe84559008d1126406584496419410f64066043d641921065802dc40d6028c1034e0a2840d082861032804cc455981901126706284496418e10c400660425001a610658026440d6011510340046c40ca02a0100400fe0455981881126706084496418410c400658425001a410640088040d6010f1034e093840d00119103280a78401601db115700618449c417e11270063843100194109400688419381b810640087840d902681034e093040ca029c100400fd8455c417c115700610449c018c10c400648425001a010640087040d902641035a096040ca029a1005a0fa8455c417a1156505f84499018c109400678419301d81035a095840ca02981005a0fa0401603f2115640618449c417a1126505f044964180109400670419381b610640086840d9025e1035809b040d3824a103280a58401603f01187c05e8455f0180109400668419301d410640086040dc025a1035809a840d30278103280a50401603ec1126505304499015611259055043d9414e10f64056043d6415210f4f05284318003d109430520424d415a1065805e0419081741035805e440d0831c103340c7840ca82e81031c0ca0401641501004e0f78401303e01002b0390400a83b210f640518418ac1441035805bc40c782da100580744401303dc1002a0eb84499014010f6504e843d901421094205904196413e1064304e0418d415a1035805b440d082fe103340c6840ca017b1031e0b604016413c1004c0f68400a415e100280f984007c0dc1125a020c43d6c12c10f4d04d04315803110949006c424d41421065b04c041934081106350560418ac0ee1034e05a440d3407d1034c05ac40cf800b10336056c40ca82e61031e0b584013407b1004104d8400d41461002b0388400a83ac1001f03684496811e10f5b045843d3407910c5600bc425240191093505004193411a1064303e8418d41561062b03b040d580091034d01d440cd815910335021440cd03181032a0b9040c782d41004d0460400ac0e01002a0ea843d90136106590438418ac0ea1031e0b48401603ce100340f70400a83a81001e0e784499011c10f65042843d901341065904304190c0f810635055040d082f4103340c5840c782d01004c0f584499007910f6404c8418d415210358059440d00167103340c5040c782ce1004c0f50449941061126404684496410c10f65042043d9008110f4f04004250c0fc1093504f8418d01781062a05b040d60163103420bc840cd03121032a0b8840c703261004e0f004013410e1004c0f48400ac0de1002a0e984499007710f65041043d9007f109340598418d017610358058440d082f0103340c40401303d010034074c4499011810f6401ec424d413c106350540418ac0e8103340c3840c782cc1004c0f38400d01d11002a0e904499410211259042843d601321094104a8424d413a1065904204193c0fe1064104a0418d414e1062b039840d6015f103400bf040ca82e01031e0b28401383be1004c0f30400a83a211258047043d9410210f4d0450419641061064d04484190c0f610635053040d6015d10348002440d082ee103340c3040c782c81004c0f28455c0102112700450419941001064d04404190412610635052840d002fa103340c2840c782c61004c0f184559010c11270044843dc40fe10f4d04404190816e103420bb040cd03081031c0c90401303c210f7004a8424d01641066503f041904124106350520418a4160103340c1840c782c4100580ef0400a03e41157103d8455c00fa1156503e043dc012810f5a0498425041241093504e04196816e1063405d0418a816a1034c0be040cd03041032a0b78401683b8100580ee8400a83a01157103c0455c00f41156503c843dc012210f5a0480424d01621063405c840d302f6103340c08401683b61157003b0449c40e61127003b84310015a1094e05804199016c1064e05a840d382ea103340c0040c703221006503a0401640ea100580ed0400d4144100290570400a03e21001d05a0455c00e01127003884250015e106650378419040e410629057040d002dc1031e0b08401903a4100580ea0401003ae1001e0e70449c00da10c410370418d81681031c0c804016039e100360e704499007110f65034843d9007310f5903504196008b1063405d840d60157103420ad040d002b8103340af8401301cb115710330455c00d0115650338449900d410f700358418d0172103340ae84016839a1157c031843df00c810f580328418d01701034c0ac040cd02b21126502e8449900c211259030043d940bc10f64031043d640be10f4f02e0419601761064205c840d600ff10342092040c7014d1005806fc401383981125a02d843d6c0ae10f4d02d04252401710935018c4196c0b01064d017c418d40c41034e03ec40d3405d1034c03f440cf800710336039c40ca80d31031e06984013405b1002a06ac449680a810f5b028043d340a4109490054424d40611064d02884190c08610635030840d580051034d015c40d0405910336039440ca80d11031e069040c7406f1031c0ab8401381bb1004d0154401301bd1002a06a4449900a610f65026043d900b41065902684190c08410635030040d082401034003e440c781a21031c050c401601b71004c06e44499409411264029043d900b21065902584193c08a1063502f840d600ef1034003d440c781a01031c0ab040138392112650240449900a211259026843d9409210f64017c43d6409610f4f0230418d01761035803b440d0823e1034003cc40c702a81004e0e404499408e11259026043d600b21065902484193c0881064102b0418d40bc1035803ac40d002461031e0678401601b51004e0e38449600a610f65023843d640941065902404193409e106430208418d40ba1035803a440d200051034208f040d000f11031e067040c7013f1005806cc401303961157002384199408c1064d0270419040aa1063502e040d002441031e066840130394115640268449c009e10f71022043d9408a10f4d0270419081701034208e840c702a6115710208455c00861156502104499009610f7002b043d680aa1065a05c0418d01721034c090840c702a21005a0e30455900531126401f84496407c10f64020043d6407a1065805984190816210358033c40c701331156601e04499c0721125901d8431000801094003104199812e1065801fc4190008910358032c40c702a0100400e28455980701126701a84496406c10c4001f8425000c21065801dc419380f410640021c40d002381031c0a78401601a71157001b8449c40661127001d84310007c109400300419380f21034e08a840d002361031c0a7040100388115710190455c006c1127001d04310007a1094002f840d002341031c0a684016837c115710188455940661126401d0425000bc106640410419301221034c08b840c702981005a0de8401603841156401b8449c4062112650190449640681094002e8419380f01034e08a040d002321031c0a58401603821187c0188455f00681094002e0419301201034c08b040d002301031c0a504016037e1125a018043d6c05a10f4d0178431240131093601ac4196c05c1064d013c418a40801034e031c40d3404d1034c032440cf80031033602d440ca80911031e0660400d819d1125a015043d6c04e10f4d0148431240111093601a441934050106430128418a407e10356000440d3404710341012c40cd80b31032a023c40c781961031d01b440c702921004e068c400d819b11564010c4499004910f6401784196404c1062901f040d000c51031e065040c701271004c06844559004511264014843d900511062901e840d600b910340030440c781921031c0a404499005011259013043d9004f10628059840d600b71034002fc40c7028c11564013040c7028a10f70015843d9005810628059040160378115700128418a01621031c0a18455c004810628057840d002241156601184499c040112590110425000c41066603604196007310628022440d600a91031c046c4559803e1126700e04496403a109400308419600711064e0340418a008710340088040c70119100580654455c003c1127100d0449c0044109400300419380ce1034e082840d30216103400878455c40321157000e8449c00421094002f8419900d41034008704016836e1157100c045594034112640108425000bc106640348419300d61034c08484016836c1156400f0449c40301126500c8449640361094002e8419380cc1034e082040d30210103400868401603721187c00c0455f00361094002e040d3020c103400860401603701127000b840190368100580da84310402e10628051840d6009f100580d8040130366100360cc84559802a10c54004c4250006310934019c418a014210358027440cd02261005900a04013402c1004100b8401001931003406644496402610c54004442500061109340194418a014010340081840cd00b11031c045c40164024100580624400d4048100340dd8449c002c100640d604010036a11570009843130058103400810400d0374115700090449c00281062804f040160358100400da0431300561062804e840d301da100580d584310402c1062804d840160183100400d98400d83301126500884310402a10c400180425000b6106410118418a407810628020c40cd81ae1031e064040100364100360cb84559802210c400178425000b4106670080419040441062901d8418a01341031e06384010036210c400144425000b2106410108418a40741062804c840d6009b1031e0630401301851004006444310402810940016c418a007b1004c060c40100360100360cb04499401e1125900804310005c1094002c0419000d81062804b84010035e1157000884310005a1094002b84199401e106410100418a40721062804b040c7818a100400d7043100058103400808431000561062804a840160354115710058455940181094002b0419680c8106400358418a01221034c07604016834e1187c0058455f001a1094002a8419600ca10628048040d301d410340080040c70278100580d404499401410c400150425000a81064f00084190403e1062901c0418a011e1034007f840c781881031c09d84496401210c400124425000a61065900404193c0001064100f0418a406e10628047040d300971034007f040c781861031c044c401601811156600504310402610c400148425000a41064100e8418a406c1062801e440d001fa1033606b040c781841031c09d0400d832a11267003843100050109400288419000711062801dc40d001f81031c043c43104024109400154418a01181034007d840cd81aa1031c0434455c001410c400138425000a01065900384193401c1064100e0418a406a10628045840d001f41031e060840c702701156400484199400c1064d0068419040361062901a0418a01141034007c840c781801031c09b8455900101127100204499400a109400278419380c61034e06d040c7026c1187c00204250009c1064c032840d301d21034007c040c7026a11564004840d001ee115700040449c400610c4001304250009a1034e06c840d001ec1031c09a042500098106650018419340181064100d0418a406610628042840d301d01031e05f840160348109400258419000d41034007a840c70264115640048425000941065900284190403210629019040d301ca1034007a040c7817c1031c09884016034611571001045594006109400248419000d210628041040d301c81005a0ce840160344115640040449c4004112590030425000901034e06c040d301c610340079840c7025e100580d084250008e106650010419640081064d005841904030106290188418a01021034c071040c7817a100580d00461f00041157c00304250008c1034c070040d001e41031c09684016033c1157c00284250008a10340078840c70258118700018455f0008109400220419300c81034c06f840c70256118720008449c801c10c40012842500086106400340418a00f410340078040c7024e1187c0000449f0018109400210419000ce1062803c840d601b810340077840c7024c118700000449f001611264006842500082106640318419000cc1062803c040d601b610340077040c7024a100640cd843d3002e1062803884019032c100580cc04013033210c4c0120418a00e01034c06a040cd02221 5 offset ending token
  | 9, i, token =>
    let offset := unpack 0x87286a86786185985685184c84383d83583382e82a82982882882482281f81d81b81881681381180b8098078028028007ff7ff7fd7fd7fb7f97f97f97f97f87f57f17ed7ec7e67e37e27e07df7de7de7dd7d97d57d37d07cc7c57c37c27c07b87b67b37b37b17ac7a87a67a479c79879879879879879779479379278c78978878578477c77a77577176d76776375b75875274f74c74473d73c73373373172972271e71871370e7087006fb6f46ed6e86e06d76d36d06cb6c46c06b66b36ac6a76a46a169e69869168b68868367d67867467367066f66866666165d65865765465364c64964664364264163f63c63863763463062f62f62d62b62a62662262161d61b61461360d6056046005fd5fc5f55f35f25f05f05ef5ed5ec5e95e45e25de5dd5d55d25c85c55c55bb5bb5b95b45b15ae5ab5aa5a95a359f59458e58558057b57156f56956355e55855655254c54754354053d53152952251d5185165125085024fd4f84f14f04ef4ea4e54e44e04de4de4da4d54d44d34cf4c94c84c74c44c14bd4b94b44ae4aa4a54a44a34a24a14a049f49b49a49649249048e48d48948648347e47b47647347046f46e46c46a46746546346145e45945845545044f44c44643f43943342f42942341e41a41a41741441340d4094064024014003ff3fb3fa3f63f23f13f03ed3e83e53e43e13df3dc3d83d73d73d63d13cf3ca3c93c83c23bc3bc3bb3bb3ba3b63b43b33b33af3ae3ab3a93a33a239d39a39339239038f38838737f37e37b37737637437136c36936736436336236236035d35935434f34934233d33a33633433332f32b32932532031d31931431130e3093042fc2fa2f12ec2e82e32da2d62d32d32ce2cd2c82c42bb2b12aa2a029a29929728c28628227e27a27727426d26326125b25625124e24c24924424123b23022c22822322021c21720f20a2052011fb1f61f41ef1e91de1d81d61cf1ca1c41be1ba1b51af1aa1a61a119b19518f18b18417f17917316d16b16616416216115f15c15815415114e14b14714313e13a13312d12a12712312111e11a11411010b1071031020fc0f60f20ee0e90e90e50e00db0d40d00ce0c90c50c10bb0b70b30b20b10ad0a80a60a109c09909509008e08a08608107e07a07707307307106c06806706106005c05a05905705605505205004e04c04b04804504204003f03e03d03b03a03703202e02902702301e01b01a01801501401200e00c009003000 12 i
    let ending := unpack 0x87286a86786185985685184c84383d83583382e82a82982882882482281f81d81b81881681381180b8098078028028007ff7ff7fd7fd7fb7f97f97f97f97f87f57f17ed7ec7e67e37e27e07df7de7de7dd7d97d57d37d07cc7c57c37c27c07b87b67b37b37b17ac7a87a67a479c79879879879879879779479379278c78978878578477c77a77577176d76776375b75875274f74c74473d73c73373373172972271e71871370e7087006fb6f46ed6e86e06d76d36d06cb6c46c06b66b36ac6a76a46a169e69869168b68868367d67867467367066f66866666165d65865765465364c64964664364264163f63c63863763463062f62f62d62b62a62662262161d61b61461360d6056046005fd5fc5f55f35f25f05f05ef5ed5ec5e95e45e25de5dd5d55d25c85c55c55bb5bb5b95b45b15ae5ab5aa5a95a359f59458e58558057b57156f56956355e55855655254c54754354053d53152952251d5185165125085024fd4f84f14f04ef4ea4e54e44e04de4de4da4d54d44d34cf4c94c84c74c44c14bd4b94b44ae4aa4a54a44a34a24a14a049f49b49a49649249048e48d48948648347e47b47647347046f46e46c46a46746546346145e45945845545044f44c44643f43943342f42942341e41a41a41741441340d4094064024014003ff3fb3fa3f63f23f13f03ed3e83e53e43e13df3dc3d83d73d73d63d13cf3ca3c93c83c23bc3bc3bb3bb3ba3b63b43b33b33af3ae3ab3a93a33a239d39a39339239038f38838737f37e37b37737637437136c36936736436336236236035d35935434f34934233d33a33633433332f32b32932532031d31931431130e3093042fc2fa2f12ec2e82e32da2d62d32d32ce2cd2c82c42bb2b12aa2a029a29929728c28628227e27a27727426d26326125b25625124e24c24924424123b23022c22822322021c21720f20a2052011fb1f61f41ef1e91de1d81d61cf1ca1c41be1ba1b51af1aa1a61a119b19518f18b18417f17917316d16b16616416216115f15c15815415114e14b14714313e13a13312d12a12712312111e11a11411010b1071031020fc0f60f20ee0e90e90e50e00db0d40d00ce0c90c50c10bb0b70b30b20b10ad0a80a60a109c09909509008e08a08608107e07a07707307307106c06806706106005c05a05905705605505205004e04c04b04804504204003f03e03d03b03a03703202e02902702301e01b01a01801501401200e00c009003000 12 (i + 1)
    kwHintFind 0xf5812a0431644a410c5812a8418a04b61032912b0401344a6100371288400a44ae10c5812704313049e1004d126843d3448a109581260425084961004d1218400d44901001311f843d9048410f5812204259049210940125040164480100411208400d448e1001d12804316447a1004d11f0400dc47810f5811d040cd84b41032812d8401344721001112c8431904701005911b04010446e1002911d8400444b010f4d11884316445a10c4d11784310c456106431148418dc44e10629119040cd84901001e12f843d9045810f5811804319445010c41115040cd848e1004013004499044610f65110043d90448109351130419084681063411a840d0846e1005812f043d3443610c4310c843d9043410c6510b04316442e10c4110c0400d848c10f6410a84316442610c4110a0400d843e1003710504310c41a10c4d10804013441e100371048400a442a100591068400d4424100591060400d44221002910a043d9042010029109843d9041e10c41106043d9041c10c41105840ca043811259105043138424112701048431304221002810f8449c04101002810f043d904061096410284250040c100591010400d44081001d103843d9040210c591000449643f810c4e0ff8449c03f610c700fe8431303fc1032810384010048c10f580fd0400404b61001012d043d903f21001012b0418d43f21001012a8424d03f41001012a0400404a410f640fc0431643ee1003610f043d903ec10c590f98431043ea1003610e8449c03e210c700f90431303e81032810384004049e10c4d0f80401343de100370f70400a43f01001110084004049c10f640f80400a43ee10011100043d903de112700f70400a043c10c640f68400dc3b610c430f0043d343ce106290f68401343c6100101260431343ca1004d0f10400dc3b4100290fb0401643c0100350f60401643be100350f58400a43ea100590ef0400d43d4100110ff840040496112640f0840ca040c100590ee8400d43d2100290fa0400443fc10010125043d903ca100290f9843d903c810f640f10431043be10f640f0843d603cc103281028401643b8100350f40400a43e4100110fe840040492112590ed8431383d8112700ed0431303d61002810e8449643b210c4e0f50449c03b010c700f40431303d21032810204004048c10c640f38401043b2100110fe04004048a10c640f304004048810c640f18431383bc10c640f08431603c8103281018401643ae100410ec0400a43e2100110fd840040484112700eb8431c03b810c4c0ee840ca04041001011e843d343ac106340fd040040474112640eb04004047010f640ea8431943a410c590e98431043a8103361020401604381125a0e8843d6c39e10f4d0e8043d903a010f650e7040d083b21001c10d84496439c10f650e6043d6439a106340ea840d083b0103340fc04016041c10042104040070434103400f5040070432115700e60418d03a8103400f48401904161001c10c0449c039a106340e9840cd03ee1001c10b8449c0398106340e9040d003d01001c10b043d603741034d0dc840cdc370103290df0400a04b61001211a840d6436e103290de8400a04b41001211a04499036a10f650d9043d9036c109340df0418a4378103580e58401084b01002812c843d34362106430d6840d3039410f640d7843d6036010c650d604310435c103360e48400d84a010c580d5840c7c35210012119843d343501034d0d384004846410c590ce04190433c106290d4040cdc322103290d8840c7c31a1003612284004846210c590cd840d3433a103370c8040ca4360100361220400a049e1001211804004845e10c590cd04310c32e106430ca8418dc324106290d3840ca03941031e0e30400d84861001e11f040c7c31810012117043d34338106350d3040d34334103350d2840c7c3161003412604007847a100121168431643301034d0cc840cdc31e103290d78400d848410028127040048458103590cb840cd434810034125840048456112640cc040d6432c103350d1840ca435c1003412504004845410f580cf040d6432a103290d6840c743801001211484496033a10c650ca040cd838e100361208400404c010f640cc843d6033a10c650c984310432c100361200400a049a10f640cc043d60336103590c9840d04328103350d1040ca43581003412484004845010c640d3040d64324103350d0840c7437e1001211384496432210c640d2843138348106350d0840c7838a10040124040078478112700c784499032010c700d10431303461034c0e3840ca0392100401238449c031c10c700cf843130340103280e404010048c112590c6843d943161064e0e004190837e103580e3040d0838a1004211f8400404be112640c4843d9430e10f640c504190837a106340df040d60388103420e18401084761001c12b843d9030c1031d0de0400704ac10012113043d9030a1031d0dd84004844a109350c3040cd43141031d0db0400704aa100121120418d03741034d0c1040cd43121031d0da8400d04741001c12a04004844610f640c2040d643021031d0da040048444112640c1043d94300106420db8418d0372103340e2040c703961004211b0400d04721001c1298400404bc103350c4040c7436610012110840d64300103410c1840cd430e1031d0d90401004701001c12904004844010f700c18418d0370103340e184013046e1001c128843d902fe1032a0e08400404ba112700bf040ca03841001012e0449c02fa103280e40400a043c10f640be0431942f210c590bd0431042f6103360e40400d840e10c590ba0431342ec1034d0ba840cdc2e2103290be0400d8406100120ea8449902e8103590b9840cd42f0103290bd8400d040c100120ea043d902ec103290bd0400483a610f640ba8431942e410c410b98400d84041001010e043d902e8103590b9040cd42ee103290bc8400d040a100120e90449c02e210c700bb8431302f0103280e40401004081125a0b8043d6c2dc10f4d0b7840d6835410f640b7843d942da100420fe040040436112590b6843d942d610f590b60418d02f8103420c70401083f610034100840040434100400ff840040432115700b58418d02f6103400d00401003fc1001010c0449c02d8106340bd0400d04001001010b8449c02d6106340bc840d0033e100400fe84004042c10c640b5043d342d21031c0dd0400d03f4112640b4843d942ce10f590b40418d02f8103420be8401083e2100400fb0400d03f0115700b38418d02f6100400fa0449c02d0106340bd0400d03ee112700b38418d02f2100400f9043d902cc10f640b28424d42cc1031c0d5843d642c81031d0b80400483a21125a0b2040d6c2c61031d0b78400483a0109350b2843d642c410f4d0b1840c70354112640b2040d642c41031d0b704004839e1031c0d40425002d4100400f68424d02d41031c0d30401003d4115700b08418d02f01031c0d00401003d2112700b08418d02ee1031c0cf8401003d01031c0cf040c742da1031c0ce0401003ce100120e7040c70336100400f30418d02ec103350b4040c742d8100400f20400d03e0100120e6840040420100400f1843d942c0106340ba8401083ae100400f10400d03de100101070418d02e8103590b0040d042c2103350b3840c742d61031c0cc0401003c2100120e60401003bc115700b00418d02e6100400ee840040416112700b00418d02e4100400ee0401303b210f700b08418d02e2103340be840c7031c1004c0ec0400d03dc10010104040c7030c100280fc840c7030a10c400b3040c7030810c400b28425002d2100400eb0418a42ae106370a90418a42ac1001e12f043d902aa10c650a98431042a8103360ad8401004c0109340ab8401304be10f640a80424d42a21004c12e8400a84b810f580a6844994290112590a484319029610c4e0a50418a4298103580af8401384a01001e11d843d6028e1034d0a30400704b610f4e0a284313c282106290a3840d042861033709c840ca429a1031f09b8401042841001f08c84007847410f580a2040d3427a10040127843d6427810f580a1843d3427a10c4309d8418dc274106290a3040c782b81004212684007c2301001e11c843d602841031f09b043d3028810c410a0040d342781034109f84010049c10f640a0040d642761034109f04496027a10f6409f84310427c1035909d040c7429e1001c12d0449902721126409c04499026e106420a7840d602b81005909b04007429c1001c12c84319026a10359099840d04268103290a6043d6425410f4d0968418a426a1034d096040d0c25010335099040ca42961031f0900401084921004012604007847011264095040d6425210341097040cd4262103290a50401004941126509304496424e10c640990431382621062909a040d382b61004e1238401304901001e11b8449942481125909284319026010c4e09784013848c10c64096840d6424410341093840ca42921004c1220449942421125909104319025810c4e0948418a4266103280af840c782b41004e1200401304861001e11b043190256103280af04319025410359090840d3424610341093040ca42901004c121045590244112700918431c025010c4c097040d002b61004c120843dc0240109340a6040d902b41005811f8400704b01126408f043d9423a10f6408f840d602b2103420ac0400704ae1033508f8400704aa109340a3840d342361033508f0400704a81126408d843d94234109340a3040cd02b21004c11f0400704a61035908d040d042381033508e84013047a1001c129043dc0238103340ac0401604781001c1288449902321035908c040c7429c10f6408a8401304661002a11284499022610f65088843d902281094208b841908268103580ab040cd02ae100590890401304641002908b0400a046a100110a8843d6c21a10f4d0878424d4228100410880400d422a1002b0820400a8448100110a804496821610f5b0840424d4226106340a68401342121002b0818400a844610f6408804016045c100341198400a84441001012e84499021410f65083043d9021e1064209384013046010f6408704013045e112640848424d42241004c1170400a84421126508284496420c10f58087042504218109350888419002641034e0a98401384501004c1168400a844011258085043d9420a10f4d08384190824c1034c0aa840130458115700828449c020e10640098840d302a81004c115043dc02181093408b840d902a4100581138400a0468115700818449c02081094008b0401904421005811104010044a1001012e04313420410c4d0808449941fc112640800449641fe10f5808104013843e1126507d8449901fa1125907e043d602021004e10f0431341f41126507b8449641f010f5807d04013843a10c6407c840ca02bc1127007a0431c01ea10c4c07b040ca02ba10f4e07984313c1e010c41079040d041e210337074043d601e410f58078843d641d810f4d07684310c1d61004210e0449601da10f640778431941d210c590750431041dc103360ae8449901d0112640738449681cc10f5b071843d341ca1125a071043d6c1be10f4d0700449901c210f6506e843d901ca103420928449941b811264070043d901c81004e10b8449941b61125906e843d601c81034009804013842c11258070843d941b610f5906e043d341bc103420920401304341157006d8449c01bc1034009784013043010f4e06d04313c1ae10c4106c840d041b01033706a843d601b210f5806c043d341ac1125806b0449901aa1126406a0449681a610f5b068843d341a410342080040d081fe112650678449901a41035808104013842610f59067843d341a01034207f04013042a1127006804013042811270066840130422112700658424d01b410634079840d0c18a103350698424d01b210634079040cd41a410f5b0648424d01b0106340788424d01ae10634078040d3419210341067040cd41a210359064040d0419a1033506804496019410f65063043d6418e10634077840d081e8115700630418d01dc1034007b0449901941093406b0418d01da10334081040cd02021033506784013042010f4d06404013041e112580650418d01d81004c1070449c01901004c1060418d01d61004c1058449c018e106340750449c018c10634074840d001ea11566062843d9819c1093406a8418d01d010334080040cd01fe10f58066840cd01fc1005810484559818810f660660424d01a810634073840cd01fa1033407e043d601961033407d8401604101126506004496418210c64061843138184103580af04013840e10f5905d043d341781034d05d840d0c1701033505f840ca4186100421028449901741035905c840d0417a1033505f040ca41841004010304499416c1125905b84319017e10c4e05f040d382ba1004e1020431901781035905a040d0416e103290608449941661125905a04319017610c4e05c840ca02bc1004e10104319017410359059840d3416a1034105b040ca41801004c1018455901681127005a8431c017010c4c05e840d002ba1125a059043d6c16010f4d058840d08270112650570449901621004e100043d6415c10f4d05784013040211270057844994158112590568418d018610358095840d002601004e0fe8455c015810634061040d0025e1004c0ff043dc015a10634060840d3024a10f700560418d01801034c0920401603f61125a05584499015410c4005504496815210f5b053843d341501034207e840d081f811265052844990150103580808401383ee10f59052843d3414c1034207d8401303f011270053040d081f011265051840d601f41004e0f9844994144112590520418d01861035807c8401383e410f59051840d081ee1004c0fb0401303ea115700510418d01841004c0fa043dc014810634060843dc0144106340600401603e210f4d050840c7028e100290550400a03f4112640508449c013e10f5904f040d0c13410335054840c741641031c0a2843d3413a1031c0a204496813c10935050840cd41501031d0588400a83ac10f5b04e040c702841126404f040d3413810341050040cd414e1031d058040c702821125804e840d641361034104f840cd414c1031d057840c702801125804e840cd02021125804e840cd414a1031d0570401303e010f4d04d8401303de1127004d84559813410f66050040cd01fa1031c09c040cd01f810f5804f840cd01f6100580f7040c7026a1004c0f68449941301125904c8418d017e1034e07a840c702601004e0f40401303d61157004c0418d017c1034c07b040c7025e1004c0f48455c012e1063405e840d001ec1063405e040d6412c1034104c840cd41481031d056840c7025a1004c0f3040cd01f4103350518401303ca1004c0f204499412a1125904b0418d01761033407c840c702561004e0ee0401303c61004c0f10418d01741035904a840d3412e1034104c040cd41441031d056040c702541004c0f08401303be1157004a8418d01721004c0ee84559012c1127004b8418d01701034007a840cd01f01033407b8401603b410f7004c8418d016e1031c092843dc01301063405b040d601e81031c0920401603b010f7004b8418d016a1034c07a043dc012c1063405a043dc012a106340598401603ae1094005584310014210940055040c702321125a04a043d6c12210f4d04984496812010f5b046843d3411c1034207384499011e10f65046043d901261064205b840d601da1126504584499011c10f64049040d381d41004e0e984499411411259046043d601241064005f840d381d21004e0e904496011e10f65045043d641161064205b040d601d81034c0778401303aa1157004504190017c10364075840d301dc1004c0ea04496811210f5b043843d341101125a043043d6c10810f4d042840d081a810f64044040d601ac112640428431001121094004a040ca01cc100400e884310011010940049840ca01ca100400e80425001241032807204310010e10940048840ca01c6100400e784310010c109400480419001521034e062040ca01c410940047840d601941032807084310010a10940047041900150103280700431001081094004684190014e1034c066040ca01be10640053040d301961032806f0425001181064c04c840ca01ba1094004584190014a10358063840ca01b8100580e68425001141064c04c040d6018c1032806d84016039810f5803d0431640f210629040840cd82be1031e0ac8401003941001f03384007838810c5903c040cd82bc1126503a8449900ee1125903b0431900fa1063503e0418a41001031e0ac0401383921001e0e18449940e41126403a0449640e610c6403d840138390112700378431c00e010c4c038840d002ba112700360431c00da10c4c037040d002b61004c0e38449900d410f650340424d0102103420ad040ca02b81004d03484013038c1001d04104007039610f700358424d01001064004184016038a11270033040160382100280e10431900c6106590308418d40c410629032840c7822e11264030043dc00be10934032841900106103280a784016037e1126402e8419640b81063502f040c7822c1157002d0449c00b610c4002f041990104103340a7040190366100580da0400d03761001c0e10449900b010f6502b843d900b21094203284196010210642040040d082981031c0ab8400a40bc100280df043d6c0a810f4d02b0424d40b21065a03f840ca823e1002b0178400a83141125a029043d6c09e1093502c0419300f41064203b840cd029a1032a08f0401340a01002b0170400a831211264028843d9409a10f6402b0419080ec103420a484013036010f6402a8449900a01002a0c404499409811259026843d600aa109410298424d40ae1065803c8419000fa103400a5840ca823a1004e0d60400a830e11258028843d9409810f4d0270419080ea103420a404013035e115700260449c009c103400a504013035c10f700298424d00ca1064003e0400a037a1062b025840c7822a100400d58400a830a11270025840160352100280dd8418d40b21031e08a04007c0581064d0248418d40b0103340a3840c782261004d0240400a40ba100280dd04499009210f650238425080c210634040840d08266103340a3040c702ac1004c0d38400a40b8100280dc8449900901031e0890425000c6106590238419040941063502b840d0026a1031e088843dc0094109400310418d01001034c09a0400a03701062b018840c78220100340d58400a83081001e0bf84196c08c1063502b040c7821e1063502a840c7821c10f59022043d3408c1063403f843d6408610f4d0228424d00c81063403f0400d0354106590220418d40a81031e0868424d00c6106590210418d40a61062902f840c782181004c0d304499407e112590200424d40941064e0368418d00fa1062a035840d002641032a08e0401383441004c0d28400a83061157001f8419300dc10340098840130346109340310418d00f8106280418401603421126501e04496407a1063403d840d002601004e0cf8455c0078103400978401303401064301a8418d40a4103340a2840c782161064d01d84190c06810635028840cd02881031e085043d6c074109350248418d00f41062a035040cd02861032a08d8400ac05a1002a0c10424d4090106350280418ac060103340a1040c782121064d01d04190408210635027840cd02821031e08404196407210635027040cd02801031e08384496007610f6501c0419080d810342091840cd027e1031c0aa8455c007010640037040d0025c1033409f040c702a81062a0348400a83021126401d843d9406e10342091040cd027a1004c0ce84196406e106410200418d409a10340096840c7820c1004c0cd84499406c1125901b842504084109350238418d00f21062a034040d002581032a08d0401383261004c0cd0400a83001125801d843d9406c10f4d01c840d082421033409e0401303321063403c040d002561065901b0419340701064101f8418d409810340095040c7820a1004c0cc0455c006c1127001c840d002521033409d84013032c1156401b8449c007010640036840d002501031c0a984013032810f700210424d00c21033409d040c702a4100580c90400a036e1156601a843d980821063403b840cd02721157001a043dc00801063403b040d3024e100580c804559006810f7001f8419600d81063403a840d3024c100580c784559806610f6601f0424d00c01063403a040cd027011570019043dc007a10634039840d3024a11564019043dc007810634039040d30248100580c70431000b21004d0188400d40961002902d8400a036c1001d0330431000b010658035040cd026e100590180400a40b4100280da8449c006210664034840190318100340d48400a03681001c0e08455c00601033409b040160318100280d98431000ae1094c02f8419900d01064c035840d30240100580c58400a0364115700170449c005e1094002f0419900ce100640c404190405e1062902d840c782081004c0c204010030a1001e0bf0425000ba1065901684190405c1062902d040d002321031e0818455c005a1094002e0419000ce10628041040d00230100580c08449c00581031c0a884310405810636033040c702a01004c0bf8400d82fc10f4d0158418d00fc112590150418d00f6103340808418d00f01034007c8455980521063403a040cd01fa11570014043dc005410634039840cd01f8115640140418d00e41033407d8401602fa115700138418d00e21034007b0449c004e10634038040d001ea10f700138418d00de1034c07a04496804c10f5b011843d3404a1065a03f04496804410f5b00f843d340401064203a04499004210f6500f043d9004a10642039840d081821126500e84499004010f640120401382f41126500e04496403c10f580120419600f01064003d840d001861004e0bc84496004210f6500e043d6403a10642039040d081801004c0be0455c0038103400610401302f610f5900d8418d404c1031e04a0449680361065b00d0418d404a1031e0498418d40481031e049043d6403210f4d00d0418d00fc1126400d84196403210635011840c781221126500b04496402e1064e0380418d00f61034005f8401382ee1157000b0419300e21034005f0401302f010f5900a84190c01c10635011040c781201031c079841934028106430068418d40421031e04784496802a10635010040c7811c1031c079043d6c0261126400a8419340261064100c0418d403e1031e046840c701e01125800a043d9402210f590090419080de1034205a840c701de115700088419000e21034005e840c701dc1126400a043d940201034205a040c701da1065900804190402e1063500f040d001781031e0460419340241063500e840c781161004c0bb04499401e112590080418d00f01034005d8401382e41125800a043d9401e10342059840c701d81004c0ba84196401e1064d00884190402c1063500e040d001741031e0450401302e811570007840d001721031c0758401302e611270009040c701d4115640080449c002210640038040d001701031c07484559801c10f6600c0418d00e81031c0738455c001a10f7000b8418d00e61034c05b84559001a10f7000b0419600de10634039040d3016c100580b884496801810f5b005043d340161065a03204496801210f5b003843d3401010642030043d900161126400404310001810940013040c701cc100400b80431000161094001284199808a1031c0728401002de10940012040c701c810c4000504250004610664021840c701c6100400b70431000121094001104193806610340059040c701c4109400108419380641031c07084310001010940010040d001621031c07004310000e1094000f84193007c10340058040c701be10340057840c701bc1094000f04193007a1034c056840c701ba1094000e840d0015c1031c06e0401602d81094000e0419300781034c056040c701b6100580b5843d6400c10629006040c781121125a00304196c00a10629005840c7811010f59002043d3400a1062803204499000c106590020418a40141031e0438418a00c61004c0b5043d64004106430000418a40121031e043040c701b41125a0010418a40101031e042840c701b210f5b0008449900041064d00084190400610629003840c781081031c06b840c701ac11566000043d9800610628030040c701a81062802e840d001541094001304250004a10666015842500048109400118425000441064e014840d001521094001084193805010940010040d001501094000f840d0014e1034005304250003c1064c015040d301481094000e840d0014a100580b40425000381034c0510401602ce100580b28401302cc100400b3040cd0156100400b2840d00142100340b48418a009010c40003042500036100400b204310000a1094000d041900056106280228401002c610c40002042500032106280218401002c410c400018425000301062801f040d001401031c066040d0013e1031c06584250002e106400150418a007a1034c04c84250002c106580138418a00781034c04c0401602c210c4000104250002a1034004f040d0013a1094000a040c7019410c400008425000261034004e040d0013610940009040c7018e1094000884193004e1034c04b840c7018c10940008040d3012c10940007840d3012a100580b00431000001094000704190005210628019840d001341031c06204250001a106400140418a00641 4 offset ending token
  | 8, i, token =>
    let offset := unpack 0xf57d3f4bd1f43cff37ccf2bc8f0fc2f03bdee7b6ed3b0ec3afebbaaea3a4e7b9be5b93e478de2b86e0f7fdf77cdeb79de375dc76ddb36ada768d9f66d875fd7f5fd735ad6757d5b52d4750d3f4ed374cd334bd2b49d2346d1b43d0f41d033ecf33ccef3bcef3aceb39ce739ce338cdf36ccf2fcaf28c9321c831fc7f1cc6719c5b15c5312c470fc3f0dc330ac2306c1b05c1705c1705c0affbfafdbf2fcbf2fcbdaf6bdaf6bd2f2bcaf1bc6eebb2ecba2e5b92e2b8ae2b8ae2b7edcb5ed7b56d4b4ad0b3eccb2ac9b26c8b1ec5b16c4b0ebfaf2bcaeab9adab6adab4aceb0ab6abaaaa7a96a3a8aa1a869fa729ba6695a5292a428da2e88a0e7f9f2779da749d2709b66c9aa679926197e5f9765c9665995a53946509364892245912429023c8ea398de358ce318ba2989a24886218821f87e1c8621886216852148521484e1283e0d8320b82205805fe7f1fa7e9f97ddf57c9f07bdec7b1ea7a9e978de177ddd76dd9761d7749d173dce735cd731c9721c7715c36fdbe6edba6e5b26bdac6a9a86919c66d96651906398b62988619846097e5f57b5e5765cd715bd6d5ad6a5a167591635855e5795e5795c5715c56d5b56d595595354952549515455053d4f5394e5354d5314a5214651545511424f93c4ed394e1374d5334c5314c5314c5314c5314c5314c12f4b52c4b12b4a52949d25491244912448d214851f47d1e4711c46d194591343d0d4310a41903404fe3e8f53ccf03bcec3a8e939ce6398e5394e4388df37cdf378de378de374dc36cd9364d8360d8360d8360d6350d0338cd32ccb32ccb32cca324c9320c7314c2308c2308c1304c02f8bb2e0b62d4b42c0af2b8aa2a4a829ca4288a127c9d26c9925c952489023c8b22c882188520c821fc7e1f07b1e8781d4731c46e1b86b1a06719c671986519064190641845f1745b15c56150531405013c4d130491184510c411003f0f83b0e4370d4340c4300bc2e0b82c0a0270982508c220802007c1f07c1e0741d0741b068180601705c1605011044100400f0300b024070180601405010040100400c030080200800 10 i
    let ending := unpack 0xf57d3f4bd1f43cff37ccf2bc8f0fc2f03bdee7b6ed3b0ec3afebbaaea3a4e7b9be5b93e478de2b86e0f7fdf77cdeb79de375dc76ddb36ada768d9f66d875fd7f5fd735ad6757d5b52d4750d3f4ed374cd334bd2b49d2346d1b43d0f41d033ecf33ccef3bcef3aceb39ce739ce338cdf36ccf2fcaf28c9321c831fc7f1cc6719c5b15c5312c470fc3f0dc330ac2306c1b05c1705c1705c0affbfafdbf2fcbf2fcbdaf6bdaf6bd2f2bcaf1bc6eebb2ecba2e5b92e2b8ae2b8ae2b7edcb5ed7b56d4b4ad0b3eccb2ac9b26c8b1ec5b16c4b0ebfaf2bcaeab9adab6adab4aceb0ab6abaaaa7a96a3a8aa1a869fa729ba6695a5292a428da2e88a0e7f9f2779da749d2709b66c9aa679926197e5f9765c9665995a53946509364892245912429023c8ea398de358ce318ba2989a24886218821f87e1c8621886216852148521484e1283e0d8320b82205805fe7f1fa7e9f97ddf57c9f07bdec7b1ea7a9e978de177ddd76dd9761d7749d173dce735cd731c9721c7715c36fdbe6edba6e5b26bdac6a9a86919c66d96651906398b62988619846097e5f57b5e5765cd715bd6d5ad6a5a167591635855e5795e5795c5715c56d5b56d595595354952549515455053d4f5394e5354d5314a5214651545511424f93c4ed394e1374d5334c5314c5314c5314c5314c5314c12f4b52c4b12b4a52949d25491244912448d214851f47d1e4711c46d194591343d0d4310a41903404fe3e8f53ccf03bcec3a8e939ce6398e5394e4388df37cdf378de378de374dc36cd9364d8360d8360d8360d6350d0338cd32ccb32ccb32cca324c9320c7314c2308c2308c1304c02f8bb2e0b62d4b42c0af2b8aa2a4a829ca4288a127c9d26c9925c952489023c8b22c882188520c821fc7e1f07b1e8781d4731c46e1b86b1a06719c671986519064190641845f1745b15c56150531405013c4d130491184510c411003f0f83b0e4370d4340c4300bc2e0b82c0a0270982508c220802007c1f07c1e0741d0741b068180601705c1605011044100400f0300b024070180601405010040100400c030080200800 10 (i + 1)
    kwHintFind 0x256419c1002a068843d3419a1033606784316019810f640658431301941004106484013419010f580638401301aa10c640630401601a810f5806204316418610c580628401301a610036069043160184103290610400a418a1062806504010418010029062043d6018010c5905f8418a01921002806984013417e100350608400a418610c640608400a01a410f6405d843d601781096405e84250017c1004105d04316017410c410598401041621002905c84004c14a1004d0578400a417010f5805804013415c1002905b84007417c10c580580431301641004d0560400d415a1002905b04007417a10f4d0558425601721094205c043d9015210f5805504259016c1094005b8401001a210f640540425901681094005a842560166100350558425601641004d0538400d41541001d05e042560162109420578400481a01095805804013414c100350548400741761125805384259015a10034068843d9014c10f580538425901581094005704319014a100580680431641461004d0518400d414810c640520431901441032806504010414210011063843d6014210336064040ca01921001006a84013413e100350500400a41441001106304319014010c6404f8400401a810f5804f04016019e10c5804e843d3413810c5904c8419041341062904e040cd81561001e06684316413010336055043d341321063504d840cd017210c5904b840cd81521033405c04499012e1033405b843d6013410f6404b843d601301033405b04010019c10c6404d843d9012c10f6404a8424d412c1063404f043d9012810340050043d9012610f64049043d9012210c580480424d411e10c5904684313411c1003605404499011a1003405a843d9011c10f640468400d016810c4d0460400d812610f640460400a411810328048040ca011e100280498400a012410f6404484259011410940045843d6010c1004d0428400a41101001d04584316010c1004d0420400a410e1001d045043d9010610964043842500110109580430401341041003504184007411210f640410425901081094004284313410210f64040844990100103280458400d016a10f64040040ca01141003405a043190100103280448401001501001006504004018410c4d03f8400d812410f6403f8431340fc100360488449900fa10328045843d900fc10f6403e840ca011410c6403e840ca01121002903f840044102100280490449900f81032804404004016a10f6403e040ca010e1001005a040040166100100590400a40fc103280430401340f61003503e0400a40fa100110400400401601126403d840ca010a10f6403d840ca0108100280488431900f81032804184004015010c6403d840ca010410c5903c8431340f4103360418401301201126403c840cd011010058047843d900f410f6403c840cd010e1063403d040cd00fe1001c0470418d00f21034003e04007011a10f5803b0431640ea1062803b8400d81a81001c06a843d900e610f5803a043d900e4109640388400d01a210c590380400d81a01033403c043d600dc1032803b8400401a610c640378400401a410f64036843d600d81033403c043d600d61034c03b843d900d410f64034840d040d0103290358400a01941001204f043d600d01032803b8400a01921002806404004019e106290350424d00d61034c03b0400a018e1035803a84010018c106410338431640cc1033603a0400d817810c59032840cd80e61003605d8449900ca1003405f043d600ce10f64032843d600cc1003405e840c7c0c41001204e8431340c610c41032043d900c41001204e040d340c21001204d843d340c01003405c8400781481003405c0449900bc1003405b843d900bc10f5802f840d000e21003405b040c700f01126402e8400d016a10f6402e8400d016810329033840c740d81001204d0431640b810036053840cd40c0100340598400481321034d02e040cd40be103290330400d01641001204c0418d40c21031e0380400d01621001e0518431640b6100360530400a01741034d02d840cd40bc103290328400d01601001204b8400d015e1126402d8400d015c1125802e040cd00e21003405684004019c10f6402d843d600b8100340560431900c210c6403004010015610c6402f840ca00e8100400550431900bc1032803984010015210c6402e840ca00e4100400540419300d810010066840d600e01004005284007018a10634035840d300dc1001c062040d000de100400510400701861031d0350400701841001204b040c740d21001204a840048128103340378401001401001c0608418d00d010334037040c700ec100340508400701801031c03a84010013e1001c05f84004019810328036840040196103280390400a012410c5902c8431340b4103360390400d81121126402c8400d011610f6402d043d900b2100340450449900b010034044043d900b010034043840ca40b41001203d0431640ae100360410400401201034d02b840cd40b01032902c8400d010c1001203c8449900ae1003404284004011e10f6402b8400d010810c6402c040ca00e410040041840d680c8103580318418d00b41003404084004011c1063402c840d000ba1004004004004011a1063402d0400d00fe1063402c8401000fa1031c032040c700c61063402c040c700ba1004003e0418d00ae1004003d8425600aa1095802a043d900a2109640290425000a610f580280400440ac1001006a843d9009a1096402704250009e100400688431900981004c0680400401a810f580250400401a610c640258400401a4106360248431640901033602684499009010334027843d900901033402704010019c1062802484007019e10f640238424d408e100400660400a819611264023040d600ac10c64022843d6408610f4d0220418a408a1034c02a84010817a1001e0510449900861004005f0431900881004c05e0431900861004c05d840d040841001c065043d600841001c064840cdc0781034101f84313c07c10629021040c780a01001f0180400781421031f01d040d0407c10335020840d3407a10f4c01f843d6007e10f4c01f84310407a1004005d043d9007a1001c06404496807810c5a02084496807610c5a020040d300a01004d01d04007408c1001c0638449900741034d01c040cd40721032902284319007210c6401c043d6406c10f4d01b8418a40721034202704010816c1004005c8400781401126401b040d0009e1004005b843d6406810f4d01a8401081681126401a04010016a11264019840cd009e1034d019040cd406e1032902204010016410f59018843d340641062901c040ca00aa1031e0260401081581004005884007813e1032802a040d3406210341019840cd406c103290218401001601126401884010015c11258019043d900661033402704010015a10c6401b84013015410c6401b040d3009a1004c05484319006a10c6401a04013015010c64019840d0009a10c6401904013014e10c6401884013014c10934022840d600981004c05284007018c1001c062840d300941001c062040d000961001c061840cd00961004c05204007018210934021040cd00941001c0600401301461001c05f840d340601031d0230449900601031c02b04319005e1035802484499005c1004004e8400a812a1001102384013405a100290170400a013c1126401684250005e1064001c8400d013a1002a04a040040198109340178401301361093501684190006e1004c04c04190006c1034c02404013012e1004c04a04010012a1001006584250005c1125a0160401301261125a0158401301241032802a04013012211264015040ca00a610f64015040ca00a410c64015040ca00a21033701184313c04c10341013040cd405210f4c01384316404810c4d012840cd80a211264012040cd00a610f58013843d3004e1004004804010011e10f64012843d900481033402904496804610c5a01484496804410c5a014040d0006a1004c047040d000681004c046840cdc03c10c4f00f840d0403e1033501084496803c10c5a01084496803a10c5a010040d080581004c0460424d0042106340148424d0040106340140418d004e1093400f8418d004c106340128418d0048103400150424d003c10634011840cd00581093400e8418d004410334015843d6403610f4d00e040d300a8100420450449900361004004584319003810c6400d84013011210f5900c843d340341034202904010810e1126400c840d000a61004004404499003010334029840d3402e1033500d040ca403810f5900b043d3402e1032802a0401081081034d00b040d040301033500c840ca40361004004304499002c1004004284496002e10f6400c040cd00a410c6400d0431900321034c02884013010610c6400c040d000a210c6400b84319002c1004c041040d08076103400200401301021063400e040d0006a1063400d840d000681004c040040d080561004c03f8418d00381004c03f0418d00361004c03e840c7008010334015840c700761063400d040c7006a1063400c840d300541031c01a0401300f81063400c040d000541063400b8418d002c1004c03d840d080441034c013840d000501064000d040d3004a1004c03d0419000321034c0120401300f21034200e840d000401062800a8401300f0112640098424d00281032802b043d600221001d00a0400700ee10c640090418d002a10c4100804310401e10f4d0070418a40241031e0258400780de1062800a843d3401a10629008840c780941001f0030400780dc1033402a840cd00a81125a00604499001610c640070401300e8112580058401300e61125a00504499001210c640068449600121004c03904499001010334029843d90010103340290431900101034002884499000e10334027843d9000e103340270401000e210c64003840d0009a109340090424d0022103280280400740261001c03b040d000981004c0380400700ea112640030418d00281002803684319000a1063400a8431040081064d0018418a400a1031e0178418a002a10c64001840c700921125a0010424d000a112640008419600281064d0000418d40021031e0170449900001063400a0400d00d21001c03684310000210658009840cd008c1064c0088400a40021002803584250000a10640009040d0008a1065a0080424d000a1064200604190801610640007040d000881004c033040d000861004c0328401300c4100280348418d00241034001c8418d0022103340210400a400010028034040c7805a10940001840d00070106340080424d0008106340078400d00c8100340318424d00061004c030840cd008210634007040d0006e1004c02f84193000e1034001b0401300bc103340200418d001a1034001a840d000681004c02e840cd007e1033401f040cd007a10640003840d000661031c024040d000641004c02e040d000621004c02d8418d00181033401e0418d0016109340010418d00141033401d8418d001210034031040cd00741094000084196000c1094000004190000c10628009840d000601031c0238418d001e106340068418d0014103340158418d001210634004040d000541065a0078419080141064200484190001a1034000e0401300b41034000d8401300b210634007840c7005010634006840d000341064c004040d000321004c02c040c7004e1031c0128419000101034000c040c700481034000b840d0002c1004c02b8418d00141031c0110418d00121065a00204190800410628002040c7004010628001040c7003a1 4 offset ending token
  | 7, i, token =>
    let offset := unpack 0x8d8c8b8a89888787868686868584848382828180807f7d7d7c7a797878777776737271706d6c6969686664636261605f5e5d5d5d5d5b5b5a5a5a5a5a5a595857575757575757575757565655545352514e4d4c4b4a4a48484847454444434342403f3f3f3f3e3d3c3a3a3a393939373736353535353534333231302f2f2e2d2c2b2b2b2a292826252322201f1e1e1d1d1c1c1b1a1919191919191919191919181616151413121111111111111010101010100f0f0f0f0f0f0f0f0f0e0e0c0b0b0a0a090707050505050505050505040302020202020100 8 i
    let ending := unpack 0x8d8c8b8a89888787868686868584848382828180807f7d7d7c7a797878777776737271706d6c6969686664636261605f5e5d5d5d5d5b5b5a5a5a5a5a5a595857575757575757575757565655545352514e4d4c4b4a4a48484847454444434342403f3f3f3f3e3d3c3a3a3a393939373736353535353534333231302f2f2e2d2c2b2b2b2a292826252322201f1e1e1d1d1c1c1b1a1919191919191919191919181616151413121111111111111010101010100f0f0f0f0f0f0f0f0f0e0e0c0b0b0a0a090707050505050505050505040302020202020100 8 (i + 1)
    kwHintFind 0x313002c1095800a8431300261095800a041960024109580088400a0024100350080431300201004000b04013002a100400098400d00281002800a0418a002010028009843d6001c10c5800704313001e1095800784256001c10c41006843d6001610c5800584313001810034009043d6001410c580050400a401a100410048400a40181001d007840048022100410040400a40161001d007043d6001010f4c0048400a002410c580040431300121095800684256001810958005842560014109580048425600101004c008840ca00201001000b04004002a10334006840cd0018103340058400d001410f5800384316000e10958003843d6000c10c5800304010400a1002900304007400e10f5800284316000a1095800304256000a103280038400d001410328003840ca000c10010005040ca000a103340030431300081062800204007002c1003400a8400a0024100340088400400281032800204004002610340002040ca0008100280080400d001e100340070400d001a100340060400d0016100340050400d0012100340040400d000e100340030400d000a10f58001843d6000410c580010425600041001100184004002c10f58000843160002100340090425600021004000884004002a1001000a04004002610334000840d300061004000784010001c1001c0080401000181034000084010001610040005040cd0002100400048401000101031c001840ca00041033400104010000e1034000104010000c1033400104010000a10f580000424d0000103280018400740001001c002040cd0004103340008418d00001064c0000418d00001 2 offset ending token
  | _, _, _ => 0

noncomputable def c0b0RootCheck (token : Nat) := kwClosed c0b0Maps (c0b0Levels 12) (c0b0Memo 12) (rootState c0b0Stock 12 token)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock0 : treeBlock 0 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock64 : treeBlock 64 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock128 : treeBlock 128 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock192 : treeBlock 192 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock256 : treeBlock 256 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock320 : treeBlock 320 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock384 : treeBlock 384 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock448 : treeBlock 448 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock512 : treeBlock 512 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock576 : treeBlock 576 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock640 : treeBlock 640 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock704 : treeBlock 704 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock768 : treeBlock 768 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock832 : treeBlock 832 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock896 : treeBlock 896 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock960 : treeBlock 960 64 c0b0RootCheck = true := by
  decide +kernel

theorem c0b0RootsVerified : treeBlock 0 1024 c0b0RootCheck = true :=
  (@treeBlock_merge 0 512 512 c0b0RootCheck (@treeBlock_merge 0 256 256 c0b0RootCheck (@treeBlock_merge 0 128 128 c0b0RootCheck (@treeBlock_merge 0 64 64 c0b0RootCheck c0b0RootsBlock0 c0b0RootsBlock64) (@treeBlock_merge 128 64 64 c0b0RootCheck c0b0RootsBlock128 c0b0RootsBlock192)) (@treeBlock_merge 256 128 128 c0b0RootCheck (@treeBlock_merge 256 64 64 c0b0RootCheck c0b0RootsBlock256 c0b0RootsBlock320) (@treeBlock_merge 384 64 64 c0b0RootCheck c0b0RootsBlock384 c0b0RootsBlock448))) (@treeBlock_merge 512 256 256 c0b0RootCheck (@treeBlock_merge 512 128 128 c0b0RootCheck (@treeBlock_merge 512 64 64 c0b0RootCheck c0b0RootsBlock512 c0b0RootsBlock576) (@treeBlock_merge 640 64 64 c0b0RootCheck c0b0RootsBlock640 c0b0RootsBlock704)) (@treeBlock_merge 768 128 128 c0b0RootCheck (@treeBlock_merge 768 64 64 c0b0RootCheck c0b0RootsBlock768 c0b0RootsBlock832) (@treeBlock_merge 896 64 64 c0b0RootCheck c0b0RootsBlock896 c0b0RootsBlock960))))

theorem c0b0Roots : kwCheckRoots c0b0Stock c0b0Maps (c0b0Levels 12) (c0b0Memo 12) 12 = true := c0b0RootsVerified

noncomputable def c0b0Check12 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt12 c0b0LevelsAt11 c0b0MemoAt11 (c0b0Hints 12) 12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level12Block0 : treeBlock 0 1 c0b0Check12 = true := by
  decide +kernel

noncomputable def c0b0Check11 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt11 c0b0LevelsAt10 c0b0MemoAt10 (c0b0Hints 11) 11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block0 : treeBlock 0 12 c0b0Check11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block12 : treeBlock 12 12 c0b0Check11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block24 : treeBlock 24 8 c0b0Check11 = true := by
  decide +kernel

theorem c0b0Level11Verified : treeBlock 0 32 c0b0Check11 = true :=
  (@treeBlock_merge 0 12 20 c0b0Check11 c0b0Level11Block0 (@treeBlock_merge 12 12 8 c0b0Check11 c0b0Level11Block12 c0b0Level11Block24))

noncomputable def c0b0Check10 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt10 c0b0LevelsAt9 c0b0MemoAt9 (c0b0Hints 10) 10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block0 : treeBlock 0 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block12 : treeBlock 12 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block24 : treeBlock 24 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block36 : treeBlock 36 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block48 : treeBlock 48 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block60 : treeBlock 60 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block72 : treeBlock 72 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block84 : treeBlock 84 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block96 : treeBlock 96 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block108 : treeBlock 108 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block120 : treeBlock 120 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block132 : treeBlock 132 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block144 : treeBlock 144 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block156 : treeBlock 156 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block168 : treeBlock 168 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block180 : treeBlock 180 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block192 : treeBlock 192 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block204 : treeBlock 204 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block216 : treeBlock 216 10 c0b0Check10 = true := by
  decide +kernel

theorem c0b0Level10Verified : treeBlock 0 226 c0b0Check10 = true :=
  (@treeBlock_merge 0 108 118 c0b0Check10 (@treeBlock_merge 0 48 60 c0b0Check10 (@treeBlock_merge 0 24 24 c0b0Check10 (@treeBlock_merge 0 12 12 c0b0Check10 c0b0Level10Block0 c0b0Level10Block12) (@treeBlock_merge 24 12 12 c0b0Check10 c0b0Level10Block24 c0b0Level10Block36)) (@treeBlock_merge 48 24 36 c0b0Check10 (@treeBlock_merge 48 12 12 c0b0Check10 c0b0Level10Block48 c0b0Level10Block60) (@treeBlock_merge 72 12 24 c0b0Check10 c0b0Level10Block72 (@treeBlock_merge 84 12 12 c0b0Check10 c0b0Level10Block84 c0b0Level10Block96)))) (@treeBlock_merge 108 60 58 c0b0Check10 (@treeBlock_merge 108 24 36 c0b0Check10 (@treeBlock_merge 108 12 12 c0b0Check10 c0b0Level10Block108 c0b0Level10Block120) (@treeBlock_merge 132 12 24 c0b0Check10 c0b0Level10Block132 (@treeBlock_merge 144 12 12 c0b0Check10 c0b0Level10Block144 c0b0Level10Block156))) (@treeBlock_merge 168 24 34 c0b0Check10 (@treeBlock_merge 168 12 12 c0b0Check10 c0b0Level10Block168 c0b0Level10Block180) (@treeBlock_merge 192 12 22 c0b0Check10 c0b0Level10Block192 (@treeBlock_merge 204 12 10 c0b0Check10 c0b0Level10Block204 c0b0Level10Block216)))))

noncomputable def c0b0Check9 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt9 c0b0LevelsAt8 (0, 0, fun _ => []) (c0b0Hints 9) 9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block0 : treeBlock 0 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block12 : treeBlock 12 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block24 : treeBlock 24 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block36 : treeBlock 36 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block48 : treeBlock 48 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block60 : treeBlock 60 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block72 : treeBlock 72 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block84 : treeBlock 84 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block96 : treeBlock 96 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block108 : treeBlock 108 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block120 : treeBlock 120 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block132 : treeBlock 132 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block144 : treeBlock 144 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block156 : treeBlock 156 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block168 : treeBlock 168 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block180 : treeBlock 180 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block192 : treeBlock 192 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block204 : treeBlock 204 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block216 : treeBlock 216 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block228 : treeBlock 228 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block240 : treeBlock 240 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block252 : treeBlock 252 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block264 : treeBlock 264 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block276 : treeBlock 276 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block288 : treeBlock 288 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block300 : treeBlock 300 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block312 : treeBlock 312 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block324 : treeBlock 324 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block336 : treeBlock 336 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block348 : treeBlock 348 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block360 : treeBlock 360 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block372 : treeBlock 372 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block384 : treeBlock 384 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block396 : treeBlock 396 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block408 : treeBlock 408 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block420 : treeBlock 420 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block432 : treeBlock 432 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block444 : treeBlock 444 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block456 : treeBlock 456 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block468 : treeBlock 468 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block480 : treeBlock 480 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block492 : treeBlock 492 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block504 : treeBlock 504 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block516 : treeBlock 516 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block528 : treeBlock 528 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block540 : treeBlock 540 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block552 : treeBlock 552 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block564 : treeBlock 564 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block576 : treeBlock 576 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block588 : treeBlock 588 3 c0b0Check9 = true := by
  decide +kernel

theorem c0b0Level9Verified : treeBlock 0 591 c0b0Check9 = true :=
  (@treeBlock_merge 0 300 291 c0b0Check9 (@treeBlock_merge 0 144 156 c0b0Check9 (@treeBlock_merge 0 72 72 c0b0Check9 (@treeBlock_merge 0 36 36 c0b0Check9 (@treeBlock_merge 0 12 24 c0b0Check9 c0b0Level9Block0 (@treeBlock_merge 12 12 12 c0b0Check9 c0b0Level9Block12 c0b0Level9Block24)) (@treeBlock_merge 36 12 24 c0b0Check9 c0b0Level9Block36 (@treeBlock_merge 48 12 12 c0b0Check9 c0b0Level9Block48 c0b0Level9Block60))) (@treeBlock_merge 72 36 36 c0b0Check9 (@treeBlock_merge 72 12 24 c0b0Check9 c0b0Level9Block72 (@treeBlock_merge 84 12 12 c0b0Check9 c0b0Level9Block84 c0b0Level9Block96)) (@treeBlock_merge 108 12 24 c0b0Check9 c0b0Level9Block108 (@treeBlock_merge 120 12 12 c0b0Check9 c0b0Level9Block120 c0b0Level9Block132)))) (@treeBlock_merge 144 72 84 c0b0Check9 (@treeBlock_merge 144 36 36 c0b0Check9 (@treeBlock_merge 144 12 24 c0b0Check9 c0b0Level9Block144 (@treeBlock_merge 156 12 12 c0b0Check9 c0b0Level9Block156 c0b0Level9Block168)) (@treeBlock_merge 180 12 24 c0b0Check9 c0b0Level9Block180 (@treeBlock_merge 192 12 12 c0b0Check9 c0b0Level9Block192 c0b0Level9Block204))) (@treeBlock_merge 216 36 48 c0b0Check9 (@treeBlock_merge 216 12 24 c0b0Check9 c0b0Level9Block216 (@treeBlock_merge 228 12 12 c0b0Check9 c0b0Level9Block228 c0b0Level9Block240)) (@treeBlock_merge 252 24 24 c0b0Check9 (@treeBlock_merge 252 12 12 c0b0Check9 c0b0Level9Block252 c0b0Level9Block264) (@treeBlock_merge 276 12 12 c0b0Check9 c0b0Level9Block276 c0b0Level9Block288))))) (@treeBlock_merge 300 144 147 c0b0Check9 (@treeBlock_merge 300 72 72 c0b0Check9 (@treeBlock_merge 300 36 36 c0b0Check9 (@treeBlock_merge 300 12 24 c0b0Check9 c0b0Level9Block300 (@treeBlock_merge 312 12 12 c0b0Check9 c0b0Level9Block312 c0b0Level9Block324)) (@treeBlock_merge 336 12 24 c0b0Check9 c0b0Level9Block336 (@treeBlock_merge 348 12 12 c0b0Check9 c0b0Level9Block348 c0b0Level9Block360))) (@treeBlock_merge 372 36 36 c0b0Check9 (@treeBlock_merge 372 12 24 c0b0Check9 c0b0Level9Block372 (@treeBlock_merge 384 12 12 c0b0Check9 c0b0Level9Block384 c0b0Level9Block396)) (@treeBlock_merge 408 12 24 c0b0Check9 c0b0Level9Block408 (@treeBlock_merge 420 12 12 c0b0Check9 c0b0Level9Block420 c0b0Level9Block432)))) (@treeBlock_merge 444 72 75 c0b0Check9 (@treeBlock_merge 444 36 36 c0b0Check9 (@treeBlock_merge 444 12 24 c0b0Check9 c0b0Level9Block444 (@treeBlock_merge 456 12 12 c0b0Check9 c0b0Level9Block456 c0b0Level9Block468)) (@treeBlock_merge 480 12 24 c0b0Check9 c0b0Level9Block480 (@treeBlock_merge 492 12 12 c0b0Check9 c0b0Level9Block492 c0b0Level9Block504))) (@treeBlock_merge 516 36 39 c0b0Check9 (@treeBlock_merge 516 12 24 c0b0Check9 c0b0Level9Block516 (@treeBlock_merge 528 12 12 c0b0Check9 c0b0Level9Block528 c0b0Level9Block540)) (@treeBlock_merge 552 24 15 c0b0Check9 (@treeBlock_merge 552 12 12 c0b0Check9 c0b0Level9Block552 c0b0Level9Block564) (@treeBlock_merge 576 12 3 c0b0Check9 c0b0Level9Block576 c0b0Level9Block588))))))

noncomputable def c0b0Check8 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt8 c0b0LevelsAt7 (0, 0, fun _ => []) (c0b0Hints 8) 8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block0 : treeBlock 0 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block12 : treeBlock 12 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block24 : treeBlock 24 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block36 : treeBlock 36 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block48 : treeBlock 48 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block60 : treeBlock 60 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block72 : treeBlock 72 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block84 : treeBlock 84 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block96 : treeBlock 96 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block108 : treeBlock 108 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block120 : treeBlock 120 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block132 : treeBlock 132 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block144 : treeBlock 144 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block156 : treeBlock 156 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block168 : treeBlock 168 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block180 : treeBlock 180 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block192 : treeBlock 192 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block204 : treeBlock 204 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block216 : treeBlock 216 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block228 : treeBlock 228 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block240 : treeBlock 240 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block252 : treeBlock 252 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block264 : treeBlock 264 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block276 : treeBlock 276 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block288 : treeBlock 288 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block300 : treeBlock 300 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block312 : treeBlock 312 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block324 : treeBlock 324 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block336 : treeBlock 336 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block348 : treeBlock 348 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block360 : treeBlock 360 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block372 : treeBlock 372 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block384 : treeBlock 384 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block396 : treeBlock 396 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block408 : treeBlock 408 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block420 : treeBlock 420 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block432 : treeBlock 432 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block444 : treeBlock 444 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block456 : treeBlock 456 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block468 : treeBlock 468 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block480 : treeBlock 480 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block492 : treeBlock 492 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block504 : treeBlock 504 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block516 : treeBlock 516 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block528 : treeBlock 528 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block540 : treeBlock 540 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block552 : treeBlock 552 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block564 : treeBlock 564 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block576 : treeBlock 576 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block588 : treeBlock 588 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block600 : treeBlock 600 9 c0b0Check8 = true := by
  decide +kernel

theorem c0b0Level8Verified : treeBlock 0 609 c0b0Check8 = true :=
  (@treeBlock_merge 0 300 309 c0b0Check8 (@treeBlock_merge 0 144 156 c0b0Check8 (@treeBlock_merge 0 72 72 c0b0Check8 (@treeBlock_merge 0 36 36 c0b0Check8 (@treeBlock_merge 0 12 24 c0b0Check8 c0b0Level8Block0 (@treeBlock_merge 12 12 12 c0b0Check8 c0b0Level8Block12 c0b0Level8Block24)) (@treeBlock_merge 36 12 24 c0b0Check8 c0b0Level8Block36 (@treeBlock_merge 48 12 12 c0b0Check8 c0b0Level8Block48 c0b0Level8Block60))) (@treeBlock_merge 72 36 36 c0b0Check8 (@treeBlock_merge 72 12 24 c0b0Check8 c0b0Level8Block72 (@treeBlock_merge 84 12 12 c0b0Check8 c0b0Level8Block84 c0b0Level8Block96)) (@treeBlock_merge 108 12 24 c0b0Check8 c0b0Level8Block108 (@treeBlock_merge 120 12 12 c0b0Check8 c0b0Level8Block120 c0b0Level8Block132)))) (@treeBlock_merge 144 72 84 c0b0Check8 (@treeBlock_merge 144 36 36 c0b0Check8 (@treeBlock_merge 144 12 24 c0b0Check8 c0b0Level8Block144 (@treeBlock_merge 156 12 12 c0b0Check8 c0b0Level8Block156 c0b0Level8Block168)) (@treeBlock_merge 180 12 24 c0b0Check8 c0b0Level8Block180 (@treeBlock_merge 192 12 12 c0b0Check8 c0b0Level8Block192 c0b0Level8Block204))) (@treeBlock_merge 216 36 48 c0b0Check8 (@treeBlock_merge 216 12 24 c0b0Check8 c0b0Level8Block216 (@treeBlock_merge 228 12 12 c0b0Check8 c0b0Level8Block228 c0b0Level8Block240)) (@treeBlock_merge 252 24 24 c0b0Check8 (@treeBlock_merge 252 12 12 c0b0Check8 c0b0Level8Block252 c0b0Level8Block264) (@treeBlock_merge 276 12 12 c0b0Check8 c0b0Level8Block276 c0b0Level8Block288))))) (@treeBlock_merge 300 156 153 c0b0Check8 (@treeBlock_merge 300 72 84 c0b0Check8 (@treeBlock_merge 300 36 36 c0b0Check8 (@treeBlock_merge 300 12 24 c0b0Check8 c0b0Level8Block300 (@treeBlock_merge 312 12 12 c0b0Check8 c0b0Level8Block312 c0b0Level8Block324)) (@treeBlock_merge 336 12 24 c0b0Check8 c0b0Level8Block336 (@treeBlock_merge 348 12 12 c0b0Check8 c0b0Level8Block348 c0b0Level8Block360))) (@treeBlock_merge 372 36 48 c0b0Check8 (@treeBlock_merge 372 12 24 c0b0Check8 c0b0Level8Block372 (@treeBlock_merge 384 12 12 c0b0Check8 c0b0Level8Block384 c0b0Level8Block396)) (@treeBlock_merge 408 24 24 c0b0Check8 (@treeBlock_merge 408 12 12 c0b0Check8 c0b0Level8Block408 c0b0Level8Block420) (@treeBlock_merge 432 12 12 c0b0Check8 c0b0Level8Block432 c0b0Level8Block444)))) (@treeBlock_merge 456 72 81 c0b0Check8 (@treeBlock_merge 456 36 36 c0b0Check8 (@treeBlock_merge 456 12 24 c0b0Check8 c0b0Level8Block456 (@treeBlock_merge 468 12 12 c0b0Check8 c0b0Level8Block468 c0b0Level8Block480)) (@treeBlock_merge 492 12 24 c0b0Check8 c0b0Level8Block492 (@treeBlock_merge 504 12 12 c0b0Check8 c0b0Level8Block504 c0b0Level8Block516))) (@treeBlock_merge 528 36 45 c0b0Check8 (@treeBlock_merge 528 12 24 c0b0Check8 c0b0Level8Block528 (@treeBlock_merge 540 12 12 c0b0Check8 c0b0Level8Block540 c0b0Level8Block552)) (@treeBlock_merge 564 24 21 c0b0Check8 (@treeBlock_merge 564 12 12 c0b0Check8 c0b0Level8Block564 c0b0Level8Block576) (@treeBlock_merge 588 12 9 c0b0Check8 c0b0Level8Block588 c0b0Level8Block600))))))

noncomputable def c0b0Check7 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt7 c0b0LevelsAt6 (0, 0, fun _ => []) (c0b0Hints 7) 7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block0 : treeBlock 0 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block12 : treeBlock 12 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block24 : treeBlock 24 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block36 : treeBlock 36 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block48 : treeBlock 48 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block60 : treeBlock 60 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block72 : treeBlock 72 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block84 : treeBlock 84 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block96 : treeBlock 96 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block108 : treeBlock 108 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block120 : treeBlock 120 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block132 : treeBlock 132 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block144 : treeBlock 144 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block156 : treeBlock 156 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block168 : treeBlock 168 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block180 : treeBlock 180 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block192 : treeBlock 192 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block204 : treeBlock 204 10 c0b0Check7 = true := by
  decide +kernel

theorem c0b0Level7Verified : treeBlock 0 214 c0b0Check7 = true :=
  (@treeBlock_merge 0 108 106 c0b0Check7 (@treeBlock_merge 0 48 60 c0b0Check7 (@treeBlock_merge 0 24 24 c0b0Check7 (@treeBlock_merge 0 12 12 c0b0Check7 c0b0Level7Block0 c0b0Level7Block12) (@treeBlock_merge 24 12 12 c0b0Check7 c0b0Level7Block24 c0b0Level7Block36)) (@treeBlock_merge 48 24 36 c0b0Check7 (@treeBlock_merge 48 12 12 c0b0Check7 c0b0Level7Block48 c0b0Level7Block60) (@treeBlock_merge 72 12 24 c0b0Check7 c0b0Level7Block72 (@treeBlock_merge 84 12 12 c0b0Check7 c0b0Level7Block84 c0b0Level7Block96)))) (@treeBlock_merge 108 48 58 c0b0Check7 (@treeBlock_merge 108 24 24 c0b0Check7 (@treeBlock_merge 108 12 12 c0b0Check7 c0b0Level7Block108 c0b0Level7Block120) (@treeBlock_merge 132 12 12 c0b0Check7 c0b0Level7Block132 c0b0Level7Block144)) (@treeBlock_merge 156 24 34 c0b0Check7 (@treeBlock_merge 156 12 12 c0b0Check7 c0b0Level7Block156 c0b0Level7Block168) (@treeBlock_merge 180 12 22 c0b0Check7 c0b0Level7Block180 (@treeBlock_merge 192 12 10 c0b0Check7 c0b0Level7Block192 c0b0Level7Block204)))))

noncomputable def c0b0Check6 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt6 (0, 0, fun _ => []) (0, 0, fun _ => []) (c0b0Hints 6) 6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block0 : treeBlock 0 12 c0b0Check6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block12 : treeBlock 12 11 c0b0Check6 = true := by
  decide +kernel

theorem c0b0Level6Verified : treeBlock 0 23 c0b0Check6 = true :=
  (@treeBlock_merge 0 12 11 c0b0Check6 c0b0Level6Block0 c0b0Level6Block12)

theorem c0b0Certified : ∀ fuel ≤ 12, treeBlock 0 (kwTableSize (c0b0Levels fuel)) (kwCheckNode false c0b0Stock c0b0Maps c0b0Levels c0b0Memo c0b0Hints fuel) = true := by
  intro fuel cap
  interval_cases fuel
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact c0b0Level6Verified
  · exact c0b0Level7Verified
  · exact c0b0Level8Verified
  · exact c0b0Level9Verified
  · exact c0b0Level10Verified
  · exact c0b0Level11Verified
  · exact c0b0Level12Block0

noncomputable def c0b0MemoCheck11 := kwCheckMemoIn c0b0MemoAt11 11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block0 : treeBlock 0 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block19 : treeBlock 19 7 c0b0MemoCheck11 = true := by
  decide +kernel

theorem c0b0Memo11Verified : treeBlock 0 26 c0b0MemoCheck11 = true :=
  (@treeBlock_merge 0 19 7 c0b0MemoCheck11 c0b0Memo11Block0 c0b0Memo11Block19)

noncomputable def c0b0MemoCheck10 := kwCheckMemoIn c0b0MemoAt10 10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block0 : treeBlock 0 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block19 : treeBlock 19 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block38 : treeBlock 38 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block57 : treeBlock 57 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block76 : treeBlock 76 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block95 : treeBlock 95 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block114 : treeBlock 114 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block133 : treeBlock 133 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block152 : treeBlock 152 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block171 : treeBlock 171 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block190 : treeBlock 190 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block209 : treeBlock 209 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block228 : treeBlock 228 5 c0b0MemoCheck10 = true := by
  decide +kernel

theorem c0b0Memo10Verified : treeBlock 0 233 c0b0MemoCheck10 = true :=
  (@treeBlock_merge 0 114 119 c0b0MemoCheck10 (@treeBlock_merge 0 57 57 c0b0MemoCheck10 (@treeBlock_merge 0 19 38 c0b0MemoCheck10 c0b0Memo10Block0 (@treeBlock_merge 19 19 19 c0b0MemoCheck10 c0b0Memo10Block19 c0b0Memo10Block38)) (@treeBlock_merge 57 19 38 c0b0MemoCheck10 c0b0Memo10Block57 (@treeBlock_merge 76 19 19 c0b0MemoCheck10 c0b0Memo10Block76 c0b0Memo10Block95))) (@treeBlock_merge 114 57 62 c0b0MemoCheck10 (@treeBlock_merge 114 19 38 c0b0MemoCheck10 c0b0Memo10Block114 (@treeBlock_merge 133 19 19 c0b0MemoCheck10 c0b0Memo10Block133 c0b0Memo10Block152)) (@treeBlock_merge 171 38 24 c0b0MemoCheck10 (@treeBlock_merge 171 19 19 c0b0MemoCheck10 c0b0Memo10Block171 c0b0Memo10Block190) (@treeBlock_merge 209 19 5 c0b0MemoCheck10 c0b0Memo10Block209 c0b0Memo10Block228))))

noncomputable def c0b0MemoCheck9 := kwCheckMemoIn c0b0MemoAt9 9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block0 : treeBlock 0 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block19 : treeBlock 19 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block38 : treeBlock 38 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block57 : treeBlock 57 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block76 : treeBlock 76 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block95 : treeBlock 95 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block114 : treeBlock 114 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block133 : treeBlock 133 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block152 : treeBlock 152 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block171 : treeBlock 171 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block190 : treeBlock 190 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block209 : treeBlock 209 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block228 : treeBlock 228 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block247 : treeBlock 247 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block266 : treeBlock 266 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block285 : treeBlock 285 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block304 : treeBlock 304 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block323 : treeBlock 323 18 c0b0MemoCheck9 = true := by
  decide +kernel

theorem c0b0Memo9Verified : treeBlock 0 341 c0b0MemoCheck9 = true :=
  (@treeBlock_merge 0 171 170 c0b0MemoCheck9 (@treeBlock_merge 0 76 95 c0b0MemoCheck9 (@treeBlock_merge 0 38 38 c0b0MemoCheck9 (@treeBlock_merge 0 19 19 c0b0MemoCheck9 c0b0Memo9Block0 c0b0Memo9Block19) (@treeBlock_merge 38 19 19 c0b0MemoCheck9 c0b0Memo9Block38 c0b0Memo9Block57)) (@treeBlock_merge 76 38 57 c0b0MemoCheck9 (@treeBlock_merge 76 19 19 c0b0MemoCheck9 c0b0Memo9Block76 c0b0Memo9Block95) (@treeBlock_merge 114 19 38 c0b0MemoCheck9 c0b0Memo9Block114 (@treeBlock_merge 133 19 19 c0b0MemoCheck9 c0b0Memo9Block133 c0b0Memo9Block152)))) (@treeBlock_merge 171 76 94 c0b0MemoCheck9 (@treeBlock_merge 171 38 38 c0b0MemoCheck9 (@treeBlock_merge 171 19 19 c0b0MemoCheck9 c0b0Memo9Block171 c0b0Memo9Block190) (@treeBlock_merge 209 19 19 c0b0MemoCheck9 c0b0Memo9Block209 c0b0Memo9Block228)) (@treeBlock_merge 247 38 56 c0b0MemoCheck9 (@treeBlock_merge 247 19 19 c0b0MemoCheck9 c0b0Memo9Block247 c0b0Memo9Block266) (@treeBlock_merge 285 19 37 c0b0MemoCheck9 c0b0Memo9Block285 (@treeBlock_merge 304 19 18 c0b0MemoCheck9 c0b0Memo9Block304 c0b0Memo9Block323)))))

theorem c0b0MemoCertified : ∀ fuel ≤ 12, treeBlock 0 (kwTableSize (c0b0Memo fuel)) (kwCheckMemo c0b0Memo fuel) = true := by
  intro fuel cap
  interval_cases fuel
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact c0b0Memo9Verified
  · exact c0b0Memo10Verified
  · exact c0b0Memo11Verified
  · exact rfl

theorem c0b0Lower : MonoLower 16777215 [30723, 98308, 917528, 1049056, 14681600, 0, 2132009, 4198484, 1188352, 0, 8667264, 591106] 4095 13 := by

  apply lowerKW c0b0Autos _ _ _ _ _ c0b0Roots c0b0Certified c0b0MemoCertified

  · simp only [c0b0Stock, List.mem_cons, List.not_mem_nil, or_false, Masked]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Masked]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · unfold c0b0Stock
    decide +kernel
  · simp only [c0b0Stock, List.mem_cons, List.not_mem_nil, or_false]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false, properWord]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- 13 gates; output wire 24 (wires 0 to 5 are the rows, 6 to 11 the columns, gate t writes wire 12 + t), replayed on the 36 inputs with one row and one column on. -/
def circ : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 23]⟩], 24⟩

def twinRows (i : Fin 24) : Fin 6 × Fin 6 :=
  ([(0, 0), (0, 5), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (3, 4), (3, 5), (4, 2), (4, 5), (0, 0), (0, 1), (0, 2), (0, 4), (1, 0), (1, 5), (2, 2), (2, 4), (2, 5), (3, 2), (4, 0), (4, 1), (4, 4)] : List (Fin 6 × Fin 6)).getD i.val (0, 0)

def twinBase : List (BitVec 24) := [30723, 98308, 917528, 1049056, 14681600, 0, 2132009, 4198484, 1188352, 0, 8667264, 591106]

end PEqualNP.Outside.V_meta_124101__k13

open PEqualNP.Outside.V_meta_124101__k13 in
theorem PEqualNP.Outside.V_meta_124101__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 617361569 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 617361569 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨circ, ?_, ?_, by decide, by decide +kernel⟩, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · intro C mono _ rep
    have existsCircuit : PEqualNP.Represents.RepSizeAtMost (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 617361569 (6 * i.val + j.val)) C.size :=
      ⟨C, mono, Nat.le_refl _, rep⟩
    have lower := repLowerOnRows twinRows twinBase (4095 : BitVec 24) 13 _
      (by decide +kernel) (by decide +kernel) c0b0Lower C.size existsCircuit
    omega
