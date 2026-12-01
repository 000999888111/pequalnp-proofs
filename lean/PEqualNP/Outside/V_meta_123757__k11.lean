import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123757__k11_aux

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
def sGoal : Nat := 0xc524e1
def z2e : Nat := 0x2940
abbrev s0Goal : Nat := sGoal &&& z2e
abbrev s0StockWords : List Nat := projectDAGStock z2e sBase [1, 6, 8, 2]
def z3b3 : (Nat × List Nat × Nat × Nat) := (z2e, s0StockWords, 3, s0Goal)
def z18b : List (Nat × List Nat × Nat × Nat) := []
def z1fb : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 13, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 11, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def z33d : (Nat × Nat) := (0x58341006, 2)
def z10c := unpackWitnesses s0StockWords []
def z1f6 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x4 0x78a8a83 6 3 4 2 1 3
def z348 : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def z45a := dagTraceTags z2e 2 (dagTagBases s0StockWords 0xa5 0x99 2) 2 z348
def z184 := dagTrace z2e s0StockWords 2 z348
def z278 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z142 := dagMoves z278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3fa : DagMovesOK z2e s0Goal 25 z142 := dagMovesOfCheck (by decide +kernel)
def z2ae := dagCheckNode z2e s0Goal z1fb (dagKnownCloses s0Goal z18b) 4 z184 z142 z1f6 z33d z45a
def z37c (token : Nat) : Bool :=
  let s := rootState s0StockWords 2 token
  !dagAllowedRoot z10c s.2.1 || dagLocal z2e s0Goal z1fb (dagKnownCloses s0Goal z18b) s ||
  dagRef 4 z184 z142 z1f6 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z207 : treeBlock 0 16 z37c = true := by decide +kernel
theorem z3dd : dagCheckRoots z2e s0Goal z1fb (dagKnownCloses s0Goal z18b) z10c (dagRef 4 z184 z142 z1f6 0) s0StockWords 2 = true := z207
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z35f : treeBlock 0 4 z2ae = true := by decide +kernel
theorem z37f : treeBlock 0 4 z2ae = true := z35f
theorem z405 : Known z18b := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7 : Lower z2e s0StockWords s0Goal 3 := by
  apply lowerDag _ _ _ _ z3fa _ _ _ z405 _ z3dd z37f
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp only [z18b, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def z1e6 : Nat := 0x3180
abbrev s1Goal : Nat := sGoal &&& z1e6
abbrev s1StockWords : List Nat := projectDAGStock z1e6 sBase [1, 7, 8, 2]
def z45c : (Nat × List Nat × Nat × Nat) := (z1e6, s1StockWords, 3, s1Goal)
def z459 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ab6292831ca418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3c4 : Lower z1e6 s1StockWords s1Goal 3 := by
  apply lowerRelabelMasked z459 z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1d7 : Nat := 0x18003
abbrev s2Goal : Nat := sGoal &&& z1d7
abbrev s2StockWords : List Nat := projectDAGStock z1d7 sBase [0, 5, 6, 3]
def z322 : (Nat × List Nat × Nat × Nat) := (z1d7, s2StockWords, 3, s2Goal)
def z461 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2e6b20b7a921400e629062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z298 : Lower z1d7 s2StockWords s2Goal 3 := by
  apply lowerRelabelMasked z461 z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1ff : Nat := 0x18c00
abbrev s3Goal : Nat := sGoal &&& z1ff
abbrev s3StockWords : List Nat := projectDAGStock z1ff sBase [2, 5, 6, 3]
def z460 : (Nat × List Nat × Nat × Nat) := (z1ff, s3StockWords, 3, s3Goal)
def z45e (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2e6b2097a0eb328a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3dc : Lower z1ff s3StockWords s3Goal 3 := by
  apply lowerRelabelMasked z45e z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1e7 : Nat := 0x48009
abbrev s4Goal : Nat := sGoal &&& z1e7
abbrev s4StockWords : List Nat := projectDAGStock z1e7 sBase [0, 5, 8, 3]
def z466 : (Nat × List Nat × Nat × Nat) := (z1e7, s4StockWords, 3, s4Goal)
def z463 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c60e6b24b7a923400e629041 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z412 : Lower z1e7 s4StockWords s4Goal 3 := by
  apply lowerRelabelMasked z463 z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1f9 : Nat := 0x48120
abbrev s5Goal : Nat := sGoal &&& z1f9
abbrev s5StockWords : List Nat := projectDAGStock z1f9 sBase [1, 5, 8, 3]
def z333 : (Nat × List Nat × Nat × Nat) := (z1f9, s5StockWords, 3, s5Goal)
def z45f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c60e6b24b7a928394c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2b9 : Lower z1f9 s5StockWords s5Goal 3 := by
  apply lowerRelabelMasked z45f z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z20f : Nat := 0x60180
abbrev s6Goal : Nat := sGoal &&& z20f
abbrev s6StockWords : List Nat := projectDAGStock z20f sBase [1, 7, 8, 3]
def z464 : (Nat × List Nat × Nat × Nat) := (z20f, s6StockWords, 3, s6Goal)
def z458 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c1ee6b24b8a92831ca418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3f8 : Lower z20f s6StockWords s6Goal 3 := by
  apply lowerRelabelMasked z458 z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1db : Nat := 0x500005
abbrev s7Goal : Nat := sGoal &&& z1db
abbrev s7StockWords : List Nat := projectDAGStock z1db sBase [0, 5, 7, 4]
def z32c : (Nat × List Nat × Nat × Nat) := (z1db, s7StockWords, 3, s7Goal)
def z45d (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6728c1ee6b2cba2922400e629061 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2a2 : Lower z1db s7StockWords s7Goal 3 := by
  apply lowerRelabelMasked z45d z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1e8 : Nat := 0x501400
abbrev s8Goal : Nat := sGoal &&& z1e8
abbrev s8StockWords : List Nat := projectDAGStock z1e8 sBase [2, 5, 7, 4]
def z462 : (Nat × List Nat × Nat × Nat) := (z1e8, s8StockWords, 3, s8Goal)
def z45b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6728c1ee6aec9a20ec328a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z411 : Lower z1e8 s8StockWords s8Goal 3 := by
  apply lowerRelabelMasked z45b z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1ef : Nat := 0x630000
abbrev s9Goal : Nat := sGoal &&& z1ef
abbrev s9StockWords : List Nat := projectDAGStock z1ef sBase [3, 6, 7, 4]
def z276 : (Nat × List Nat × Nat × Nat) := (z1ef, s9StockWords, 3, s9Goal)
def z465 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2727b9ac5aac9aa0f1340a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1d8 : Lower z1ef s9StockWords s9Goal 3 := by
  apply lowerRelabelMasked z465 z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z172 : Nat := 0x900009
abbrev s10Goal : Nat := sGoal &&& z172
abbrev s10StockWords : List Nat := projectDAGStock z172 sBase [0, 5, 8, 4]
def z3ff : (Nat × List Nat × Nat × Nat) := (z172, s10StockWords, 3, s10Goal)
def z3be (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b56728c1ee6b2eba2923400e629041 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z349 : Lower z172 s10StockWords s10Goal 3 := by
  apply lowerRelabelMasked z3be z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z16a : Nat := 0x900120
abbrev s11Goal : Nat := sGoal &&& z16a
abbrev s11StockWords : List Nat := projectDAGStock z16a sBase [1, 5, 8, 4]
def z42e : (Nat × List Nat × Nat × Nat) := (z16a, s11StockWords, 3, s11Goal)
def z3f5 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b56728c1ee6b2eba2928394c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z343 : Lower z16a s11StockWords s11Goal 3 := by
  apply lowerRelabelMasked z3f5 z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z171 : Nat := 0xa00140
abbrev s12Goal : Nat := sGoal &&& z171
abbrev s12StockWords : List Nat := projectDAGStock z171 sBase [1, 6, 8, 4]
def z2b3 : (Nat × List Nat × Nat × Nat) := (z171, s12StockWords, 3, s12Goal)
def z3f7 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b52728c1ee6b2ebaa928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z26c : Lower z171 s12StockWords s12Goal 3 := by
  apply lowerRelabelMasked z3f7 z7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z2a : Nat := 0x2d60
abbrev s13Goal : Nat := sGoal &&& z2a
abbrev s13StockWords : List Nat := projectDAGStock z2a sBase [1, 5, 6, 8, 2]
def z78 : List (Nat × List Nat × Nat × Nat) := [z3b3]
def z1aa : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 6, 10, 13, 5, 5, 5, 5, 5, 5, 5, 5, 8, 11, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def z2e2 : (Nat × Nat) := (0x5834100d058181005, 4)
def z81 := unpackWitnesses s13StockWords []
def z194 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x2 0x2e0d 4 2 5 1 1 2
def z2a0 : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1a i
def z407 := dagTraceTags z2a 4 (dagTagBases s13StockWords 0xcc213 0xa5a05 4) 3 z2a0
def zb7 := dagTrace z2a s13StockWords 3 z2a0
def z268 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b8cc4152b3b54418820 5 i.val)
def z11e (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b8cc4152b3b54418820 5 i.val)
def z24e : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1ffd29f, 0), (0x100, 3), (0x20, 5), (0x40, 7)], [(0x800, 3), (0x400, 5), (0x2000, 7)])], z268, z11e)]
def z74 := dagMoves z24e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z37e : DagMovesOK z2a s13Goal 25 z74 := dagMovesOfCheck (by decide +kernel)
def z256 := dagCheckNode z2a s13Goal z1aa (dagKnownCloses s13Goal z78) 1 zb7 z74 z194 z2e2 z407
def z2bb (token : Nat) : Bool :=
  let s := rootState s13StockWords 3 token
  !dagAllowedRoot z81 s.2.1 || dagLocal z2a s13Goal z1aa (dagKnownCloses s13Goal z78) s ||
  dagRef 1 zb7 z74 z194 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c1 : treeBlock 0 32 z2bb = true := by decide +kernel
theorem z334 : dagCheckRoots z2a s13Goal z1aa (dagKnownCloses s13Goal z78) z81 (dagRef 1 zb7 z74 z194 0) s13StockWords 3 = true := z1c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2ef : treeBlock 0 1 z256 = true := by decide +kernel
theorem z2eb : treeBlock 0 1 z256 = true := z2ef
theorem z3b5 : Known z78 := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6 : Lower z2a s13StockWords s13Goal 4 := by
  apply lowerDag _ _ _ _ z37e _ _ _ z3b5 _ z334 z2eb
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s13StockWords; decide +kernel
  · decide +kernel
  · simp only [z78, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def z152 : Nat := 0x35a0
abbrev s14Goal : Nat := sGoal &&& z152
abbrev s14StockWords : List Nat := projectDAGStock z152 sBase [1, 5, 7, 8, 2]
def z3f4 : (Nat × List Nat × Nat × Nat) := (z152, s14StockWords, 4, s14Goal)
def z43c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ab6292831ca418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3a2 : Lower z152 s14StockWords s14Goal 4 := by
  apply lowerRelabelMasked z43c z6
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z18 : Nat := 0x39c0
abbrev s15Goal : Nat := sGoal &&& z18
abbrev s15StockWords : List Nat := projectDAGStock z18 sBase [1, 6, 7, 8, 2]
def z2b1 : (Nat × List Nat × Nat × Nat) := (z18, s15StockWords, 4, s15Goal)
def z71 : List (Nat × List Nat × Nat × Nat) := [z3b3, z45c]
def z1b0 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 7, 13, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 11, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def z2be : (Nat × Nat) := (0x6034100d0601c1007, 4)
def z8d := unpackWitnesses s15StockWords []
def z189 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x3 0x593809 4 2 5 2 1 2
def z2ba : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x193024 i
def z3d8 := dagTraceTags z18 4 (dagTagBases s15StockWords 0xcc303 0xa5a05 4) 3 z2ba
def zcd := dagTrace z18 s15StockWords 3 z2ba
def z262 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z63 := dagMoves z262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z392 : DagMovesOK z18 s15Goal 25 z63 := dagMovesOfCheck (by decide +kernel)
def z264 := dagCheckNode z18 s15Goal z1b0 (dagKnownCloses s15Goal z71) 3 zcd z63 z189 z2be z3d8
def z2d1 (token : Nat) : Bool :=
  let s := rootState s15StockWords 3 token
  !dagAllowedRoot z8d s.2.1 || dagLocal z18 s15Goal z1b0 (dagKnownCloses s15Goal z71) s ||
  dagRef 3 zcd z63 z189 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1bf : treeBlock 0 32 z2d1 = true := by decide +kernel
theorem z36c : dagCheckRoots z18 s15Goal z1b0 (dagKnownCloses s15Goal z71) z8d (dagRef 3 zcd z63 z189 0) s15StockWords 3 = true := z1bf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z309 : treeBlock 0 3 z264 = true := by decide +kernel
theorem z306 : treeBlock 0 3 z264 = true := z309
theorem z390 : Known z71 := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z3c4) z7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z15 : Lower z18 s15StockWords s15Goal 4 := by
  apply lowerDag _ _ _ _ z392 _ _ _ z390 _ z36c z306
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s15StockWords; decide +kernel
  · decide +kernel
  · simp only [z71, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z162 : Nat := 0x18063
abbrev s16Goal : Nat := sGoal &&& z162
abbrev s16StockWords : List Nat := projectDAGStock z162 sBase [0, 1, 5, 6, 3]
def z1f8 : (Nat × List Nat × Nat × Nat) := (z162, s16StockWords, 4, s16Goal)
def z3c6 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2e6b20b0994f480a839062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1b2 : Lower z162 s16StockWords s16Goal 4 := by
  apply lowerRelabelMasked z3c6 z6
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z149 : Nat := 0x18c60
abbrev s17Goal : Nat := sGoal &&& z149
abbrev s17StockWords : List Nat := projectDAGStock z149 sBase [1, 2, 5, 6, 3]
def z456 : (Nat × List Nat × Nat × Nat) := (z149, s17StockWords, 4, s17Goal)
def z3c2 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2e6b2095990f3a8a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z353 : Lower z149 s17StockWords s17Goal 4 := by
  apply lowerRelabelMasked z3c2 z6
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z135 : Nat := 0x48129
abbrev s18Goal : Nat := sGoal &&& z135
abbrev s18StockWords : List Nat := projectDAGStock z135 sBase [0, 1, 5, 8, 3]
def z1d4 : (Nat × List Nat × Nat × Nat) := (z135, s18StockWords, 4, s18Goal)
def z3da (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c60e6b2481ad4f2812731041 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z19c : Lower z135 s18StockWords s18Goal 4 := by
  apply lowerRelabelMasked z3da z15
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z156 : Nat := 0x4a409
abbrev s19Goal : Nat := sGoal &&& z156
abbrev s19StockWords : List Nat := projectDAGStock z156 sBase [0, 2, 5, 8, 3]
def z3cc : (Nat × List Nat × Nat × Nat) := (z156, s19StockWords, 4, s19Goal)
def z44c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c60e62e491b50f3814629041 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z374 : Lower z156 s19StockWords s19Goal 4 := by
  apply lowerRelabelMasked z44c z6
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z16b : Nat := 0x4a520
abbrev s20Goal : Nat := sGoal &&& z16b
abbrev s20StockWords : List Nat := projectDAGStock z16b sBase [1, 2, 5, 8, 3]
def z3bd : (Nat × List Nat × Nat × Nat) := (z16b, s20StockWords, 4, s20Goal)
def z442 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c60e62e49434ef3154418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z329 : Lower z16b s20StockWords s20Goal 4 := by
  apply lowerRelabelMasked z442 z6
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z165 : Nat := 0x52940
abbrev s21Goal : Nat := sGoal &&& z165
abbrev s21StockWords : List Nat := projectDAGStock z165 sBase [1, 2, 6, 8, 3]
def z413 : (Nat × List Nat × Nat × Nat) := (z165, s21StockWords, 4, s21Goal)
def z3ed (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c5ee629a9448eb29a0418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z39c : Lower z165 s21StockWords s21Goal 4 := by
  apply lowerRelabelMasked z3ed z6
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z15a : Nat := 0x5800b
abbrev s22Goal : Nat := sGoal &&& z15a
abbrev s22StockWords : List Nat := projectDAGStock z15a sBase [0, 5, 6, 8, 3]
def z2ad : (Nat × List Nat × Nat × Nat) := (z15a, s22StockWords, 4, s22Goal)
def z3c3 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c5cd62c030a92f9410731482 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z22c : Lower z15a s22StockWords s22Goal 4 := by
  apply lowerRelabelMasked z3c3 z15
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z147 : Nat := 0x58160
abbrev s23Goal : Nat := sGoal &&& z147
abbrev s23StockWords : List Nat := projectDAGStock z147 sBase [1, 5, 6, 8, 3]
def z1f3 : (Nat × List Nat × Nat × Nat) := (z147, s23StockWords, 4, s23Goal)
def z42b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c5cd62e4a7c128394c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z18e : Lower z147 s23StockWords s23Goal 4 := by
  apply lowerRelabelMasked z42b z6
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z133 : Nat := 0x5ac00
abbrev s24Goal : Nat := sGoal &&& z133
abbrev s24StockWords : List Nat := projectDAGStock z133 sBase [2, 5, 6, 8, 3]
def z2a7 : (Nat × List Nat × Nat × Nat) := (z133, s24StockWords, 4, s24Goal)
def z3e6 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c5cc4a2077c8cb2a9a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z240 : Lower z133 s24StockWords s24Goal 4 := by
  apply lowerRelabelMasked z3e6 z6
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z13a : Nat := 0x681a0
abbrev s25Goal : Nat := sGoal &&& z13a
abbrev s25StockWords : List Nat := projectDAGStock z13a sBase [1, 5, 7, 8, 3]
def z401 : (Nat × List Nat × Nat × Nat) := (z13a, s25StockWords, 4, s25Goal)
def z40c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c1cd62e517a928394c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z339 : Lower z13a s25StockWords s25Goal 4 := by
  apply lowerRelabelMasked z40c z15
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z176 : Nat := 0x701c0
abbrev s26Goal : Nat := sGoal &&& z176
abbrev s26StockWords : List Nat := projectDAGStock z176 sBase [1, 6, 7, 8, 3]
def z41b : (Nat × List Nat × Nat × Nat) := (z176, s26StockWords, 4, s26Goal)
def z3bc (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49bdcd62e4a8c12829cc418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3b1 : Lower z176 s26StockWords s26Goal 4 := by
  apply lowerRelabelMasked z3bc z6
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z14b : Nat := 0x5000a5
abbrev s27Goal : Nat := sGoal &&& z14b
abbrev s27StockWords : List Nat := projectDAGStock z14b sBase [0, 1, 5, 7, 4]
def z210 : (Nat × List Nat × Nat × Nat) := (z14b, s27StockWords, 4, s27Goal)
def z3d9 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6728c1ee6b2cb11d54480a831061 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1b9 : Lower z14b s27StockWords s27Goal 4 := by
  apply lowerRelabelMasked z3d9 z6
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z168 : Nat := 0x5014a0
abbrev s28Goal : Nat := sGoal &&& z168
abbrev s28StockWords : List Nat := projectDAGStock z168 sBase [1, 2, 5, 7, 4]
def z3e8 : (Nat × List Nat × Nat × Nat) := (z168, s28StockWords, 4, s28Goal)
def z400 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6728c1ee6aec961d14328a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z39b : Lower z168 s28StockWords s28Goal 4 := by
  apply lowerRelabelMasked z400 z6
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z16d : Nat := 0x6300c0
abbrev s29Goal : Nat := sGoal &&& z16d
abbrev s29StockWords : List Nat := projectDAGStock z16d sBase [1, 3, 6, 7, 4]
def z20d : (Nat × List Nat × Nat × Nat) := (z16d, s29StockWords, 4, s29Goal)
def z436 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2727b9ac5aac989d152c0c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z19b : Lower z16d s29StockWords s29Goal 4 := by
  apply lowerRelabelMasked z436 z6
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z163 : Nat := 0x900129
abbrev s30Goal : Nat := sGoal &&& z163
abbrev s30StockWords : List Nat := projectDAGStock z163 sBase [0, 1, 5, 8, 4]
def z1f2 : (Nat × List Nat × Nat × Nat) := (z163, s30StockWords, 4, s30Goal)
def z40a (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b56728c1ee6b2e81ad542812731041 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z183 : Lower z163 s30StockWords s30Goal 4 := by
  apply lowerRelabelMasked z40a z15
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z138 : Nat := 0x948009
abbrev s31Goal : Nat := sGoal &&& z138
abbrev s31StockWords : List Nat := projectDAGStock z138 sBase [0, 3, 5, 8, 4]
def z212 : (Nat × List Nat × Nat × Nat) := (z138, s31StockWords, 4, s31Goal)
def z3ee (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5671839ac5a8147a503bc8e629041 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1ab : Lower z138 s31StockWords s31Goal 4 := by
  apply lowerRelabelMasked z3ee z15
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z14a : Nat := 0x948120
abbrev s32Goal : Nat := sGoal &&& z14a
abbrev s32StockWords : List Nat := projectDAGStock z14a sBase [1, 3, 5, 8, 4]
def z2a5 : (Nat × List Nat × Nat × Nat) := (z14a, s32StockWords, 4, s32Goal)
def z3df (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5671839ac5a8b47a4e8bc8c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z272 : Lower z14a s32StockWords s32Goal 4 := by
  apply lowerRelabelMasked z3df z15
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z145 : Nat := 0xa50140
abbrev s33Goal : Nat := sGoal &&& z145
abbrev s33StockWords : List Nat := projectDAGStock z145 sBase [1, 3, 6, 8, 4]
def z402 : (Nat × List Nat × Nat × Nat) := (z145, s33StockWords, 4, s33Goal)
def z3e2 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b52717b9ac5aae9448f529a0418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z33a : Lower z145 s33StockWords s33Goal 4 := by
  apply lowerRelabelMasked z3e2 z6
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z13c : Nat := 0xb00160
abbrev s34Goal : Nat := sGoal &&& z13c
abbrev s34StockWords : List Nat := projectDAGStock z13c sBase [1, 5, 6, 8, 4]
def z451 : (Nat × List Nat × Nat × Nat) := (z13c, s34StockWords, 4, s34Goal)
def z410 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b4e5183dcd62ef5a2928314e418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z336 : Lower z13c s34StockWords s34Goal 4 := by
  apply lowerRelabelMasked z410 z15
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z173 : Nat := 0xd03400
abbrev s35Goal : Nat := sGoal &&& z173
abbrev s35StockWords : List Nat := projectDAGStock z173 sBase [2, 5, 7, 8, 4]
def z434 : (Nat × List Nat × Nat × Nat) := (z173, s35StockWords, 4, s35Goal)
def z43a (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace5183dcb4a2c7a5ccc2a9a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z340 : Lower z173 s35StockWords s35Goal 4 := by
  apply lowerRelabelMasked z43a z6
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z14d : Nat := 0xe70000
abbrev s36Goal : Nat := sGoal &&& z14d
abbrev s36StockWords : List Nat := projectDAGStock z14d sBase [3, 6, 7, 8, 4]
def z44e : (Nat × List Nat × Nat × Nat) := (z14d, s36StockWords, 4, s36Goal)
def z3e7 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4dee6b16a4a2c7adcd12c24418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z373 : Lower z14d s36StockWords s36Goal 4 := by
  apply lowerRelabelMasked z3e7 z6
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1f : Nat := 0x3de0
abbrev s37Goal : Nat := sGoal &&& z1f
abbrev s37StockWords : List Nat := projectDAGStock z1f sBase [1, 5, 6, 7, 8, 2]
def z3d5 : (Nat × List Nat × Nat × Nat) := (z1f, s37StockWords, 5, s37Goal)
def z6c : List (Nat × List Nat × Nat × Nat) := [z3f4, z2b1]
def z187 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 6, 7, 10, 13, 5, 5, 5, 5, 5, 5, 5, 8, 11, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def z300 : (Nat × Nat) := (0x0, 0)
def z9e := unpackWitnesses s37StockWords []
def z1a5 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z2a9 : (Nat → Nat × Nat) := fun _ => (0,0)
def z3ea := dagTraceTags z1f 0 (dagTagBases s37StockWords 0x0 0x0 0) 4 z2a9
def zfd := dagTrace z1f s37StockWords 4 z2a9
def z21e : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z7b := dagMoves z21e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3ac : DagMovesOK z1f s37Goal 25 z7b := dagMovesOfCheck (by decide +kernel)
def z330 := dagCheckNode z1f s37Goal z187 (dagKnownCloses s37Goal z6c) 0 zfd z7b z1a5 z300 z3ea
def z304 (token : Nat) : Bool :=
  let s := rootState s37StockWords 4 token
  !dagAllowedRoot z9e s.2.1 || dagLocal z1f s37Goal z187 (dagKnownCloses s37Goal z6c) s ||
  dagRef 0 zfd z7b z1a5 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1cd : treeBlock 0 64 z304 = true := by decide +kernel
theorem z34a : dagCheckRoots z1f s37Goal z187 (dagKnownCloses s37Goal z6c) z9e (dagRef 0 zfd z7b z1a5 0) s37StockWords 4 = true := z1cd
theorem z316 : treeBlock 0 0 z330 = true := rfl
theorem z3b7 : Known z6c := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z15) z3a2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z30 : Lower z1f s37StockWords s37Goal 5 := by
  apply lowerDag _ _ _ _ z3ac _ _ _ z3b7 _ z34a z316
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s37StockWords; decide +kernel
  · decide +kernel
  · simp only [z6c, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z16f : Nat := 0x781e0
abbrev s38Goal : Nat := sGoal &&& z16f
abbrev s38StockWords : List Nat := projectDAGStock z16f sBase [1, 5, 6, 7, 8, 3]
def z42c : (Nat × List Nat × Nat × Nat) := (z16f, s38StockWords, 5, s38Goal)
def z43b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49b9ac5aa517c128394c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z32e : Lower z16f s38StockWords s38Goal 5 := by
  apply lowerRelabelMasked z43b z30
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z24 : Nat := 0x948129
abbrev s39Goal : Nat := sGoal &&& z24
abbrev s39StockWords : List Nat := projectDAGStock z24 sBase [0, 1, 3, 5, 8, 4]
def z29b : (Nat × List Nat × Nat × Nat) := (z24, s39StockWords, 5, s39Goal)
def z69 : List (Nat × List Nat × Nat × Nat) := [z1f2, z212, z2a5]
def z180 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 18, 23, 0, 0, 0, 0, 0, 0, 0, 0, 15, 3, 8, 20, 15, 15, 15, 15, 15, 15, 15, 15], rfl⟩
def z2e7 : (Nat × Nat) := (0x0, 0)
def z8c := unpackWitnesses s39StockWords []
def z1a0 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z29f : (Nat → Nat × Nat) := fun _ => (0,0)
def z3d3 := dagTraceTags z24 0 (dagTagBases s39StockWords 0x0 0x0 0) 4 z29f
def zd8 := dagTrace z24 s39StockWords 4 z29f
def z266 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z9c := dagMoves z266
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z33c : DagMovesOK z24 s39Goal 25 z9c := dagMovesOfCheck (by decide +kernel)
def z36d := dagCheckNode z24 s39Goal z180 (dagKnownCloses s39Goal z69) 0 zd8 z9c z1a0 z2e7 z3d3
def z314 (token : Nat) : Bool :=
  let s := rootState s39StockWords 4 token
  !dagAllowedRoot z8c s.2.1 || dagLocal z24 s39Goal z180 (dagKnownCloses s39Goal z69) s ||
  dagRef 0 zd8 z9c z1a0 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1be : treeBlock 0 64 z314 = true := by decide +kernel
theorem z351 : dagCheckRoots z24 s39Goal z180 (dagKnownCloses s39Goal z69) z8c (dagRef 0 zd8 z9c z1a0 0) s39StockWords 4 = true := z1be
theorem z2f9 : treeBlock 0 0 z36d = true := rfl
theorem z346 : Known z69 := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z272) z1ab) z183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z220 : Lower z24 s39StockWords s39Goal 5 := by
  apply lowerDag _ _ _ _ z33c _ _ _ z346 _ z351 z2f9
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s39StockWords; decide +kernel
  · decide +kernel
  · simp only [z69, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def z13e : Nat := 0x94a520
abbrev s40Goal : Nat := sGoal &&& z13e
abbrev s40StockWords : List Nat := projectDAGStock z13e sBase [1, 2, 3, 5, 8, 4]
def z423 : (Nat × List Nat × Nat × Nat) := (z13e, s40StockWords, 5, s40Goal)
def z44d (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b56718398b49cb47a8c8bc9a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z344 : Lower z13e s40StockWords s40Goal 5 := by
  apply lowerRelabelMasked z44d z30
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z164 : Nat := 0xa52940
abbrev s41Goal : Nat := sGoal &&& z164
abbrev s41StockWords : List Nat := projectDAGStock z164 sBase [1, 2, 3, 6, 8, 4]
def z43f : (Nat × List Nat × Nat × Nat) := (z164, s41StockWords, 5, s41Goal)
def z403 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b52717b98a49cd55c0a8bb64418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z360 : Lower z164 s41StockWords s41Goal 5 := by
  apply lowerRelabelMasked z403 z30
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z175 : Nat := 0xc63180
abbrev s42Goal : Nat := sGoal &&& z175
abbrev s42StockWords : List Nat := projectDAGStock z175 sBase [1, 2, 3, 7, 8, 4]
def z3d7 : (Nat × List Nat × Nat × Nat) := (z175, s42StockWords, 5, s42Goal)
def z3eb (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ad2707b96a498f1658a8936e418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z35e : Lower z175 s42StockWords s42Goal 5 := by
  apply lowerRelabelMasked z3eb z30
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z16e : Nat := 0xf001e0
abbrev s43Goal : Nat := sGoal &&& z16e
abbrev s43StockWords : List Nat := projectDAGStock z16e sBase [1, 5, 6, 7, 8, 4]
def z437 : (Nat × List Nat × Nat × Nat) := (z16e, s43StockWords, 5, s43Goal)
def z3ec (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189ca307b9ac5aaf5a5928314e418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z37d : Lower z16e s43StockWords s43Goal 5 := by
  apply lowerRelabelMasked z3ec z30
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z159 : Nat := 0x39ce
abbrev s44Goal : Nat := sGoal &&& z159
abbrev s44StockWords : List Nat := projectDAGStock z159 sBase [0, 1, 6, 7, 8, 2]
def z3e4 : (Nat × List Nat × Nat × Nat) := (z159, s44StockWords, 4, s44Goal)
def z205 := unpackWitnesses s44StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3a4 : Lower z159 s44StockWords s44Goal 4 := by
  apply essentialLift (witnesses := z205) (cut := z18)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s15StockWords) (by decide +kernel)
  · exact z15
  · decide +kernel
def z22 : Nat := 0x5816b
abbrev s45Goal : Nat := sGoal &&& z22
abbrev s45StockWords : List Nat := projectDAGStock z22 sBase [0, 1, 5, 6, 8, 3]
def z408 : (Nat × List Nat × Nat × Nat) := (z22, s45StockWords, 6, s45Goal)
def za2 : List (Nat × List Nat × Nat × Nat) := [z1f8, z1d4, z2ad, z1f3, z333]
def z181 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 16, 18, 0, 0, 0, 0, 0, 0, 0, 1, 3, 8, 15, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def z2d9 : (Nat × Nat) := (0x1e12040480612078400210040180206078141005078001000018000200, 13)
def z94 := unpackWitnesses s45StockWords []
def z18c : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x884008440078c007440068c000018200162001510014144c00404003c4000000f 0x1731c5d8a1893458c7150284cc53162a4807110123e4d0e028b18a8c012200488628298a896281c04853280cc72d03ed00f6403b800ea1039500de6036400d4d02f2c0b8602d1007c201b0405c000f 10 4 12 5 1 4
def z2aa : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x12695628b98e540a2a06e0314980e4404a206a09347014380bc0024c02e03151d8a0ec508012381680ca0a03e031c180d8005c001e0 i
def z414 := dagTraceTags z22 13 (dagTagBases s45StockWords 0x3e01c001e000fc1e000f 0x2450c960a0c8a1128543 13) 5 z2aa
def zd5 := dagTrace z22 s45StockWords 5 z2aa
def z26d (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4982257b9ac5a92139a0418912 5 i.val)
def z12c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4982257b9ac5a92139a0418912 5 i.val)
def z233 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1fafedc, 0), (0x2, 7), (0x20, 11), (0x1, 18)], [(0x100, 7), (0x10000, 11), (0x40000, 18)])], z26d, z12c)]
def z8b := dagMoves z233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z324 : DagMovesOK z22 s45Goal 25 z8b := dagMovesOfCheck (by decide +kernel)
def z3e := dagCheckNode z22 s45Goal z181 (dagKnownCloses s45Goal za2) 25 zd5 z8b z18c z2d9 z414
def z2f5 (token : Nat) : Bool :=
  let s := rootState s45StockWords 5 token
  !dagAllowedRoot z94 s.2.1 || dagLocal z22 s45Goal z181 (dagKnownCloses s45Goal za2) s ||
  dagRef 25 zd5 z8b z18c 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c6 : treeBlock 0 64 z2f5 = true := by decide +kernel
theorem z3a7 : dagCheckRoots z22 s45Goal z181 (dagKnownCloses s45Goal za2) z94 (dagRef 25 zd5 z8b z18c 0) s45StockWords 5 = true := z1c6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z308 : treeBlock 0 16 z3e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z288 : treeBlock 16 9 z3e = true := by decide +kernel
theorem z26b : treeBlock 0 25 z3e = true := (@treeBlock_merge 0 16 9 z3e z308 z288)
theorem z2cf : treeBlock 0 25 z3e = true := z26b
theorem z396 : Known za2 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z2b9) z18e) z22c) z19c) z1b2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z27 : Lower z22 s45StockWords s45Goal 6 := by
  apply lowerDag _ _ _ _ z324 _ _ _ z396 _ z3a7 z2cf
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s45StockWords; decide +kernel
  · decide +kernel
  · simp only [za2, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z154 : Nat := 0x5ac0b
abbrev s46Goal : Nat := sGoal &&& z154
abbrev s46StockWords : List Nat := projectDAGStock z154 sBase [0, 2, 5, 6, 8, 3]
def z435 : (Nat × List Nat × Nat × Nat) := (z154, s46StockWords, 6, s46Goal)
def z446 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c2327b98941ccb2b54408860 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z34c : Lower z154 s46StockWords s46Goal 6 := by
  apply lowerRelabelMasked z446 z27
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z21 : Nat := 0x5ad60
abbrev s47Goal : Nat := sGoal &&& z21
abbrev s47StockWords : List Nat := projectDAGStock z21 sBase [1, 2, 5, 6, 8, 3]
def z1e4 : (Nat × List Nat × Nat × Nat) := (z21, s47StockWords, 6, s47Goal)
def z99 : List (Nat × List Nat × Nat × Nat) := [z456, z3bd, z413, z1f3, z2a7, z333]
def z1b1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 6, 13, 16, 18, 5, 5, 5, 5, 5, 5, 11, 8, 15, 11, 11, 11, 11, 11, 11, 11, 11, 11], rfl⟩
def z31d : (Nat × Nat) := (0x1e12040481e1005840160d040341e0a058281006078141005, 11)
def z7c := unpackWitnesses s47StockWords []
def z1ac : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x506440088bc8000f 0x18282b9a050a018384b28040e4c0f8607ad03b801d180e5606ee036121aa40bd085c202d080f8106c802e000f 9 4 10 3 4 4
def z2b0 : (Nat → Nat × Nat) := fun i => decodeNode 3 9 0x51a8af871b89b078 i
def z42a := dagTraceTags z21 11 (dagTagBases s47StockWords 0x3c066030806c3c007 0x28922519144864225 11) 5 z2b0
def z10a := dagTrace z21 s47StockWords 5 z2b0
def z22f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49b62a5ba4c7c128394c418820 5 i.val)
def z122 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49b62a5ba4c7c128394c418820 5 i.val)
def z269 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c2327b8cc4152b3b54418820 5 i.val)
def z12b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c2327b8cc4152b3b54418820 5 i.val)
def z23c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49aa2d5b8ac4192f3ca0418820 5 i.val)
def z114 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab499a2543a0c7c92b3a9a418820 5 i.val)
def z257 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2d43a0c5992f3a8a418820 5 i.val)
def z112 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2d43a0c5992f3a8a418820 5 i.val)
def z216 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c2265ba4c4352f3954418820 5 i.val)
def z129 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49b6324394c7952b3c0c418820 5 i.val)
def z228 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49aa257b9ac4492b39a0418820 5 i.val)
def z113 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49aa257b9ac4492b39a0418820 5 i.val)
def z242 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab499a305b8ac7a9283c9a418820 5 i.val)
def z127 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab499a305b8ac7a9283c9a418820 5 i.val)
def z259 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49962a7b8cc5c1283b64418820 5 i.val)
def z118 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49962a7b8cc5c1283b64418820 5 i.val)
def z21f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab499a2543a0c7c92b3a9a418820 5 i.val)
def z120 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49aa2d5b8ac4192f3ca0418820 5 i.val)
def z263 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1fa539f, 0), (0x20, 1), (0x800, 4), (0x2000, 5), (0x400, 6)], [(0x40, 1), (0x8000, 4), (0x40000, 5), (0x10000, 6)])], z22f, z122), ([([(0x1fad29f, 0), (0x10000, 2), (0x100, 3), (0x20, 5), (0x40, 7)], [(0x40000, 2), (0x800, 3), (0x400, 5), (0x2000, 7)])], z269, z12b), ([([(0x1fa529f, 0), (0x2100, 3), (0x840, 4), (0x420, 8)], [(0x8000, 7), (0x10000, 11), (0x40000, 12)])], z23c, z114), ([([(0x1fe5abf, 0), (0x2000, 3), (0x40, 4), (0x100, 7)], [(0x10000, 3), (0x400, 4), (0x8000, 7)])], z257, z112), ([([(0x1fa529f, 0), (0x20, 1), (0x10000, 2), (0x100, 3), (0x800, 4), (0x40, 10)], [(0x2000, 3), (0x40400, 5), (0x8000, 7)])], z216, z129), ([([(0x1faf2df, 0), (0x100, 3), (0x400, 8), (0x20, 11)], [(0x800, 3), (0x40000, 8), (0x10000, 11)])], z228, z113), ([([(0x1fb579f, 0), (0x800, 4), (0x20, 8), (0x40, 12)], [(0x8000, 4), (0x2000, 8), (0x40000, 12)])], z242, z127), ([([(0x1fadb9f, 0), (0x400, 6), (0x40, 7), (0x20, 13)], [(0x10000, 6), (0x2000, 7), (0x40000, 13)])], z259, z118), ([([(0x1fa529f, 0), (0x100, 7), (0x20, 11), (0x40, 12)], [(0x10800, 3), (0x8400, 4), (0x42000, 8)])], z21f, z120)]
def z8a := dagMoves z263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z39a : DagMovesOK z21 s47Goal 25 z8a := dagMovesOfCheck (by decide +kernel)
def z24b := dagCheckNode z21 s47Goal z1b1 (dagKnownCloses s47Goal z99) 7 z10a z8a z1ac z31d z42a
def z318 (token : Nat) : Bool :=
  let s := rootState s47StockWords 5 token
  !dagAllowedRoot z7c s.2.1 || dagLocal z21 s47Goal z1b1 (dagKnownCloses s47Goal z99) s ||
  dagRef 7 z10a z8a z1ac 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c3 : treeBlock 0 64 z318 = true := by decide +kernel
theorem z335 : dagCheckRoots z21 s47Goal z1b1 (dagKnownCloses s47Goal z99) z7c (dagRef 7 z10a z8a z1ac 0) s47StockWords 5 = true := z1c3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2c4 : treeBlock 0 7 z24b = true := by decide +kernel
theorem z2f6 : treeBlock 0 7 z24b = true := z2c4
theorem z368 : Known z99 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z2b9) z240) z18e) z39c) z329) z353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z38 : Lower z21 s47StockWords s47Goal 6 := by
  apply lowerDag _ _ _ _ z39a _ _ _ z368 _ z335 z2f6
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s47StockWords; decide +kernel
  · decide +kernel
  · simp only [z99, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z19 : Nat := 0x681ad
abbrev s48Goal : Nat := sGoal &&& z19
abbrev s48StockWords : List Nat := projectDAGStock z19 sBase [0, 1, 5, 7, 8, 3]
def z40e : (Nat × List Nat × Nat × Nat) := (z19, s48StockWords, 6, s48Goal)
def z68 : List (Nat × List Nat × Nat × Nat) := [z1d4, z401, z466, z464]
def z195 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 7, 18, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 8, 15, 17, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def z2cb : (Nat × Nat) := (0x22120784810120184822070401c0407078141005078001000018000400, 13)
def z65 := unpackWitnesses s48StockWords []
def z1a4 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x2e2002c2ac400002a19cc000000090db9684000000064554001410013100121408003c40f 0x758d1c31ce8ca9a01e580716328618d1731c540a0462090c5110080e4b23620cccaad3144c07b201248045001034020b0102c078e32a340a8c01e28070802810040401c14c743012040a3403eec0f5b03ba40e99039500dcf036240d6702f880ba602d1c07c601b0805c000f 10 4 12 5 1 4
def z2a6 : (Nat → Nat × Nat) := fun i => decodeNode 5 16 0xc69c639c076003da0720c69563956516051506e003d002300111021006c0654a054a03ca03cb038a06a0050803e0036063a30384024302e0050101e0 i
def z429 := dagTraceTags z19 13 (dagTagBases s48StockWords 0x3c01e000e000fc3e000f 0x32506968a0a0a0928243 13) 5 z2a6
def zaa := dagTrace z19 s48StockWords 5 z2a6
def z23a (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c870439ac5a92f018a488827 5 i.val)
def z10d (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c870439ac5a92f018a488827 5 i.val)
def z224 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1fd7e76, 0), (0x101, 7), (0x8, 14)], [(0x8080, 7), (0x20000, 14)])], z23a, z10d)]
def z75 := dagMoves z224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z321 : DagMovesOK z19 s48Goal 25 z75 := dagMovesOfCheck (by decide +kernel)
def z39 := dagCheckNode z19 s48Goal z195 (dagKnownCloses s48Goal z68) 30 zaa z75 z1a4 z2cb z429
def z2d8 (token : Nat) : Bool :=
  let s := rootState s48StockWords 5 token
  !dagAllowedRoot z65 s.2.1 || dagLocal z19 s48Goal z195 (dagKnownCloses s48Goal z68) s ||
  dagRef 30 zaa z75 z1a4 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1ca : treeBlock 0 64 z2d8 = true := by decide +kernel
theorem z32a : dagCheckRoots z19 s48Goal z195 (dagKnownCloses s48Goal z68) z65 (dagRef 30 zaa z75 z1a4 0) s48StockWords 5 = true := z1ca
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2c3 : treeBlock 0 16 z39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z27a : treeBlock 16 14 z39 = true := by decide +kernel
theorem z270 : treeBlock 0 30 z39 = true := (@treeBlock_merge 0 16 14 z39 z2c3 z27a)
theorem z2c0 : treeBlock 0 30 z39 = true := z270
theorem z342 : Known z68 := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z3f8) z412) z339) z19c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z32 : Lower z19 s48StockWords s48Goal 6 := by
  apply lowerDag _ _ _ _ z321 _ _ _ z342 _ z32a z2c0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s48StockWords; decide +kernel
  · decide +kernel
  · simp only [z68, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def z28 : Nat := 0x6b40d
abbrev s49Goal : Nat := sGoal &&& z28
abbrev s49StockWords : List Nat := projectDAGStock z28 sBase [0, 2, 5, 7, 8, 3]
def z77 : List (Nat × List Nat × Nat × Nat) := [z3cc]
def z197 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 10, 13, 18, 0, 0, 0, 0, 0, 0, 0, 0, 2, 12, 3, 15, 17, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def z2fa : (Nat × Nat) := (0x88481e12060480612018341e0a078000400, 8)
def z98 := unpackWitnesses s49StockWords []
def z1ae : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x3 0xb67517 4 2 6 1 1 2
def z2a1 : (Nat → Nat × Nat) := fun i => decodeNode 2 8 0xd45c i
def z439 := dagTraceTags z28 8 (dagTagBases s49StockWords 0xf0f800070c03 0xc618a1462019 8) 4 z2a1
def zc1 := dagTrace z28 s49StockWords 4 z2a1
def z25c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4980501b94c5b528398a47c432 5 i.val)
def z12d (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4980501b94c5b528398a47c432 5 i.val)
def z235 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1f95bf2, 0), (0x400, 3), (0x8, 12), (0x4, 15), (0x1, 18)], [(0x2000, 3), (0x8000, 12), (0x20000, 15), (0x40000, 18)])], z25c, z12d)]
def z86 := dagMoves z235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z32f : DagMovesOK z28 s49Goal 25 z86 := dagMovesOfCheck (by decide +kernel)
def z234 := dagCheckNode z28 s49Goal z197 (dagKnownCloses s49Goal z77) 2 zc1 z86 z1ae z2fa z439
def z30d (token : Nat) : Bool :=
  let s := rootState s49StockWords 4 token
  !dagAllowedRoot z98 s.2.1 || dagLocal z28 s49Goal z197 (dagKnownCloses s49Goal z77) s ||
  dagRef 2 zc1 z86 z1ae 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c4 : treeBlock 0 64 z30d = true := by decide +kernel
theorem z3a5 : dagCheckRoots z28 s49Goal z197 (dagKnownCloses s49Goal z77) z98 (dagRef 2 zc1 z86 z1ae 0) s49StockWords 4 = true := z1c4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2de : treeBlock 0 2 z234 = true := by decide +kernel
theorem z2c6 : treeBlock 0 2 z234 = true := z2de
theorem z387 : Known z77 := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2d : Lower z28 s49StockWords s49Goal 5 := by
  apply lowerDag _ _ _ _ z32f _ _ _ z387 _ z3a5 z2c6
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s49StockWords; decide +kernel
  · decide +kernel
  · simp only [z77, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def z146 : Nat := 0x6b5a0
abbrev s50Goal : Nat := sGoal &&& z146
abbrev s50StockWords : List Nat := projectDAGStock z146 sBase [1, 2, 5, 7, 8, 3]
def z3e9 : (Nat × List Nat × Nat × Nat) := (z146, s50StockWords, 6, s50Goal)
def z3c8 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca0d439693106f128a188187 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z36a : Lower z146 s50StockWords s50Goal 6 := by
  apply lowerRelabelMasked z3c8 z27
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z151 : Nat := 0x701ce
abbrev s51Goal : Nat := sGoal &&& z151
abbrev s51StockWords : List Nat := projectDAGStock z151 sBase [0, 1, 6, 7, 8, 3]
def z426 : (Nat × List Nat × Nat × Nat) := (z151, s51StockWords, 5, s51Goal)
def z44f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c86f43a016998b524a488807 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z393 : Lower z151 s51StockWords s51Goal 5 := by
  apply lowerRelabelMasked z44f z2d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z150 : Nat := 0x739c0
abbrev s52Goal : Nat := sGoal &&& z150
abbrev s52StockWords : List Nat := projectDAGStock z150 sBase [1, 2, 6, 7, 8, 3]
def z431 : (Nat × List Nat × Nat × Nat) := (z150, s52StockWords, 6, s52Goal)
def z3ce (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49b5f2439492906b140c160227 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3a8 : Lower z150 s52StockWords s52Goal 6 := by
  apply lowerRelabelMasked z3ce z27
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z177 : Nat := 0x98273
abbrev s53Goal : Nat := sGoal &&& z177
abbrev s53StockWords : List Nat := projectDAGStock z177 sBase [0, 1, 5, 6, 9, 3]
def z2ac : (Nat × List Nat × Nat × Nat) := (z177, s53StockWords, 5, s53Goal)
def z43d (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4942717b8c96958b520e309040 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z22b : Lower z177 s53StockWords s53Goal 5 := by
  apply lowerRelabelMasked z43d z2d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z13d : Nat := 0x9ce60
abbrev s54Goal : Nat := sGoal &&& z13d
abbrev s54StockWords : List Nat := projectDAGStock z13d sBase [1, 2, 5, 6, 9, 3]
def z3fd : (Nat × List Nat × Nat × Nat) := (z13d, s54StockWords, 5, s54Goal)
def z41c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4942717b4c96150720c415b80a 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3af : Lower z13d s54StockWords s54Goal 5 := by
  apply lowerRelabelMasked z41c z2d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z143 : Nat := 0xce720
abbrev s55Goal : Nat := sGoal &&& z143
abbrev s55StockWords : List Nat := projectDAGStock z143 sBase [1, 2, 5, 8, 9, 3]
def z3f6 : (Nat × List Nat × Nat × Nat) := (z143, s55StockWords, 5, s55Goal)
def z41d (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab48ca707b1ae5a8e620c4142405 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3a0 : Lower z143 s55StockWords s55Goal 5 := by
  apply lowerRelabelMasked z41d z2d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z174 : Nat := 0xd6b40
abbrev s56Goal : Nat := sGoal &&& z174
abbrev s56StockWords : List Nat := projectDAGStock z174 sBase [1, 2, 6, 8, 9, 3]
def z3d0 : (Nat × List Nat × Nat × Nat) := (z174, s56StockWords, 5, s56Goal)
def z3c1 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab48b5cf5b253540e520c4142406 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3a1 : Lower z174 s56StockWords s56Goal 5 := by
  apply lowerRelabelMasked z3c1 z2d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z25 : Nat := 0x738007
abbrev s57Goal : Nat := sGoal &&& z25
abbrev s57StockWords : List Nat := projectDAGStock z25 sBase [0, 3, 5, 6, 7, 4]
def z29a : (Nat × List Nat × Nat × Nat) := (z25, s57StockWords, 5, s57Goal)
def z66 : List (Nat × List Nat × Nat × Nat) := [z322, z32c, z276]
def z193 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 16, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 1, 2, 17, 20, 21, 15, 15, 15, 15, 15, 15], rfl⟩
def z2fd : (Nat × Nat) := (0x0, 0)
def z9a := unpackWitnesses s57StockWords []
def z192 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z2b8 : (Nat → Nat × Nat) := fun _ => (0,0)
def z445 := dagTraceTags z25 0 (dagTagBases s57StockWords 0x0 0x0 0) 4 z2b8
def zc9 := dagTrace z25 s57StockWords 4 z2b8
def z23b : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z8e := dagMoves z23b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z38c : DagMovesOK z25 s57Goal 25 z8e := dagMovesOfCheck (by decide +kernel)
def z331 := dagCheckNode z25 s57Goal z193 (dagKnownCloses s57Goal z66) 0 zc9 z8e z192 z2fd z445
def z2fb (token : Nat) : Bool :=
  let s := rootState s57StockWords 4 token
  !dagAllowedRoot z9a s.2.1 || dagLocal z25 s57Goal z193 (dagKnownCloses s57Goal z66) s ||
  dagRef 0 zc9 z8e z192 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1bd : treeBlock 0 64 z2fb = true := by decide +kernel
theorem z356 : dagCheckRoots z25 s57Goal z193 (dagKnownCloses s57Goal z66) z9a (dagRef 0 zc9 z8e z192 0) s57StockWords 4 = true := z1bd
theorem z2e9 : treeBlock 0 0 z331 = true := rfl
theorem z345 : Known z66 := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z1d8) z2a2) z298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z18d : Lower z25 s57StockWords s57Goal 5 := by
  apply lowerDag _ _ _ _ z38c _ _ _ z345 _ z356 z2e9
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s57StockWords; decide +kernel
  · decide +kernel
  · simp only [z66, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def z13f : Nat := 0x739c00
abbrev s58Goal : Nat := sGoal &&& z13f
abbrev s58StockWords : List Nat := projectDAGStock z13f sBase [2, 3, 5, 6, 7, 4]
def z41a : (Nat × List Nat × Nat × Nat) := (z13f, s58StockWords, 5, s58Goal)
def z40f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9a941cc520c410316a 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z34e : Lower z13f s58StockWords s58Goal 5 := by
  apply lowerRelabelMasked z40f z18d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z132 : Nat := 0xb0016b
abbrev s59Goal : Nat := sGoal &&& z132
abbrev s59StockWords : List Nat := projectDAGStock z132 sBase [0, 1, 5, 6, 8, 4]
def z441 : (Nat × List Nat × Nat × Nat) := (z132, s59StockWords, 6, s59Goal)
def z433 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b4e5185eafa39ac5a92831ca418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z385 : Lower z132 s59StockWords s59Goal 6 := by
  apply lowerRelabelMasked z433 z32
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z16c : Nat := 0xb5800b
abbrev s60Goal : Nat := sGoal &&& z16c
abbrev s60StockWords : List Nat := projectDAGStock z16c sBase [0, 3, 5, 6, 8, 4]
def z2ab : (Nat × List Nat × Nat × Nat) := (z16c, s60StockWords, 6, s60Goal)
def z447 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b4e2e6828c7ad4941cc3b96440d450 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z222 : Lower z16c s60StockWords s60Goal 6 := by
  apply lowerRelabelMasked z447 z32
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z136 : Nat := 0xb58160
abbrev s61Goal : Nat := sGoal &&& z136
abbrev s61StockWords : List Nat := projectDAGStock z136 sBase [1, 3, 5, 6, 8, 4]
def z432 : (Nat × List Nat × Nat × Nat) := (z136, s61StockWords, 6, s61Goal)
def z3f1 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b4e2e6dd9242d4939075140c1a01e5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z386 : Lower z136 s61StockWords s61Goal 6 := by
  apply lowerRelabelMasked z3f1 z27
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z15c : Nat := 0xd001ad
abbrev s62Goal : Nat := sGoal &&& z15c
abbrev s62StockWords : List Nat := projectDAGStock z15c sBase [0, 1, 5, 7, 8, 4]
def z3e1 : (Nat × List Nat × Nat × Nat) := (z15c, s62StockWords, 6, s62Goal)
def z40b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace5185df6a39ac5a92831ca418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3ae : Lower z15c s62StockWords s62Goal 6 := by
  apply lowerRelabelMasked z40b z27
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z15d : Nat := 0xd035a0
abbrev s63Goal : Nat := sGoal &&& z15d
abbrev s63StockWords : List Nat := projectDAGStock z15d sBase [1, 2, 5, 7, 8, 4]
def z3f0 : (Nat × List Nat × Nat × Nat) := (z15d, s63StockWords, 6, s63Goal)
def z3c5 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace5185df6a39ab6292831ca418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3ad : Lower z15d s63StockWords s63Goal 6 := by
  apply lowerRelabelMasked z3c5 z38
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z155 : Nat := 0xd6800d
abbrev s64Goal : Nat := sGoal &&& z155
abbrev s64StockWords : List Nat := projectDAGStock z155 sBase [0, 3, 5, 7, 8, 4]
def z452 : (Nat × List Nat × Nat × Nat) := (z155, s64StockWords, 6, s64Goal)
def z3f3 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace0e681eca2d4941cc3916e414436 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z36f : Lower z155 s64StockWords s64Goal 6 := by
  apply lowerRelabelMasked z3f3 z32
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z160 : Nat := 0xd681a0
abbrev s65Goal : Nat := sGoal &&& z160
abbrev s65StockWords : List Nat := projectDAGStock z160 sBase [1, 3, 5, 7, 8, 4]
def z404 : (Nat × List Nat × Nat × Nat) := (z160, s65StockWords, 6, s65Goal)
def z3fc (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace0e6c99742d4931071158e178285 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z377 : Lower z160 s65StockWords s65Goal 6 := by
  apply lowerRelabelMasked z3fc z27
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z137 : Nat := 0xe039c0
abbrev s66Goal : Nat := sGoal &&& z137
abbrev s66StockWords : List Nat := projectDAGStock z137 sBase [1, 2, 6, 7, 8, 4]
def z440 : (Nat × List Nat × Nat × Nat) := (z137, s66StockWords, 6, s66Goal)
def z44a (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4e51835f7439492906c158e1582a6 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z395 : Lower z137 s66StockWords s66Goal 6 := by
  apply lowerRelabelMasked z44a z27
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z15e : Nat := 0xe701c0
abbrev s67Goal : Nat := sGoal &&& z15e
abbrev s67StockWords : List Nat := projectDAGStock z15e sBase [1, 3, 6, 7, 8, 4]
def z2a3 : (Nat × List Nat × Nat × Nat) := (z15e, s67StockWords, 6, s67Goal)
def z3d6 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4dee6dd96aae4a8c12829cc418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z265 : Lower z15e s67StockWords s67Goal 6 := by
  apply lowerRelabelMasked z3d6 z38
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z161 : Nat := 0x15002b5
abbrev s68Goal : Nat := sGoal &&& z161
abbrev s68StockWords : List Nat := projectDAGStock z161 sBase [0, 1, 5, 7, 9, 4]
def z3e3 : (Nat × List Nat × Nat × Nat) := (z161, s68StockWords, 5, s68Goal)
def z41e (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17ace5185b0fa38e96958b520c311020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z399 : Lower z161 s68StockWords s68Goal 5 := by
  apply lowerRelabelMasked z41e z2d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z15f : Nat := 0x16b02c0
abbrev s69Goal : Nat := sGoal &&& z15f
abbrev s69StockWords : List Nat := projectDAGStock z15f sBase [1, 3, 6, 7, 9, 4]
def z417 : (Nat × List Nat × Nat × Nat) := (z15f, s69StockWords, 5, s69Goal)
def z454 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17a49ee6db0caace95190520c418cc10 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3ba : Lower z15f s69StockWords s69Goal 5 := by
  apply lowerRelabelMasked z454 z2d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z29 : Nat := 0x5ad6b
abbrev s70Goal : Nat := sGoal &&& z29
abbrev s70StockWords : List Nat := projectDAGStock z29 sBase [0, 1, 2, 5, 6, 8, 3]
def z9b : List (Nat × List Nat × Nat × Nat) := [z435, z1e4]
def z1a1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 6, 13, 16, 18, 0, 0, 0, 0, 0, 1, 11, 3, 8, 15, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def z2bd : (Nat × Nat) := (0x0, 0)
def z6d := unpackWitnesses s70StockWords []
def z1b6 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z29c : (Nat → Nat × Nat) := fun _ => (0,0)
def z3cd := dagTraceTags z29 0 (dagTagBases s70StockWords 0x0 0x0 0) 6 z29c
def zde := dagTrace z29 s70StockWords 6 z29c
def z219 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z6e := dagMoves z219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z38e : DagMovesOK z29 s70Goal 25 z6e := dagMovesOfCheck (by decide +kernel)
def z38a := dagCheckNode z29 s70Goal z1a1 (dagKnownCloses s70Goal z9b) 0 zde z6e z1b6 z2bd z3cd
def z40 (token : Nat) : Bool :=
  let s := rootState s70StockWords 6 token
  !dagAllowedRoot z6d s.2.1 || dagLocal z29 s70Goal z1a1 (dagKnownCloses s70Goal z9b) s ||
  dagRef 0 zde z6e z1b6 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c2 : treeBlock 0 64 z40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1b7 : treeBlock 64 64 z40 = true := by decide +kernel
theorem z130 : treeBlock 0 128 z40 = true := (@treeBlock_merge 0 64 64 z40 z1c2 z1b7)
theorem z39d : dagCheckRoots z29 s70Goal z1a1 (dagKnownCloses s70Goal z9b) z6d (dagRef 0 zde z6e z1b6 0) s70StockWords 6 = true := z130
theorem z31b : treeBlock 0 0 z38a = true := rfl
theorem z37b : Known z9b := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z38) z34c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f : Lower z29 s70StockWords s70Goal 7 := by
  apply lowerDag _ _ _ _ z38e _ _ _ z37b _ z39d z31b
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s70StockWords; decide +kernel
  · decide +kernel
  · simp only [z9b, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z2b : Nat := 0x6b5ad
abbrev s71Goal : Nat := sGoal &&& z2b
abbrev s71StockWords : List Nat := projectDAGStock z2b sBase [0, 1, 2, 5, 7, 8, 3]
def z9f : List (Nat × List Nat × Nat × Nat) := [z40e, z3e9]
def z1a2 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 7, 13, 18, 0, 0, 0, 0, 0, 0, 2, 12, 3, 8, 15, 17, 2, 2, 2, 2, 2, 2], rfl⟩
def z2cd : (Nat × Nat) := (0x0, 0)
def z95 := unpackWitnesses s71StockWords []
def z17e : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z2b5 : (Nat → Nat × Nat) := fun _ => (0,0)
def z415 := dagTraceTags z2b 0 (dagTagBases s71StockWords 0x0 0x0 0) 6 z2b5
def zbc := dagTrace z2b s71StockWords 6 z2b5
def z25f : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def za0 := dagMoves z25f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z35c : DagMovesOK z2b s71Goal 25 za0 := dagMovesOfCheck (by decide +kernel)
def z384 := dagCheckNode z2b s71Goal z1a2 (dagKnownCloses s71Goal z9f) 0 zbc za0 z17e z2cd z415
def z3f (token : Nat) : Bool :=
  let s := rootState s71StockWords 6 token
  !dagAllowedRoot z95 s.2.1 || dagLocal z2b s71Goal z1a2 (dagKnownCloses s71Goal z9f) s ||
  dagRef 0 zbc za0 z17e 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c7 : treeBlock 0 64 z3f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1af : treeBlock 64 64 z3f = true := by decide +kernel
theorem z119 : treeBlock 0 128 z3f = true := (@treeBlock_merge 0 64 64 z3f z1c7 z1af)
theorem z37a : dagCheckRoots z2b s71Goal z1a2 (dagKnownCloses s71Goal z9f) z95 (dagRef 0 zbc za0 z17e 0) s71StockWords 6 = true := z119
theorem z2e1 : treeBlock 0 0 z384 = true := rfl
theorem z328 : Known z9f := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z36a) z32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z338 : Lower z2b s71StockWords s71Goal 7 := by
  apply lowerDag _ _ _ _ z35c _ _ _ z328 _ z37a z2e1
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s71StockWords; decide +kernel
  · decide +kernel
  · simp only [z9f, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z2c : Nat := 0x739ce
abbrev s72Goal : Nat := sGoal &&& z2c
abbrev s72StockWords : List Nat := projectDAGStock z2c sBase [0, 1, 2, 6, 7, 8, 3]
def z70 : List (Nat × List Nat × Nat × Nat) := [z431, z426, z2b1, z41b, z3e4]
def z19e : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 7, 13, 16, 18, 6, 6, 6, 6, 6, 6, 6, 1, 11, 2, 12, 3, 8, 17, 1, 1, 1, 1, 1], rfl⟩
def z2d4 : (Nat × Nat) := (0x8848101201848221006040161000840180d05834100d0183422070601c16070401c0407040180206, 18)
def z7f := unpackWitnesses s72StockWords []
def z185 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x9a33065880000000241c4486304a008007e2001f080000000000377000d84000006a2a353880000000000000000894002110000010095b0005040000026248400000000000810001e200025804 0x198143202862050cd8d1900e310106d280d4ca1a18e300344e650acca1318e2931c56c50a4cd13c962662a0ac4094ca5218a2201e3e01088040f8082ec385b26c2a4b1631a9a62a10c526d881519b2831e46638840a9000e9e0082e6505e4b01b10163142803c44020a0081101039870264b0db150c62934c4064cd8c18f1531c26054480748004063280a6380cc70331a0531c066503b0e06c9a8c92c16c6c298a84b14886200e66c10ca8118f010085e0fc741d878370005e 11 4 12 6 1 4
def z299 : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x25030328c0c730634c40731010c40d3007e030e1e936798d5e628accd9e334a4c79e92c918aa432990c52431c78042202a78075e0107c021e076030e1062a41881033640c79092c58c51631c40041402a40075001044021006e030e01935064b01636058a81629058801336058d0531c14ca813280cc781008041780 i
def z438 := dagTraceTags z2c 18 (dagTagBases s72StockWords 0x3f800e1e00007c1e00c0780001fc0000 0x240406062a6464068443630404288885 18) 6 z299
def za3 := dagTrace z2c s72StockWords 6 z299
def z244 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z96 := dagMoves z244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z382 : DagMovesOK z2c s72Goal 25 z96 := dagMovesOfCheck (by decide +kernel)
def z1d := dagCheckNode z2c s72Goal z19e (dagKnownCloses s72Goal z70) 55 za3 z96 z185 z2d4 z438
def z43 (token : Nat) : Bool :=
  let s := rootState s72StockWords 6 token
  !dagAllowedRoot z7f s.2.1 || dagLocal z2c s72Goal z19e (dagKnownCloses s72Goal z70) s ||
  dagRef 55 za3 z96 z185 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1cc : treeBlock 0 64 z43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1b3 : treeBlock 64 64 z43 = true := by decide +kernel
theorem z111 : treeBlock 0 128 z43 = true := (@treeBlock_merge 0 64 64 z43 z1cc z1b3)
theorem z341 : dagCheckRoots z2c s72Goal z19e (dagKnownCloses s72Goal z70) z7f (dagRef 55 za3 z96 z185 0) s72StockWords 6 = true := z111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z30f : treeBlock 0 16 z1d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z28d : treeBlock 16 16 z1d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z27e : treeBlock 32 16 z1d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z27d : treeBlock 48 7 z1d = true := by decide +kernel
theorem z225 : treeBlock 0 55 z1d = true := (@treeBlock_merge 0 32 23 z1d (@treeBlock_merge 0 16 16 z1d z30f z28d) (@treeBlock_merge 32 16 7 z1d z27e z27d))
theorem z2bc : treeBlock 0 55 z1d = true := z225
theorem z38f : Known z70 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z3a4) z3b1) z15) z393) z3a8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z31 : Lower z2c s72StockWords s72Goal 7 := by
  apply lowerDag _ _ _ _ z382 _ _ _ z38f _ z341 z2bc
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s72StockWords; decide +kernel
  · decide +kernel
  · simp only [z70, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z166 : Nat := 0x781ef
abbrev s73Goal : Nat := sGoal &&& z166
abbrev s73StockWords : List Nat := projectDAGStock z166 sBase [0, 1, 5, 6, 7, 8, 3]
def z42d : (Nat × List Nat × Nat × Nat) := (z166, s73StockWords, 7, s73Goal)
def z43e (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c86e436016196f028a988887 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3a9 : Lower z166 s73StockWords s73Goal 7 := by
  apply lowerRelabelMasked z43e z338
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z14f : Nat := 0x7bde0
abbrev s74Goal : Nat := sGoal &&& z14f
abbrev s74StockWords : List Nat := projectDAGStock z14f sBase [1, 2, 5, 6, 7, 8, 3]
def z42f : (Nat × List Nat × Nat × Nat) := (z14f, s74StockWords, 7, s74Goal)
def z418 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9cd426045986f128a188187 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z371 : Lower z14f s74StockWords s74Goal 7 := by
  apply lowerRelabelMasked z418 z2f
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z26 : Nat := 0xb82f7
abbrev s75Goal : Nat := sGoal &&& z26
abbrev s75StockWords : List Nat := projectDAGStock z26 sBase [0, 1, 5, 6, 7, 9, 3]
def z450 : (Nat × List Nat × Nat × Nat) := (z26, s75StockWords, 6, s75Goal)
def z8f : List (Nat × List Nat × Nat × Nat) := [z2ac]
def z1ad : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 7, 16, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 9, 15, 17, 19, 1, 1, 1, 1, 1], rfl⟩
def z2c2 : (Nat × Nat) := (0x984022100784002100981c22070101c0406078141205010141e00, 12)
def z93 := unpackWitnesses s75StockWords []
def z19d : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x799015383 0xd93450282028201c33281034806e406d002f 6 2 12 3 1 2
def z2b2 : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0x28a368ca08388342178 i
def z3d2 := dagTraceTags z26 12 (dagTagBases s75StockWords 0xf000000e0f1000f0fe001 0xec9884472100209004132 12) 5 z2b2
def z103 := dagTrace z26 s75StockWords 5 z2b2
def z271 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4248400b9ac5a928394d31c5f0 5 i.val)
def z126 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4248400b9ac5a928394d31c5f0 5 i.val)
def z229 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1f47f88, 0), (0x20, 1), (0x2, 14), (0x14, 15), (0x1, 16)], [(0x40, 1), (0x8000, 14), (0xa0000, 15), (0x10000, 16)])], z271, z126)]
def z64 := dagMoves z229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z358 : DagMovesOK z26 s75Goal 25 z64 := dagMovesOfCheck (by decide +kernel)
def z21d := dagCheckNode z26 s75Goal z1ad (dagKnownCloses s75Goal z8f) 6 z103 z64 z19d z2c2 z3d2
def z49 (token : Nat) : Bool :=
  let s := rootState s75StockWords 5 token
  !dagAllowedRoot z93 s.2.1 || dagLocal z26 s75Goal z1ad (dagKnownCloses s75Goal z8f) s ||
  dagRef 6 z103 z64 z19d 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c8 : treeBlock 0 64 z49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z182 : treeBlock 64 64 z49 = true := by decide +kernel
theorem z12a : treeBlock 0 128 z49 = true := (@treeBlock_merge 0 64 64 z49 z1c8 z182)
theorem z34d : dagCheckRoots z26 s75Goal z1ad (dagKnownCloses s75Goal z8f) z93 (dagRef 6 z103 z64 z19d 0) s75StockWords 5 = true := z12a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2c1 : treeBlock 0 6 z21d = true := by decide +kernel
theorem z2ee : treeBlock 0 6 z21d = true := z2c1
theorem z378 : Known z8f := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z22b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z196 : Lower z26 s75StockWords s75Goal 6 := by
  apply lowerDag _ _ _ _ z358 _ _ _ z378 _ z34d z2ee
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s75StockWords; decide +kernel
  · decide +kernel
  · simp only [z8f, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def z157 : Nat := 0xd837b
abbrev s76Goal : Nat := sGoal &&& z157
abbrev s76StockWords : List Nat := projectDAGStock z157 sBase [0, 1, 5, 6, 8, 9, 3]
def z428 : (Nat × List Nat × Nat × Nat) := (z157, s76StockWords, 7, s76Goal)
def z419 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab48c026736434316f0154799122 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z355 : Lower z157 s76StockWords s76Goal 7 := by
  apply lowerRelabelMasked z419 z31
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z14c : Nat := 0xdec1b
abbrev s77Goal : Nat := sGoal &&& z14c
abbrev s77StockWords : List Nat := projectDAGStock z14c sBase [0, 2, 5, 6, 8, 9, 3]
def z3db : (Nat × List Nat × Nat × Nat) := (z14c, s77StockWords, 7, s77Goal)
def z3f9 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab48c86d626015a0ef028c5991c2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z383 : Lower z14c s77StockWords s77Goal 7 := by
  apply lowerRelabelMasked z3f9 z31
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z23 : Nat := 0xdef60
abbrev s78Goal : Nat := sGoal &&& z23
abbrev s78StockWords : List Nat := projectDAGStock z23 sBase [1, 2, 5, 6, 8, 9, 3]
def z3f2 : (Nat × List Nat × Nat × Nat) := (z23, s78StockWords, 7, s78Goal)
def z84 : List (Nat × List Nat × Nat × Nat) := [z1e4, z3fd, z3f6, z3d0]
def z191 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 6, 13, 16, 18, 5, 5, 5, 5, 5, 5, 11, 8, 9, 14, 15, 19, 11, 11, 11, 11, 11, 11], rfl⟩
def z2d5 : (Nat × Nat) := (0x98481e1204048261007840161007034160d040341e0a07028160a058181206040181e05048141005, 18)
def z87 := unpackWitnesses s78StockWords []
def z17c : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x796a5300002604 0x18141acd05038e6405194080d126528b14081ad2049902208080c2fc017880ba001f 8 3 11 3 3 3
def z2b4 : (Nat → Nat × Nat) := fun i => decodeNode 3 10 0x146395a4be1a9104f8 i
def z406 := dagTraceTags z23 18 (dagTagBases s78StockWords 0x3f000000038e001c0e001c703f00003f 0x3610492248820905181210407380821b 18) 6 z2b4
def zeb := dagTrace z23 s78StockWords 6 z2b4
def z254 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47362a5ce4c7c128394c418820 5 i.val)
def z116 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47362a5ce4c7c128394c418820 5 i.val)
def z238 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c2327a4cc415cb3b54418820 5 i.val)
def z10e (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c2327a4cc415cb3b54418820 5 i.val)
def z258 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab472a2d5a4ac41a6f3ca0418820 5 i.val)
def z124 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab449a2544e0c7c9cb3a9a418820 5 i.val)
def z261 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab449a2544e0c7c9cb3a9a418820 5 i.val)
def z10f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab472a2d5a4ac41a6f3ca0418820 5 i.val)
def z25a (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4496264394c5b66f3c24418820 5 i.val)
def z131 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4496264394c5b66f3c24418820 5 i.val)
def z252 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1f2139f, 0), (0x20, 1), (0x800, 4), (0x6000, 5), (0x400, 6)], [(0x40, 1), (0x8000, 4), (0xc0000, 5), (0x10000, 6)])], z254, z116), ([([(0x1fa909f, 0), (0x10000, 2), (0x100, 3), (0x220, 5), (0x40, 7)], [(0x40000, 2), (0x800, 3), (0x4400, 5), (0x2000, 7)])], z238, z10e), ([([(0x1f2109f, 0), (0x2100, 3), (0x840, 4), (0x4200, 5), (0x420, 8)], [(0x8000, 7), (0x80000, 10), (0x10000, 11), (0x40000, 12)])], z258, z124), ([([(0x1f2109f, 0), (0x100, 7), (0x200, 10), (0x20, 11), (0x40, 12)], [(0x10800, 3), (0x8400, 4), (0x84000, 5), (0x42000, 8)])], z261, z10f), ([([(0x1f2589f, 0), (0x400, 3), (0x100, 7), (0x240, 10), (0x20, 13)], [(0x2000, 3), (0x8000, 7), (0x90000, 10), (0x40000, 13)])], z25a, z131)]
def z82 := dagMoves z252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z372 : DagMovesOK z23 s78Goal 25 z82 := dagMovesOfCheck (by decide +kernel)
def z241 := dagCheckNode z23 s78Goal z191 (dagKnownCloses s78Goal z84) 7 zeb z82 z17c z2d5 z406
def z4f (token : Nat) : Bool :=
  let s := rootState s78StockWords 6 token
  !dagAllowedRoot z87 s.2.1 || dagLocal z23 s78Goal z191 (dagKnownCloses s78Goal z84) s ||
  dagRef 7 zeb z82 z17c 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1cb : treeBlock 0 64 z4f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1b5 : treeBlock 64 64 z4f = true := by decide +kernel
theorem z11b : treeBlock 0 128 z4f = true := (@treeBlock_merge 0 64 64 z4f z1cb z1b5)
theorem z3a6 : dagCheckRoots z23 s78Goal z191 (dagKnownCloses s78Goal z84) z87 (dagRef 7 zeb z82 z17c 0) s78StockWords 6 = true := z11b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f4 : treeBlock 0 7 z241 = true := by decide +kernel
theorem z31a : treeBlock 0 7 z241 = true := z2f4
theorem z381 : Known z84 := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z3a1) z3a0) z3af) z38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z17f : Lower z23 s78StockWords s78Goal 7 := by
  apply lowerDag _ _ _ _ z372 _ _ _ z381 _ z3a6 z31a
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s78StockWords; decide +kernel
  · decide +kernel
  · simp only [z84, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def z179 : Nat := 0xe83bd
abbrev s79Goal : Nat := sGoal &&& z179
abbrev s79StockWords : List Nat := projectDAGStock z179 sBase [0, 1, 5, 7, 8, 9, 3]
def z3ca : (Nat × List Nat × Nat × Nat) := (z179, s79StockWords, 6, s79Goal)
def z1fa := unpackWitnesses s79StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z217 : Lower z179 s79StockWords s79Goal 6 := by
  apply essentialLift (witnesses := z1fa) (cut := z19)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s48StockWords) (by decide +kernel)
  · exact z32
  · decide +kernel
def z15b : Nat := 0xef7a0
abbrev s80Goal : Nat := sGoal &&& z15b
abbrev s80StockWords : List Nat := projectDAGStock z15b sBase [1, 2, 5, 7, 8, 9, 3]
def z3ef : (Nat × List Nat × Nat × Nat) := (z15b, s80StockWords, 7, s80Goal)
def z3e5 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4815ea598f161068934414cdc0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z332 : Lower z15b s80StockWords s80Goal 7 := by
  apply lowerRelabelMasked z3e5 z31
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z178 : Nat := 0xf7bc0
abbrev s81Goal : Nat := sGoal &&& z178
abbrev s81StockWords : List Nat := projectDAGStock z178 sBase [1, 2, 6, 7, 8, 9, 3]
def z443 : (Nat × List Nat × Nat × Nat) := (z178, s81StockWords, 7, s81Goal)
def z3c0 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab479970514ec890686c8414ba60 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z398 : Lower z178 s81StockWords s81Goal 7 := by
  apply lowerRelabelMasked z3c0 z31
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z20 : Nat := 0x7380e7
abbrev s82Goal : Nat := sGoal &&& z20
abbrev s82StockWords : List Nat := projectDAGStock z20 sBase [0, 1, 3, 5, 6, 7, 4]
def z2af : (Nat × List Nat × Nat × Nat) := (z20, s82StockWords, 6, s82Goal)
def z90 : List (Nat × List Nat × Nat × Nat) := [z29a, z210, z20d]
def z19a : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 16, 7, 22, 0, 0, 0, 0, 0, 0, 15, 1, 2, 17, 20, 21, 15, 15, 15, 15, 15, 15], rfl⟩
def z2fe : (Nat × Nat) := (0x0, 0)
def z89 := unpackWitnesses s82StockWords []
def z198 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z29e : (Nat → Nat × Nat) := fun _ => (0,0)
def z3bf := dagTraceTags z20 0 (dagTagBases s82StockWords 0x0 0x0 0) 5 z29e
def zfe := dagTrace z20 s82StockWords 5 z29e
def z253 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def za1 := dagMoves z253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z36b : DagMovesOK z20 s82Goal 25 za1 := dagMovesOfCheck (by decide +kernel)
def z35d := dagCheckNode z20 s82Goal z19a (dagKnownCloses s82Goal z90) 0 zfe za1 z198 z2fe z3bf
def z45 (token : Nat) : Bool :=
  let s := rootState s82StockWords 5 token
  !dagAllowedRoot z89 s.2.1 || dagLocal z20 s82Goal z19a (dagKnownCloses s82Goal z90) s ||
  dagRef 0 zfe za1 z198 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c0 : treeBlock 0 64 z45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1a9 : treeBlock 64 64 z45 = true := by decide +kernel
theorem z115 : treeBlock 0 128 z45 = true := (@treeBlock_merge 0 64 64 z45 z1c0 z1a9)
theorem z357 : dagCheckRoots z20 s82Goal z19a (dagKnownCloses s82Goal z90) z89 (dagRef 0 zfe za1 z198 0) s82StockWords 5 = true := z115
theorem z2ce : treeBlock 0 0 z35d = true := rfl
theorem z35a : Known z90 := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z19b) z1b9) z18d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z72 : Lower z20 s82StockWords s82Goal 6 := by
  apply lowerDag _ _ _ _ z36b _ _ _ z35a _ z357 z2ce
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s82StockWords; decide +kernel
  · decide +kernel
  · simp only [z90, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def z141 : Nat := 0x739ce0
abbrev s83Goal : Nat := sGoal &&& z141
abbrev s83StockWords : List Nat := projectDAGStock z141 sBase [1, 2, 3, 5, 6, 7, 4]
def z427 : (Nat × List Nat × Nat × Nat) := (z141, s83StockWords, 6, s83Goal)
def z457 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9a941062398a10316a 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z337 : Lower z141 s83StockWords s83Goal 6 := by
  apply lowerRelabelMasked z457 z72
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1a : Nat := 0xb5816b
abbrev s84Goal : Nat := sGoal &&& z1a
abbrev s84StockWords : List Nat := projectDAGStock z1a sBase [0, 1, 3, 5, 6, 8, 4]
def z29d : (Nat × List Nat × Nat × Nat) := (z1a, s84StockWords, 8, s84Goal)
def z91 : List (Nat × List Nat × Nat × Nat) := [z408, z441, z2ab, z432, z29b, z1f8, z2ad, z1f3, z1f2, z212, z2a5, z402, z451, z3ff, z2b3]
def z1a3 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 16, 18, 23, 0, 0, 0, 0, 0, 0, 15, 1, 3, 8, 20, 21, 15, 15, 15, 15, 15, 15], rfl⟩
def z2bf : (Nat × Nat) := (0x2a170a05c10170185c02170a84828120784810120184802120a84028100784010100184002100a81828060781810060181802060a81428050781410050181402050a8002800078001000018000200, 35)
def z67 := unpackWitnesses s84StockWords []
def z19f : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xb612d61b40c000b28c000b204000b186c030002be1ae0c000ad84000ad04000ab1294ca486901a19684100027c400000009e0800000027230002701000264694a64e2920e46191040008f100008e862c78a84000890e2218804000861000085840008504000819e04100020217f89df077040007608000000000074100000001cc26f21b820001b040001ac26a09a61000000067159a1658800000019220001901621000061840006104000000182100017855d840005d057025538000540800053854a2000148150113e100013c100013a14d0d248000000047100004609161000114100000000000000438d0073f840003c98f013b84e4500000003808de100000000000000360ccc62dacb412c080000000000289c00000009c323208a121888412008000000000000000001d94000000000000006e400006c116a40001588000000054114844c3128400012044420000421000000010043840a20014 0xde4a07019038a650c731c5f8146d71018a638be034db62030ccd176050bf01c5f80830590180638be028dbc9a6e310178638bb01c5b9942dd8d173880b89405b19a2d4ca369e99bac4cdeca670990388c69c6628631a0310cd184650bd0405d01a2d00a152650a833458e1c1fe4b2a6c40ac32a53994290ca15d8704992c3f3102acc7959880ab34054496299882a4628a663454c9aa9e4d085258a56205219ad60c5165882b0c402461c1f64b15ec82ad640ad3102a8ca946651906404c014678cd11a0688901c4e98e6298d336c539d6204e98a26c049360518b9353649627d8813c6549c3284b81526807b22669946404c01425c07126c689131cc9c9624d8831e6548f01e4899a23ccd12b258946354931a5e18812063c8e02a4680f228041140508b3344480e623104ef87196941c64a05ea4d8f526b7792cd031b6658d342c54a133650195264ca12c06c8c034440151fd8a50b8707e62a41c96a0a4b102c56466203fca01f99010d26a4592c4231aa018d0fac575b62a26314d65882cb268690343c49a1cd8d0e2c50660343c4a01b0ca2dec5065028371941d24b0e6c6b6f6203598f180078c8050716403181a1bd8a0dc6505f0103631a1accd0c40685e01c34ca0190c70c86686792c3331a995880c663c6201e2f80817c0a0c06685e01c3de209eb0e0f3283769363bc9a9da4b0eac6c72634383151b4cd8d4654680363081a1740a8b06505301c29008160c74a2024500102b310154c7e826284f0122900e148070a003c5332a2881513c0a0b72585a62ba23151658a68ec405732a2a194138078978704962a2331410cca892c80423282098e1198d08666a4231d2098e1324b094c6a4862b23b151158a488c404032a1a0140f70e0392582a62a0f3148a588070054330341880e0330e0292583a6201b8150c00a0706803731c1918e0264b064c40313140561c0d64b04ec40343361998f0c0c7021e8822c3816c9b08e4d4592583e6421e3200ed8a872c50360361781a0a990052c682702815e1c0aa4b036c54296290b3140758804c03c276360231a098cd85b8720fc381649b8824d81b26a2192c1431b0940a83cc801c6340a3140758a836c54166280fe1c07a4b03ac541c6290db100664b4312581762b0b3100518d8478720ec381149b8864d82326a2092c0d31b0558d026c540c6280501a0100a0120500c6360401b0080d0126380932805314820c78066380332a034960158ac08c400231e08e1c0424dc1f26c0e93506c9602d8a80e06c010345983fcb81fb440faa207bae03bc001da7e0eb4d07343837c481baf80da7c06b2e02fc901789a0ba3f05b1701f8900dc2405e0001f 14 5 12 8 1 5
def z2b7 : (Nat → Nat × Nat) := fun i => decodeNode 8 20 0x31cc7340b431cc5334b4334c3328b4640be31cbe010bf028be040b431cbb01cbb034b4c40b5940b5634b7334b5328b5028b407f00c41a3c38b1c40a3641a3c38ae640a3c40ab340ab32aa3935a492ca8934a4634a6620a4335a4328a307b003368832a886209a32a9a3149d3289a0289b01e9a328880289701c970368892c8d6358d620936348d3349131e8d3348f02a8d01e8d03488334890288a01c8902a8806f009357dc38856357d92d8192c8162b816347d9407e6407e62b7d06b00c415dc385d9415d940789355d92c5d6365d92c73635736345d6407162a5d6286e3286e3365d6346b3346b32a5d940690365d92c6263562620623346431e6201e620345d3345e0285f01c5e02a5d05f0092c4e62b4e6294e31d5832a4e6205531f553284e32a4f01c5202a4f01e500284f01e4e05d0092c40c384b635406404962b4062a406344662940620403354131d4131c4132a4005b006422fc383d6402f62a2f6203a6282f3403731c370362f92c303363031e30620313143131c300342f03f00c392593725c382992c296292963625636263362602a2503700c3913937139361392c13c381b92c1b62a1b6291b6201b6361392d1692c1662b1662016634136361462a1302f00c380193701936019350192c016360c62a01629083280931e080360192c0262b026200232a0331e020340101f00 i
def z453 := dagTraceTags z1a 35 (dagTagBases s84StockWords 0x1f00000003ff800000000fff000000001ffe0fff000000001ffe000000003f 0x18c30c30c0c30c30c3461861861430c30c30020820820820820820c30c30c3 35) 7 z2b7
def zcc := dagTrace z1a s84StockWords 7 z2b7
def z226 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x180582399626439ac5a92f3c244a0ab7 5 i.val)
def z123 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x180582399626439ac5a92f3c244a0ab7 5 i.val)
def z24d : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x14a7e94, 0), (0x100, 7), (0x40, 10), (0x20, 13), (0x8, 17), (0x2, 20), (0x1, 23)], [(0x8000, 7), (0x10000, 10), (0x40000, 13), (0x100000, 17), (0x200000, 20), (0x800000, 23)])], z226, z123)]
def z6b := dagMoves z24d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z379 : DagMovesOK z1a s84Goal 25 z6b := dagMovesOfCheck (by decide +kernel)
def z2 := dagCheckNode z1a s84Goal z1a3 (dagKnownCloses s84Goal z91) 200 zcc z6b z19f z2bf z453
def z4d (token : Nat) : Bool :=
  let s := rootState s84StockWords 7 token
  !dagAllowedRoot z67 s.2.1 || dagLocal z1a s84Goal z1a3 (dagKnownCloses s84Goal z91) s ||
  dagRef 200 zcc z6b z19f 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1ba : treeBlock 0 64 z4d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z190 : treeBlock 64 64 z4d = true := by decide +kernel
theorem z125 : treeBlock 0 128 z4d = true := (@treeBlock_merge 0 64 64 z4d z1ba z190)
theorem z3b9 : dagCheckRoots z1a s84Goal z1a3 (dagKnownCloses s84Goal z91) z67 (dagRef 200 zcc z6b z19f 0) s84StockWords 7 = true := z125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2fc : treeBlock 0 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z282 : treeBlock 16 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z27b : treeBlock 32 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z28e : treeBlock 48 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z284 : treeBlock 64 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z287 : treeBlock 80 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z286 : treeBlock 96 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z250 : treeBlock 112 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z260 : treeBlock 128 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z26f : treeBlock 144 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z23f : treeBlock 160 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z245 : treeBlock 176 16 z2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z26e : treeBlock 192 8 z2 = true := by decide +kernel
theorem z251 : treeBlock 0 200 z2 = true := (@treeBlock_merge 0 96 104 z2 (@treeBlock_merge 0 48 48 z2 (@treeBlock_merge 0 16 32 z2 z2fc (@treeBlock_merge 16 16 16 z2 z282 z27b)) (@treeBlock_merge 48 16 32 z2 z28e (@treeBlock_merge 64 16 16 z2 z284 z287))) (@treeBlock_merge 96 48 56 z2 (@treeBlock_merge 96 16 32 z2 z286 (@treeBlock_merge 112 16 16 z2 z250 z260)) (@treeBlock_merge 144 32 24 z2 (@treeBlock_merge 144 16 16 z2 z26f z23f) (@treeBlock_merge 176 16 8 z2 z245 z26e))))
theorem z2c9 : treeBlock 0 200 z2 = true := z251
theorem z3b4 : Known z91 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z26c) z349) z336) z33a) z272) z1ab) z183) z18e) z22c) z1b2) z220) z386) z222) z385) z27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z9d : Lower z1a s84StockWords s84Goal 8 := by
  apply lowerDag _ _ _ _ z379 _ _ _ z3b4 _ z3b9 z2c9
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s84StockWords; decide +kernel
  · decide +kernel
  · simp only [z91, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z134 : Nat := 0xb5ad60
abbrev s85Goal : Nat := sGoal &&& z134
abbrev s85StockWords : List Nat := projectDAGStock z134 sBase [1, 2, 3, 5, 6, 8, 4]
def z416 : (Nat × List Nat × Nat × Nat) := (z134, s85StockWords, 7, s85Goal)
def z41f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b4e2e6192541e047c86b129a1a8297 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3ab : Lower z134 s85StockWords s85Goal 7 := by
  apply lowerRelabelMasked z41f z2f
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z167 : Nat := 0xd681ad
abbrev s86Goal : Nat := sGoal &&& z167
abbrev s86StockWords : List Nat := projectDAGStock z167 sBase [0, 1, 3, 5, 7, 8, 4]
def z297 : (Nat × List Nat × Nat × Nat) := (z167, s86StockWords, 8, s86Goal)
def z424 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189562f9de16a39ac5a92831ca418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z26a : Lower z167 s86StockWords s86Goal 8 := by
  apply lowerRelabelMasked z424 z9d
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z148 : Nat := 0xd6b5a0
abbrev s87Goal : Nat := sGoal &&& z148
abbrev s87StockWords : List Nat := projectDAGStock z148 sBase [1, 2, 3, 5, 7, 8, 4]
def z3bb : (Nat × List Nat × Nat × Nat) := (z148, s87StockWords, 7, s87Goal)
def z3fe (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace0e59d2541ac4a5c6c129a1881f2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z367 : Lower z148 s87StockWords s87Goal 7 := by
  apply lowerRelabelMasked z3fe z2f
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z140 : Nat := 0xe701ce
abbrev s88Goal : Nat := sGoal &&& z140
abbrev s88StockWords : List Nat := projectDAGStock z140 sBase [0, 1, 3, 6, 7, 8, 4]
def z420 : (Nat × List Nat × Nat × Nat) := (z140, s88StockWords, 7, s88Goal)
def z409 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4dee1ddb240acc89c355c0ca49480 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z34b : Lower z140 s88StockWords s88Goal 7 := by
  apply lowerRelabelMasked z409 z17f
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z17a : Nat := 0xe739c0
abbrev s89Goal : Nat := sGoal &&& z17a
abbrev s89StockWords : List Nat := projectDAGStock z17a sBase [1, 2, 3, 6, 7, 8, 4]
def z3c9 : (Nat × List Nat × Nat × Nat) := (z17a, s89StockWords, 7, s89Goal)
def z449 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4dee51d26416c4adc71142416016d 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z361 : Lower z17a s89StockWords s89Goal 7 := by
  apply lowerRelabelMasked z449 z2f
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z139 : Nat := 0xf03de0
abbrev s90Goal : Nat := sGoal &&& z139
abbrev s90StockWords : List Nat := projectDAGStock z139 sBase [1, 2, 5, 6, 7, 8, 4]
def z422 : (Nat × List Nat × Nat × Nat) := (z139, s90StockWords, 7, s90Goal)
def z3cf (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189ca307ddcd426c461c74128a1a8166 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z375 : Lower z139 s90StockWords s90Goal 7 := by
  apply lowerRelabelMasked z3cf z2f
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1e : Nat := 0xf7800f
abbrev s91Goal : Nat := sGoal &&& z1e
abbrev s91StockWords : List Nat := projectDAGStock z1e sBase [0, 3, 5, 6, 7, 8, 4]
def z467 : (Nat × List Nat × Nat × Nat) := (z1e, s91StockWords, 7, s91Goal)
def z76 : List (Nat × List Nat × Nat × Nat) := [z2ab, z452]
def z1b4 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 16, 18, 22, 23, 0, 0, 0, 0, 0, 0, 0, 15, 1, 2, 17, 3, 20, 21, 15, 15, 15, 15, 15], rfl⟩
def z2d6 : (Nat × Nat) := (0x0, 0)
def z80 := unpackWitnesses s91StockWords []
def z1a8 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z2a4 : (Nat → Nat × Nat) := fun _ => (0,0)
def z448 := dagTraceTags z1e 0 (dagTagBases s91StockWords 0x0 0x0 0) 6 z2a4
def zfb := dagTrace z1e s91StockWords 6 z2a4
def z24c : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z6f := dagMoves z24c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z327 : DagMovesOK z1e s91Goal 25 z6f := dagMovesOfCheck (by decide +kernel)
def z365 := dagCheckNode z1e s91Goal z1b4 (dagKnownCloses s91Goal z76) 0 zfb z6f z1a8 z2d6 z448
def z42 (token : Nat) : Bool :=
  let s := rootState s91StockWords 6 token
  !dagAllowedRoot z80 s.2.1 || dagLocal z1e s91Goal z1b4 (dagKnownCloses s91Goal z76) s ||
  dagRef 0 zfb z6f z1a8 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c5 : treeBlock 0 64 z42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1a7 : treeBlock 64 64 z42 = true := by decide +kernel
theorem z128 : treeBlock 0 128 z42 = true := (@treeBlock_merge 0 64 64 z42 z1c5 z1a7)
theorem z352 : dagCheckRoots z1e s91Goal z1b4 (dagKnownCloses s91Goal z76) z80 (dagRef 0 zfb z6f z1a8 0) s91StockWords 6 = true := z128
theorem z2e5 : treeBlock 0 0 z365 = true := rfl
theorem z369 : Known z76 := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z36f) z222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z38b : Lower z1e s91StockWords s91Goal 7 := by
  apply lowerDag _ _ _ _ z327 _ _ _ z369 _ z352 z2e5
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s91StockWords; decide +kernel
  · decide +kernel
  · simp only [z76, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z169 : Nat := 0xf781e0
abbrev s92Goal : Nat := sGoal &&& z169
abbrev s92StockWords : List Nat := projectDAGStock z169 sBase [1, 3, 5, 6, 7, 8, 4]
def z3d1 : (Nat × List Nat × Nat × Nat) := (z169, s92StockWords, 7, s92Goal)
def z455 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189b9ac5dd52426c489c75140c1a01e5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z320 : Lower z169 s92StockWords s92Goal 7 := by
  apply lowerRelabelMasked z455 z2f
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z14e : Nat := 0xf7bc00
abbrev s93Goal : Nat := sGoal &&& z14e
abbrev s93StockWords : List Nat := projectDAGStock z14e sBase [2, 3, 5, 6, 7, 8, 4]
def z3e0 : (Nat × List Nat × Nat × Nat) := (z14e, s93StockWords, 6, s93Goal)
def z425 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189da2c726b05a0e629062bc9a1051ea 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z31e : Lower z14e s93StockWords s93Goal 6 := by
  apply lowerRelabelMasked z425 z72
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z158 : Nat := 0x17002f7
abbrev s94Goal : Nat := sGoal &&& z158
abbrev s94StockWords : List Nat := projectDAGStock z158 sBase [0, 1, 5, 6, 7, 9, 4]
def z3fb : (Nat × List Nat × Nat × Nat) := (z158, s94StockWords, 6, s94Goal)
def z430 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x179ca30c3eb6a39ac5a92831ca418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z354 : Lower z158 s94StockWords s94Goal 6 := by
  apply lowerRelabelMasked z430 z196
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z153 : Nat := 0x17b82e0
abbrev s95Goal : Nat := sGoal &&& z153
abbrev s95StockWords : List Nat := projectDAGStock z153 sBase [1, 3, 5, 6, 7, 9, 4]
def z2b6 : (Nat × List Nat × Nat × Nat) := (z153, s95StockWords, 6, s95Goal)
def z3cb (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17939acc2e96aa9041892129cd303e30 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z21c : Lower z153 s95StockWords s95Goal 6 := by
  apply lowerRelabelMasked z3cb z196
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z170 : Nat := 0x1b0037b
abbrev s96Goal : Nat := sGoal &&& z170
abbrev s96StockWords : List Nat := projectDAGStock z170 sBase [0, 1, 5, 6, 8, 9, 4]
def z44b : (Nat × List Nat × Nat × Nat) := (z170, s96StockWords, 6, s96Goal)
def z3de (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x169ca30c5eafa39ac5a92831ca418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z32b : Lower z170 s96StockWords s96Goal 6 := by
  apply lowerRelabelMasked z3de z217
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z144 : Nat := 0x1de83a0
abbrev s97Goal : Nat := sGoal &&& z144
abbrev s97StockWords : List Nat := projectDAGStock z144 sBase [1, 3, 5, 7, 8, 9, 4]
def z2a8 : (Nat × List Nat × Nat × Nat) := (z144, s97StockWords, 7, s97Goal)
def z444 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x15839ac59e36518afa106895c414cf00 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z21a : Lower z144 s97StockWords s97Goal 7 := by
  apply lowerRelabelMasked z444 z31
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z13b : Nat := 0x1e07bc0
abbrev s98Goal : Nat := sGoal &&& z13b
abbrev s98StockWords : List Nat := projectDAGStock z13b sBase [1, 2, 6, 7, 8, 9, 4]
def z421 : (Nat × List Nat × Nat × Nat) := (z13b, s98StockWords, 7, s98Goal)
def z3c7 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x149ca3079d96514cba90686dc414bb00 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z394 : Lower z13b s98StockWords s98Goal 7 := by
  apply lowerRelabelMasked z3c7 z31
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z62 : Nat := 0x1ef03c0
abbrev s99Goal : Nat := sGoal &&& z62
abbrev s99StockWords : List Nat := projectDAGStock z62 sBase [1, 3, 6, 7, 8, 9, 4]
def z40d : (Nat × List Nat × Nat × Nat) := (z62, s99StockWords, 7, s99Goal)
def z3d4 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x147b9acc5d76ace4a8c12829cc418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z22a : Lower z62 s99StockWords s99Goal 7 := by
  apply lowerRelabelMasked z3d4 z17f
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z14 : Nat := 0xf83ff
abbrev s100Goal : Nat := sGoal &&& z14
abbrev s100StockWords : List Nat := projectDAGStock z14 sBase [0, 1, 5, 6, 7, 8, 9, 3]
def z34f : (Nat × List Nat × Nat × Nat) := (z14, s100StockWords, 8, s100Goal)
def z34 : List (Nat × List Nat × Nat × Nat) := [z42d, z428]
def ze7 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 7, 16, 18, 0, 0, 0, 0, 0, 0, 1, 2, 3, 8, 4, 9, 15, 17, 19, 1, 1, 1], rfl⟩
def z279 : (Nat × Nat) := (0x0, 0)
def z56 := unpackWitnesses s100StockWords []
def z104 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z22e : (Nat → Nat × Nat) := fun _ => (0,0)
def z33f := dagTraceTags z14 0 (dagTagBases s100StockWords 0x0 0x0 0) 7 z22e
def z5e := dagTrace z14 s100StockWords 7 z22e
def z201 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z4b := dagMoves z201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2dc : DagMovesOK z14 s100Goal 25 z4b := dagMovesOfCheck (by decide +kernel)
def z30c := dagCheckNode z14 s100Goal ze7 (dagKnownCloses s100Goal z34) 0 z5e z4b z104 z279 z33f
def za (token : Nat) : Bool :=
  let s := rootState s100StockWords 7 token
  !dagAllowedRoot z56 s.2.1 || dagLocal z14 s100Goal ze7 (dagKnownCloses s100Goal z34) s ||
  dagRef 0 z5e z4b z104 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z17d : treeBlock 0 64 za = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z110 : treeBlock 64 64 za = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zd2 : treeBlock 128 64 za = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zb0 : treeBlock 192 64 za = true := by decide +kernel
theorem zb2 : treeBlock 0 256 za = true := (@treeBlock_merge 0 128 128 za (@treeBlock_merge 0 64 64 za z17d z110) (@treeBlock_merge 128 64 64 za zd2 zb0))
theorem z2f8 : dagCheckRoots z14 s100Goal ze7 (dagKnownCloses s100Goal z34) z56 (dagRef 0 z5e z4b z104 0) s100StockWords 7 = true := zb2
theorem z277 : treeBlock 0 0 z30c = true := rfl
theorem z30e : Known z34 := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z355) z3a9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1d1 : Lower z14 s100StockWords s100Goal 8 := by
  apply lowerDag _ _ _ _ z2dc _ _ _ z30e _ z2f8 z277
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s100StockWords; decide +kernel
  · decide +kernel
  · simp only [z34, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z16 : Nat := 0xfffe0
abbrev s101Goal : Nat := sGoal &&& z16
abbrev s101StockWords : List Nat := projectDAGStock z16 sBase [1, 2, 5, 6, 7, 8, 9, 3]
def z3b6 : (Nat × List Nat × Nat × Nat) := (z16, s101StockWords, 8, s101Goal)
def z36 : List (Nat × List Nat × Nat × Nat) := [z3ef, z443]
def zb6 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 6, 7, 13, 16, 18, 5, 5, 5, 5, 5, 11, 12, 8, 9, 14, 15, 17, 19, 11, 11, 11, 11], rfl⟩
def z280 : (Nat × Nat) := (0x0, 0)
def z55 := unpackWitnesses s101StockWords []
def ze8 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z230 : (Nat → Nat × Nat) := fun _ => (0,0)
def z32d := dagTraceTags z16 0 (dagTagBases s101StockWords 0x0 0x0 0) 7 z230
def z5b := dagTrace z16 s101StockWords 7 z230
def z1eb : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z4a := dagMoves z1eb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f3 : DagMovesOK z16 s101Goal 25 z4a := dagMovesOfCheck (by decide +kernel)
def z2d2 := dagCheckNode z16 s101Goal zb6 (dagKnownCloses s101Goal z36) 0 z5b z4a ze8 z280 z32d
def zb (token : Nat) : Bool :=
  let s := rootState s101StockWords 7 token
  !dagAllowedRoot z55 s.2.1 || dagLocal z16 s101Goal zb6 (dagKnownCloses s101Goal z36) s ||
  dagRef 0 z5b z4a ze8 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z17b : treeBlock 0 64 zb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z11f : treeBlock 64 64 zb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zd9 : treeBlock 128 64 zb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ze4 : treeBlock 192 64 zb = true := by decide +kernel
theorem zf5 : treeBlock 0 256 zb = true := (@treeBlock_merge 0 128 128 zb (@treeBlock_merge 0 64 64 zb z17b z11f) (@treeBlock_merge 128 64 64 zb zd9 ze4))
theorem z2e4 : dagCheckRoots z16 s101Goal zb6 (dagKnownCloses s101Goal z36) z55 (dagRef 0 z5b z4a ze8 0) s101StockWords 7 = true := zf5
theorem z283 : treeBlock 0 0 z2d2 = true := rfl
theorem z313 : Known z36 := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z398) z332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zb9 : Lower z16 s101StockWords s101Goal 8 := by
  apply lowerDag _ _ _ _ z2f3 _ _ _ z313 _ z2e4 z283
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s101StockWords; decide +kernel
  · decide +kernel
  · simp only [z36, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z7a : Nat := 0x1f003ff
abbrev s102Goal : Nat := sGoal &&& z7a
abbrev s102StockWords : List Nat := projectDAGStock z7a sBase [0, 1, 5, 6, 7, 8, 9, 4]
def z326 : (Nat × List Nat × Nat × Nat) := (z7a, s102StockWords, 8, s102Goal)
def z376 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x139460fc5eb6a39ac5a92831ca418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2c7 : Lower z7a s102StockWords s102Goal 8 := by
  apply lowerRelabelMasked z376 z1d1
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z6a : Nat := 0x1f07fe0
abbrev s103Goal : Nat := sGoal &&& z6a
abbrev s103StockWords : List Nat := projectDAGStock z6a sBase [1, 2, 5, 6, 7, 8, 9, 4]
def z36e : (Nat × List Nat × Nat × Nat) := (z6a, s103StockWords, 8, s103Goal)
def z31f (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x139460fc5eb6a39ab6292831ca418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z30b : Lower z6a s103StockWords s103Goal 8 := by
  apply lowerRelabelMasked z31f zb9
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z92 : Nat := 0x1ff801f
abbrev s104Goal : Nat := sGoal &&& z92
abbrev s104StockWords : List Nat := projectDAGStock z92 sBase [0, 3, 5, 6, 7, 8, 9, 4]
def z39e : (Nat × List Nat × Nat × Nat) := (z92, s104StockWords, 7, s104Goal)
def z1c9 := unpackWitnesses s104StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z305 : Lower z92 s104StockWords s104Goal 7 := by
  apply essentialLift (witnesses := z1c9) (cut := z1e)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s91StockWords) (by decide +kernel)
  · exact z38b
  · decide +kernel
def z7d : Nat := 0x1ff83e0
abbrev s105Goal : Nat := sGoal &&& z7d
abbrev s105StockWords : List Nat := projectDAGStock z7d sBase [1, 3, 5, 6, 7, 8, 9, 4]
def z232 : (Nat × List Nat × Nat × Nat) := (z7d, s105StockWords, 8, s105Goal)
def z33e (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6b16ac5e96ace4f8c12829cc418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1d0 : Lower z7d s105StockWords s105Goal 8 := by
  apply lowerRelabelMasked z33e zb9
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z1c : Nat := 0xdef7b
abbrev s106Goal : Nat := sGoal &&& z1c
abbrev s106StockWords : List Nat := projectDAGStock z1c sBase [0, 1, 2, 5, 6, 8, 9, 3]
def z3d : List (Nat × List Nat × Nat × Nat) := [z3db, z3f2]
def z106 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 6, 13, 16, 18, 0, 0, 0, 0, 0, 1, 11, 3, 8, 4, 9, 14, 15, 19, 1, 1, 1], rfl⟩
def z285 : (Nat × Nat) := (0x0, 0)
def z52 := unpackWitnesses s106StockWords []
def zed : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z221 : (Nat → Nat × Nat) := fun _ => (0,0)
def z380 := dagTraceTags z1c 0 (dagTagBases s106StockWords 0x0 0x0 0) 7 z221
def z5c := dagTrace z1c s106StockWords 7 z221
def z1ee : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z46 := dagMoves z1ee
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z307 : DagMovesOK z1c s106Goal 25 z46 := dagMovesOfCheck (by decide +kernel)
def z2ed := dagCheckNode z1c s106Goal z106 (dagKnownCloses s106Goal z3d) 0 z5c z46 zed z285 z380
def z9 (token : Nat) : Bool :=
  let s := rootState s106StockWords 7 token
  !dagAllowedRoot z52 s.2.1 || dagLocal z1c s106Goal z106 (dagKnownCloses s106Goal z3d) s ||
  dagRef 0 z5c z46 zed 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z18f : treeBlock 0 64 z9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z11d : treeBlock 64 64 z9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zb5 : treeBlock 128 64 z9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zaf : treeBlock 192 64 z9 = true := by decide +kernel
theorem zf4 : treeBlock 0 256 z9 = true := (@treeBlock_merge 0 128 128 z9 (@treeBlock_merge 0 64 64 z9 z18f z11d) (@treeBlock_merge 128 64 64 z9 zb5 zaf))
theorem z2ca : dagCheckRoots z1c s106Goal z106 (dagKnownCloses s106Goal z3d) z52 (dagRef 0 z5c z46 zed 0) s106StockWords 7 = true := zf4
theorem z28a : treeBlock 0 0 z2ed = true := rfl
theorem z302 : Known z3d := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z17f) z383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zf7 : Lower z1c s106StockWords s106Goal 8 := by
  apply lowerDag _ _ _ _ z307 _ _ _ z302 _ z2ca z28a
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s106StockWords; decide +kernel
  · decide +kernel
  · simp only [z3d, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z10 : Nat := 0xf781ef
abbrev s107Goal : Nat := sGoal &&& z10
abbrev s107StockWords : List Nat := projectDAGStock z10 sBase [0, 1, 3, 5, 6, 7, 8, 4]
def z39f : (Nat × List Nat × Nat × Nat) := (z10, s107StockWords, 9, s107Goal)
def z37 : List (Nat × List Nat × Nat × Nat) := [z29d, z297]
def zc0 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 16, 7, 18, 22, 23, 0, 0, 0, 0, 15, 1, 2, 17, 3, 8, 20, 21, 15, 15, 15, 15], rfl⟩
def z281 : (Nat × Nat) := (0x0, 0)
def z51 := unpackWitnesses s107StockWords []
def zb8 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z25e : (Nat → Nat × Nat) := fun _ => (0,0)
def z359 := dagTraceTags z10 0 (dagTagBases s107StockWords 0x0 0x0 0) 8 z25e
def z59 := dagTrace z10 s107StockWords 8 z25e
def z209 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z4c := dagMoves z209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2c5 : DagMovesOK z10 s107Goal 25 z4c := dagMovesOfCheck (by decide +kernel)
def z2ec := dagCheckNode z10 s107Goal zc0 (dagKnownCloses s107Goal z37) 0 z59 z4c zb8 z281 z359
def zc (token : Nat) : Bool :=
  let s := rootState s107StockWords 8 token
  !dagAllowedRoot z51 s.2.1 || dagLocal z10 s107Goal zc0 (dagKnownCloses s107Goal z37) s ||
  dagRef 0 z59 z4c zb8 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z186 : treeBlock 0 64 zc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z11a : treeBlock 64 64 zc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ze9 : treeBlock 128 64 zc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z102 : treeBlock 192 64 zc = true := by decide +kernel
theorem zab : treeBlock 0 256 zc = true := (@treeBlock_merge 0 128 128 zc (@treeBlock_merge 0 64 64 zc z186 z11a) (@treeBlock_merge 128 64 64 zc ze9 z102))
theorem z2d3 : dagCheckRoots z10 s107Goal zc0 (dagKnownCloses s107Goal z37) z51 (dagRef 0 z59 z4c zb8 0) s107StockWords 8 = true := zab
theorem z290 : treeBlock 0 0 z2ec = true := rfl
theorem z303 : Known z37 := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z26a) z9d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z312 : Lower z10 s107StockWords s107Goal 9 := by
  apply lowerDag _ _ _ _ z2c5 _ _ _ z303 _ z2d3 z290
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s107StockWords; decide +kernel
  · decide +kernel
  · simp only [z37, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def z17 : Nat := 0xf7bde0
abbrev s108Goal : Nat := sGoal &&& z17
abbrev s108StockWords : List Nat := projectDAGStock z17 sBase [1, 2, 3, 5, 6, 7, 8, 4]
def z325 : (Nat × List Nat × Nat × Nat) := (z17, s108StockWords, 9, s108Goal)
def z35 : List (Nat × List Nat × Nat × Nat) := [z42f, z416, z3bb, z3c9, z422, z3d1, z1e4, z3f0, z404, z440, z2a3, z427, z3e0, z3d5, z42c, z423, z43f, z3d7, z437, z41a, z2a7, z3e8, z20d, z434, z44e, z460, z462, z276, z42e, z2b3]
def z109 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 6, 16, 7, 13, 18, 22, 23, 5, 5, 5, 15, 11, 12, 17, 8, 20, 21, 15, 15, 15, 15, 15], rfl⟩
def z293 : (Nat × Nat) := (0x2a170a05c10170a8582816088581816088481e12040482a10088401e100604016100a834280d088341e0d06034160d040342a0a0a0281e0a06028160a0402828070881c1e070601c10070a81828060781818060581810060a0142205078141805058141005, 45)
def z57 := unpackWitnesses s108StockWords []
def zc2 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x27829b966c19a0a642978e52694064c200024a1000248190122e900022c18a0a223880400087861647d45f217b89e830001e617889dc375100007485ce2720dc237005ba36d89b4168a5a010000000661000064117e900017c15e097235c040005a8d5e600015a200015810000000000152351993e44e893814d0932100000004c052a3000126246991810000000458400043910c10000000420900438bcde23688d813584d410000d020000000330800000000002f20aa90000a430000a21270c9a126040002584000240c000238476c1c886470000000178c0000000000160c00015845220eb00000e040000c8c019 0xe152801000343846264390d0021c6380fe04007200e03f00a0214c800fa03407c01403c009020d2800f60340770180c1313061129810833408219403d01001d80786fc63437d4a004000401f86680f863417b4a00be99001f40500f601c37a6262bfa530dfcc988fe33427a19413f8c705fc0680fe02807a00e03c24d05dd8800ee3283767a613b18d01d86500e601c07301a0ba3d301d06802e40340720144b8c960e05eb0b0cc583864ac4389931218c805026342863143388d3061868010c33408119403c81301d40906e204027101a03880a01b00100de93406b0040b731001b86500d400806c3140b5a4d01ac0386d4c4026a1940350070db5e984da63406d194034802019cc502cc93406600e1b2b1009946500ca01c25d31402e8cd01380800980280621a012e0c7012c0684b631c04a01a02400a0181e880be34225a18e02980d411c06848a02904400e91c80440cc0100b231c05b61c02900a410c02206400805961c02b00d414405206200805d7a202e0d081686800b031c05502082800d410803a47001103000402b0c70954c500aa33425218e12080a010003807e0100521a00288c700f80384a664c2503140298d3014066847a03403d0141248cd012406809803404a61c024a4b012006c09cf4404d61c1258d0891c6800960420470200218ca010406847802803700802000d00f005007e0280431a001f00d00fc03807e0340411a002001000f805047834003c020022993011069808433403d02001d80d00d802006e01c0371a001c99300e0c5006c02803500e11900400c80680620102331a01180c700cc0800600280639281309938978c984ae6280611a702f0d3015c6680a804d04f02082301008e806a07402923400e81a00440bc010e4e64001b0140140cd1c780680463340221943908cd00a0c52e3802872518e0128041c8d25ae4492c026315812189c08cc4204462072118f01080a9c4d87005893702b49681524b1c60c6c05262a02719b0100cd1c7406c03c03601c01400b804007066803a64001b01a00b004005402002e01c01719a00c190005805002a01c01319a3893d11c65884e2894272d32138f9901c6868405a03501f01a00d00a406403a028011012004303a4b001c01100cc3860b31b4070cd804063801c01d20b008803002003866801a03400a00800598a002805001201c0070081030c70018050c0af44808621304250a030c8441e62860c1a10078cd083006a01802920800e804004401401000601c20200e80100440040100e00ff66807f21703f44b81f745c0f7a0007b20203d4c441e6e5c0ef70007728883b44101d6c5c0df60006f20883744441b60d00bf06405f20002f440017605c07f21103b80881bc0100be00003f 14 5 13 8 4 5
def z243 : (Nat → Nat × Nat) := fun i => decodeNode 8 21 0x18e438cd1c4c810a334824a0418ca208650e2010800143d0cd1f8050f66347c00e3d8071e8098e2934781943b8ca1d8090e23407201a3980a1c8050e20ff0049a378ca1b8650d26286c00e358071a8010d20bf0031433807198038ca0be00928178d018869c5ef445f1a12f8d30bde88b03425861c2d8d0161870b231c5819a178c7158668aa04d2f1a6280d0144638a23345002097bd111d8708e0344c02123b0e1212589003648020238100bcc987634c3b1a0218cd0ec6807c0403e01a1f80a0f8080760403c01a1d80a4bcc986a628351a01b80a0d40386a0112f0201800d0c402062028300041781fc0006a24937204969024b080c54406292819b1018ac840204a6272131090988084054423342001a0900d878c80363341c01a0d80a44803a246401519a0b80a0540382a0111219a098020480de0031c1019a028cd0340681a029053140480a02403812011050080380a0180100a05f0000e018044040100203f00 i
def z350 := dagTraceTags z17 45 (dagTagBases s108StockWords 0xfe00000000070e0fe0000007800003e000007c0000fc0000003f001f80ff000000000007ffc00000000001ffff 0xd82183086101020020841041c514114229204614408824888a18a31402cc304308600818618430c40800821041 45) 8 z243
def z60 := dagTrace z17 s108StockWords 8 z243
def z1e3 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189422f9deb6a39ab6292831ca418820 5 i.val)
def za9 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189422f9deb6a39ab6292831ca418820 5 i.val)
def z1e2 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959b58a5ba517c128394c418820 5 i.val)
def za5 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959b58a5ba517c128394c418820 5 i.val)
def z215 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18941f19b56a63af5a5928314e418820 5 i.val)
def z105 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x186a98b9de96aba4f8c12829cc418820 5 i.val)
def z1dd (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x186a98b9de96aba4f8c12829cc418820 5 i.val)
def zdc (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18941f19b56a63af5a5928314e418820 5 i.val)
def z1d5 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x186a96c9c9f08baf4ad928298e418820 5 i.val)
def za7 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x186a96c9c9f08baf4ad928298e418820 5 i.val)
def z20c (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x183da2c99ab05b8b47a928bc9a418820 5 i.val)
def zf2 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x183da2c99ab05b8b47a928bc9a418820 5 i.val)
def z1fc (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18342ab99e36638afa292895da418820 5 i.val)
def zc4 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18342ab99e36638afa292895da418820 5 i.val)
def z1df (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x183d9919968a7b8d55c128bb64418820 5 i.val)
def za4 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x183d9919968a7b8d55c128bb64418820 5 i.val)
def z1d2 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1834175995eaa38f165928936e418820 5 i.val)
def ze0 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x182aa8f99d968b8cbac1286de4418820 5 i.val)
def z1d6 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x182aa8f99d968b8cbac1286de4418820 5 i.val)
def zd1 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1834175995eaa38f165928936e418820 5 i.val)
def z1fd : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x108673f, 0), (0x840, 1), (0x20000, 4), (0x48000, 5), (0x10000, 6)], [(0x1080, 1), (0x200000, 4), (0x900000, 5), (0x400000, 6)])], z1e3, za9), ([([(0x1c8439f, 0), (0x100020, 1), (0x800, 4), (0x3000, 5), (0x400, 6)], [(0x200040, 1), (0x8000, 4), (0x60000, 5), (0x10000, 6)])], z1e2, za5), ([([(0x108431f, 0), (0x60, 1), (0x21000, 3), (0x42000, 5), (0x18c00, 6)], [(0x80, 2), (0x300000, 9), (0x800000, 10), (0x400000, 12)])], z215, z105), ([([(0x108431f, 0), (0x20, 2), (0x1800, 9), (0x2000, 10), (0x400, 12)], [(0xc0, 1), (0x108000, 3), (0x840000, 5), (0x630000, 6)])], z1dd, zdc), ([([(0x10d435f, 0), (0x8020, 2), (0x1000, 8), (0x2800, 10), (0x400, 12)], [(0x20080, 2), (0x100000, 8), (0xa00000, 10), (0x400000, 12)])], z1d5, za7), ([([(0x149471f, 0), (0x20800, 4), (0x1020, 8), (0x40, 12), (0x80, 16)], [(0x208000, 4), (0x102000, 8), (0x40000, 12), (0x800000, 16)])], z20c, zf2), ([([(0x12a471f, 0), (0x1000, 3), (0x10000, 6), (0x20, 8), (0x800, 9), (0x80, 11), (0x40, 17)], [(0x8000, 3), (0x400000, 6), (0x2000, 8), (0x100000, 9), (0x40000, 11), (0x800000, 17)])], z1fc, zc4), ([([(0x148cb1f, 0), (0x20000, 3), (0x400, 6), (0x40, 7), (0x1000, 9), (0x20, 13), (0x80, 16)], [(0x100000, 3), (0x10000, 6), (0x2000, 7), (0x200000, 9), (0x40000, 13), (0x800000, 16)])], z1df, za4), ([([(0x108431f, 0), (0x8000, 2), (0x10480, 6), (0x800, 10), (0x20, 13), (0x40, 17)], [(0x201000, 1), (0x120000, 5), (0x2000, 7), (0x40000, 11), (0x400000, 12), (0x800000, 18)])], z1d2, ze0), ([([(0x108431f, 0), (0x100800, 1), (0x9000, 5), (0x40, 7), (0x80, 11), (0x400, 12), (0x20, 18)], [(0x20000, 2), (0x412000, 6), (0x200000, 10), (0x40000, 13), (0x800000, 17)])], z1d6, zd1)]
def z47 := dagMoves z1fd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2ea : DagMovesOK z17 s108Goal 25 z47 := dagMovesOfCheck (by decide +kernel)
def z3 := dagCheckNode z17 s108Goal z109 (dagKnownCloses s108Goal z35) 136 z60 z47 zc2 z293 z350
def zd (token : Nat) : Bool :=
  let s := rootState s108StockWords 8 token
  !dagAllowedRoot z57 s.2.1 || dagLocal z17 s108Goal z109 (dagKnownCloses s108Goal z35) s ||
  dagRef 136 z60 z47 zc2 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1b8 : treeBlock 0 64 zd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z121 : treeBlock 64 64 zd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zc8 : treeBlock 128 64 zd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zd3 : treeBlock 192 64 zd = true := by decide +kernel
theorem zea : treeBlock 0 256 zd = true := (@treeBlock_merge 0 128 128 zd (@treeBlock_merge 0 64 64 zd z1b8 z121) (@treeBlock_merge 128 64 64 zd zc8 zd3))
theorem z2df : dagCheckRoots z17 s108Goal z109 (dagKnownCloses s108Goal z35) z57 (dagRef 136 z60 z47 zc2 0) s108StockWords 8 = true := zea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z27c : treeBlock 0 16 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z25b : treeBlock 16 16 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z24a : treeBlock 32 16 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z227 : treeBlock 48 16 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z249 : treeBlock 64 16 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z21b : treeBlock 80 16 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z247 : treeBlock 96 16 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1dc : treeBlock 112 16 z3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1ea : treeBlock 128 8 z3 = true := by decide +kernel
theorem z1f4 : treeBlock 0 136 z3 = true := (@treeBlock_merge 0 64 72 z3 (@treeBlock_merge 0 32 32 z3 (@treeBlock_merge 0 16 16 z3 z27c z25b) (@treeBlock_merge 32 16 16 z3 z24a z227)) (@treeBlock_merge 64 32 40 z3 (@treeBlock_merge 64 16 16 z3 z249 z21b) (@treeBlock_merge 96 16 24 z3 z247 (@treeBlock_merge 112 16 8 z3 z1dc z1ea))))
theorem z27f : treeBlock 0 136 z3 = true := z1f4
theorem z2e3 : Known z35 := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z26c) z343) z1d8) z411) z3dc) z373) z340) z19b) z39b) z240) z34e) z37d) z35e) z360) z344) z32e) z30) z31e) z337) z265) z395) z377) z3ad) z38) z320) z375) z361) z367) z3ab) z371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2da : Lower z17 s108StockWords s108Goal 9 := by
  apply lowerDag _ _ _ _ z2ea _ _ _ z2e3 _ z2df z27f
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s108StockWords; decide +kernel
  · decide +kernel
  · simp only [z35, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z11 : Nat := 0x17b82f7
abbrev s109Goal : Nat := sGoal &&& z11
abbrev s109StockWords : List Nat := projectDAGStock z11 sBase [0, 1, 3, 5, 6, 7, 9, 4]
def z3b0 : (Nat × List Nat × Nat × Nat) := (z11, s109StockWords, 8, s109Goal)
def z3a : List (Nat × List Nat × Nat × Nat) := [z450, z2af, z3fb, z2b6, z2ac, z29a, z3e3, z417, z210, z20d, z276]
def zcf : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 16, 7, 22, 0, 0, 0, 0, 0, 0, 15, 1, 2, 17, 4, 9, 19, 20, 21, 24, 15, 15], rfl⟩
def z28b : (Nat × Nat) := (0x30160a85828160885804160a8402610088401e100204004100084022070481c04070a81812060201804060081828050981422050781412050a8002800098001e00048000800010000200, 33)
def z58 := unpackWitnesses s109StockWords []
def zba : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xea2e81000000e42dc4d06cc2000ca1000000c62ba6000b62000b41000a290000009e20009c10009a18e60008c18a10000008627e40007c10007827426c46826426025e15c10000005250005010004e14260000003e2307018 0x3e250170038776341bc9a0d98d0f1880759401c01a0d4071f3e98f4c4c5c9a02d0ca0720803401c5899a0b80a0620502f31c1700e2c19015ac50b2334191940c01005a068ab3341581a0a4c72d1898e894c943202a18a1ce69aa731d340200a00d04e024a2340110200880d040638a164c4fb14090d30466802104c0f81a068100320681a02a0c8140771043866c1b3340c020250c7128c52143290ac9a84cc712cc80926280b0200480d11ac500d0344398e01c0a10a638050280598e228c70172588a6200518a0200a80c01008010030080370e0192580931c0381b20c0440a010036280100e043d1108c500f3424098e838c5008068010128f07f0cc3f4bc1f72c0f78887b4a83d5ae1e66c0efab8771a83b4a21d62c0df8b86f0a8374ae1b6260bf8005f0942f4801761e07f4b83b85c1bc220be0003f 12 5 12 6 3 5
def z237 : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x40d00d35934d98d3601cd407340fd00ca2d028c4102d31cb8072e034b437c0034ac374031ca40d270129c2fc00bd00d31f3407c0d2204c7cc7200347c1fc0c4160cd98334600a9902864101806f0010129354cca5431c4c0d1205f03d10134204c501c38164b0592c28c50a31c140408036140406008140d01628080702012040fc0 i
def z323 := dagTraceTags z11 33 (dagTagBases s109StockWords 0xf8000000000000003e03800000fe3e00000000fff83f800000003ffe00000000ff 0xe40108604122624b064a88804882220812080092809c4038c00012021010e4e007 33) 7 z237
def z5f := dagTrace z11 s109StockWords 7 z237
def z1de (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x13bc22fc4ab6a39ac5a92831ca418440 5 i.val)
def z107 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x13bc22fc4ab6a39ac5a92831ca418440 5 i.val)
def z1f5 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda95248400b9ac5a928394d31c5f0 5 i.val)
def zd0 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda95248400b9ac5a928394d31c5f0 5 i.val)
def z203 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x13bc1f124820139ac5a928314f81d696 5 i.val)
def zbd (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x4b8041c4a96ab9ac5a92829cd31be30 5 i.val)
def z1ec (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x4b8041c4a96ab9ac5a92829cd31be30 5 i.val)
def zf8 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x13bc1f124820139ac5a928314f81d696 5 i.val)
def z1e5 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x4b80229c9f08b9ac5a928298f81d2b6 5 i.val)
def zc5 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x4b80229c9f08b9ac5a928298f81d2b6 5 i.val)
def z1fe : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x847f39, 0), (0x42, 1), (0x20000, 4), (0x88000, 5), (0x10000, 6)], [(0x84, 1), (0x200000, 4), (0x1100000, 5), (0x400000, 6)])], z1de, z107), ([([(0x1c47f88, 0), (0x100020, 1), (0x2, 14), (0x14, 15), (0x1, 16)], [(0x200040, 1), (0x8000, 14), (0xa0000, 15), (0x10000, 16)])], z1f5, zd0), ([([(0x847f08, 0), (0x60, 1), (0x20000, 3), (0x80000, 5), (0x18000, 6), (0x4, 13), (0x10, 15), (0x3, 16)], [(0x80, 2), (0x300000, 19), (0x1000000, 20), (0x400000, 22)])], z203, zbd), ([([(0x847f08, 0), (0x20, 2), (0x6, 19), (0x10, 20), (0x1, 22)], [(0xc0, 1), (0x100000, 3), (0x1000000, 5), (0x600000, 6), (0x8000, 13), (0x80000, 15), (0x30000, 16)])], z1ec, zf8), ([([(0x8d7f48, 0), (0x8020, 2), (0x4, 18), (0x12, 20), (0x1, 22)], [(0x20080, 2), (0x100000, 18), (0x1200000, 20), (0x400000, 22)])], z1e5, zc5)]
def z4e := dagMoves z1fe
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z310 : DagMovesOK z11 s109Goal 25 z4e := dagMovesOfCheck (by decide +kernel)
def ze := dagCheckNode z11 s109Goal zcf (dagKnownCloses s109Goal z3a) 58 z5f z4e zba z28b z323
def z8 (token : Nat) : Bool :=
  let s := rootState s109StockWords 7 token
  !dagAllowedRoot z58 s.2.1 || dagLocal z11 s109Goal zcf (dagKnownCloses s109Goal z3a) s ||
  dagRef 58 z5f z4e zba 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1a6 : treeBlock 0 64 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z12e : treeBlock 64 64 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zec : treeBlock 128 64 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zc3 : treeBlock 192 64 z8 = true := by decide +kernel
theorem zef : treeBlock 0 256 z8 = true := (@treeBlock_merge 0 128 128 z8 (@treeBlock_merge 0 64 64 z8 z1a6 z12e) (@treeBlock_merge 128 64 64 z8 zec zc3))
theorem z317 : dagCheckRoots z11 s109Goal zcf (dagKnownCloses s109Goal z3a) z58 (dagRef 58 z5f z4e zba 0) s109StockWords 7 = true := zef
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z295 : treeBlock 0 16 ze = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z25d : treeBlock 16 16 ze = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z273 : treeBlock 32 16 ze = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z239 : treeBlock 48 10 ze = true := by decide +kernel
theorem z20a : treeBlock 0 58 ze = true := (@treeBlock_merge 0 32 26 ze (@treeBlock_merge 0 16 16 ze z295 z25d) (@treeBlock_merge 32 16 10 ze z273 z239))
theorem z291 : treeBlock 0 58 ze = true := z20a
theorem z311 : Known z3a := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z1d8) z19b) z1b9) z3ba) z399) z18d) z22b) z21c) z354) z72) z196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1cf : Lower z11 s109StockWords s109Goal 8 := by
  apply lowerDag _ _ _ _ z310 _ _ _ z311 _ z317 z291
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s109StockWords; decide +kernel
  · decide +kernel
  · simp only [z3a, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z88 : Nat := 0x17bdee0
abbrev s110Goal : Nat := sGoal &&& z88
abbrev s110StockWords : List Nat := projectDAGStock z88 sBase [1, 2, 3, 5, 6, 7, 9, 4]
def z364 : (Nat × List Nat × Nat × Nat) := (z88, s110StockWords, 8, s110Goal)
def z362 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b50418921398ae0316a 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2d7 : Lower z88 s110StockWords s110Goal 8 := by
  apply lowerRelabelMasked z362 z1cf
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z79 : Nat := 0x1bd837b
abbrev s111Goal : Nat := sGoal &&& z79
abbrev s111StockWords : List Nat := projectDAGStock z79 sBase [0, 1, 3, 5, 6, 8, 9, 4]
def z370 : (Nat × List Nat × Nat × Nat) := (z79, s111StockWords, 8, s111Goal)
def z1bb := unpackWitnesses s111StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1ce : Lower z79 s111StockWords s111Goal 8 := by
  apply essentialLift (witnesses := z1bb) (cut := z1a)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s84StockWords) (by decide +kernel)
  · exact z9d
  · decide +kernel
def z97 : Nat := 0x1bdef60
abbrev s112Goal : Nat := sGoal &&& z97
abbrev s112StockWords : List Nat := projectDAGStock z97 sBase [1, 2, 3, 5, 6, 8, 9, 4]
def z391 : (Nat × List Nat × Nat × Nat) := (z97, s112StockWords, 8, s112Goal)
def z3b2 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x168b0e44986544e027c9cb0a9b8a8297 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2db : Lower z97 s112StockWords s112Goal 8 := by
  apply lowerRelabelMasked z3b2 zf7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z7e : Nat := 0x1de83bd
abbrev s113Goal : Nat := sGoal &&& z7e
abbrev s113StockWords : List Nat := projectDAGStock z7e sBase [0, 1, 3, 5, 7, 8, 9, 4]
def z3aa : (Nat × List Nat × Nat × Nat) := (z7e, s113StockWords, 8, s113Goal)
def z397 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x139562fc5e16a39ac5a92831ca418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z319 : Lower z7e s113StockWords s113Goal 8 := by
  apply lowerRelabelMasked z397 z1ce
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z73 : Nat := 0x1def7a0
abbrev s114Goal : Nat := sGoal &&& z73
abbrev s114StockWords : List Nat := projectDAGStock z73 sBase [1, 2, 3, 5, 7, 8, 9, 4]
def z366 : (Nat × List Nat × Nat × Nat) := (z73, s114StockWords, 8, s114Goal)
def z389 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1582cc449c65462c2a5dcc0a9b3881f2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f2 : Lower z73 s114StockWords s114Goal 8 := by
  apply lowerRelabelMasked z389 zf7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z85 : Nat := 0x1ef03de
abbrev s115Goal : Nat := sGoal &&& z85
abbrev s115StockWords : List Nat := projectDAGStock z85 sBase [0, 1, 3, 6, 7, 8, 9, 4]
def z3b8 : (Nat × List Nat × Nat × Nat) := (z85, s115StockWords, 7, s115Goal)
def z1bc := unpackWitnesses s115StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z30a : Lower z85 s115StockWords s115Goal 7 := by
  apply essentialLift (witnesses := z1bc) (cut := z62)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s99StockWords) (by decide +kernel)
  · exact z22a
  · decide +kernel
def z83 : Nat := 0x1ef7bc0
abbrev s116Goal : Nat := sGoal &&& z83
abbrev s116StockWords : List Nat := projectDAGStock z83 sBase [1, 2, 3, 6, 7, 8, 9, 4]
def z347 : (Nat × List Nat × Nat × Nat) := (z83, s116StockWords, 8, s116Goal)
def z33b (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x147a8a449c66462c2ade710c24e6016d 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f0 : Lower z83 s116StockWords s116Goal 8 := by
  apply lowerRelabelMasked z33b zf7
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def z12 : Nat := 0x1ff83ff
abbrev s117Goal : Nat := sGoal &&& z12
abbrev s117StockWords : List Nat := projectDAGStock z12 sBase [0, 1, 3, 5, 6, 7, 8, 9, 4]
def z3a3 : (Nat × List Nat × Nat × Nat) := (z12, s117StockWords, 10, s117Goal)
def z3b : List (Nat × List Nat × Nat × Nat) := [z39f, z29d, z297, z34f, z326, z232, z3b0, z370, z3aa, z420, z2a8, z40d, z39e, z3b8, z3e1, z2a3, z3ca, z2af, z2b6, z44b, z29b, z1f8, z1d4, z210, z1f2, z212, z322, z32c]
def ze5 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 16, 7, 18, 22, 23, 0, 0, 0, 0, 15, 1, 2, 17, 3, 8, 4, 9, 19, 20, 21, 24], rfl⟩
def z294 : (Nat × Nat) := (0xc05c2a170a05c10170185c02170c0582a160a0582216078580416008582612088481e12040480612010482a100a0402610088401e100104002100881c1e070481c10070181c04070a81828060481810060181802060a0141e050481410050a8002800088001e00048000800010000200, 50)
def z53 := unpackWitnesses s117StockWords []
def zd6 : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x47828ec318aa300c5c28b43158a224c3e387070c8e0f541c18305048e0143fa47f02fd8400000007cd00001f2080007c42f598000000000000001e62800079420001e123b667682eb8dd41b9a70000e605ca138677044df89bc180006ec20001ba0800000000001b0500006b84000000035820000d509a050000000000019a3000066040001970800065820001950b20563c2c60d891800061c4000186080006088000000030025e10b5b56722cc15942b015593aa475442a8054a3275000009c09370a6a24d02990800025e34b449605272a42648028e8d0f721a242c4850509080000000811c000202100008004fa31ea53cc4780cee100003b047508e719cc138c67104e109bc300006d8c0001b41000000000001ae3329a0000c90800032020000c70800031826284000000030865f8cb5515a82b025508000152129c4520ca0213c227424d889a0800025880000941000024c2000092091a521cc000000010830000410800010211f863e087b080001e0600007708e831c463234000000018c2300c5f08bc117422c9056189c812c6248847108a211021f943a287020dc21a8833100000000188830085460a42000000000000000130c23180000000110421083a407020000182000005840a84000000000000988101800003c205900530005 0x7f2531da334758ca3fcf447f24b3f86427e18a9e6335750cd1ac314fd0109f402a590049d23347e1931d03407380d1f464c730101fec387ea531f6636ed0d35e4341728d01aa3147c80d962012718d01960405f80a1c43406501017c028708cd1920345e8071ee64d7b18d5ea620ec8d35e2341700d01a8314640101780285800495a01079a5315801057810172028558043e4c58f8a561e46407898a15c04cdc010170034550043dc94cf21931dc334720c71d8640759903d6c387624b1d6620f48cd9d231ef380d9be02a738079d2340738d01dcc3876a4b1d4640740ca9bc0367300a9c8c38718d05c4329708c51ba0366f8d03bc64cee8d31bc0286e8041def44f2a533c064c728cd1c031c6e0109520106281037603454004188040db80d16e0286d3161b29586c0d618604cdd01016c034538041ac6406100d16a01ceaa533a864c6a8cd1a831c608103680345a00a39e64c678c739a640668c71a2934e719319831c6698a19a62867b0e19c9366618d996341650ca592314e281058e0365780d584008e38d318e0106299318804ce10d0184010693d13a0c4268250b9064c640c738604d6301095c041618045820085f8d057c3295e8c51760415c80d56a0085d8c716e0105c8c716e04c5a80417831c5d0135700415b0045680085680d16494cd4813158040578d035004c5581035e64c578c715a640d625335664c560cd15631c54a5315064cd8b1636095858990160628570d334e0585501314e01cfc3163e89587c1901e8628eb8d65e034d6d8d31ae31d698c518004cd981016603453004b3294cd198d1466284c8cd1283283d80d1466405118d1263343d0100a201cc799311e328a08135140353c00d0820111e802138640490c528a0414400a4e6028280048780083780a0da0284eb0e122314430074d601c27804876008ce30e13c6374e188330337cb0cd9343294c0c7d2c31e480c531c0374280a4d402847007cb4013270048740084d19012831c3380d13064c330100ca0284b0d00c80344a0cd0c603424004122340308070be010c8b0e122314420074bc01c1c802124620480d02840414180a4ba0281c0021040344719328804c4081013e92c4d9901323354b8cad2a32a498c751e314a18105000352e00d11a02b2c804c8e0121b80231294c448cd30664c418ca10e6404319030cc3843a4b10c620420c5304036410078b0012420d010434044b0e11092c429901063144080a8ae01245bd130094c451881003342b007aee64c3b80a2ec6403c8c50ec028b41930d00283d8ca0c6028b10d00c401c3ca4b2ba3402e8070e43403a1880e2334310020dc340360cd0e8620358cd0c2008b624b0d8314300020e063036a4b0d83142f8022d692cb718ace4621389880de32b370c7cd6314b380aeca02a34807cce013328048bc008348d00ce3403280d0c00342f80d2be92c300c50be008311880c23142f00d0ee92d3b24b0ea62b399880d43343400accc01f320078c60112e8020fcc393eb0e2b86403e0cdef43293d0c74f03142e00a0b00342d2530ae0402c1902ae94c2b80d2b2c582c8d00ac04ca62532a4334290ca098034a51930940282480a0a43352400a09e640a7b0e09e620268ca4963142699009201c258d00920292824b09c640260cd4943142400728e94c2a1904a6620a88cd0a23282380d08af44211880880422119308004c200c508694c2098807e04c9c0d007001c1d8cd27692c1d8c50720081c80d0786201d0cd0700089b99007a3141b80a31894c521907426355098a540620460cd27c04d3f8104b60402a807c8c01e1f00446c0081998a068c389924d8646361881003e0280f00a04e335110c503a01c0700484c34c0e00d01a0101798d45c6211698804a341160c7c423140d80a0180121418a03403404804032028040040300280380402e01c0300402c028143d104e620130c782a028028040552501499384a6280a00d0080100980d004010090040443140880704231c0800a02e0290900202c0400f8ca43c3150e8c502a0350e004c220080c0c7030c380b8c502c0120d3d10323420a8c70240080880403631c0a0104260110800200c034071880163410281001a01e0598a00601c038c700ec38030c5012f44040d080a31c01810418628050d340804c01007056628120d344631d100c501e0340080494a17f1a85f86017d8005ec0007f 15 5 13 8 1 5
def z223 : (Nat → Nat × Nat) := fun i => decodeNode 9 22 0x61c3e5258fe4a63e4c98fc31b3e4c98fa01b3e4c80a6326bd4c6af53103d4c50a64a63ccc80f13143c469aa67a2371870e6496399258eb3103acc80e61a03a4654e61a039c054e619a371870e11a0b84652e118a384638dc1a037c050dd008374084dc1a62998b0d84ac3606b0d818ea98c80d619a350638d418a299e88c149a345284c161c32526cc9314334c6cc91a0b24652c918a324638c100831c084c1326310098c4008b04020c2004304098a61a0af4652bd18a2f4638b418e2ec09ab418e2e4082b40262dc022b40082d4010b401a299298b232029cc50a718e2bc698a73202b4668ab18e2ac098a74a62a0c98a800e29c024a60bf800c8236320288c68a23148d8c4036496234c6e9c61c274c409c320234c809a19aa34c9898195a34680961952346689418ea34c409018a2446809018a234c988e015a34668367a2200c408061c20525881496218c40863202046808418a20468082015204668800208d98725c61c17066e5c1941ec63a5c4961e46285c4969752585d315974c4074310174c426b3101acc60701959ac63e6b4961b06286c18a1ac6685d1a01a40565d1a019c03e5d01a19403c5d008974c405e18a1786285f00417c0685e0041740505c0200d92985a1a0158c805801a15c0985600f8d8c824731011c66a5219411d2584831013cc804832013466a481a012c628480149240384801a11c03c367a2110084444a60fcc98423100fc628400260fc0223618a0dcc403818a0ec6683801a0e4010380140dc010360bf001870323140ccc6c320200c42fa0031a8b0c422c3100b063e2c3140064a025327095e882631009863c2631409469a0118e8046282218e0846280119487062a1c18a0700261c18e041e88151a10558701618a0580241618e05408210008840010120080440101001a004c400d00f034c500231402c69a027a20146840561c0186280618e0140980202080c038020090040fe00 i
def z388 := dagTraceTags z12 50 (dagTagBases s117StockWords 0x3ffe0000000000000000000003f01f8000000003f8003f0000000007f03f0000000000003ffc001fff0000000000003fffc000000000000ff 0x38e00600308c08204040820830600300186100005222a10008914204102108120a1091043140019c1cc004301000800c30c203061830c3007 50) 9 z223
def z61 := dagTrace z12 s117StockWords 9 z223
def z1e9 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x139422fc5eb6a39ac5a92831ca418440 5 i.val)
def zda (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x139422fc5eb6a39ac5a92831ca418440 5 i.val)
def z200 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x7f39, 0), (0x42, 1), (0x20000, 4), (0xc8000, 5), (0x10000, 6)], [(0x84, 1), (0x200000, 4), (0x1900000, 5), (0x400000, 6)])], z1e9, zda)]
def z44 := dagMoves z200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z301 : DagMovesOK z12 s117Goal 25 z44 := dagMovesOfCheck (by decide +kernel)
def z1 := dagCheckNode z12 s117Goal ze5 (dagKnownCloses s117Goal z3b) 256 z61 z44 zd6 z294 z388
def z5 (token : Nat) : Bool :=
  let s := rootState s117StockWords 9 token
  !dagAllowedRoot z53 s.2.1 || dagLocal z12 s117Goal ze5 (dagKnownCloses s117Goal z3b) s ||
  dagRef 256 z61 z44 zd6 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z188 : treeBlock 0 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z12f : treeBlock 64 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zbb : treeBlock 128 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zf3 : treeBlock 192 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zbe : treeBlock 256 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z108 : treeBlock 320 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zf9 : treeBlock 384 64 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zff : treeBlock 448 64 z5 = true := by decide +kernel
theorem zfa : treeBlock 0 512 z5 = true := (@treeBlock_merge 0 256 256 z5 (@treeBlock_merge 0 128 128 z5 (@treeBlock_merge 0 64 64 z5 z188 z12f) (@treeBlock_merge 128 64 64 z5 zbb zf3)) (@treeBlock_merge 256 128 128 z5 (@treeBlock_merge 256 64 64 z5 zbe z108) (@treeBlock_merge 384 64 64 z5 zf9 zff)))
theorem z2f1 : dagCheckRoots z12 s117Goal ze5 (dagKnownCloses s117Goal z3b) z53 (dagRef 256 z61 z44 zd6 0) s117StockWords 9 = true := zfa
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z292 : treeBlock 0 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z267 : treeBlock 16 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z248 : treeBlock 32 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z255 : treeBlock 48 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z24f : treeBlock 64 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z246 : treeBlock 80 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z23e : treeBlock 96 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z211 : treeBlock 112 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1da : treeBlock 128 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1f1 : treeBlock 144 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1d9 : treeBlock 160 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1f7 : treeBlock 176 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1f0 : treeBlock 192 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z20e : treeBlock 208 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z204 : treeBlock 224 16 z1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1d3 : treeBlock 240 16 z1 = true := by decide +kernel
theorem z202 : treeBlock 0 256 z1 = true := (@treeBlock_merge 0 128 128 z1 (@treeBlock_merge 0 64 64 z1 (@treeBlock_merge 0 32 32 z1 (@treeBlock_merge 0 16 16 z1 z292 z267) (@treeBlock_merge 32 16 16 z1 z248 z255)) (@treeBlock_merge 64 32 32 z1 (@treeBlock_merge 64 16 16 z1 z24f z246) (@treeBlock_merge 96 16 16 z1 z23e z211))) (@treeBlock_merge 128 64 64 z1 (@treeBlock_merge 128 32 32 z1 (@treeBlock_merge 128 16 16 z1 z1da z1f1) (@treeBlock_merge 160 16 16 z1 z1d9 z1f7)) (@treeBlock_merge 192 32 32 z1 (@treeBlock_merge 192 16 16 z1 z1f0 z20e) (@treeBlock_merge 224 16 16 z1 z204 z1d3))))
theorem z274 : treeBlock 0 256 z1 = true := z202
theorem z2e8 : Known z3b := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z2a2) z298) z1ab) z183) z1b9) z19c) z1b2) z220) z32b) z21c) z72) z217) z265) z3ae) z30a) z305) z22a) z21a) z34b) z319) z1ce) z1cf) z1d0) z2c7) z1d1) z26a) z9d) z312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2e6 : Lower z12 s117StockWords s117Goal 10 := by
  apply lowerDag _ _ _ _ z301 _ _ _ z2e8 _ z2f1 z274
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s117StockWords; decide +kernel
  · decide +kernel
  · simp only [z3b, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z13 : Nat := 0x1ffffe0
abbrev s118Goal : Nat := sGoal &&& z13
abbrev s118StockWords : List Nat := projectDAGStock z13 sBase [1, 2, 3, 5, 6, 7, 8, 9, 4]
def z363 : (Nat × List Nat × Nat × Nat) := (z13, s118StockWords, 10, s118Goal)
def z3c : List (Nat × List Nat × Nat × Nat) := [z325, z3b6, z36e, z232, z364, z391, z366, z347, z2a8, z421]
def zd7 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 6, 16, 7, 13, 18, 22, 23, 5, 5, 5, 15, 11, 12, 17, 8, 9, 14, 19, 20, 21, 24, 15], rfl⟩
def z289 : (Nat × Nat) := (0x30170a85c28170405c30160a8582816088581e160605826120884810120a8402810098402210078401810058401c0d040342a0a0a0281e0a07028180a0582822070601c12070a8181606048182805078141205, 37)
def z54 := unpackWitnesses s118StockWords []
def zad : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x7e47860007717166b66a10006916726070005e25d10005b25560005414e642c0003f33a53820003623510000003322e52682420002220002110001c51b11830001711520001410f50000e10c2057005 0x740104620351580d044008198c71ce04d1801045404053004442008188c72e0c58782562606405818a0e0340180cd2da94c7699325a334568c70da0341680a0580101624b05ac381580405cf44b52531d464c950cd15431c3500d054028142531ca04c3281314a94c129930cec583325604e6401318a0c805812007044010b0a531c264c908cd14231c3080d042028b93161e495899190164628390d00643347181645e04d1481314601d118044400080a80d4160090180203a31c0a010524011050024040084c18a0303340d0d012e31c0b0c702cc3804802030f440b8d082a31c488044100080dc9413264e4a18a03234e0a0cd12001d0800440e0080881040c0080898a01e01c078130246280801341c01d0680700a0080480d01631c0401010c0100480411031c0400a00c31c4518a0143340381310a01c02804006010410c70040284e18a0383340981351801d060044080090080203e17f0f05fa0017d2005ec0007f 12 4 13 6 3 4
def z231 : (Nat → Nat × Nat) := fun i => decodeNode 6 19 0x18e663348063988cd30026c0f44a98715a4b2c00856028a80990253283204862890c99280724008c0010880510802200bf8017e00638e8cd01928283406869ca3d1151a12ac3858638a8cd140268262834c5088134d0261e01d3403868044118e1633414020480a080260a31c180202802410080602808010081fc0 i
def z35b := dagTraceTags z13 37 (dagTagBases s118StockWords 0x1ff8000000000000000781c0600003f0000380000fe0038000003f03801ff8000000003fc000000001ff 0x1dc0c060248821084248804020000054280b0088082423022824180300d8e044080100e1d20201008049 37) 9 z231
def z5a := dagTrace z13 s118StockWords 9 z231
def z1e0 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x139422fc5eb6a39ab6292831ca418820 5 i.val)
def zc7 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x139422fc5eb6a39ab6292831ca418820 5 i.val)
def z208 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda957358a5ce517c128394c418820 5 i.val)
def zfc (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda957358a5ce517c128394c418820 5 i.val)
def z1e1 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x13941f17356a662f5a5928314e418820 5 i.val)
def ze2 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6a98bc5e96ace4f8c12829cc418820 5 i.val)
def z1ed (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6a98bc5e96ace4f8c12829cc418820 5 i.val)
def za6 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x13941f17356a662f5a5928314e418820 5 i.val)
def z214 (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6a96c9c9f08e2f4ad928298e418820 5 i.val)
def zcb (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6a96c9c9f08e2f4ad928298e418820 5 i.val)
def z20b : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x673f, 0), (0x840, 1), (0x20000, 4), (0xc8000, 5), (0x10000, 6)], [(0x1080, 1), (0x200000, 4), (0x1900000, 5), (0x400000, 6)])], z1e0, zc7), ([([(0x1c0039f, 0), (0x100020, 1), (0x800, 4), (0x7000, 5), (0x400, 6)], [(0x200040, 1), (0x8000, 4), (0xe0000, 5), (0x10000, 6)])], z208, zfc), ([([(0x31f, 0), (0x60, 1), (0x21000, 3), (0xc6000, 5), (0x18c00, 6)], [(0x80, 2), (0x300000, 9), (0x1800000, 10), (0x400000, 12)])], z1e1, ze2), ([([(0x31f, 0), (0x20, 2), (0x1800, 9), (0x6000, 10), (0x400, 12)], [(0xc0, 1), (0x108000, 3), (0x18c0000, 5), (0x630000, 6)])], z1ed, za6), ([([(0xd035f, 0), (0x8020, 2), (0x1000, 8), (0x6800, 10), (0x400, 12)], [(0x20080, 2), (0x100000, 8), (0x1a00000, 10), (0x400000, 12)])], z214, zcb)]
def z41 := dagMoves z20b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2e0 : DagMovesOK z13 s118Goal 25 z41 := dagMovesOfCheck (by decide +kernel)
def zf := dagCheckNode z13 s118Goal zd7 (dagKnownCloses s118Goal z3c) 52 z5a z41 zad z289 z35b
def z4 (token : Nat) : Bool :=
  let s := rootState s118StockWords 9 token
  !dagAllowedRoot z54 s.2.1 || dagLocal z13 s118Goal zd7 (dagKnownCloses s118Goal z3c) s ||
  dagRef 52 z5a z41 zad 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z18a : treeBlock 0 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z117 : treeBlock 64 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ze1 : treeBlock 128 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ze6 : treeBlock 192 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zb4 : treeBlock 256 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zdb : treeBlock 320 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zf0 : treeBlock 384 64 z4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zac : treeBlock 448 64 z4 = true := by decide +kernel
theorem zb1 : treeBlock 0 512 z4 = true := (@treeBlock_merge 0 256 256 z4 (@treeBlock_merge 0 128 128 z4 (@treeBlock_merge 0 64 64 z4 z18a z117) (@treeBlock_merge 128 64 64 z4 ze1 ze6)) (@treeBlock_merge 256 128 128 z4 (@treeBlock_merge 256 64 64 z4 zb4 zdb) (@treeBlock_merge 384 64 64 z4 zf0 zac)))
theorem z31c : dagCheckRoots z13 s118Goal zd7 (dagKnownCloses s118Goal z3c) z54 (dagRef 52 z5a z41 zad 0) s118StockWords 9 = true := zb1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z28f : treeBlock 0 16 zf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z22d : treeBlock 16 16 zf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z23d : treeBlock 32 16 zf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z218 : treeBlock 48 4 zf = true := by decide +kernel
theorem z213 : treeBlock 0 52 zf = true := (@treeBlock_merge 0 32 20 zf (@treeBlock_merge 0 16 16 zf z28f z22d) (@treeBlock_merge 32 16 4 zf z23d z218))
theorem z275 : treeBlock 0 52 zf = true := z213
theorem z2dd : Known z3c := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z394) z21a) z2f0) z2f2) z2db) z2d7) z1d0) z30b) zb9) z2da
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2c8 : Lower z13 s118StockWords s118Goal 10 := by
  apply lowerDag _ _ _ _ z2e0 _ _ _ z2dd _ z31c z275
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s118StockWords; decide +kernel
  · decide +kernel
  · simp only [z3c, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def z1b : Nat := 0x1ffffff
abbrev s119Goal : Nat := sGoal &&& z1b
abbrev s119StockWords : List Nat := projectDAGStock z1b sBase [0, 1, 2, 3, 5, 6, 7, 8, 9, 4]
def z33 : List (Nat × List Nat × Nat × Nat) := [z3a3, z363]
def zae : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 10, 6, 16, 7, 13, 18, 22, 23, 0, 0, 15, 1, 11, 2, 12, 17, 3, 8, 4, 9, 14, 19], rfl⟩
def z296 : (Nat × Nat) := (0x0, 0)
def z50 := unpackWitnesses s119StockWords []
def zca : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def z236 : (Nat → Nat × Nat) := fun _ => (0,0)
def z38d := dagTraceTags z1b 0 (dagTagBases s119StockWords 0x0 0x0 0) 10 z236
def z5d := dagTrace z1b s119StockWords 10 z236
def z206 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def z48 := dagMoves z206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z315 : DagMovesOK z1b s119Goal 25 z48 := dagMovesOfCheck (by decide +kernel)
def z2f7 := dagCheckNode z1b s119Goal zae (dagKnownCloses s119Goal z33) 0 z5d z48 zca z296 z38d
def z0 (token : Nat) : Bool :=
  let s := rootState s119StockWords 10 token
  !dagAllowedRoot z50 s.2.1 || dagLocal z1b s119Goal zae (dagKnownCloses s119Goal z33) s ||
  dagRef 0 z5d z48 zca 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z199 : treeBlock 0 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z11c : treeBlock 64 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zdd : treeBlock 128 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem za8 : treeBlock 192 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zb3 : treeBlock 256 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ze3 : treeBlock 320 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zf6 : treeBlock 384 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zd4 : treeBlock 448 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zce : treeBlock 512 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zf1 : treeBlock 576 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zbf : treeBlock 640 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z100 : treeBlock 704 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zc6 : treeBlock 768 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zdf : treeBlock 832 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zee : treeBlock 896 64 z0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z10b : treeBlock 960 64 z0 = true := by decide +kernel
theorem z101 : treeBlock 0 1024 z0 = true := (@treeBlock_merge 0 512 512 z0 (@treeBlock_merge 0 256 256 z0 (@treeBlock_merge 0 128 128 z0 (@treeBlock_merge 0 64 64 z0 z199 z11c) (@treeBlock_merge 128 64 64 z0 zdd za8)) (@treeBlock_merge 256 128 128 z0 (@treeBlock_merge 256 64 64 z0 zb3 ze3) (@treeBlock_merge 384 64 64 z0 zf6 zd4))) (@treeBlock_merge 512 256 256 z0 (@treeBlock_merge 512 128 128 z0 (@treeBlock_merge 512 64 64 z0 zce zf1) (@treeBlock_merge 640 64 64 z0 zbf z100)) (@treeBlock_merge 768 128 128 z0 (@treeBlock_merge 768 64 64 z0 zc6 zdf) (@treeBlock_merge 896 64 64 z0 zee z10b))))
theorem z2ff : dagCheckRoots z1b s119Goal zae (dagKnownCloses s119Goal z33) z50 (dagRef 0 z5d z48 zca 0) s119StockWords 10 = true := z101
theorem z28c : treeBlock 0 0 z2f7 = true := rfl
theorem z2d0 : Known z33 := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) z2c8) z2e6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2cc : Lower z1b s119StockWords s119Goal 11 := by
  apply lowerDag _ _ _ _ z315 _ _ _ z2d0 _ z2ff z28c
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s119StockWords; decide +kernel
  · decide +kernel
  · simp only [z33, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.not, [15]⟩, ⟨.and, [5, 18]⟩, ⟨.or, [17, 19]⟩], 20⟩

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
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12920033 (5 * i.val + j.val)) C := by
  refine ⟨witnessCircuit, witnessFan, witnessReadsBack, by decide, ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C →
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12920033 (5 * i.val + j.val)) C →
    11 ≤ C.size := by
  intro C hfan _ hrep
  by_contra hlt
  have hle : C.size ≤ 10 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
  let raw : List (BitVec (5 * 5)) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec (5 * 5) := 0xc524e1
  let stock : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000]
  have checked : Lower (fullMask (5 * 5)) stock target.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) z2cc
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  exact promiseLower raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel)
    ⟨C, hfan, hle, hrep⟩

end PEqualNP.Outside.V_meta_123757__k11_aux

open PEqualNP.Outside.V_meta_123757__k11_aux in
theorem PEqualNP.Outside.V_meta_123757__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12920033 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12920033 (5 * i.val + j.val)) C →
  11 ≤ C.size) := by
  exact ⟨upper, lower⟩
