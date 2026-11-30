import Mathlib.Data.List.GetD
import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_100287.Checked29932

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




def c0b0Stock : List Nat := [34321, 229760, 264354, 2244616, 3932672, 4201487, 5312576, 8413296, 8921348]

def c0b0Maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Autos : ∀ f ∈ c0b0Maps, KWAuto 4095 c0b0Stock f := by simp [c0b0Maps]

def dictionary : Nat := 0xfc7e7fd97d7fd17c7fc87d7fc07c7fbe6baebe630cbe6278bc6bf6bc6af2bc6374bc6270bc2ba6bc2304ae69aeabe7fdabe79dabe1fcaae77daae71daa617caa610ca8270da3e7f9a3e1f8a260788c69f68c29a68be7f58be1f48ba79588e77588a7158861748821048468f283e7f183e1f08060707d1eef7d1e4f7d1ae27c1eaf7c1e0f559ef3551cef5518e2539fdf539dcf5397d15391c0519e5f519651511c4f511040441caf439f9f439d8f409e1f401d8f401c0f3f8fb33e4aaa3e42083c8eb33c0aa23c020026cebb2648aa23c79923c18822c619224008200609078fb3048eb30409a60408a20387910381e0038180008671008611000986000180000104000070000060

def emptyTable : (Nat × Nat × (Nat → List Nat)) := (0,0, fun _ => [])

def c0b0Memo (_ : Nat) := emptyTable

def levelsAt4 : (Nat × Nat × (Nat → List Nat)) := (2, 5, fun i => unpackKW dictionary 7 5 (unpack 0x5965326a87207ded8 35 (i - 0)))

def levelsAt5 : (Nat × Nat × (Nat → List Nat)) := (49, 6, fun i => unpackKW dictionary 7 6 (if i < 32 then unpack 0x164ce276f40593389dbcc164cb9c52dc5932ca5bd5164cb296f505902ca5e55163cfa464f450d388dfcc142ce23894050b2e8e255142cb29895450b2ca2255142cb23935450b2c8e3d50e40fad64f4390387decd0e40b1f7b5038b207db580e2081c7b6031d5eca9800c3cfaa64f430c50c193f0c2d4316efc30b50b9bbf0c2cfaa650830b2ca23d50c28e2b7f3030862fe6540c20831a1502912c71632041881f5af4086207ded8 42 (i - 0) else (unpack 0x99c40a994c265ce2054dc7132e711b71c40e22794069052c59361681141975059f48ca10016713b2913059c4eb5bc1165ce276f24597389dbc816594b68350596408a4d51658e296f2459638a5bc11658e27935459338a5bce 42 (i - 32))))

def levelsAt6 : (Nat × Nat × (Nat → List Nat)) := (399, 7, fun i => unpackKW dictionary 7 7 (if i < 32 then unpack 0xc2081656fab861040b2b7d5830820595beaa184102cadf540c2079c54c9e861034e237f3030816a18377e1840b46c5bbf0c205a35cddf86102d1ab893830816715c49c1840b38a99420c2059c4712806102cba3895c308165d1c4aa1840b2ca22570c205965112a86102cb238f5428d2258e2264145912c712320a1889638a99050c40b1c58c820638bd953000c30b50c193f0418816387de820c2c81f5ad81061040e2d7a043103eb593d021881c3ef66810c40b1f7b500861640fb6b0043082071ed8 49 (i - 0) else (if i < 64 then unpack 0xc2881c56ca606142ce2b7f2c30a16711bf981849038f66800c2481c5ac9e86108d5bd7f4430846adebf9a184225cfe6540c20e3164fe60610717bf995030838adfcc001841c56f5fd10c20e2b7afe6861070f2a7f303082ec5b3fa81841746fe6540c20b2b7afeb0610595bd7f503082c8d5be881841646adf3f0c20b2146fa20610590a37cfc3082c715be881841638adf3f0c2089c56ca60610418b69f5030820c594ca81841044ba8540c2081c62ca8061040e2fa150308205d8b7a8184102e8e854 49 (i - 32) else (if i < 96 then unpack 0xc2cb1c50f9f861658e286f1c30b2c71347aa1859452c19360c2c91c50de7061648b286f5430b2459437a81859150c59360c2c8a860c9e8616414b164d830b20a58327a1859050c59370c2c82860ddf06164143064f830b20a17326e1859050b5bbe0c2c8285ac9f061640e28773830b205d437ac185902ea1bd40c2c81650eea86163cfaa64d830b1e7d1327a1851c5eca6530c28e2a7f300061471532994c30a38a994a981851c4289fcc0c28c9c56c9e86145ce2b6cfc30a2c715bd7e1851038c594c 49 (i - 64) else (if i < 128 then unpack 0xc2cfa85ade206167d42d6efc30b3e996b77e1859f44ca1000c2cfa25cddf86167d0a2893830b38997377e1859c3eaa24e0c2ce1f4512806165d4367f5830b2ea1b3fa81859746a1bbf0c2cb9f4512a86165ce286efc30b2ca225700185965112a800c2cb287afeb06165943d7f5030b2ca1b40a81859650adbc40c2cb2856ddf861659328895430b2c8d43e881859646a1f3f0c2cb2150de20616590a86efc30b2c7d544aa185963ea22550c2cb1f4d12a861658fa28f5430b2c75232941859638a1f44 49 (i - 96) else (if i < 160 then unpack 0xc44b1d54c9e86208152d64f43103ebd94ca81881f58b593d0c40faa64f6c06207d52d6ef83103ea96b27c1881d5eca6000c40e205eca606207102a6530310387d7b2a0188164299f550c40b214cfaa061a58ea2652830d20a18b26c1869050c193d0c30fa25ac9f8618591a864fc30c20a183200185a862c9b3f0c2d4306f1000616a18377e0030b50c193d7e185a85cc9b3f0c2d42d6f1000616a16b77e0030b50b593d7e185a856d9fcd0c2d3285addf86168d43d7f3430b3ea96b7881859f54b5bbf 49 (i - 128) else (if i < 192 then unpack 0x1034f2144fe5881a592ab6cfc40d20958b26c206903889cd0103481646e5f0816712328b3040b389194200205973891bc6102c89c48de8081644e246f3040b1e712327a2050b2c8e2550e40b1c3ec9e871640fad64d838b2070fb69a1c5902c7db540e2081c7b340071040e2d64f43882058e3da81c40b2071b580c7d52d64f5f86387d7b27f3031c3ea9ebf9a18b9d44ca9800c58faa7afea062c755329400316388533e8818b1c4299f3f0c58e1f54fa2062c70faa7cfc3113ea96b27a1889c3ea994c 49 (i - 160) else (if i < 224 then unpack 0x142c99c44de80a164ce226f3050b265ce236e285932c8dbd5142c99646dea0a1648e236f3850b24591b7aa2859138a9bce142c89c44de80a1644b236ef850b208d6b77c2859038a9cce142c81c52de70a1640e286f3850b20713b7a028590389dbcc142c81c46f270a1640e23773850b20711b7a0285903889e50142c81c44e680a1640ba36f5450b205ce296e285902ca5bd5142c81652dea0a1640b286f5450b2059437a8285902c8de55142c81646eea8a1634e237f2c50b1a591b7882089c3ca994c 49 (i - 192) else (if i < 256 then unpack 0x142cb9c4ede20a165ce276f0c50b2e711b78828597388a255142cb9c44de48a165ce226f2050b2e711378c2859652d9fd4142cb286cfea0a16591c4aa0050b2c8dbc6002859646da0d4142cb2146de20a1659022895450b2c7d144aa2859638a9bc6142cb1c52de20a1658e296efc50b2c714378828596389e255142cb1c4d12a8a1658e237d1050b2c711b79228596388dbc7142cb1c46de08a1658e22935450b2c71147aa28594389dbce142ca1c44f270a164ce236f3850b267114eaa28593388a754 49 (i - 224) else (if i < 288 then unpack 0x1438e22650e60a1c5ce226f1050e2e7113786287103889bd0143881c44de60a1c40b9c46dc50d3889fcc002869c44ca6531434e22653290a1a71132953050d3889943982869a388d9361434b9c46d9f8a1a5ce226f1050d2c711bd7e28694388d94b143482362c9b0a1a40e23653050d2071137a0286903889bcc142d1ad6f1000a168113f975050b40896b77e2859c4eca54c142ce27650e60a16713ad6efc50b388e24e002859c4512800142ce22832ea0a1671132913050b38896b7822859c428a24e 49 (i - 256) else (if i < 320 then unpack 0x1640b1c52d1b8b2058e27795458f3e91936002c716389dbc41638996388db8b1c40e22793858d2c713b7882c69052c193614717b2994c00a38a994ca60051c54ca54c0028d9c44ca653146ce22650e60a3071132994c51838899439828c1a388d936144ce2a653000a26715327b3051338a96b27a2899c428994c144cb9c54dc00a265ce2144dc5112c715377c2882054b593d1440e205eca60a207102a653051030711b2982881738815371440b2144faa8a1c71132994c50e388994ca42871c44ca54c 49 (i - 288) else (if i < 352 then unpack 0x164ce2054ca58b26710226f3859338811329c2c99c408994c164cb9c52c9b0b265ce276e005932e713b66e2c9973881137164cb2964daa0b26590226f545932c81137a82c99638a5b80164cb1c52c9e8b2658e2964dc5932c713b7aa2c996389dbd4164cb1c4eddf0b2658e276ef45932c710a76e2c99638815371644fa45cc9b0b227d22d64f45912c752327a2c896389dbbe1641022692ea0b20713b27530590389d6b46e2c817389dbbc1640b9c4eddd0b20594b46d505902c8113caa2c81638a5bbc 49 (i - 320) else (if i < 384 then unpack 0x1c40b1c44f1f0d22591a864f469040897326c34820428994b1a40ba352c9b0d20594ab64d86902c713397c2ce27652258016713ad64da08b3881132832c597389d936902cb2044da0d41658e2964da08b2c713b79200596389dbc8002cb1c4ede3001658e276f0400b2c713b68350596389d93d902cb1c4089bc91658e2044de08b2858e276ef0593408994ba82c99c52c9b4d164ce276f3800b26713b79600593389d93d982c99c4ec9ecb164ce2764da60b26713ae64d8593389d6b27a2c99c4eb5937 49 (i - 352) else (unpack 0x132e7102a64d899638853b27a4cb1c40a993d2258e1f58c9e90368112e64d881840897326c40ba044d1b541c4cb9c46c9b0e265ce226e0071040897326c38820428994b1c40e2264ea60e205ce226ef07102e7113774388164085137 49 (i - 384)))))))))))))))

def levelsAt7 : (Nat × Nat × (Nat → List Nat)) := (1028, 8, fun i => unpackKW dictionary 7 8 (if i < 32 then unpack 0xc205902c8df540c205902c8ddd50c205902c8dcbe0c2058f38a99360c2058f388993d0c2058d388dfcb0c2058d2c8dbc40a1881638a99000a186902c711320a185912c711320a185902c71232082c896389193d0818b9c44ca9800818b1c54ca500081889638a993d081881c5eca6000818696388994a0818596389194a061859f44b593f061859646a193f061859050c190004185902c70fb604184102c71e80041840b20716b60218816387d93d02185903eb59360218590387db4d02185902c7db54021841038f6680021841038b593d02184102c71ed4021840b2071b58 56 (i - 0) else (if i < 64 then unpack 0xc20590473aa800c20590473aa000c2059046c59370c2059046c1bbe0c2059046c193e0c2059046b99370c2059046b5bbe0c2059046b593e0c2059046adbce0c2059038adbce0c2059038a9cce0c2059038a1bce0c205903891bd00c205903891bcc0c20590388ddce0c20590388dbd00c205903889cd00c205902e8dbd70c205902e8dbd60c205902e8dbd50c205902e8dbd40c205902cadbd70c205902cadbd60c205902cadbd50c205902cadbd40c205902ca1bd70c205902ca1bd60c205902ca1bd50c205902ca1bd40c205902c8df570c205902c8df560c205902c8df55 56 (i - 32) else (if i < 96 then unpack 0xc20596428dbc40c20596428dbbf0c205963e8a2550c2059638adbc40c2059638adbbf0c2059638aa2550c2059638a9bc60c2059638a1bc40c2059638a1bbf0c20596389a2550c205963895ebf0c20596388df440c20596388df3f0c20596388dbc70c20596388a3d50c205944ac19360c205943891bcb0c20592388dbce0c205922c8dbd50c205922c8dbd40c2059146c59360c2059146c193d0c2059138ad94b0c2059138a9bce0c2059138a9bcb0c20591388d94c0c205913889bd00c205913889bcc0c205912c8dbbe0c2059050c19370c205904ac59360c205904ac193d 56 (i - 64) else (if i < 128 then unpack 0xc2059c44b9bbf0c2059c428a24e0c2059c3ca9fcb0c2059c3c89fcc0c2059746de2000c2059746ddf800c2059746d9fd60c2059746d9fd40c205973895b3f0c205973891bc40c20597388dbc40c20597388dbbf0c20597388a2550c205973889bc60c2059656d9fd60c2059656d9fd40c2059650d9fd60c2059650d9fd40c205964aadb3f0c205964712b800c205964712a800c2059646fa2000c2059646f9f800c2059646f5fd60c2059646f5fd40c2059646de3000c2059646da0540c2059646adbc40c2059646adbbf0c2059646a1bc40c2059646a1bbf0c205964695ebf 56 (i - 96) else (if i < 160 then unpack 0xc205a362c9b3f0c205a360f5f800c205a360de2000c205a360ddf800c205a360c9ebf0c205a35cc9b3f0c205a35ade2000c205a35addf800c205a35ac9ebf0c205a356d9fd10c205a356d9fcd0c2059f44b5bbf0c2059e4289fcb0c2059c56fe5800c2059c56d9fd10c2059c56d9fcd0c2059c55127000c2059c54ca2cb0c2059c54b5bc40c2059c54b5bbf0c2059c4cb5bbf0c2059c48ca54c0c2059c48ca1cc0c2059c47127000c2059c46fe6000c2059c46f5fd10c2059c46f5fcd0c2059c46da0510c2059c46d9fcf0c2059c45128000c2059c44ca2cc0c2059c44ca100 56 (i - 128) else (if i < 192 then unpack 0xc208164289f550c208164289f540c2081638adbbe0c2081638ad93e0c2081638a9f550c2081638a9f540c2069c44fe6000c2069c44ca6530c2069c44ca6520c2069c44ca54c0c2069c44ca1cc0c2069c4289fcb0c2069a388d9360c20699388d93d0c20697388db3f0c206973889bc40c2069646f5f800c2069646adb3f0c20696388debf0c2069446c19360c20694388d94b0c2069046c59360c2069046c193d0c20690388d94c0c206903889bd00c206903889bcc0c206902c8dbbe0c205a860c9b3f0c205a389380000c205a37f2ea000c205a37afe8800c205a37afe680 56 (i - 160) else (if i < 224 then unpack 0xc2081c5eda7d40c2081c5eca8000c2081c5eca6540c2081c58b593d0c2081c56ca6000c2081c56c9ecd0c2081c54c9ed80c2081c54b5bbe0c2081c54b593e0c2081c48b994c0c2081c44b99500c2081c3cbd94c0c2081c3ca994c0c20818388d94c0c2081762c9b540c2081746dea000c2081746da7d40c2081746ca6540c2081744b9bd40c2081738c59370c2081738bdbd40c2081738adb800c20817388d9500c20817388a8540c2081656d5b560c2081656d5b540c2081656c9ed60c2081656c9ed40c2081646adbbe0c2081646ad93e0c20816428dbbe0c20816428d93e 56 (i - 192) else (if i < 256 then unpack 0xc20b1c58f5f800c20b1c56f5f800c20b1c56d5b3f0c20b1c56c9ebf0c20b1c54fa2000c20b1c54f9f800c20b1c54f5fd40c20b1c4291ebf0c20b1c4289f440c20b1c4289f3f0c20b1c3ca9ebf0c20a2356c9b4d0c20a1c56ca5800c20a1c54de7000c20a1c54de5800c2089c54ca6000c2089c54ca5cc0c2089c54c9ecc0c2089c54c9ecb0c2089c54b593d0c2089c428994c0c2089738ad9360c2089646ad93d0c2089638ad93d0c2089638a9bbe0c2089638a9bbd0c2082356c9ecd0c208225cda7d40c208225cca6540c2081e54b593d0c2081c62ca6000c2081c62c9b4f 56 (i - 224) else (if i < 288 then unpack 0xc20e2a65329800c20e2a652e9800c20e2a652a6000c20e2a652a5800c20e2a5af5f800c20e2a5ac9ebf0c20e225cc9fcc0c20e2144fe6000c20e2144f5fd10c20e2144f5fcd0c20d1c62c9b000c20d1c48b99360c20c9c56c9e800c20c9c3ca993d0c20c1c44ca6530c20c1c44ca1cc0c20c1a388d9360c20ba36cfea000c20ba25cd9fd40c20b9c62c9b3f0c20b9c5ed9fd40c20b9c56d9f800c20b9c46c9fcc0c20b9c44fe6540c20b9c3ca9b3f0c20b9a46c9b540c20b2356f5f800c20b2356d5b3f0c20b2356c9ebf0c20b2146d5b3f0c20b2146c9ebf0c20b2144f5fd4 56 (i - 256) else (if i < 320 then unpack 0xc2859c44ca1cc0c2859c4289fcb0c2859a388d9360c2859938ad9360c28599388d93d0c28597388db3f0c285973889bc40c2859646de2000c2859638adb3f0c2859638a9bc40c28596388debf0c2859446c19360c28594388d94b0c285943889bcb0c2859046c59360c2859046c193d0c2859038ad94b0c2859038a9bce0c2859038a9bcb0c28590388d94c0c285903889bd00c285903889bcc0c285902c8dbbe0c2481638c9e800c2459038da6800c2459038b59360c20e2f65329800c20e2f64fe6000c20e2f64da9800c20e2a7f300000c20e2a7afe8800c20e2a7afe680 56 (i - 288) else (if i < 352 then unpack 0xc28b9c4289b3f0c28b9a388d9360c28b1c54f5f800c28b1c54c9eca0c28b1c4289ebf0c28a1c428994b0c28a1746c9b000c28a1646ad9360c2881c5eca6000c2881c5ec9b4c0c2881c54ca6000c2881c54ca5cc0c2881c54c9ecc0c2881c54c9ecb0c2881c54b593d0c2881c44b994c0c2881c428994c0c2881738c59360c2881738ad9360c28817388d94c0c2881646ad93d0c2881638ad93d0c2881638a9bbe0c2881638a9bbd0c2859c54fe5800c2859c54ca5d20c2859c54ca1cb0c2859c46fe5800c2859c44fe6000c2859c44ca6530c2859c44ca6520c2859c44ca54c 56 (i - 320) else (if i < 384 then unpack 0xc2c81646a193e0c2c81642a1b800c2c81642a19370c2c8164299bd50c2c8164299bd40c2c8163ea9bd50c2c8163ea9bd40c2c8163ea1bd50c2c8163ea1bd40c2c8163e99bd50c2c8163e99bd40c2c8163e89dd50c2c8163a9193d0c2c81638a1bbe0c2c81638a1bbb0c2c81638a193e0c2c816389dbbe0c2c8163899f550c2c8163899f540c2c8163899dd50c2c8163899cbe0c2c79f44c9b000c2c6963899bc40c2c69050c19360c28d1c44b99360c28d1c42899360c28c9c54c9e800c28c9c428993d0c28b9c5ec9b430c28b9c54d9f800c28b9c44ca6530c28b9c44ca1cc 56 (i - 352) else (if i < 416 then unpack 0xc2c81c4cb99370c2c81c4cb5bbe0c2c81c4cb593e0c2c81c40a994b0c2c81c408994c0c2c81c3ea9bce0c2c81c3ea1bce0c2c81c3e99bce0c2c81c3e89dce0c2c81c3e89bd00c2c81750c9b560c2c81750c9b540c2c81746a59360c2c81746a19370c2c8173e89bd50c2c8173e89bd40c2c81738a19370c2c8173899bd40c2c81652ad9360c2c81650deb800c2c81650deb000c2c81650dea800c2c81650dea000c2c81650cdb540c2c81650c9ed60c2c81650c9ed40c2c81650adb800c2c81650ad9370c2c8164ca1bd50c2c8164ca1bd40c2c81646a593d0c2c81646a1bbe 56 (i - 384) else (if i < 448 then unpack 0xc2c82860dc0000c2c82860c9e800c2c82860c9b800c2c82860c9ab60c2c8285cc9b000c2c8285adc0000c2c8285ac9e800c2c8285ac9b800c2c8285ac9ab60c2c82856c9b4d0c2c82650b59370c2c82350c9ecd0c2c82054b59360c2c82044b99360c2c82044b593d0c2c820428994b0c2c81f58b59360c2c81f54c9b580c2c81f54b5b800c2c81f54b59370c2c81f50b5b800c2c81f50b59370c2c81f4cb59370c2c81f48b99360c2c81f48b593d0c2c81f44c9ed80c2c81f44b99370c2c81f44b5bbe0c2c81f44b593e0c2c81f4289bce0c2c81c50cdb4d0c2c81c4cee700 56 (i - 416) else (if i < 480 then unpack 0xc2ca2860c9b000c2ca2350c9b4d0c2ca2044b59360c2ca1f48b59360c2ca1c408994b0c2ca1646a59360c2c91c50c9b4d0c2c91c4cde7000c2c91c4cb59370c2c91c46da04d0c2c91c3e89bce0c2c91650c9b540c2c9163e89bd50c2c9163e89bd40c2c91638a1b800c2c91638a19370c2c9163899bd50c2c9163899bd40c2c8a860c9b000c2c89f54b59360c2c89f44b99360c2c89f44b593d0c2c89f428994b0c2c89c3ea994b0c2c89c3e8994c0c2c89746a19360c2c89650ad9360c2c89646a193d0c2c8963a8993d0c2c8963899bbe0c2c82960c9b000c2c82862c9b00 56 (i - 448) else (if i < 512 then unpack 0xc2cb1f4512a800c2cb1f44f5fd40c2cb1f44da0540c2cb1f4289bc40c2cb1f4289bbf0c2cb1d44ca5000c2cb1c50de2000c2cb1c50ddf800c2cb1c50d5b3f0c2cb1c50c9ebf0c2cb1c50c9b400c2cb1c4ede2000c2cb1c4d12a800c2cb1c4cfa2000c2cb1c4cf9f800c2cb1c4cf5fd40c2cb1c4cde3800c2cb1c4cde3000c2cb1c4cda0540c2cb1c4ca1bc40c2cb1c4ca1bbf0c2cb1c4299bc40c2cb1c4299bbf0c2cb1c3ea9bc40c2cb1c3ea9bbf0c2cb1c3ea1bc40c2cb1c3ea1bbf0c2cb1c3e99bc40c2cb1c3e99bbf0c2cb1c3e89f440c2cb1c3e89f3f0c2cb1c3e89bc7 56 (i - 480) else (if i < 544 then unpack 0xc2cfa25ac9ebf0c2cfa144d9fcd0c2ce2689380000c2ce265cc9b3f0c2ce265ade2000c2ce265addf800c2ce265ac9ebf0c2ce265ac9b400c2ce1f54d9fcd0c2ce1f45127000c2ce1f44f5fcd0c2ce1f44d9fcf0c2cba350c9b3f0c2cb9f44d9fd40c2cb9c50c9b3f0c2cb9c4cde2000c2cb9c4cddf800c2cb9c4cd9fd40c2cb9c3e89bc40c2cb9c3e89bbf0c2cb286cfeb000c2cb286cfea000c2cb2856c9b3f0c2cb2650d9fd40c2cb2350de2000c2cb2350ddf800c2cb2350d5b3f0c2cb2350c9ebf0c2cb2150c9b3f0c2cb1f54d9fd40c2cb1f50d9fd40c2cb1f4cd9fd4 56 (i - 512) else (if i < 576 then unpack 0xc40b214cc9ed40c40b1f54c9ed40c40b1d54c9e800c40b1c4299bbe0c40b1c429993e0c40b1c40a993d0c40b1c3eb193d0c40b1c3ea9bbe0c40b1c3ea993e0c3481f44b99360c3481f44b593d0c3481f428994b0c3481c3e8994c0c3481746a19360c3481650ad9360c3481646a193d0c348163a8993d0c348163899bbe0c30b1c3e8993f0c3081f44b59000c3081c3e8994d0c3081646a19000c2d43064d9f800c2d42d64d9f800c2d3285ac9b3f0c2d1a86cfe6800c2cfaa5ac9b3f0c2cfa85ac9b3f0c2cfa65ac9b3f0c2cfa25cc9b3f0c2cfa25ade2000c2cfa25addf80 56 (i - 544) else (if i < 608 then unpack 0xc5cd1c40899360c5cd1c3e919360c58e214cd5b3f0c58e214cc9ebf0c58e1f54d5b3f0c58e1f54c9ebf0c50faa5ac9b000c44b9f42899360c44b9c3ea99360c44b1c3ea993d0c40faa5ac9e800c40faa5ac9ab60c40e1f5eca6000c40e1f5ec9b4f0c40e1f54ca6000c40e1f54c9ecd0c40c1f44b99360c40c1c3e8994c0c40ba044b99360c40ba042899360c40b9f5ec9b540c40b9f48b99360c40b9f44ca6540c40b9f44b99370c40b9d44ca6000c40b9c40bd9360c40b9c40a99360c40b9c408994c0c40b9c3ebd9370c40b9c3e9194c0c40b9c3e899500c40b214cd5b54 56 (i - 576) else (if i < 640 then unpack 0x102c8974695936102c8973895936102c8973891b80102c8973891b37102c896469593d102c896389593d102c8963891bbe102c8963891bbd102c81c48c9c4c102c8173891bb9102c79c48c9b00102c69c3c89fcb102c6964695b3f102c6963891bc4102c6904ac1936102c6903889cce102c6902c8dbb9102859646d9fd41028596388dbc41028596388a2551028590388dbce10285902c8dbd510285902c8dbd40e2c816387d9360e2081638c9e800e2059038da6800e2059038b59360e205902c71b540c68e1f5ec9b000c5cfa25cc9b3f0c5ce1f5ec9b3f0c5ce1f44c9fcc 56 (i - 608) else (if i < 672 then unpack 0x142c6902c8db801044b9c3ca99361044b1c58c9e801044b1c429193d1044b1c3ca993d1040c1e44b99361034c9e42899361034b1e4289b3f1034897388d936103489646c9e801034896388d93d103481e44b9936103481e428994b103481c44c9c4c1034817469593610348173889bb910348164aad93610348163889cbe102ce246516580102cb9c48c9b45102cb1c48de300102cb1c48c9ec5102ca1c48c9c4b102c89c48de700102c89c48de580102c89c48c9ecc102c89c48c9ecb102c89c48c9b4c102c89c48b9936102c89c48b593d102c89c3ca994b102c89c3c8994c 56 (i - 640) else (if i < 704 then unpack 0x142c816389dbbe142c816389dbbd142c8163899bd5142c8163899bd4142c816388dbbe142c816388dbbc142c816388dbbb142c816388da37142c8163889f55142c8163889e55142c8163889e3e142c8163889dd5142c8163889cbe142c81638853b7142c8163881537142c71c44ca5d2142c71c44ca1cb142c7163889bc4142c7163889bc3142c7103889bce142c7103889bcb142c7102c711b7142c69c44fe580142c69c44ca5d2142c69c44ca1cb142c699388d936142c696388db3f142c6963889bc4142c69046c1936142c690388d94b142c6903889bce142c6903889bcb 56 (i - 672) else (if i < 736 then unpack 0x142c81c408994c142c81c3e89bce142c81738a5936142c817389db80142c817389db37142c817388db80142c8173889bd5142c8173889bbc142c8173889bba142c8173889bb9142c8173881137142c81652c9b54142c81650c9b54142c81646dea80142c81646dea00142c81646ddc80142c81646d1b54142c816428db80142c8164289bd5142c8164089bd5142c8164089bd4142c8164085137142c8163e89bd5142c8163e89bd4142c81638a9bb9142c81638a5b80142c81638a593d142c81638a5937142c81638a1b80142c81638a1937142c816389dbd5142c816389dbd4 56 (i - 704) else (if i < 768 then unpack 0x142c820428994b142c81f44b5937142c81c52c9b4d142c81c50c9b4d142c81c4ede700142c81c4ede580142c81c4ec9ecc142c81c4ec9ecb142c81c4ec9b4c142c81c4eb9936142c81c4eb593d142c81c4eb5937142c81c4cde700142c81c4cb5937142c81c46de700142c81c46d1b4d142c81c453aa80142c81c453aa00142c81c44f2700142c81c44ee700142c81c44e6700142c81c44de800142c81c44de600142c81c44d2700142c81c44d25d4142c81c44c9d4c142c81c44b5bbe142c81c44b5a37142c81c4289bce142c81c40a994b142c81c4089bce142c81c408994e 56 (i - 736) else (if i < 800 then unpack 0x142c99c428994b142c997388d936142c9973889b80142c9973889b37142c99646c9b54142c99638a9b80142c996388db80142c996388d93d142c996388d937142c9963889bd5142c9963889bd4142c9963889bbe142c9963889bbd142c9963885137142c91c46c9b4d142c91c44de700142c91646c9b54142c916388db80142c9163889bd5142c89c44de700142c89746c9b00142c8973889b80142c89646dc000142c89638a9b80142c8963889bbe142c8235cc9b00142c8235adc000142c82054b5936142c82044ca5d4142c82044b9936142c82044b593d142c82044b5937 56 (i - 768) else (if i < 832 then unpack 0x142cb1c44fa200142cb1c44de480142cb1c44de400142cb1c44de380142cb1c44de300142cb1c44de080142cb1c44da0d4142cb1c44c9ec8142cb1c4289bc4142cb1c4089bc4142cb1c4089bbf142cb1c3e89bc4142ca1c44de700142ca16389db80142ca163889bbc142c99c54ca580142c99c54b5936142c99c46ca580142c99c46c9b4d142c99c44de700142c99c44de580142c99c44da6d4142c99c44ca700142c99c44ca600142c99c44ca5d4142c99c44ca5cc142c99c44c9ecc142c99c44c9ecb142c99c44c9b4c142c99c44b9936142c99c44b593d142c99c44b5937 56 (i - 800) else (if i < 864 then unpack 0x142ce227f2ea00142ce226532980142ce226532900142ce22652a600142ce226522580142ce22650e600142ce226506580142ce225ade200142ce225addf80142ce225ac9b41142ce2044c9fcb142cb9c4ec9b43142cb9c44de200142cb9c44de180142cb9c44c9b48142cb236cfea00142cb2044d9fd4142cb1f44d9fd4142cb1c52c9b3f142cb1c50c9b3f142cb1c4ede200142cb1c4ede180142cb1c4eddf80142cb1c4ed9fd4142cb1c4ec9eca142cb1c4ec9ec3142cb1c4cde200142cb1c4cd9fd4142cb1c46de200142cb1c46ddf80142cb1c46c9b41142cb1c4512a80 56 (i - 832) else (if i < 896 then unpack 0x143881638851371434d1c44c9b001434b9c44d9f801434b9c44c9b431434b1c44f5f801434b1c44c9eca1434b1c44c9ec31434a1c44ca5801434a1c44b59361434a16388d936143481c44ca600143481c44ca5cc143481c44c9ecc143481c44c9ecb143481c44c9b4c143481c44b9936143481c44b593d143481c428994b143481746c9b001434817388d93614348173889b8014348173889b37143481646ad9361434816388d93d14348163889bbe14348163889bbd142d0225ac9b3f142cfa25ac9b3f142ce27650e580142ce275ac9b3f142ce265ac9b3f142ce228938000 56 (i - 864) else (if i < 928 then unpack 0x1440b9c54dc0001440b9c4eb99361440b9c44dea001440b9c44d1b801440b9c44d1b541440b9c4289b801440b9c40bd9361440b9c40a99361440b9c408994c1440b9c40899371440b9b388d9361440b98388d9361440b1c429d93d1440b1c4289bbe1440b1c40a993d1438b9c44c9b431438b1c44c9eca1438b1c44c9ec3143881c44ca600143881c44ca5cc143881c44c9ecc143881c44c9ecb143881c44c9b4c143881c44b9936143881c44b593d143881c428994b1438817388d93614388173889b8014388173889b371438816388d93d14388163889bbe14388163889bbd 56 (i - 896) else (if i < 960 then unpack 0x163489646a1936163482044b5936163481c408994b163481646a59361634816389db8016348163899bb91460d1c44c9b00145ce226532980145ce22650e600145cd9c44c9b43145cc1c44c9b431458e2a64f65001450b9c4ec9b00144cb9c54c9b00144cb9c4289936144cb1c54c9e80144cb1c428993d1440e2f65300001440e2a65300001440e2a64f66001440e2a5ac9e801440e225cca6001440e2144ca6001440d9c44ca6001440d9c44c9b4c1440d9c44b99361440c1c44ca6001440c1c44c9b4c1440c1c44b99361440ba044c9b541440ba044b99361440ba04289936 56 (i - 928) else (if i < 992 then unpack 0x164cb1c408993d164cb1c40899371644fa45ac9b001644b9c4ec9b001644b9c3e919361644b1f42919361644b1c4edc0001644b1c3eb19361644b1c3e9193d1640e2764ea5801640e275ac9a361640e2044c9a4b1640b9c4ec9b3a1640b2044d1b541640b1c52c9a361640b1c4edde001640b1c4eddd001640b1c4eddc801640b1c4ed1b801640b1c4ed1b541640b1c4ec9d3d1640b1c4089bbc1640b1c4089a371638996388d93616389963889b80163882044b5936163881c44c9d4b163881c408994b1638816389db8016388163889bbc16388163889bba16388163881137 56 (i - 960) else (if i < 1024 then unpack 0x1c40b9c4ec9b001c40b9c44c9b3a1c40b9c40899361c40b2042899361c40b1c44c9d3d1a44b9c3e899361a44b1c3e8993d1a40b9c4ec9b001a40b9c40899361a40b2042899361658e2764da4001658e2764da0801658e2044c9b41164ce27652c000164ce2764da680164ce2764da580164ce275ac9b00164ce2044ca580164ce2044c9b4d164cb9c4ec9b00164cb9c4089936164cb2044c9b54164cb1c52c9b00164cb1c4edc000164cb1c4ed9b80164cb1c4ec9e80164cb1c4ec9b80164cb1c4ec9b54164cb1c4ec9b3d164cb1c429d936164cb1c40a9936164cb1c4089b80 56 (i - 992) else (unpack 0x205ce2044c9a36205cd9c4089936205cc1c40899361c4cb9c44c9b00 56 (i - 1024)))))))))))))))))))))))))))))))))))

def levelsAt8 : (Nat × Nat × (Nat → List Nat)) := (951, 9, fun i => unpackKW dictionary 7 9 (if i < 32 then unpack 0xc205902c7113baa1840b2058e2272f8308163ce2264d8006102c69c44fe5800c2058d388994ba41840b1a71132872c3081634c9c46c9b06102c69646d9f800c2058d2c711b67e1840b1a58e226f10308163482360c9b06102c690388d94b0c2058d20711379c1840b1a40e226f2c308163481646dc0050c2c81638899000818817388994c00103102c715327a002061a40b1c44c9e840c2cb1c44ca50008185912c711327a1030b2058e2464f41861658e1f44c9f830c2c81f44b59000618590387d1329a0c30b20591a86400106102c81638d80010c2c816387d93602184102c7193d00043081640e369a00086102c81c5ac9b010c205902c71b54 63 (i - 0) else (if i < 64 then unpack 0xc205902c8d9b6a81840b20591b27c003081640b2364f6b06102c81646c9ed40c205902c8d5b7001840b20591ab64dc3081640b2350dc006102c81646a19370c205902c8d2b27a1840b20590a36e003081640b2146c9b86102c8164289bd50c205902c85137a81840b2058fa26f543081640b1f44dea06102c81638adb800c205902c715b26e1840b2058e2a6f543081640b1c54dea06102c81638a9bb90c205902c71437001840b2058e2864dc3081640b1c4cdea86102c8163899bd40c205902c712b27a1840b2058e246ef83081640b1c48dde86102c816388dbbe0c205902c711b7761840b2058e2364f83081640b1c44faa86102c8163889f54 63 (i - 32) else (if i < 96 then unpack 0xc2059038896b77c1840b207112d64f83081640e2144de706102c81c3e89bce0c205903879532961840b2070f2265303081640ba36e00006102c81746c9b800c205902e8d936ac1840b205d1b26d503081640ba34ac9b06102c81738959360c205902e71237001840b205ce246cdc3081640b9c46dc006102c817388d9370c205902e71137aa1840b205ce226f503081640b9c44ddc86102c81656c9b560c205902cad936a81840b20594326d583081640b2864daa06102c8164aad9360c205902c8dbd7001840b20591b7ac003081640b236f54006102c81646dea000c205902c8dbbe001840b20591b772003081640b236adab06102c81646d5b54 63 (i - 64) else (if i < 128 then unpack 0xc2059038ad9369a1840b20715379c003081640e2a6f2c006102c81c54c9c4b0c2059038a9936b01840b207152d6e003081640e2a5ac9b86102c81c50c9b4d0c205903899bce001840b207132d64dc3081640e246f38006102c81c48de5800c20590389193d981840b20712327b2c3081640e2464da606102c81c48b99360c2059038916b27a1840b20711b79c003081640e2366da686102c81c46ca7000c20590388d94c001840b20711b27b343081640e2364da786102c81c453aa800c20590388a754001840b207113b9c003081640e227338006102c81c44de8000c205903889bcc001840b20711327b603081640e2264e2606102c81c44b9937 63 (i - 96) else (if i < 160 then unpack 0xc205912c8d93d001840b22591ab64d83081644b1c56c9b06102c89638a9b800c205912c715366e1840b2258e2364f43081644b1c44ddf06102c8963889bbd0c2059050c1936001840b20958326c0030816411b79c00006102c8236d36a000c2059046ca5d4001840b208d93d9a0030816411b164d8006102c82360dc0000c2059046c193d001840b208d8326e0030816411b064d5b06102c8235cc9b000c2059046b5b80001840b208d6b27a0030816411ad64dc006102c8235ac9ab60c2059046ad9369a1840b207d12d64dc3081640f2a5ac9b06102c81e44b99360c205903c896b27a1840b20790a2652c3081640e2c5ac9b06102c81c56ca580 63 (i - 128) else (if i < 192 then unpack 0xc205942c8d936a81840b28591a564d83081650b1c4ac9b06102ca163891b370c20592388d9369a1840b24711379c003081648e225ac9b86102c91646c9b540c205922c711b7001840b2458e2364dc3081648b1c44dea86102c9163889bd40c2059146c1936001840b227153296003081644e2a64da586102c89c54b59360c20591388d94b001840b22711379c003081644e226f2c006102c89c44ca6000c20591388994b981840b22711327b303081644e2264f6586102c89c44c9b4c0c2059138897326c1840b227112d64f43081644e2144ca586102c89746c9b000c205912e711b26c1840b225ce226e003081644b9c44d9b86102c89646dc000 63 (i - 160) else (if i < 224 then unpack 0xc20596388d936801840b2c71144aa003081658e227d10006102cb1c44f9f800c205963889ebfa81840b2c711378e003081658e226f18006102cb1c44da0540c20596388993d8a1840b2c710a46cfc3081658e2144de206102cb1c4289bbf0c20596387d137881840b2c70fa26efc3081658e1e54d9f86102cb1c3c89ebf0c205952c8d936001840b288d9369a0030816511b064d8006102ca235ac9b000c205943c896b26c1840b28712326d2c3081650e245ac9b06102ca1c46ca5800c20594388d9369a1840b28711379c003081650e226f2c006102ca1c44c9c4b0c205943889936b01840b2870f22652c3081650b236e00006102ca1646c9b56 63 (i - 192) else (if i < 256 then unpack 0xc2059646adb3f001840b2c8d5b26cfc30816591a864d9f86102cb234ad9f800c20596428db3f001840b2c851b26cfc30816590a26cfea06102cb1f44d9fd40c205963c851367e1840b2c716367e003081658e2b6cfc006102cb1c56c9b3f0c2059638a9bc4001840b2c7153786003081658e2a6efc006102cb1c54d9fd40c2059638a99368a1840b2c714326cfc3081658e266f10006102cb1c4cddf800c205963899b3fa81840b2c712b67e003081658e247afc006102cb1c48de2000c20596389193d941840b2c712327b0c3081658e237afc006102cb1c46de2000c20596388dbbf001840b2c711b67f003081658e236ad9f86102cb1c46c9ebf 63 (i - 224) else (if i < 288 then unpack 0xc2059c44b593d7e1840b38896b26d0030816710a27f2c006102ce2144d9fd10c2059c4289b3f9a1840b387913f96003081668e2364d8006102cd1c3c899360c205993c851326c1840b32715b26c003081664e2364f4006102cc9c3ca99360c2059938791327a1840b2e8db3f0000308165d1b26cfc006102cb9c48d9f800c205973891936861840b2e711b67e00308165ce2364d9f86102cb9c44de2000c205973889bc3001840b2e711377e00308165ce226cfea06102cb9c44c9b450c2059738791367e1840b2c8debf000030816591b78800006102cb236efc0000c2059646d9fd6001840b2c8db3fa80030816591b56cfc006102cb2364f5f80 63 (i - 256) else (if i < 320 then unpack 0xc2059f44b59367e1840b38a9fcb000030816715367f44006102ce2a6cfe6800c2059c54ca5d2001840b38a99439600308167152d6cfc006102ce2a5ac9b3f0c2059c4cb59367e1840b3891943960030816711bf9600006102ce236cfe8800c2059c46d9fcd001840b388d93f960030816711449c00006102ce227f300000c2059c44fe5d4001840b3889ebfa200308167113d7f34006102ce226d028800c2059c44d9fcf001840b388994ca60030816711329948006102ce22652e9800c2059c44ca54c001840b388994a960030816711328b2c006102ce22650e6000c2059c44b99367e1840b38896bd7e00308167112d6f10006102ce225addf80 63 (i - 288) else (if i < 352 then unpack 0xc206973889b3f001840d2e711326d0c3081a58e227afc0061034b1c44c9eca0c20696388993d861840d2c710a26cfc3081a50e22652c0061034a1c44b59360c206942c8d936001840d2858e2364d83081a40e226530006103481c44ca5cc0c20690388993d981840d20711327b2c3081a40e2264da606103481c44b99360c2069038896b27a1840d20710a2652c3081a40ba364d80061034817388d9360c206902e71137001840d205ce226cdc3081a40b2364f4006103481646ad9360c206902c711b27a1840d2058e226ef83081a40b1c44dde86102d1b67f440000c205a36cfe680001840b46c1b3f0000308168d8326cfc006102d1ad64d9f80 63 (i - 320) else (if i < 384 then unpack 0xc20817388d9369e184102e71137a800308205ce226d3ea061040b9c44ca8000c20817388994ca8184102e7112e64dc308205ce2144dc0061040b9c3cbd9360c2081738795326c184102e70f226530308205cc1c46c9b061040b2356c9e800c2081646ad9356c184102c851b27a0030820590a364d5b061040b2144d5b540c20816428993da8184102c716327a003082058e2b64f40061040b1c56c9ab60c2081638a9bbe00184102c715377a003082058e2a6adaa061040b1c54c9f000c2081638a993da8184102c710a464f43082058e2144ddf061040b1c428993e0c2081638795327a1840d34711326c003081a64e2264f40061034c9c4289936 63 (i - 352) else (if i < 416 then unpack 0xc2089638a99367a184112c710a264f430820717b298000061040e2f64da7800c2081c5ec9b4c001841038a994c0000308207153297300061040e2a64f66800c2081c54c9ecc001841038a993d9600308207152d64f40061040e2a5ac9ab60c2081c44b994c001841038897326d3c30820710a265300061040e2144c9ecd0c20818388994c001841030711326d303082060e225cc9b061040ba364daa000c2081744b9936a8184102e7912e64d8308205cf2144c9b061040b9c62c9b000c2081738bd93700184102e717b26d50308205ce2b64d80061040b9c54dc0000c20817389194c00184102e7122e64d8308205ce2365300061040b9c46c9b80 63 (i - 384) else (if i < 448 then unpack 0xc20b9c44c9b53001841738897326cfc3082e710a26cfc006105cd1c48c9b000c20b9a388d936001841734711326d503082e68e1e44c9b06105cc1c44c9b430c20b1c54f5f80001841638a9ab67e003082c715327b280061058e2a64f5f800c20b1c54c9b4a0018416388513d7e003082c710a26ad9f861058e2144c9ebf0c20a1c54ca580001841438a99369600308287152d64d80061050e2144ca5800c20a1c42899369a184142e8d9360000308285ce2464d80061050b2356c9b000c20a16428d93600184142c715b26c003082858e2a6e000061050b1c54d9b800c20a1638852326c184112e715326c00308225ce2144c9b061044b1c54c9e80 63 (i - 416) else (if i < 480 then unpack 0xc285903889936981850b207112e64d830a1640e225ac9e86142c81c428994b0c285902e8d936001850b205ce2364d830a1640b9c44dc006142c8173889b370c285902c8db80001850b20591b27a0030a1640b2356c9b06142c81638ad9360c285902c71537001850b2058e2a6cdc30a1640b1c46c9e86142c8163889bbe0c285902c711377a1848b2058e326c0030834717b26c000061068e225cc9b000c20d1c4289936001841938a993d000030832710a264f40061060d1c44c9b000c20b9c5ec9b43001841738bd9367e003082e715367e00006105ce2364d9f800c20b9c44d9fd40018417388994ca6003082e711328730006105ce2264fe600 63 (i - 448) else (if i < 512 then unpack 0xc2859a3889936001850b32715326c0030a1664e2364d8006142cc9c44c9e800c2859938851326c1850b2e711367e0030a165ce2264da186142cb1c54d9f800c2859638a9936861850b2c711b67e0030a1658e227afc006142cb1c44de2000c28596388993d941850b2c711327b0c30a1658e2144d9f86142ca1c44ca5800c285943889936961850b287112d64d830a1650b2364d8006142ca16388d9360c285942c711366e1850b208d8326c0030a1640e2a652c006142c81c54c9b4b0c2859038a96b26c1850b20711b2960030a1640e226f38006142c81c44de5800c28590388994c001850b2071132973030a1640e2264f6606142c81c44c9ecb 63 (i - 480) else (if i < 544 then unpack 0xc2c816387d6326c185902c70faa6e0030b2058e1f54c9b861640b1c3ea1b800c2c816387d4326e185902c70fa66e0030b2058e1f4cc9b861640b1c3e9193d0c2c816387d1377c185902c70fa26eec30b2058e1f44c9f06163481f44b59360c2c690387d132961858d20591a864d830b1a40b1c4cdc006145ce2264da1800c28b9a388993600185142e711326c0030a2858e2144c9b061440b9c5ec9b000c2881738a993600185102e711b26c0030a205ce2265300061440b9c44c9b4c0c2881738897326c185102e710a264d830a2058e2a64f40061440b1c54c9b3d0c2881638851327a1850b3889fcb000030a16711329748006142ce22650e580 63 (i - 512) else (if i < 576 then unpack 0xc2c8163ea9936a8185902c7d4326d5030b2058fa664daa061640b1f44dea800c2c8163e89bd400185902c7d1336d5030b2058fa264f6a061640b1f42919360c2c8163e8513700185902c7d0a264dc30b2058ea264f40061640b1c50dc0000c2c81638a193d00185902c714326e0030b2058e2864d5b061640b1c50c99b60c2c816389db8000185902c71337aa0030b2058e266f500061640b1c4cddf000c2c8163899bbb00185902c71337720030b2058e266adaa061640b1c4ccdb540c2c816389993e00185902c713327b5030b2058e2650dc0061640b1c4ca19370c2c816388533700185902c710a664dc30b2058e2054c9b061640b1c408993d 63 (i - 544) else (if i < 608 then unpack 0xc2c81c3ea994b0018590387d5326d3430b2070fa864da6861640e1f4cc9b4d0c2c81c3e89bce0018590387d1336d3430b2070fa265300061640e1f44c9ecd0c2c81c3e899369e185902e8d4326c0030b205cfa264daa061640b9c50c9b000c2c817389d93600185902e71337000030b205ce2664dc0061640b9c4cc9b540c2c81738811326c185902e70fa464d830b205ce1f44dc0061640b9c3e899370c2c81650c9b5600185902ca1936a80030b205942b64d80061640b2650c9b540c2c81646a593600185902c8d437000030b20591a864f40061640b2350c9b800c2c81646a19356c185902c854326c0030b20590a664daa061640b204289936 63 (i - 576) else (if i < 640 then unpack 0xc2c897387d1326c185912c8d4326c0030b2258fa144c9b061644b1c4cdc0000c2c896387d5326c185912c70fa264f430b20a18326c00006164142d64d80000c2c82650b5936001859046a19369a0030b208112d64d80061640faa5ac9b000c2c81f50b593600185903e996b26c0030b207d22d64d80061640fa264dac000c2c81f44b993600185903e896b7000030b207d12d64f40061640fa25ac9b800c2c81f44b59356c185903e85132960030b207d0a264da6861640e266f380000c2c81c4ccdb4d001859038997326c0030b207132d6e000061640e265ac9e800c2c81c4cb5937001859038996b26ad830b207132d64cdb061640e2044ca580 63 (i - 608) else (if i < 672 then unpack 0xc2cb1c3ea99367e18596387d4326cfc30b2c70fa664d9f861658e1f44de2000c2cb1c3e89bbf0018596387d1356cfc30b2c70fa264f5f861658e1f44c9b400c2ca1f44b59360018594387d132960030b2870fa264da6861650b2350c9b000c2ca163899b8000185942c7102264d830b2858e1f48c9b061648fa25ac9b000c2c91c4cc9b4d001859238996b26c0030b24711b26d340061648e226d026800c2c91c3e899369a185922c7d1326d5030b2458e2864d80061648b1c4cdc0000c2c916389993700185922c713326d5030b2458e2364da0061648b1c3e89b800c2c916387d1326e185913e896b26c0030b2270fa2652c0061644b9c4cc9b00 63 (i - 640) else (if i < 704 then unpack 0xc40b9c3ea99360018817387d2326c003102e70fa26530006205ce1f44c9b800c40b9c3e899369e188173070fa264d83102c710a664f40062058e214cc9ab60c40b1c3ea993d0018816387d5326ad830d205ce2664d80061a40b9c3e899360c348163e851326c186902c70fa264f430c2058e1f44c8006167d12d64d9f800c2ce265ac9b3f001859c3e89b3f9a0030b2e713326cfc006165ce1f44c9b3f0c2cb2350c9b3f00185963e89b3fa80030b2c7d0a264d9f861658e2864d9f800c2cb1c4cde20000185963899bbf000030b2c713367f500061658e266ad9f800c2cb1c4cc9ebf00185963899936800030b2c7132864d9f861658e214cc9b3f 63 (i - 672) else (if i < 736 then unpack 0x102c69938791326c2058d2c70f226cfc40b1a44b2364d80081634896388d936102c6903c896b26c2058d2071132712c40b1a40e1e44ca58816348164695936102c6902c71237002058d2058e226ee440a167112d64d9f88142cb1c46c9b3f10285963889bc4002050b2c711367f5040a1640e2364da688142c81c44de700102859038896b26e2050b20591b26d5040a1640b1c46dc008142c816388d93710285902c71137aa2050b2058e226f503881640b1c64d80062e70fa264d9f800c5cd1c3e899360018a17389993600003142c70faa64d8006205cfa264daa000c40b9f44b993600188173e851326c003102e7102264d8006205ce1f5ec9b00 63 (i - 704) else (if i < 768 then unpack 0x142c6902c71137002858d2058e226cdc4102e60e1e44c9b081a44b9c44c9b001034896388993d00206902e712326c0040d205ce2264d9c081a40b9c3c8993610348163c851326c206902c7113270f440b2c712326d140081654b1c48c9b00102ca16389193670205913891936960040b227122d64d80081644e1e44ca580102c897389193600205912e70f2264d840b22591a564d80081644b1c58c9b00102c896389593600205912c71237000040b2258e246cdc0081644b1c48c9e80102c89638919367a205912c710a464d840b2258e1e54c9b081644b1c3c8993d102c81c48c9c4b00205902e712326ce040b2058e246ee40081640b1c48c9c3d 63 (i - 736) else (if i < 800 then unpack 0x142c8163889bbe00285902c711377a0050b2058e226ef000a1640b1c44ddd80142c8163889bba00285902c71137720050b2058e2268dc00a1640b1c44d1b54142c816388993a7a285902c710a764d850b2058e2144dc00a1640b1c40a9936142c816388113700285902c7102264f450b2058e2044c9b8a1640b1c3e89b80142c816387d1326e2858e2c711326d0c50b1c40e22652c00a163881c44c9b4b142c71038896b26c2858e2058e2364d850b1c40b1c44dc00a16388163889b37142c6993889936002858d2c711367e0050b1a58e2264da18a163481c44ca580142c6903889936962858d207112d64d850b1a40b2364d800a1634816388d936 63 (i - 768) else (if i < 832 then unpack 0x142c81c408994b002859038811326d3450b2070fa264da68a1640b9c4ec9b00142c817388d93600285902e71137000050b205ce226cdc00a1640b9c44c9b3a142c81738811326c285902c8d936a80050b20590a364d800a1640b2044c9b54142c81640851326c285902c7d1326d5050b2058e2a6e0000a1640b1c52c9b00142c81638a193600285902c713b7000050b2058e276cdc00a1640b1c4ec9e80142c816389d93700285902c713b26d5050b2058e2764d9e8a1640b1c4cdc000142c816389993700285902c713326d5050b2058e236e0000a1640b1c46c9e80142c816388d93700285902c711b268d850b2058e226f5400a1640b1c44dea00 63 (i - 800) else (if i < 864 then unpack 0x142c8235ac9b00002859040896b26c0050b207d12d64d800a1640e2a652c000142c81c54b59360028590389d94b000050b20713b26d3400a1640e2764da580142c81c4eb5936002859038999369a0050b207132d64d800a1640e23652c000142c81c46c9b4d00285903889bce000050b2071137960000a1640e226d36a00142c81c44d1b4d0028590388994e000050b2071132980000a1640e22652ea00142c81c44ca5cc0028590388993d980050b20711327b2c00a1640e2264ea580142c81c44c9b4c00285903889934960050b207112e64d800a1640e225adc000142c81c44b593d002859038896b26e0050b207112d64d1b0a1640e2144ca580 63 (i - 832) else (if i < 896 then unpack 0x142cb1c44c9eca0028596388993d860050b2c711326d2000a1658e2264da080142cb1c40899367e28596387d1326cfc50b2871132960000a1650b1c4ec9b00142ca163889b800028593388994b000050b26711326d3400a164ce2264da580142c99c44b593600285932e711326c0050b2658e2a64d800a164cb1c46c9b00142c9963889b8000285932c711366e0050b2658e2264f400a164cb1c44c9b80142c9963889936a8285932c711326cf450b2658e2144c9b0a1648e2264da680142c91c44b593600285922c711b26c0050b2458e226e0000a1648b1c44c9b54142c897388993600285912c8d936000050b2258e2a64d800a1644b1c44dc000 63 (i - 864) else (if i < 928 then unpack 0x1440b9c44c9b540028817388993698005102e7113268d800a205ce225cc9b001440b9c4289936002881738811326c005102e6ce2264d800a205cc1c44c9b001440b1c54c9e80002881638851327a0050e205ce2264d800a1c40b1c44c9e80143881638899367a287102c710a264d850d2858e2264d800a1a40b9c44c9b001434816388993d00286902c711326cf450d2058e2144c9b0a16711329748000142ce22650e580002859c44c9fcb000050b38896b26cfc00a165ce2264da180142cb1c4ec9b430028596389d9367e0050b2c713326cfc00a1658e2364d9f80142cb1c44de20000285963889bc3000050b2c711377e0000a1658e226cfea00 63 (i - 896) else (unpack 0x2c996389d93600005932c7102264d800b2258e2764d80001644b1c3e91936002c816389d93674005902c713b268d800b2058e2044c9a3616389963889936002c7102c713b26c0058e2058e2264d9d0b1c40b1c40899361634896387d1326c2c6902c713b26c0058d2058e2044c9b0a2e711326d0c000145cd1c44c9b000028a17388993600005102e717b26c0000a205ce2a64d80001440b9c4ec9b000028817388d93600005102e71132980000a205ce2264dc000 63 (i - 928))))))))))))))))))))))))))))))))

def levelsAt9 : (Nat × Nat × (Nat → List Nat)) := (322, 10, fun i => unpackKW dictionary 7 10 (if i < 32 then unpack 0xc205902c711b266d83081640b1c44dea800c205902c71137a8003081640b1c44ddf000c205902c711377a003081640b1c44ddd800c205902c7113772003081640b1c44d5b540c205902c711336d503081640b1c44c9f000c205902c711327b503081640b1c44c9c3d0c205902c710a464d83081640b1c4289b800c205902c710a264dc3081640b1c3e89b800c205902c70fa264dc3081640b1c3ca99360c205902c70f2264f43081634c9c44c9b000c2058d2c711367e003081634b1c44c9b430c2058d20711329600308163481c44c9b4b0c2058d207112d64d8308163481646c9b000c2058d2058e2364d830816348163889b800c2058d2058e226cdc2061640b1c44c9e8006185902c70fa26400086102c81638c9b00 70 (i - 0) else (if i < 64 then unpack 0xc205902c8d93d00003081640b2364dc0000c205902c8d936ac003081640b2364daa000c205902c8d9356c003081640b2356c9b000c205902c8d4326c003081640b234ac9b000c205902c851b26c003081640b2144c9b540c205902c7d1326d503081640b1e42899360c205902c716326c003081640b1c56c9b000c205902c7153700003081640b1c54d9b800c205902c715326e003081640b1c54c9b540c205902c715326ce03081640b1c50c9b000c205902c7133700003081640b1c4cc9b800c205902c713326d503081640b1c4ac9b000c205902c7123700003081640b1c48d9b800c205902c712327a003081640b1c48c9b3d0c205902c711b700003081640b1c46c9e800c205902c711b26e003081640b1c46c9ab6 70 (i - 32) else (if i < 96 then unpack 0xc2059038899b69a003081640e2265380000c20590388994c00003081640e22652ea000c20590388994b98003081640e2264f66800c20590388993d98003081640e2264f65800c20590388993896003081640e2264dac000c2059038899369e003081640e2264da6000c2059038897326c003081640e225adc0000c2059038896b27a003081640e225ac9b800c2059038896b26ad83081640e225ac99b60c20590388513296003081640e2144c9b4d0c20590387d1326d343081640e1e44ca5800c205902e8d93600003081640b9c48c9b000c205902e711b26c003081640b9c44dc0000c205902e711366e003081640b9c44c9b800c205902e711326d503081640b9c44c9b380c205902e70f2264d83081640b236e00000 70 (i - 64) else (if i < 128 then unpack 0xc205922c711326e003081648b1c44c9b540c20591388994b00003081644e2264da5800c2059138896b26c003081644b9c44c9b000c205912c8d93600003081644b1c54c9b000c205912c711b26c003081644b1c44dc0000c205912c711366e003081644b1c44c9e800c205912c711326cf43081644b1c42899360c2059046c9b4d000030816411b064d80000c2059046b593600003081640fa25ac9b000c205903c896b26c003081640e2a652c0000c2059038a99369a003081640e2a64da5800c2059038a96b26c003081640e2664da6800c2059038996b26c003081640e2464da5800c2059038916b26c003081640e23652c0000c20590388d9369a003081640e226f380000c205903889bcb00003081640e226d36a00 70 (i - 96) else (if i < 160 then unpack 0xc205963889bc300003081658e226efc0000c205963889b3fa8003081658e226cfe0000c205963889ab67e003081658e2264f65000c20596388993d86003081658e2264f5f800c20596388993694003081658e2264da2800c20596388993680003081658e2144d9f800c2059638851326cfc3081658e1f44c9b3f0c2059638791367e003081654b1c44c9b000c20594388994b00003081650e2264da6800c20594388993696003081650e225ac9b000c205942c8d93600003081650b1c48c9b000c205942c711b26c003081650b1c44dc0000c205942c711366e003081650b1c44c9b540c205942c711326ce03081650b1c3c899360c2059238899369a003081648e225ac9b000c205922c711b26c003081648b1c44dc000 70 (i - 128) else (if i < 192 then unpack 0xc206902c711326cf43081a40b1c42899360c2059c44fe580000030816711367f440000c2059c44d9fcd0000308167113297480000c2059c44ca1cb000030816711327f2c0000c2059c44b5b3f0000308167112d64d9f800c2059a388993600003081664e2a64d80000c20599389193600003081664e2364d80000c20599388993d00003081664e2144c9b000c2059938791326c00308165ce226cfc0000c2059738899368600308165ce2264d9f800c2059646d9f80000030816591b26cfc0000c2059638a9b3f00003081658e2a64da1800c2059638a99367e003081658e2664d9f800c205963891b3f00003081658e2464da1800c20596388db3f00003081658e2364d9f800c205963889ebf00003081658e226f10000 70 (i - 160) else (if i < 224 then unpack 0xc285902c71137000030a1640b1c44d9b800c285902c711327a0030a1640b1c44c9b3d0c285902c710a264d83082e711326d0c0000c20b9c44c9b3f00003082e68e2264d80000c20a17388993600003082858e2a64d80000c20a1638851326c00308205ce2f64d80000c2081738a99360000308205ce2464d80000c20817388d9360000308205ce2265300000c2081738899370000308205ce2264daa000c2081738899369e00308205ce2264da6000c2081738897326c00308205ce2144c9b000c2081738791326c00308205cc1c44c9b000c2081638a993d00003082058e2a64d9e800c2081638a99356c003082058e2144c9e800c2081638851326ad83081a50b1c44c9b000c206902e711326c003081a40b1c44c9e80 70 (i - 192) else (if i < 256 then unpack 0xc2c8163899b80000030b2058e2664f40000c2c8163899937000030b2058e2664daa000c2c81638999356c0030b2058e2664cdb000c2c81638994326c0030b2058e214cc9b000c2c81638811326c0030b2058e1f54c9b000c2c816387d4326c0030b2058e1f4cc9b000c2c816387d2326c0030b2058e1f44dc0000c2c816387d1327a0030b2058e1f44c9b800c2c816387d1326ad830b2058e1f44c99b60c2c6902c713326c0030b1a40b1c3e899360c288173889936000030a1664e2264d80000c285963889b3f000030a1658e2264da1800c285942c711326c0030a1640e22652c0000c285903889936960030a1640e225ac9b000c285902e711326c0030a1640b2364d80000c285902c715326c0030a1640b1c46c9b00 70 (i - 224) else (if i < 288 then unpack 0x102c6902c711326ce040b1a40b1c3c89936102859638899367e0040a1640e2264da680102859038896b26c0040a1640b1c46c9b0010285902c71137000040a1640b1c44c9b8010285902c711326d503102e70fa264d80000c2cb1c4cc9b3f000030b2c70fa264d9f800c2ca163899936000030b2858e1f44c9b000c2c91c44c9b4d000030b2458e2664d80000c2c916388d936000030b2458e2264da0000c2c916387d1326c0030b2258e2664d80000c2c896387d1326c0030b207d12d64d80000c2c81c4cb5936000030b2070fa2652c0000c2c81c3e899369a0030b205ce2664d80000c2c817387d1326c0030b20591a864d80000c2c8163e89936a80030b2058fa144c9b000c2c81638a1936000030b2058e2764d8000 70 (i - 256) else (if i < 320 then unpack 0x142cb1c44c9b3f000050b2858e2264d8000142c9963889936000050b2458e2264d8000142c8963889936000050b20711329600000142c81c44c9b4d000050b20711326d2c000142c81c44b5936000050b205ce2264d8000142c81638a9936000050b2058e2764d8000142c8163899936000050b2058e2364d8000142c8163889b80000050b2058e226cdc000142c816388993d000050b2058e2264dc000142c8163889936a80050b2058e2264d9e80142c8163889936740050b2058e2264d1b00142c81638851326c0050b2058e2044c9b00142c816387d1326c0050b1c40b1c44c9b00142c6902c711326c0040b2258e2464d8000102c89638791326c0040b2058e2464d9c00102c6912c711326c0040b1a40b1c48c9b00 70 (i - 288) else (unpack 0x1440b9c44c9b00000050b2c711326d0c000 70 (i - 320)))))))))))))

def levelsAt10 : (Nat × Nat × (Nat → List Nat)) := (37, 10, fun i => unpackKW dictionary 7 10 (if i < 32 then unpack 0xc285902c711326c00308205ce2264d80000c20599388993600003081658e226cfc0000c20596388993686003081658e2264d9f800c205942c711326c003081648b1c44c9b000c205912c711326c003081640e22652c0000c2059038899369a003081640e2264da5800c2059038896b26c003081640b9c44c9b000c205902c8d93600003081640b1c54c9b000c205902c713326c003081640b1c48c9b000c205902c711b26c003081640b1c44dc0000c205902c711366e003081640b1c44c9e800c205902c711326e003081640b1c44c9b540c205902c711326cf43081640b1c44c9b380c205902c711326ad83081640b1c44c99b60c205902c710a264d83081640b1c3e899360c205902c70f2264d830816348163889936 70 (i - 0) else (unpack 0x50b2058e2264d800010285902c711326c0030b2458e2264d80000c2c8163899936000030b2058e1f44c9b00 70 (i - 32))))

def levelsAt11 : (Nat × Nat × (Nat → List Nat)) := (1, 9, fun i => unpackKW dictionary 7 9 (unpack 0x6102c8163889936 63 (i - 0)))

def c0b0Levels : Nat → (Nat × Nat × (Nat → List Nat))
  | 4 => levelsAt4
  | 5 => levelsAt5
  | 6 => levelsAt6
  | 7 => levelsAt7
  | 8 => levelsAt8
  | 9 => levelsAt9
  | 10 => levelsAt10
  | 11 => levelsAt11
  | _ => emptyTable

def hintsAt5 (i token : Nat) : Nat :=
  kwHintFind 0x18a0002106340008418a000210334000840cd0002100340008400a00021093400004190000010640000040cd0000103280000400400001 2 (unpack 0xdddddddddddddcbbaaaaa99888887766543211111111111110 4 i) (unpack 0xdddddddddddddcbbaaaaa99888887766543211111111111110 4 (i+1)) token

def hintsAt6 (i token : Nat) : Nat :=
  kwHintFind 0x3d3005e1034c018040d3006010948001043d3005c1093501704190005a1064c0168418a00581063401604010405210c40014040cd005610c40013040d0005210628012840cd005610c400110418d004a106350108418a40461001101384004404c10629011040c7805010628012840d000521093401184190004810934011040cd00561062901004010403e1004100f04310003c10340014840d000501004c0180424d004010034018043d3003a1093500e84190803e1034201384190003c1034001304310003a10040017843100036103340128424d0038103400120424d00361094200e0419080401034201184007403a1094000d840d000441093400e040d000421093400d84193003e1064c00f04007005e1033000c840cd005610340014840d000501034c013840d3004c103340128424d0034103400120425000341034c011840d000441093400d040d00042103400150401040321002801704013005a100340160400780601002a0178400400601001001784010005a1001c0170418a40301064000c04190003010028016041900030100340158401000521004c014040d0402e1062900b840070056100280148400a00501004c01384013004c1094000b04190002e1093400b0400d004e1003401304010004a1031d00b0400d40261002900a8400a004a1093400a8401000481093400a04250002a1004c0118401300441094000a0424d002a100400108424d00281064000b84250002610034011842500024100340110424d0026100340108400a0048109340090400d00401003400f8400d003c1004000e84004005c106400098400d00381003400d8419000241001c01004007003e1001c00f04190002e1001001684190002c1001c00e84190002a1004000d0400700381001c00d841900028106400098400d003410640009040d30030100280160400700541002800c8401000241003400a04250001e106400080418a002210c40007040d300221094c007040d000201094c007040d0001e10941006840ca802010c40006840ca00221094c006840cd001e10640006840cd001c10328006040cc00161093c0008424c0000103400060400a00581062800504190801410c40004840ca401210c40004040ca4010103290038400a0054106280040418a0010106280048418a0010106340048418a00101093400304250000c1093400304190000c100100160419000121064000404190000c1064c003840d30016103340058400d0032106290028424d000a1064000284190000a1064000284193000a10634002840070030106280020418d00081062800204004400a106340020418a000810c40001843100006106340020424d0006109400018424d0006109400018424d00061032800584004003010328004840ca00101032800384004002e1001000b040d0000c1001000a040cd000c10010009040d0000410340001040d000041031c0010400700181001c0050424d00021064c0008418d000210c400000400400221094c0000400400201094c00004004001e1064000004004001c1063400004004001a1 4 (unpack 0x84c1e0f0682c160b058240e070381c0a050280c060301803fdfefe7ebf1f4f87b3cde4f2783bddcec75badd4ea7439dcee772b95cae471b89c4e170375b6d96bb55a8d06833998cb6532592c86431d8ec76331588c3613057ebd5e2e970b85bad96cb55aad56ab55aad56ab55a2d168b459acd66b359ac964b158ac562b158ac562b0582bd5cae572b95cae56ab558ac55aa954aa552a552a95429d4ca55228d44a250a813c9d4e26d369a4d25d2e964b251269348a411e8d4622d128843a11068341a09048240a00fc7c3d9ecf47a3d1e8f47a3c9e4f0773b9dcec753a9d0e670379b8dc6c359a8d46a351a8d269349a4d068341a0ce6531180bc5c2d160ac542a150a8532994ca6532994ca45229148a45128140a04f2793c9e4f2793c9c4e27134984b259289449249209048241209048241209046229148844221108843219088442211088442209048241209008040200fc7e3f1f8f87a3d1e8f0783c1e0ec763a1d0e872391c8e472391c0d86834198cc6632190c46030178b8582c160b0582b150a45028140a04e26130984c26130984c26130944622108803e1e0f0783c1e0e870381b0d06834190c0602e170a84c24110803c1c0d0602c1408030100400 9 i) (unpack 0x84c1e0f0682c160b058240e070381c0a050280c060301803fdfefe7ebf1f4f87b3cde4f2783bddcec75badd4ea7439dcee772b95cae471b89c4e170375b6d96bb55a8d06833998cb6532592c86431d8ec76331588c3613057ebd5e2e970b85bad96cb55aad56ab55aad56ab55a2d168b459acd66b359ac964b158ac562b158ac562b0582bd5cae572b95cae56ab558ac55aa954aa552a552a95429d4ca55228d44a250a813c9d4e26d369a4d25d2e964b251269348a411e8d4622d128843a11068341a09048240a00fc7c3d9ecf47a3d1e8f47a3c9e4f0773b9dcec753a9d0e670379b8dc6c359a8d46a351a8d269349a4d068341a0ce6531180bc5c2d160ac542a150a8532994ca6532994ca45229148a45128140a04f2793c9e4f2793c9c4e27134984b259289449249209048241209048241209046229148844221108843219088442211088442209048241209008040200fc7e3f1f8f87a3d1e8f0783c1e0ec763a1d0e872391c8e472391c0d86834198cc6632190c46030178b8582c160b0582b150a45028140a04e26130984c26130984c26130944622108803e1e0f0783c1e0e870381b0d06834190c0602e170a84c24110803c1c0d0602c1408030100400 9 (i+1)) token

def hintsAt7 (i token : Nat) : Nat :=
  kwHintFind 0x1900310103280c5040ca031210f4c0c30424d430e10f4c0c0841930306106280c2844960300106580c20418d030a106580c184315001a100400c58418a02fa106580be0418d02fa10c400b8840d002f0100410b68400442ea10c400b78418d42dc106290b9840c782ee10f4c0b58424d02e6106400ba040d302ec106290b40431002cc103400bc0401342c6100410b2043d342c0103420bb8401342c2100350b1043d342ba106420b4840d082ec1004d0ae0400d42be112580ae8424d02d010f4e0ac843d302b4109350ad8419382c61062a0b1040d382ea112580ac0431002b6106580ae04010031c10f4c0aa8424d02ae1064c0b4840d002e810f4d0a9043d302a8109420ab8419082d0103420b98401342a61001d0ad84250c2a2109350aa0419082ce103420b904010c29e1002b0a68400742b4106400b3040d002e2100410a70400742b2109350a98419382ca1062a0b08400a831a109410a80424d42a41062a0b0040d002de10f4c0a80424d02ae103400b7043d3029c106580b18419302c81034c0b684496029a106340b104016031a112580a60419602be100580c604007031c10c400aa0425382ac1064e0af040d382d8100410a60400742b010c400a98419602b8100400c60431002a41094c0aa8419602ba1034c0b5840cc027a1004d0a50400d4296106280a58418d0296103420b804010c290100580c5843150018106280a5040100316103400bc04013428c10f580a2840d302ee106400a3840d302ec10f4c0a184193028c103580ba8424d02841064c0a3840d002e81001c0c4043d6027e109400a1040d302e61094109f0424d42801034c0b9040074288100110b5040d302e21001d0a1840d302e01093509f8418a828a103400b78424d0284103400b704196028c1034c0b68431002801094c0a0840d602d810c4009f840d302d61125809d8400a030e10c4109d8400a030c100400c2840160306100280c20419382781094c09d0401302fe100280c10400a0302100340c00401602fc100400be8400a02f81093409c0400d02f4100280bd8419382721004c0bc8424d42601032809b84004426810011099840d302661034c098840d0026a10f4c09584193025e1002a0c70449602541065809604193825c1064c0978418a825a1002a0c6041960258100400c6840d0826e1001f093840d0826c1001f09304004425e1034009a84004425c1001d09404004425a10011096040d382681034c0998400a031410935092840d382641034c0988400a0312100400c40400703141002b092040044256100280c4040044254106580938449602481065809304004031c1064009384196024a1031c09804004031a1094c09184196024c1062809404004031810f4c08e84193023e1064c09004193023e1064e0910419302421064c090043d302361064c08f840130306100280c28400a03081125808d04007030e10c4108d0425382381064e08f0401383041001c0c30425302361064c08e8401303021095808e0401302fe1095808d8400d03001093508a0424d42261064008c84193022a109350888419002321064c08b04193022a109350880425602201062808a0424d421c1064e08c0419002321064c08b84193022c10f4c08604193022a100280be8400a02f8109360878400d82f6109580870419302261062808a04253821a1064e089042530218109400878400d02f4109580870419302221095808684256021810f4c084840d3420e100400bc043d3020c100580bb8418a420a10341082040c7c200100350818400742141032809b04004424410011090840ca026a100290840400442401034d0810400a02f0100410810400a420e1001108f8418d42061001e0bb0418a02161004d0808400a420c1001d084843d30202100280bb8419002141004c0bb043d301fc1064c0838401602ea1094107e0424d41fa106400820401341f61003507f84004423c1004d07d0400d41fc1001108e843d301f41064c0810400d02ea1004107a0400a41f01093407c0419002141004c0ba0424d01ee10f4c0770425001f0100580b98425001ee109410760424d41de1031d07f8401302e41001209e040c741fc1004c0b88424d41dc1062a0830401302de1093407c0401302dc1064c08404193020e100580b68425041d6109350768424d01ee1094007b04190020a10628085840d041d410329079840c741fa1004d0748400d41de1004d0738400d41dc10f4c0738425001e8100340b98424d01ec1031d07e0401041cc100350760400a41e410935075041900208109410730424d41d21031d07d8400d02e41002a0b6040c741f4100340b88425041ca109350740424d01ea10335078040c741f2100340b80424d41ce1062a0808400d02de1002a0b58424d01e8106400818400d02dc100280ba041930204100340b68425001e61064c0800431001de1094c0790401602d810c400770418a0212100580b58431001da1094c0788401041c6100350720425381c81004e0b50425301c6100400b5040d3025e1002a0af840d6025a100340b40425041c210935071040d341be100340b38400a82bc1034d06f0400d02cc10f4c0700425041c01002a0ae840cd025e1032a0960400a82b810f4c070041900206100280b4840cd025c100340b28400d02c810f4c06f041930204100340b18400d02c4103340968400d02c21064c0808400d02c0103580960449601ba100400ad84004030e10c4106e8425381be1064e07d840d00256103360950401002b4100360ac04004030c1094c06f0419301f4100400ac843d301b61064007a0400d02ae103280958400d829810c4e06e0425381c41064e074840ca41ba100400aa040048276100400a98431301b61064c0738401002a410c4006e0425301c21064c0730401002a2100340ab0431001b61094c0700401002a0100340aa8425601be100400a78425601bc100400a7040ca02541004c0a68424d41b410c4e06c8425381b41064e0740431001b21064c072840d341ae1033506c0425381ae1064e07c8419081ea1034306b0425381b01064e078040d3825210c4006b0425601ae1034009484010029010642085840d0c1aa10358094041900214100400a38400702d2100100c2840cd02501064c0848400403081001c0b40424d41a61034d068840c741c81001c0b3840d341a01001c0b30419302101001c0b28400702c810f4c06804193020e1004c0a30400702c61001c0b10400702c21064c08304013028a1001c0b00424d41a410640082840d3419a100410678400d41a61001d0710400741c21001d0700424d419e1034d066040c741c61001209d0424d419c1034d065840cd41a810935066841900208100410660400d41a21001d06f840044238100350680400741bc1001108d841900206100280a3841930204100340a30400403061093406a841930202100340a2841930200103580930400702be10c400698400702bc1001c0ae840d0024c1001c0ae0431001a4112580648400702b610c410648425381a21064e07f8401382881001c0ad0425301a01064c07f0401302861001c0ac8431381941094e0668419381fa100410648400741ba1001108d0431001941064c07e0425301981065807d840100288100100c10419601f4100400a18400403021094c0658419601f210f4c064840d302481001c0ac043d3018e1064007c0401002841001c0ab843d3018a1064007b8419001ec10329065040104188100350640400741b8100350638400741b61064c07a8419001e8100340a10419381e61034c0918431001901064c0790401302821001c0ab04310018e1001c0aa84004030010c400630419301e210c400628425301a8106580780431381901094e0698419381de103290648401382801001c0aa0400702a610c4c0638419301dc1004c09f8400702a410c4e0630425381a41064e07684313018a10c400640419301d81004c09f0400702a210c400638400702a01095806884007029e1095806804007029c10c400630419301d610c4006284256019a1093406a8419301d410c4c06204253019e1065807484010028010c4c06184253019c106580740419301ce1004009f840cd024610c400620419301cc1004009f0400d0282109580660400402fe10c400618419301ca1095806584007029a103280920400702981034c090840d6023e1032808f0401002781032808e840d602381004c09d040d602361033408d0400a027610935061040d302321034c08b840d6022a1032808a0425301841034c088840ca022610c40060840ca02241004009c840d0021e1003409c04253018410358087040ca022010358086840d602181094e0608419601801002a0c5841960180100280c484193017e100360bf0400a02fa1064c05f8400a02f81093405e8401002f61094c05e04250017a1064c05f0400d02f410c4005d842560178100400bc840d341741064c05d040c74170100340b80419301741034d05b840d3416c10f4c05b041930174100280a58418f016a100280a5040d601801034006004253816e1064e05c04253016c1095805b8401002901095805b0419301741065805c0419301721034d05a8400a027a1032805f840cd017c1004009c840d0017a1003409c040d601781034c05d8400d01ee10c4c05a0401601d0100400768431001681004c0728401001d61003407884013019c100400690400a01b41094c05a040130186100400630400a01b2100400628431301601094c0588424d01641035805984310415a109400578424d815c1033605984313415810640057840cd816210f4c05604196015c103340590431601581064c056840d001601034c055040cd015410f4c052043d3014810f4c051043d3014410640053840d001521031c05584196014010c540058419601401062805084010031610f4d04c8431081361093e002040d081561002904e04007413c1001105084496013210f4d04a84190813a103420550400a412e1125804a8400a412c100110500430f00061065804d840d00152100280c48400703121064c04e8418d013a1063404c040d301501065804b84196012c1064004b84196012a1064004a843d3012610f4c0498430f00041065804d840d0014e1034c05304004413e1094c04a040d3014a1094c049840d301481065804b0418a013c10f480038431500141062804e0400403161062804d040d301461062804c840d30144100280be840cd0138100280be0424d0122100400bd842500122100340bd0424d01201001c0bf0419601241004c0bc8418a011e1064e0478424d011a1064e0470431001141063d004040d041121032904604310010c10341042840ca411010f4c041840cd41041031d042043d301001034c055843d300fc10f4c03e843d300f6106280440418a40fe10628043840ca41021062903f0418a010c1033503d840ca410010628042840ca015610f4c03c8418a0110106280438418a810610628043040cd40f210628042840d001521034d03b840cd40f01031d03d040cd015210f4c03a0425000ec106280460424d00ea10f4c0390425000ea106280440424d40e41062a03c8424d00ea1094c0398419300ee10c400390418a00f610335037840c740ec10335037040c740ea10f4c035841900108106340460425000e210628045840d040d2103290360418a011410341034040ca40d61031d03a043d300d010f4c0340425000de106400410418a011210f4c0330418a0110103400538424d40c810934038040cd40ca1031d0398424d00dc103340538424d00da109400338419300f4109400330418d00f6103340530400d40c2100110490425000e010628043840d040c0103290338418a010c1034102f840ca40cc1031d039043d300be10f4c02f8425000dc106280428425000da1004c0b8040048272109360350424d00e010935030040ca814a1093502f840ca8148109340370425040ba1093502f0400d02e0109340368425300d4106280418425000ce1034c0528425000cc1063403c840d301481094c0328419300f010628040840d3014610628040040d301441094c0320418a00fe1062803f0425300c61062803e8431000c01064c03b840d0014610c4002f840d0014410c4002f0425300c41002902e0424d00b81093502d8431000b610f4c02c8419000da10c4002d0419300c410c4002c8431380b41094e02d8419380bc10c4c02c8431000b41064c02e8431000b21034d02b840cd40b01063c025040d60142100340a58418f0092103340508400d029410358050040d001401093402c0425000b01093402b8400402fc1034004f840100292100400a4040d340aa1033502b040c740b81001209c043d340a8106420460400a40ac1001d02c04004412210642045840d0c0a610f4d0290419081121002902a8400740ae100110480419001141034d029040cd40a811258029043d340a21064204404190810e10343028043d3409e1064204284190010c1034d027840cd40a2112580278419001081064c0418419001041035804f0400402fa1033404f0400402f810c48003040d6013810c3c000840d301361064e040840d381341064c040040d601321064e03f8419300fc1064c03e8400702961033404e0400702941033404d8424d00a21064c03d8424d00a01033404d0424d009e1033404c8419300f4109350270424d00a21064c03c8424d00a010934027840d6012c1034004b0419300f010c400270419300ee10f4c0268419000ec10f4c0260419000ea1093402b0400402f610c4c0268424d00a81064c03a0419300e610c40026043130098109340288419300e410c400260425000ac100100bd0419000e2103290268419000e0103290260419000da106400378419000dc1064e0360425000a81064c0358419300d41093402a8424d00a61064c0348424d00a41064c0340419380ce109340288419300cc1034c04a040d301261064c0328419300c81064c0318431000961064c0310419600c21001c0a48424d00a01064c0300431300961094c0270419600bc109340278419300be1001c0a4040cd0128103340498431000961064c02e8400402f21064c03e040d34092103350250400d027a1004009c840d60120103400488400d0270109350218431000861093502104190008e106340240400702641001c0988431000841064c0220400702601093502084190008e1064c0228431000821064c0220424d40801064e024040ca812e1093501f84193808c10640023840ca812c1064c022840ca013c10c4002004310007e1064c0220425600801095801f841930084109400200400a024a1095801f841930082106280218400702521093501f04193008e1064d01e8418d407c1001e0610424d407a106340238418a80881001c08c8418d008c1001c08c04007022e1063402284007022c1001c08a84310007c10658022040070228106580218419000861094c01e8419000841001c0898401601f21001c0890401301ea1001e06084253007c1064c0208418a00841005807804253007a106400208400702221033402e0400702201033402b04007021e1033402a84253007c1065801f8401301a81002806c04253007a1064001f84007021c1004c0658400a01ae1001c0868400702181002806b0425000781093601d8419000781065801d840cf00121001102404004026e1063501b0418a406e1031e0550418a406a1001f01904004408e1062901a0418a40661031e05484004408c1001009b04004408a1001009a840c701561093401b8419000701093401a8400440881093401a0424d00661001102184004026410010098840040260106350180418a4062109340188419000701094001884193006e1093401884190006c1064001a840044084109400180418d006e109340180418d006c1062801c0419300641064e01d043d3005810f4c01604250005e1064001c843d3005410f4c0150424d005c1064e01a04190006a10011020843d3005010f4c01404250005c106400198424d40521032a0518424d40501032a0510424d005c1032805384310005210940015840d0014a10c400140425000541034005204193006410935013840ca81401002a0600418f00361032805084310004e1095801384256004e1001009484190007210f4c0120424d004c10f4c0120424d004a1064001c040ca013c10f4d01184250804a1064201b8400440801125801184250004c10f4c0110424d004c109410110424d40461032a04a843d300441093401284190006c1032804e84312000a1032804e04190006a1001d01384004407e106400198430f00001032804d840ca01341032804c8431000461094c012040cd012e1064c019040cd012c1001c06004004024a10f4c01084253004a10940013041900062109410100424d404210f4c0100424d004c10f4c0100424d004a106400180431000421094c012043130042109580118431000421094c01104313004010940011843100040109400110424d004810f4c00f043d3003810f4c00f04190005e10f4c00e04190005c10c4c00f84193005a10c4c00f0419300581064c01584193005410c4000e840d00128100100918431000381034004984313003a1064c0148431300381064c01404310003a10c4000e0424d40341001008c8400402301001008b84004022c1001008a8400a017e1001008a042530034100100898400402241003405f04253003410010088840040220103340488400d017a10010087840cd01201094c00d04004021c1004c05e04004021a1001008604013017610f4c00c8418ac02c1062a01d0418a80721032a041043d3003010328046040ca01161063500c040ca403210328045040ca011210f4c00b840ca0110103280438400402161063500b840ca010c103280428419000741064001c840ca01081033403e84007017e1064c01a84004407c1064001a0419000661093500a840ca80f010328040840ca01001032803e8401301741064d0098418d402a100100828418d006a1001d00d04004407a1063401a0418d006610935009840ca80ee100100820400d01741063500a040ca00f81003405c8424d002e1033403c840ca00f610c4000a840ca00f410010080041960064106400190431040241093600c040cd80e81033403b040cd00ea1005805c0431300221094c0098400401fa1093400b840d000e410c40008840cd00e61001007e0401001701001007c84190005e10640017040d300da1001007b84007017c10629009040cd4020103340388418a402210341007040cd401e103340380400481681001007b0418d805a103360348418d8058103360340418d005e103340378418d005c103340370400401ea1033403684253002c1064c016840cd00d81094000c041930058103340358431300201093400c841930056103400338400401e61093400b8419300541034003304310001e1034c031040d000c61001007884253002a1064c014841930050103340328400401e010c4c007840d600bc1001007684310001e1034c02e840cd00c610010075842530026106400148418d0056103400300400401d4106400140418d00541034002f84313001c1034002f0400401d010c40007040d000ba103340310400401ca1033402e040d000b61001006d04253001c1034002d0400401b21034002c840cd00b01033402b84196004e1001006c04190004e1004005b8400401ae1004005b0400401ac1094c00c840cd00ac1001c05e840cd00aa1094c00c040cd00a810334029840cd00a41094c00b840cd00a2103340280400401aa1033402784253002c1094c00a8400401a81034c027040ca00b6100100690400a016e1002805b040d0009c1001006704253002610010066840070178100100658425300241034002684253002210010065040d000981064c00f84193003c1064c00e8419300381094c00804253001e1034c025840ca00b410010063040ca00b21001006284190003e1064000f04190003a1064000e04253001c103400258400401861001c05d8425600281065800d840cd00941064000d840cd00921004005a8419600341001006104004018210341005040c740161064c005040ca001a1064c005840d300181031c006841930014103280060400d0292106340048400a0150100280530400d013e1064c0048400a0130100340490400d00c21001c0478424d00101001c0470425380101001c04684310000c1065800384310800a1064200384256000a106400030431300041094c0018424d000810010059843d300021065800204004016410c58000841930006100100588431600021064c00104004016010c4d0000418d80061001c01e04004015e10f4c0000418d00081001c01d84004015c10c5800004190000410010056842530000106400008400401581 5 (unpack 0x6dddb9b6f6d6d8db1b5b6aed2da3b4767ecfd9db33646c4d81b035febbd6facb586aad4da8b4de94d21a3344685d039fb3d674ce39b73566acd39a333665cc59832f65ccb39572964dc9792b23e45c879031f63cc758e71c637c6d8cf19631c618bf1762bc558a714626c4b89311e22c4587f0ee19c2f85709610c1d83b06e0cc1782b04607c0d81702604c0580b01602c03802ffdfcbf77eefddf9bf17defa5f2be37c2f7deebdb7b6f55e9bd37a2f35e1bbd77aee5dbbb5766ebdd6ba974ee95d1ba373ee65cbb9572ae45c7b8f71ae25c1b7f6fade5bab736e2dbdb7b6b6ced9db0b5d6b2d5da8b4d68ed0da0b3b66eccd96b21636c5588b0b612c0d80af75e6bb574ae75c6b7d6eacd592b0d5cab5556a9d51a9b526a2d43a834fa9dd39a6f4d699d31a614c297d2aa5149e92d22a3f47e8ed1ca334628b514a2744284505a054027d4f99ed3c676ceb9d339e73ce69cd38e70cdf9bf3766dcd89a9352694d199d336664cb99532a64cc998b30e60cc09792ee5d4b796d2da58cb19612be55caa95128a4fc9f93b26a4cc9792d2524949191f23a464879071f63dc778e91ca37c6b8d3192314618bf17a2ec598af15a2a4538a312e2544688710a1f43c8750e21b4358650ba15c298510921142083f07a0e41b8350620bc1582904a0840f81d0360540780b00a00c007feff9febfd7f8fedfdbfa7f4fe5fcbf87ecfd9fa3f37e0fb5f63eb7d2fa1f43e77ccf99f33e47c6f85f03df7bef7deebdc7b8f71ed3d97b0f5dea3d37a4f45e7bce79af31e4bc5784ef9debb976aec9d7bac758eb1d5baa754ea9d4ba874ee8dd1ba3744e79cbb96724e45c7b8c716e2dc538a712e25c438870ce15c2383704e09c0b806fedf1bd3786ecdd1b836e6d8dadb53696d2d9db2b636c4d85b035f6bed75acb566aad4da8b5069ed35a5346688d11a2342682cf99eb3d678ce59c33866acd198b3165ecb99632a650c9991b2363ec6d8d316628c4d89b1361ec358630a610c1580afd5f8be57c2f65e8bc9782ef5dabb175aea5d2b9d722e05bcb716dada5b2b596a2d25a2b4568ad15a2b41682cf59eb3d672cc594b25632c5586b09602be57aae95d2b9570add5b2b4564ac556aa854ca854f29d536a654ba94526a4948a9051ea3946a8c514a2143284506a0940a804fc9f53da794ee9d93b2754e69c938a704de9b93726e4da9b1352684cc98d312614bc9752da5a4b29612ba564aa95129a514a094127a4d4969292424748c91522a4448890d21a4147e8f51d23846e8d91aa334648b916a2a4548a914a28450899122234428810f21d43686d0da1b4308610a21442684d0921141e8390620a41481d03206408811022013fa7ecfd1f83ee7d4fa1f33e47bcf69eb3d079cf21e33c4788f01df3ba76ced9d83aa750e99d13a073ce61c9392718e29c3382704df9bf37e6f8de1ba3726e0dc1b836e6dcdb1b53686c8d81ae3586a8d41a5348690d19a233e678ce99c338664cc195326644c798f318624c4188310620c418530a614c2983304604c09802fe5fcbf17c2f25e0ba1722e05b4b49672c858cb09602be57cae95c2b2560aa1522a0534a594928e51ca29422825009f13c2744e09b9362664c49792d2584ac9492824e4989292424648c9092024047c8e91d2384648c11622844c891112204408790d21642c8510720c410811001fe3f87e0fb1f43e07b8f61e83d0798f21e23c4780ed1d43a4740e81d0394720e11bc36c6d0d91b03586a8d41a834c680ce196324640c718e314620c11762e45b8b51662c8588ae1562a8548a914c28c4f89d13826c4d09712e24c4988e116220420831062043f07d0f81ec3d0790f21e03b0750e81cc388700e01c03706d0d81a8340670cc194320610c017c2e85b0b21602b8550a814c290510a013c2784b0921202384608a1082083e0760e41c0360680c41782e0580ac1502804e0981282304207c0e81b02e0500880e01401801800 11 i) (unpack 0x6dddb9b6f6d6d8db1b5b6aed2da3b4767ecfd9db33646c4d81b035febbd6facb586aad4da8b4de94d21a3344685d039fb3d674ce39b73566acd39a333665cc59832f65ccb39572964dc9792b23e45c879031f63cc758e71c637c6d8cf19631c618bf1762bc558a714626c4b89311e22c4587f0ee19c2f85709610c1d83b06e0cc1782b04607c0d81702604c0580b01602c03802ffdfcbf77eefddf9bf17defa5f2be37c2f7deebdb7b6f55e9bd37a2f35e1bbd77aee5dbbb5766ebdd6ba974ee95d1ba373ee65cbb9572ae45c7b8f71ae25c1b7f6fade5bab736e2dbdb7b6b6ced9db0b5d6b2d5da8b4d68ed0da0b3b66eccd96b21636c5588b0b612c0d80af75e6bb574ae75c6b7d6eacd592b0d5cab5556a9d51a9b526a2d43a834fa9dd39a6f4d699d31a614c297d2aa5149e92d22a3f47e8ed1ca334628b514a2744284505a054027d4f99ed3c676ceb9d339e73ce69cd38e70cdf9bf3766dcd89a9352694d199d336664cb99532a64cc998b30e60cc09792ee5d4b796d2da58cb19612be55caa95128a4fc9f93b26a4cc9792d2524949191f23a464879071f63dc778e91ca37c6b8d3192314618bf17a2ec598af15a2a4538a312e2544688710a1f43c8750e21b4358650ba15c298510921142083f07a0e41b8350620bc1582904a0840f81d0360540780b00a00c007feff9febfd7f8fedfdbfa7f4fe5fcbf87ecfd9fa3f37e0fb5f63eb7d2fa1f43e77ccf99f33e47c6f85f03df7bef7deebdc7b8f71ed3d97b0f5dea3d37a4f45e7bce79af31e4bc5784ef9debb976aec9d7bac758eb1d5baa754ea9d4ba874ee8dd1ba3744e79cbb96724e45c7b8c716e2dc538a712e25c438870ce15c2383704e09c0b806fedf1bd3786ecdd1b836e6d8dadb53696d2d9db2b636c4d85b035f6bed75acb566aad4da8b5069ed35a5346688d11a2342682cf99eb3d678ce59c33866acd198b3165ecb99632a650c9991b2363ec6d8d316628c4d89b1361ec358630a610c1580afd5f8be57c2f65e8bc9782ef5dabb175aea5d2b9d722e05bcb716dada5b2b596a2d25a2b4568ad15a2b41682cf59eb3d672cc594b25632c5586b09602be57aae95d2b9570add5b2b4564ac556aa854ca854f29d536a654ba94526a4948a9051ea3946a8c514a2143284506a0940a804fc9f53da794ee9d93b2754e69c938a704de9b93726e4da9b1352684cc98d312614bc9752da5a4b29612ba564aa95129a514a094127a4d4969292424748c91522a4448890d21a4147e8f51d23846e8d91aa334648b916a2a4548a914a28450899122234428810f21d43686d0da1b4308610a21442684d0921141e8390620a41481d03206408811022013fa7ecfd1f83ee7d4fa1f33e47bcf69eb3d079cf21e33c4788f01df3ba76ced9d83aa750e99d13a073ce61c9392718e29c3382704df9bf37e6f8de1ba3726e0dc1b836e6dcdb1b53686c8d81ae3586a8d41a5348690d19a233e678ce99c338664cc195326644c798f318624c4188310620c418530a614c2983304604c09802fe5fcbf17c2f25e0ba1722e05b4b49672c858cb09602be57cae95c2b2560aa1522a0534a594928e51ca29422825009f13c2744e09b9362664c49792d2584ac9492824e4989292424648c9092024047c8e91d2384648c11622844c891112204408790d21642c8510720c410811001fe3f87e0fb1f43e07b8f61e83d0798f21e23c4780ed1d43a4740e81d0394720e11bc36c6d0d91b03586a8d41a834c680ce196324640c718e314620c11762e45b8b51662c8588ae1562a8548a914c28c4f89d13826c4d09712e24c4988e116220420831062043f07d0f81ec3d0790f21e03b0750e81cc388700e01c03706d0d81a8340670cc194320610c017c2e85b0b21602b8550a814c290510a013c2784b0921202384608a1082083e0760e41c0360680c41782e0580ac1502804e0981282304207c0e81b02e0500880e01401801800 11 (i+1)) token

def hintsAt8 (i token : Nat) : Nat :=
  kwHintFind 0x3d387ce10f4d1f2843d307d0109431f20424d47d21064e1f80419307e4106421f88418a87de1034e1fa840d087e81004f1f18401347cc1002b1f10400747d8112591ef0449607c010c401f48425387d4106581f70419387da1034e1f98401647be100411f08400747d610f4c1ec8400747b8106281ee8401647ae100411ec0400a47b41001d1ed843d3079e1064c1eb040d607ea1004d1e58400747a610f581e6842504798109351e88418a87aa1034c1fa04499079210c401e88425307a4106641ea040d607e61001c20184496078e10c411e40400a0800112581e18400a07fe112581e084256078a100581fd8400a07fc115641e0042590788109341e30400d07f8100281fe840d307b0100641fc8400a07f4112581dd8400a07f0109641de8424d077c100341fb0400a07ee103411db84004c76c100351d984193075c1002b1cc843d3073e1064c1d68400ac730100111d90418ac73c1001f1ca8418d075c1062a1d5040d387701002b1cb840074750109411ce8401047381002b1cb043d3073a100411cd8400a47441034c1db84007474e10f581ce0425047361002a201841960754100351cf0400a47421001d1d3044960734106581d48400a4740100111d884496472c1094e1d104196472e106411cc8418a47421004e20184007880410c411ca84196874e106581d40418d874c1035a1db0400d880410c411ca041968748106581d28418d87461035a1da840c70772100362008419387581064c1d68418a87561034e1da0400ac722100111d8041960752100411c984004475e1125a1c184496070810c411c2842568712109581c68424d87101065a1c80401687fc100401ff8400d87fa1001c2000431047041095a1c584256071a109361c384196871e112581c0042590712109581c504196071c100581fd8455906fe109641c3042500710100341fe0431046ec109581bc0424d86ee106281bf0449686d4112581b58431046d810c401b68425686e2109581ba8424d86e01065a1be0419306fa106281bf0401007f0100361fb8431046d01095a1b98425606ea109361b78419686f41064c1bd8449606cc109641b88425606e4106581bc8425906dc109401b80400d07ec103411ae84004c5601034d1ad0401046b6100291b184004c55e106351af8401046b21001f1aa843d306ae100591ab0400a46c41001d1b2843d306a41064c1ad0401646a2100351aa04004472010f4c1a50419306c61034d1a3040c746a8100581fa843d30692109411a40424d469a1062a1b10401607e8109411a20424d46981062a1b0843d30684109401a8040164682100351a6842504680109351a18419006c01062a1ac040d0467e1032b19b840c746a61004d19f0400d46961002b19b04004c55c1031d1a904013467a100351a504004c55a109351a10418a86ae1004d19d0400d46921002b19a8424d06a0106401af840134672100351a40400a469e1064c1ae040cd0768100351a384004471e1064c1ad040164670100351a304004471c10f4c19e8419306b61034d19c040c746a2100341fa843d306741094119c8424d46821064c1ac8418a86ac100341fa0400a87e61125819a84310069a1094c1a78419606aa106281b28401907e610c401a604253069c106281b2044960664103281d98425386661004f19884010466410f4d19484250c64e109351970419086b21034f193040d3465010335198040cac63e100341f90400a87dc11258194842504654109351968400d07e21002a1f6843d306561064c1ad840d646461034d1920400d07e0112591900419386ac10359190840d04644103351978400d07de1125a18e04496063a10c4118f042568646109581940424d86441065a1a8840d00764103361d88401007d8100361f58400408001125818d04256066010936197840d60760103281d90400d87c21125918b84496063210c4e18d84256065c1094e1968419386821035918c040ca463c100401f484004879010c4f18b0431046321094e19604193867c1034f18a040d0463410337189040ca463a100401f40400d87c0100121e38425306561064c19e840d346261032918e0401007ce10c4118c04256864a109581940424d8642103401d8040cd875e100401f30400d87be10c4d18a84310462e109581948424d86401064c19d0401007ca100361ef04496062a10c4018d84256064e1094c195041930672100401f20400d07d41125818984259064610958192041960670100401f18455906241096418f842500644103641d7840ca07621004c1f10424d46221125818704313861e1094e18884313c61a10c411870425386201064e19e04310061e11258185043100616100401ee043d306121032918584496061010c401848425386181064e19d840d3c60e10341184040ca4614100401ec843d3060a103351830449646001064e1b2840d6460210341181040cd4608100121e30449645fc1064e1b2040d3075a1002b171040074660103581d58400a46081001d1978400707e41093517e8400707e210f4c17d0419306c61035917b840d345f01004c1eb0400707e01125917a0419386c41035917a840d045ec1004e1ea8400707de1093517e0449645e41064e1b084007465c100411780400d45fa1001d1968425045de109351788419006c01034d175040cac5c61031d1998401045da1003517d8400ac5c21001d19604004c5581034d1748400d45f41001d19584004c55610f4c177040074654112581740424d45e0109411770401045d01002b1700400746521064e1af040cd075a1032a1d48400ac5be1001d19404004471a10f4c1770419006be100411738400a46061001d1938419306ba1001d1930400447181064c1ae040cd07581003517c84007464a100111c58400d45f01001d1920400447141064c1ad840d645cc100341eb04004878a10f4c1748419306b41004d1730400d45ee1001d19184004471210f581740425045ce1064c1ac8400a87a8109341830400d45ec10029181040074644100111c40424d060a1064e1ac040d3c5ca103341d58400d45ea10029180840074642100111c38419306ae1004d1720400d45e810029180040074640112641720419606ac100341ea840d607521002917f84007463e100111c30449645c01094e1818419386aa1035916f840d045c41032917f8401387a81001c1f7040048788115641700431005fa1001c1f68431005f81125a16d8449605b810c4116e8425685ee1093617b0419686a81031c1d98401687a61001c1f60400407fe1125816d0424d060c1004116e84007463c100111c284313c5b210c4116d0425385d41064e1a9840d0073e103361cd04013c5b01004116e0400dc5aa1001d18e8400447081094c1748419306a41004d16b8401045b61001d18e0400447061125816b8425605cc106641a88401007a6100101ff0455905aa10f4c16e8425905be10934181040d30730103341d00400707d6100101fe843d305a2106401a804010459e1003516a040074636112581670424d060c112581658431005a81095818184193069e103281d10401307a41001c1f50455905941096417f842500604103281d00400407f8112581640431005a61064c1a7040ca073e100371588400746341125916204496058c10c4e16a0425385fa1064e1a6840d6458a1032916e8401387a21001c1f4844964584112581618431385a61094e17e04193869810c4f16084310458c1094e17d8419386961034f15f840cdc5641032916e040c746641004e1e80400707d0100121e18425305f41064c1a5040d3457c1032916d84013079e1001c1f384310458a1095a17c8424d85ea1065a1a3840cd87261001c1f304313458010c411620424d85e81064c1a484013079a1001c1f284496058010c4016a0419306901004c1e60400707c81125815f0425905ee1095817c04196068c100581e58400707c610c4f15e8431045861094e17984193868a10c4d15e0431045841093617904496057810c4016984193068810c4e1690425385e2109341828419386861034f15d840cd459c1032916d04013c574100411630400746321001315504010458a1001d18c04004470410c4c1688419306841004d15c0401045881001d18b84499057010c4c1678425305e0106581a08401007a210c401690425305de1064c1a0040d3456e10335166840ca45b21004d15b0401045821003516604007462c10c401688425305dc103281ce8401045801003516584007462a10c4d15b843104576109581750424d85ca1064c19f840cd87241004d15a84010457e1001d18a0400447021095817484010457c1001d18984004470010c4d15b0431045741094c17684196067c1034d15a840ca45b01031d1988401007a0100361e504004878410c4d15a0431045721094c1760419606781065819e840ca45ae100401e784004878210c401680425305d61065819d840d3456610341163840ca45ac100401e7043104570109581740424d85c81064c19d040ca0738100401e68400d879210c401678425605ce1064c19c840ca0736100401e60400d07a410964173041960670100401e58400407f6115641590425005ec103641c98400707c410c5a16684313059c1095a17184196866e1035a1c9040ca07341004d1590400d45941001d1890400446fe115641588425905c410934182040d90722103281cc0400707c210f4c1630431685981095a17084196866c1034d158840cd45941032916a8401687941001c1f004004878010f4c1628425905be10934180840d307221001c1ef843d3058810c581658425905c01093418004196066a103281cb0401607921001c1ef043d3058610c5a1648425685bc1065a19a043d3058410c581640424d05fc1125815684256055e103581c7040ca07201095a158040d68718103581c6840cd870c100361e204496055610958157840d90712103581c504016078a103641c3840d30710100341e3045590554103641c1040cd070a100281e4043d3455410c5a15604256855c1035a1c0840d086fe103341c20401687841004c1e1840108780100281e384316055610958156840d60700103341c184016078210c41153040ca06fc10c411528425305521034c1bd840ca06fa10958153840d606f2103281be0431045441095a1540425305521035a1ba040d606ea103361b7040ca06f0100361de84496054010958153840d906e2103581b9040d906de1034c1b8040ca06ee100341df04496053e10c42151840d086d2103341b684010877810c6415104256054a10934153040d906d0103341b6040ca06ec10f4c14f8431685421095a152040d686ce103341b584013077610c58150040d606cc103341b50418d05341004020084310452e100361fd04310452a10c4014b040d0053a100361fc8401007f0109581490424d0528100401fb8425905261094014a0419605301062814c8400d07ec1096414904193051a1034d145040c7451810958144843d3050e1064c146840d645081034d1428418f04ea10359141040d04506100281ee840d64500103411408449684f81125813e8431044fc1095a1420424d85061065a1460401007b8100361ed843d304fc10964140040d3053c1035913d840ca44fe1035814e8400d87b01035913d040ca44fc1094e1440419385161034f13c840ca44fa100401ec84253050e1034d13c040ca44f810c4113d04256850c10936141040d0053a1033614e040158028100361eb8449604f01096414204256050a106581450425005061036414e0400d07b410964140840d905361032814f043d304f410964140040d305361064c146840d644ee1031d1448425604ee106641460419605161032913b04010079c1096413b8419605141033414c8425604e81033414c040d6052c100421df840d9052a1033414b840d30528100341df040d905241095813a040cd0526100401de8431004e210958139840d0051e103341488401307781095a13904013077610f4c1378431604e010358147040cd05201004c1dd0400d06c2100281b20431304dc100401a60431344d810c41136840160678100401a28400d866810c40137040100688100341a70401005f8100281888431044d61004c1760401005e61003616f0400a0620100401790400d05fc112581348425304dc100401698400a061e10f5a1350431684d61095a1368401685721004c1618400a061c10f5813484013058410f4c1350425604d81005815a04013057a100401648400a061a10f4c13484013057810040164043d344c810c4c1330431084ca10658133840d084d01034d130040cd44c21031d131040d004c61004112f0400d44be1062812c841934492106351258449644901034e1310400d44941002912684007449e100291260400444b01065912204190448c10629126840c784be1001e2008449644861094e1258419604a61064e129040d384c21031c1318400d448c106581288400d448a1001112b84196448410629125040c784bc1125912084253849210640129840d384c0100411210400d44881001d127041964482106411218418a4490115641208419004a4106641270418d049e100402008449644761094e11f840d384b81156411d8425304801034c12e84496446e10f4a0038431500301094e11f0419604a21064e1280418a04aa1034e12d0401044721003511d0400444ac1156411b8418a04a81034c12d8401007f0109641198424d046c100401fb8400707f41096411a04250046c100341fb043d8002e109641198424d046a1034c11c8400707f21095a1158424d04581065a116843d30440106490068418a444810628114040d3443e10335111040ca444a10f4c10d0418a844e10628114040d344321033510e040d644281034110a840cd442e1031d10f043d3041e109411070424d44221062a10e04496041810c401088425304241064c10a0418a044410f4c1030431240181094010584190044c10628114840d3440810341102840ca44121031d1098424d440210934105040d043fc10335101040c74424112580fd8425004061064c10f0418d044410f4c0fc04250041410628114040d343ec103410fb840ca44061031d1088425043e6109370f60424d43f21064010e8418a8436103410f9040cac3d41031d1080401343dc100350fa04004c2d2109370f58424d43f01062a10d040d043e21032b0f4840c7441e109361040424d0414103410f8040c7441c10f4c0f88424d43ee1032a12e843d303e2109410f80424d43ec1062a10c840ca84b8109410f68424d43ea1062a10c0449603d61094c1040418a044e112580f48425004061063410e040d604b81034c12e8449603ce1094c10104193042e10628112840d604b41034c12d8449603ca1094c1008418a0448112580f1842530400106281118431043cc10c400fc8425303fe1064c10b0418a04421034d0f1040d043d0103290fe040c7441a10c410f28431003f010628110040d343c2103410f3840ca43f61031d1060449603c210c400fb8419304281034012d8449603c210c400fb0425303fc1064c10a8418a043e1034012d0431003ea1094c0fe840cd04b2100350ee0400a43ba100350ed8425383bc109340ef8401043b4109640ed8424d03ba109340ee0424d43b2112590eb841938430106410eb0424d43ac10c400ec8449603a410c400ea0419303fa112590e80449603a210c4e0ea0425383b21064e0fa84313c39e10c410e88425383b01064e0f784313439c10c410e80424d83ae112580e70431003a81064c0f68425303ac10f4c0e88431683a61095a0ea8419683c010f4c0e80431603a41063c0b5040d64394103410e5840cd4398100341ee840d6438e103410e4040ca4392100401ee04259038e109340e5840d304ae1033412c0401307b6100101fd0424d039a103590e2040cd438a103290e304004877e109640e48425003961032812c0401307b41064e0f7040d3c384100401ec842590390109340e6040d904ac1032812b8401307b010f6000b04259038e109340e5040d304ac1004c1eb8400407f210f4d0de843d3037e109490058419084521034d0df040d0c378103350e0040c743be100290e084007439a100130b4043d3437010f4c0dd0419084501034d0dc840d0c36e103350dd84496436a1064e11384190044c1034d0da040ca436c1031d0ef040d64362103410d9040cd43661031d0ee84004877c112590d604496035a10f4e0d704312800c1064e112840d604aa1034e12a040c704b2100350d78400a43661001d0e6044964354112580d5841938448112590d4841938446103590d3840d04350103350d7840c743b81001c1ee840d3434c103350d704496434a109340dd841938444100350d40400a43641001d0e584004446c109350d58424d03741064e110840d3c348103350d684496434610f4e0d30424d03721064e10f840cd04aa100350d38400a43621001d0e504004446a109350d50424d03701064c110040d64346103410d2840cd4358115640d18424d036e1033412a0400a43601001d0e48400444681064c10f04190043a109350d084496433e109340dd841938438109340dd0419384361034f0cf04496433a109340dc841938432109360da8424d03701064c10d040d6433a103410cf84559033a109340db841960430103590cd840d04338103290d8040c743b6100121de840d604a2100350ce04007439010f4800284259035c1064c10b840d604a010c410cc84193042c103590cb040d04334103290d1043100342103401288400d43361001d0e3840044466109640d304193042a10340128041930428112590c904313832a109340e0041938426100410c984007438c1001111904496032010c400ca041930424112590c7843138328109340dd8419384221001c1ee0400407f01064e10804313431c10c410c78424d833e1064c10784496031c10c400ca04193041c109640cd8424d03641034c122840cd0498100101fb8424d03501001c1ed8431683221095a0cb04196841a10f4c0c7843160320109340d284196041810f4c0c58419004161034d0c3840ca432a10f4c0c48419004141034d0c3040ca4328112590c204496030a1094e0db0425003801064e1048400d431a1001d0e2840044462112580c1041930410109340e0840d64302103350c6840ca43261031d0ed04004877810c4e0c60424d037e1064e103840d3c300103350c28449642fe10c4e0c3842538368109340df041938408100410c084007438810011118043130316109340de84193040c103590bf840cd4308103290c90455902fe109340de04193040a112590be8449602fc109340dd841938406112580bd840d6047e1034c120042590360109400d9040ca0498100101fb0449602f210f4800204259035c1064c101040d6047c112580bb841930402112580ba84193040010c410bc0431003141064c0ff840d042f4103290c88431042ee10c400c4840d042f2103290c80431003101064c0fe84310030c109640d30419303fc1034011f0425003501001c1ed0431302fc1095a0d10419683f810c4c0be84250034a106580fd8419603f41034011e8401042e61001d0e184004445e10c4e0c50424d03741064e0fc840d3c2e4103350bf0449642e010c4e0c30424d03721064e0fb043130312109340dc0419303f0103590b8040cd42fa103290c78455902e0109340db8419303ee10c4c0c4042530342106580fa8419383e81034f0b784013879c1001c1ec84004877610c420c18431003141064c0f9840d342dc103350be04310830410c400c4840d342da103350bd840ca431c10c4d0b70431042e4109360cf0419303e41033611e0401342d6100410b7840074384100111170431342d810c410b8842530340106580f78419603dc1034d0b584010079c100121dd0449602da103341200431003101064c0f68431342da10c410b80424d833a1064c0f8840cd8476112580b684310030c1064c0f8040cd047e10c5a0c18419683d810c580c10424d036a106580f58431682f810c4c0bf0419683d41035a11e0431602f610c4c0be84250033e106580f4840d90476109640ce0424d03661036411d040ca048a109640cd8424d03621034c11d044950014109340d7840d904721001c1ec0431682f41095a0cd0424d035a1065a0f4040d6847010c580bc8424d0358106580f3840d9046e10c5a0bc042568332109340d58419683cc10c580bb8424d0354106580f28431682ec1095a0cc0419683c810c580ba8424d0352106580f1843d8002a109340d3840d304721001c1eb843d302e4109640cb0424d0348106580f1040d3047010f4c0b88431602e8109580cb8419903c010f4c0b80424d0346106580f0840d3046e106400d7840d9046a1034c11b0400d077c10364119840cd0468100401de8431002d010364118040d0046210334119040130778100281df8425682d21035a1170401687741004c1dd8419342c0106350b184007876a10c410af0418d82ce1033612f84007077210c400ac8425902b4106280b304310429c1095a0ab0425602ae1065a0b1840cd848c10c410a68425602aa1064c0b1040cd848a109590a604250429c1062a0af0400a872810c410a60425002ae109360a80419682c2103361220400a074a109400ab0419602c0100281d2043d3029c109640a80418a02ce103341268400a074610f4c0a684259029e106580af8418a02cc103341260431042941095a0a98425602aa109360a88419682b81064c0ae8418a02ca1033611d044960290109580a9043d30294109640a78419602b6106280b20424d42881064d0a18418d428e1062b09f0400785521064d0a08418d428c1001e15404196427e106350a284007854e10c4109e8418d82cc1001c1bf043104278106580b28419642761064109e0418a427a1001e153043104276106400b28418d82c810f4c09e0419902c8106280b30431042741094c0a18419002c4106360af8400706fa1095809f8400706f810c4109b84253028e1064c0ae8418a02c4109580a28425302881064d09a84190426e1062909d04007854a10c4109a842530286106400ae8418d82b61001c1bd8431002701064109b0418a4272103400fa0401606761001e152042560280106400ae0400706f41095809f8400706f210f4c09b84256027c106580ad8418a02be10c410998418d82b4103360ed8400706f011258099040cd03ba1001c1bb843108268106420ac0418d02b2103420ed0431902661093409e8400706ec10c58099041964260106410988418a4268103340e084007854610c4109784256828c1094c0a38419682a8106580aa840cd83381125809684256028a106580a90419902a2103340d98425302881065909604190425e106290998400785441065909584190425c1004c1758400a06181001e150841964254106410968418a42641001e1500431042581095a0a1042530286106400aa8418d829e103360cd8400706ea109580a08419002a81001c1ba042560280106400a98400706e6106400a90400706e41125809504256027e1001c1b8840cd03641001c1b80419002a2103340d88400706de10f4c09784256027c106640a78418a02b4103340d80400706dc10c420988418a02b2103420c98400a06161001c1b68431902581095809d0424d027a1064c0a68400706d810c5a0958425682721005a16b0400a06141001c1b58431602541001c1b50425382701064f0948401385a01002818484007853e10c42098041908296103420c0843130262106640a58418a02b0103400c68400706d210c6409784256026e1093409e041990294106340a684316825c1095a09b0419682921005a1638400a061010c5809684196029010c6409604256026a1093409d8419302941001c1b4043d3025210c640958419302921034c0b7840160566100281838400706ce10c640950419302901001c1b304313024e10c420930419602501093508a8419382461032a13184310022a1003508a0400442ce100110b30424d42261002b0890400442ca10c400898400442c810c41087840040772106580918400442c6109410858424d42181064c092040ca84c2109350850419002441002b0838400442c410940087041934212106350860424d021c106410840418d4216106290868418d024a10348009840074222100110b08400407701001d0880400442c0100101db842504210109350848418d02481062a08c840ca84c0106340918431002181094c086841960232103281310431002141064c08c0400442be1063608a040cd84bc10c4e08304190022a1001d0878400442bc10c40083040d004be1065808804004076a1093507f041938242106400910418a82361003507f8400ac1ea100110ae843d301f41093507e840ca84b61064c08e840d20024100110ae04004076810f4c07d0425041f21093507e0419002401062a08d040ca84b41064c08e0431001fc1065a08b8419302301004107c0400442b61125807b0431001fa10940081040d004ba1125807b0431001f81094c0800425002021064c08b040d004b81093507984193823c10f4c0788419302381032812c8431001e6100110ad0400442b21094e07a0400442b0109580798425381e41094c0788431041d410958078040cd84ae1003614f043d301d410964075840cd04b010c410740425681dc109580780424d81d810356008840cd84ac1004014e8400d8536112580730425601da10f4c0740425901d61004c14e043d341bc1094306e8424d41c21064e0928419082481034a008040ca84a61002b06a0400442ae100101d70449601bc1094106f8424d41c01032a129041960246100110ab0424d41b61064e08f8419002441032a1288400ac1a61001d0780400442aa100101d684196023c1001d0778400442a810c3c0018425641b21093506d0419002401032a12804193023a1001d0770400442a6100101d60419302381001d0768400442a41125906b843d381b210c4a0010419382341064c08d840ca04aa1003506e0400a41c41001d0760400442a2100101d58455901ae1032812a0449641aa10c400708425381c61064e08c8400d41ac100110a80400407541156406a8431001c01094c0720431001b61064c08c0400741d6100110a784004075210c4006d04193022c10c410690419682221033612704004074a10658088040040748103341278400d0534100101d1843d301a01094d06704250419e1093506884190021c1062a08304496019a10c400688425601c61094c07204193021a103341268400a05341033412604496419810c4e0688425601c21094e0700419382181062808a84004429c10c4d0658431041981095806f040cd8486112580658431001a21095806e8425301be1064c085840cd0496112580650425601b61064c0850400741d4100110a6843104194100101cf8424d81ac103361210425901ac1062808a040cd04941125906484313819c109400708419382121002906904004429810c4c0680425641921094106604559019210c4c0678425001c010c40068042534190109410658424d419a100101ce84496019010c400678425001be1093407204313419010c410648425001bc1093606a840cd84821125806404310019c1094006e8424d01c61064c084040cd049210f4c06604316019a1096406a840cd049010f4c0650400407341096406a040d0048c1096406984196020e1034012284007053c1094c06a040d00488109640690418a021e100101ca04496418410c4e0628425381ca1064e08184193020a1001d0748400442961156406104313018e1064c0820449641801064e0808455901801064c08104496017c10c40063040d004801125805f0431001881064c080040d0047e10f480048424d81b81064c07f840cd84721001c14e84496417810c4e0620425601b61094e06d0419381f81064c07f0418a02261001d0740400442941156405e04313018c1064c07e84313417610c4105e8424d81b01064c07d840cd84701001d0738400442921001d0730400442901125805d04310018c10c4d05d0431041781093606b8419301f41033611b84496017410f480008431001881096406c8419301f21033411f0419601f01001c14e043d3017a10c5805f8431301821065807b840d30478100101c9043d3017810c5805f0431301801065807b040d30476109640698424d01c41065807a8418a02241034011d04007053610c410598400406fc10c410590400d053210c41058842530172100101be84256016a100101be04310415a10c400578425301721064007f8400406f61095805b040d5001e100101bd04256016a100101bc8425601681003414c043104156100101bc0400406ee10c42056043190156109340598400406ec10c410540425681701094c05c840cd8466100101ba84256016e100101ba04256016c100101b98400406e41125805304256016a100581490400406e21033411b0400d0528100101b80419001b81033411a8400406de1095805a040cd0468100341498400406dc10c42055040d08464100421488400406da10c64054042560162109340598400a052e100101b604316814e1095a058040168520100101b584316014c100101b50431081521094c057840d084601002814b04313015410958057040d00462100401478400406d210c6405404256015a109340590400a052a100101b4043d3014a10c64053840d3045c100581470400406ce10c640530400406cc106350508418ac12c106350500418ac12a1032a11304190413c10f4c04e0419341361063504f840ca414810328114843d301301064d04b8418d413410328114044960128103341118400406c8109350490419302441002b03e84004428e10935048841900242109350480419002401032a10b84196023c100110a30419302381004d04704004428a1064c08d8449601181065808d040ca044a11258045840d90430103281118400406c21065904484013051a1064d0438418d41241001f00d040044288106410430418d41221034d042041964106106410428418d4120109400510424d411010934051841934104106350478418ac0fc1033410e840ca842c100101b00424d410e106340910418a82301002b03e040074172100110a18424d0144100101af8424d410c109340508418d02421062a08b8424d410a109340500418d02401062a08b040ca842a109350420424d41061032a10a0418d023e1001d05c040044284100101af04007416e100110a08400406ba1063408f0418d023a1003504504007416c100110a00400406b81063408e041964102106350470400d051a1004d0408400d41121001d05a84004427e100101ad0449600fe1093404d040cd0438103281110418d02361093404c8418d411a1033410d840ca0442100101ac0424d01301064103f8418d411810335045840cd04341032904a040ca0440100101ab8424d012e1063408d040cd04321032810f840cd043010c40049041960230100290498400741681001109f0431001221064c08b8431001201064c08b040ca043c1065903e0419040fa106290498400784e81001d05984004427a1001c14c8419602261001109e0419002261001d0590400442761066408904193022410f4c03d0431040f21093604f840cd842610c4103b8425601121006414604253010e106400850401040ee1001d0588400442741125803a0431300f01094c0418424d0134103401088431340e610c4103a8431000f61094c041040d00420103361068401640e41004103b0400741601001109c8400406a6100101a90431040e810c4003d0424d80fe10340107840cd841810c4003c040d0041c1033410904256010210040146043d300ee1095803e04193020e1094e0508424d813c106360828400dc0c01001d0578431040d8109400518424d813a106410350418dc0c81062903d840cdc0c4103361038401340cc1001f00c8400442701093604e0419040d2106370318418a40f410337030840cd840c106410340418d40e21062903c840cd40de10334105842500144106410338418d40e01062903c0418a021c1034d032840cd40dc103341050400484dc100101a8043d300d210636082040cd840a10f4c0348431040d0109400500424d813610636081840cd84081095a04b04193020a1003503684007415c112580318431300e21094c04a84250013e10658081841930208103341048449600c210c4c0378424d01481064d0300418d40da1001e1398449600bc1093404d0419602021064c081040d0040610c4003804193020010c40037040d603fa1034010004004069c109580498400705301064c07f8425681221094c0490419301fc1062808504004426e1125802d8431300e01094c0480419601f81064c07e8431340b410c4102e04253011e109360468419301f6103360f40401640b21001109b0431040b6109360460419301f4103360f38431000e01064c07c840cd0404109580470449600ae10c4c037040d903ea100101a60431340ac10c4102c040d603de103360f204004068a10c4102b8424d8116103360f18431000dc103580f6840cd0400100101a20419340aa1062903b8431040aa1064007f8418d81f01062903b040d003e8100581458400784e410958045040d5001c109580448401905141095a04304253010e1064007f0401040aa1001d05684004426a10c4c0358425301101093404c8419340a81064102e0418d40be1062903a840d640a41034102c040d003f2100121368400406861093404c0419340a61064102d8418d40bc1062903a040d040ae103400fc040040684109580420449600a61094c0418419001fa10634081040d003ee112580298431300ce1094c0428424d012e1064007e0418d0202103400fb0431300ca103400fa8431000d61064102d0418a40e61034d028840d040ac103400f9840cd40ba103340ff8400484d8100101a00431040a810c400350425301041064007d8418d81ee103400f9040cd83c41001019f8431040a610c400348419001f41063607b040d003e2103360f08431000ce1064007c8418d0200103400f8040cd03fc10c4d0288431040a4103400f7840cd83c01001019e0431000cc1064102c8418a40e4103400f70401005161001019d8431000ca103400f6840cd03fa109580408401005141065807c043d300b810c4c02f8425600fc1065807b840d303d4103340fe04004066e10f4c02d8431300bc1094003f8419601ec1034c0f4840cd03f610f4c02c0431600ba103640f0040d303c81001019a043d300ae1093404a040d303c61095803e8419601ea10628083843d300aa1095803e0419301ea1063607a040cd83bc103340ef8400d40a01001d056040044268103340ee84496009e10058144840cd03b810640079840074156100110998419001e4100101998419001e21004102784004426410040144840d003b610c40028040d303b410c58027840d003b21001018884310409c103400ec040cd83aa10010188040d003ae112580260425300ca103400ea04004061e10f5a02684316809c1095a029040d303a210010187043d600981034c0e8043d3009a10958028840d3039e103400e984004061a10f4c026040d3039c103400e904196409410641025840cd039a10c410248419681de10658078040cd83901003614084496008e109580470419601da1094800e0419901d8103340e604196408c1064102484196408a10641024040100510100101860419640881064102384010050e10c410230419001e010636075840cd838e100361400419001de1064007704010050c1064007684010050a1125802204256010210040142040cd03961004014184252003610640076040cd039410040141043d3009210664075840cd039210c42025840d0838c1004213f84004061610c640230419301d41004c13f04007052e10c5a0228425680e41004c13e84004061410c580220401304f81094e03304193c0861001018484310809410642074840d083881004213d84007052c10c4c0258419901d2103400e2843190092106640740418d01d410c5a0240425680b21065a07384004061010c580238419601cc10c640230419301d01004c13d04007052a10f4c02184319008a1064c073840d303841004c13c84004060e10c640220419301cc1004c13c0449640841094e052041964080106410208418a40a0103340e08400784e2109400518418dc06e10f4c01f043d3007c1094005104250014010636072840cd83681125901e84253813e103340e00400d4082100290258400741541001109884253813a1064f01e040cd037e1125901d8425381361094c04f040cd037c100350200400a40941001d0548400442601094c04e0419640761064101e840cd4084103340de845590076103340de0449640741094e04d040cd0376100101830425381321064f01c840cd0374100101828449640701094e04b840cd03721094c04c0419640701064101d040cd03701156401c040cd036e1094c04a8419601ca1062807a040cd036c1095804a040d003521001017f0419901c4103340d9840cd03641001c14a0419001c4103340d8842560126103340d804007052610f540040419901b8103340d78425301241065806d8418a01e61002902484004425e1094c0480419601b410c4101b04253011e10628079040cd83341004d01a8400a4090100110970418a01e21002902384004425a10958047043d200001065806c840cd035c1095a0468419681b0103340d68425601181066406b840cd03581034c0d0840ca03b21001017e0431040681034c0d0040cd8330103280ec0400405e610958045840cd0352103280eb8400405e4106590198400a0510106590190418a409e10028143842560114100281430400a050a112580190425601121005813b8400a0508103340d40400a05061064006e040cd034e1002814104313007e1094c0440419640601064101b040d340621034101a040ca409c100121358400405e2103400d084313007c1094c0438419001b6100290230400741501001109604253010a1064006d04253010610c4001f8400405de10c4001f0400405dc10c41018840d00340103360cb8400405d81065901784190406a1001e1380400405d610c41018042530104103360cb04013405e100410198400a408a1001d053840044256100101750401040641002902204007414c100110950400405d21064006c840cd034c109580408401004ee1001c1490431000741095803f840d0033e103340d28431000721064006c040d0033c103340d20400405ca10c4001c0419001ae103400ce840cd034610f4c01b0425600fc103340d10400405c610f4c01a040d6032e1034c0cc040ca03aa1001016f0425600fa10664069840d00338100281408425600f81064c069840d0033610028140043d3c05c1094e03d843d3405a10c4201e8425300f4103420c904496005a1094c03c840d0032a112580158425300f0103400ca0431000821034c0c98400a04fe1001c1488425600ee1002813f0431680661095a03b0401684ec1002813e8431600641002813e043d6805810c5a0180425680ea1064c0650400405b410f580158431000741095803a040d3031e10f4c0160425600e6103400c88400405b210f4c015840d3031c103400c804316005e109640390401304ec1001c1480400405ac112580148425300e21065806284193018e112580138425300e01065806204193018c112580128425300de112580118425300dc1034c0c4040ca03a81001016984313008210958036840d0031a1001c1478425300d81064d01104190405410635017040d0404c103400c6041934042106410148418d405a10341012840d0031610c4c01f8425300d61064d01004190405010635016040d3403c10341012040d00314103290268400484d41001016904313007c1064d00f84190404e106350158418d01a010341011840d00312103290260400484d210010168843d3404410c4201e0425300d410642061840d083001004d00e8400a40861001d0528400442521095803304193403a1001e1378400405a01125801084190018e1125800f84190018c1094c032840d0031010f4d0108431080761094c034841908184103420bf8449600421094c03404190018a103400c384496003e1094c033841900188103400c3043d6805410c5a01b8425680c81065a061840d0030a10f5801484313007a10958031841990184103400c2043d6804c1095a031043d6004a10c400210425600c210c400200425600c01034c0c08400a04f61095a02f8419681821034c0bf04004059c10c4001d0425600bc10664060040d302fa10f4c01404196017e1034c0be04004059a10f4c01384196017c1034c0bd843d300481095802e840d602e81034c0bb040ca03a610010164843d300461034c0ba840ca03a410010164043d6805010c5a01b0425680b81065a05e8418d019410f580138425600b61066405e043d300501095802d041960176103400bd043d3004e1065805d040d002f210c5801a8425900b210010163843d6804810c5a01a0425680b01035a0b8840ca03a210010161843d600461095802b840ca03a010010161043d300481095802b040d602d8103400bb040ca039e1001015e843d30046103400ba840ca039c1001015e0425600aa1002813d0431900661034c0b78400a04f210c640190400a04f010f5801004319006010c4001c8425600a81064c05e8419001821034c0b904004057610f5800f04316006210964029040d302e21001015c843d6003e10c4001c0425600a61064c05e0419001801034c0b8043d300401064c05d84190017e1034c0b704004056e10f4c00f8419301741064005f040d302da10f4c00f0425600a21034c0b6040d002e81001015a043d3003a10c64017840d302d61001c147040040566109580400419640361064100e040cd02d41004013a8431040341065805c8418d81681003613a0400405521065805b8400405501066405a84004054e106640590418d01661001015304193015e106420570401084e610c5800d04196015a1063405884004054a10f4c00c8418d01601034c0b48401304e4100101520419901521064c0550418d0158103400b40401004e210010151843160034106640540418d01561001015104199014e100581380400405421066405304004054010c5a00c84196814a1005a13784004053e1064c00c040d3402a1032900b040c7402e10940008041960026100341238419600241031d0088400d047a1096400784010045e10640009040d0401c1031d0078400d03f41064c008840d30028100400e184259001c1032800a0401002e61093400684007045a1095a0068400704581001c1158431000161095a00604007045410f4e0040425600121064e005043d6000810c5800284310000c106640038400404d010f4d00084313000610c4200104190800e1001c0940400404ce10f590000425300061064200284007024e100101330449600001096400104190000c1001c0930400404ca10f640000425600021064c0020400404c81 5 (unpack 0xe37e28e1ee1ce17e12e0de07e04e02dfedf9df6df4df0deedeededdebde7de6de5de0dddddadd8dd5dd1dcddc6dc0db9db3db0da5da0d9bd97d93d87d81d7dd7ad78d74d71d6dd68d63d5ed5bd57d4cd48d43d3ed3ad36d31d2ad24d21d21d1fd1cd12d0dd08d02cf6cf0ce6cdbcd6ccecc7cc0cbbcb5cb4cb4cb1cadcacca9ca7ca6c9fc9dc97c95c92c8fc8ec8cc86c80c7fc7dc7cc79c6ec6ac68c66c62c5cc57c54c4fc4cc48c42c3ec39c36c31c2cc29c25c1cc19c18c0ec09bfebf8bf3bebbe6be4bddbd8bd5bd2bc9bc4bb9bb3badba7ba2b9cb98b95b92b87b84b7fb7ab70b6ab60b5cb52b4eb4ab43b3cb36b32b2eb24b1eb14b0fb07b03b00afcaf7af2aefaebae1adcadaad6ad3acbac7ac3abeab8ab2aafaadaabaa7aa6aa5aa3a9ea9da9aa9aa99a95a91a8fa87a84a82a80a7ea79a76a6fa6ba68a65a62a5fa5da5aa58a57a55a53a51a4fa4ea4ba46a44a3fa3da3ba36a33a31a2ca2aa26a20a1ea18a15a10a0da0aa0aa09a07a02a009fb9f49f19ee9e79e49e29df9dc9d99ce9cb9ca9c69c39be9bb9b49af9ab9a79a299999499098997e97897497196c96996696195b95895594c94594193b93993693593593293293092f92f92e92c92b92a92992692191d91a91791691291090b9089079018fc8f88f58f08ea8df8d98d78d38ce8c38c08be8b98b78b08ab8a289c89989689589489389088d88a88588388287d87a87687687687187086c86986886185e85a85885785385084b84984684283e83a83283082a82581d81781481080d8098048028007fb7f77f57f17ef7ec7e97e47df7db7d57d27cf7ca7c57c07b77b37af7ad7ab7a67a27a079d79979479078d78978478077c77977677376f76a76676275e75b75575174e74a74974774273e73a73473172c72771f71d71971471170e70b7097057026ff6fa6f86f46f36ee6e96e36e06de6da6d66d56d36cf6cc6cb6c66c06bd6bb6b66b16ad6a66a36a069e69b69969669068b68668167f67a67767266d66866666165a65765465164e64d64a64864664464063c63963563062d62862762362061e61a61961861660f60c6086026015fc5f85f25f05ee5ed5eb5eb5ea5ea5e85e85e75e65e55e55e15de5d65d45d15c75c35c15b95b65b15ad5aa59f59d59659358e58c58858658357d57857657556e56a56455f55d55b55855254f54c54754353e53853453253052c52a52752051d51b51951651250d5045014fa4f84f64f14eb4e94e34de4d84d64d54d44d14cf4ca4c74c54c34c14c04bf4bc4b74b54b34b24ae4ab4a84a44a049b49749549148c48748248047e47b47a47547146e46a46846546346045f45c45845645244f44c44b44343d43b43743243142f42b42842742242141e41941541440f4074034023fd3fb3f83f43f23f23f13ef3ec3eb3ea3ea3e63e53e33de3d93ce3cd3c83c53c33c03bb3b03aa3a539b39839238e38738438138137c37a37637437336e36936136135d35a35935535034d34934734434033e33c33632a32232131c3153133093012fb2f62f12eb2e82e62e52de2d82d32d02cd2ca2ca2c82c42c42c32c12c02bd2bd2bb2b82b72b72b62b62b62b62b42b42b32b12ad2ac2a82a32a129c29929629128e28b28928528227d27c27a27827527326f26c26826426025e25b25625325024c24a24624023d23b23623423323122e22722421c21721521120d20a2062042001fd1fb1f91f71f41f11ec1ea1e31e01df1dc1d91d61d31ce1ca1c81c51c31c21be1bc1b91b01af1ae1a91a71a61a41a219e19a19118c18a18718317e17a17617116d16916716316015d15915715315114c14814414113c13813413212d12912311e1131091000fc0fa0f80f60f10ed0e90e40df0dd0da0d60d20ce0ca0c70c10bd0b80b50b10ae0ab0a50a109b09709509209008808307d07807406f06a06506005e05c05905605204d04704304003e03a03603303002e02a02702402202001f01c01901400e009004000 12 i) (unpack 0xe37e28e1ee1ce17e12e0de07e04e02dfedf9df6df4df0deedeededdebde7de6de5de0dddddadd8dd5dd1dcddc6dc0db9db3db0da5da0d9bd97d93d87d81d7dd7ad78d74d71d6dd68d63d5ed5bd57d4cd48d43d3ed3ad36d31d2ad24d21d21d1fd1cd12d0dd08d02cf6cf0ce6cdbcd6ccecc7cc0cbbcb5cb4cb4cb1cadcacca9ca7ca6c9fc9dc97c95c92c8fc8ec8cc86c80c7fc7dc7cc79c6ec6ac68c66c62c5cc57c54c4fc4cc48c42c3ec39c36c31c2cc29c25c1cc19c18c0ec09bfebf8bf3bebbe6be4bddbd8bd5bd2bc9bc4bb9bb3badba7ba2b9cb98b95b92b87b84b7fb7ab70b6ab60b5cb52b4eb4ab43b3cb36b32b2eb24b1eb14b0fb07b03b00afcaf7af2aefaebae1adcadaad6ad3acbac7ac3abeab8ab2aafaadaabaa7aa6aa5aa3a9ea9da9aa9aa99a95a91a8fa87a84a82a80a7ea79a76a6fa6ba68a65a62a5fa5da5aa58a57a55a53a51a4fa4ea4ba46a44a3fa3da3ba36a33a31a2ca2aa26a20a1ea18a15a10a0da0aa0aa09a07a02a009fb9f49f19ee9e79e49e29df9dc9d99ce9cb9ca9c69c39be9bb9b49af9ab9a79a299999499098997e97897497196c96996696195b95895594c94594193b93993693593593293293092f92f92e92c92b92a92992692191d91a91791691291090b9089079018fc8f88f58f08ea8df8d98d78d38ce8c38c08be8b98b78b08ab8a289c89989689589489389088d88a88588388287d87a87687687687187086c86986886185e85a85885785385084b84984684283e83a83283082a82581d81781481080d8098048028007fb7f77f57f17ef7ec7e97e47df7db7d57d27cf7ca7c57c07b77b37af7ad7ab7a67a27a079d79979479078d78978478077c77977677376f76a76676275e75b75575174e74a74974774273e73a73473172c72771f71d71971471170e70b7097057026ff6fa6f86f46f36ee6e96e36e06de6da6d66d56d36cf6cc6cb6c66c06bd6bb6b66b16ad6a66a36a069e69b69969669068b68668167f67a67767266d66866666165a65765465164e64d64a64864664464063c63963563062d62862762362061e61a61961861660f60c6086026015fc5f85f25f05ee5ed5eb5eb5ea5ea5e85e85e75e65e55e55e15de5d65d45d15c75c35c15b95b65b15ad5aa59f59d59659358e58c58858658357d57857657556e56a56455f55d55b55855254f54c54754353e53853453253052c52a52752051d51b51951651250d5045014fa4f84f64f14eb4e94e34de4d84d64d54d44d14cf4ca4c74c54c34c14c04bf4bc4b74b54b34b24ae4ab4a84a44a049b49749549148c48748248047e47b47a47547146e46a46846546346045f45c45845645244f44c44b44343d43b43743243142f42b42842742242141e41941541440f4074034023fd3fb3f83f43f23f23f13ef3ec3eb3ea3ea3e63e53e33de3d93ce3cd3c83c53c33c03bb3b03aa3a539b39839238e38738438138137c37a37637437336e36936136135d35a35935535034d34934734434033e33c33632a32232131c3153133093012fb2f62f12eb2e82e62e52de2d82d32d02cd2ca2ca2c82c42c42c32c12c02bd2bd2bb2b82b72b72b62b62b62b62b42b42b32b12ad2ac2a82a32a129c29929629128e28b28928528227d27c27a27827527326f26c26826426025e25b25625325024c24a24624023d23b23623423323122e22722421c21721521120d20a2062042001fd1fb1f91f71f41f11ec1ea1e31e01df1dc1d91d61d31ce1ca1c81c51c31c21be1bc1b91b01af1ae1a91a71a61a41a219e19a19118c18a18718317e17a17617116d16916716316015d15915715315114c14814414113c13813413212d12912311e1131091000fc0fa0f80f60f10ed0e90e40df0dd0da0d60d20ce0ca0c70c10bd0b80b50b10ae0ab0a50a109b09709509209008808307d07807406f06a06506005e05c05905605204d04704304003e03a03603303002e02a02702402202001f01c01901400e009004000 12 (i+1)) token

def hintsAt9 (i token : Nat) : Nat :=
  kwHintFind 0x3d34740109431cf8424d47441064f1cf041934742106351d28418ac7381034e1d4040c7874e100431ce8400d47461002b1cd04007c73210f4c1c10419307161034d1bf040c747101031c1d40401646fa100351c384004c61c10f4c1c0842504700109351c20419307141062a1c48401646f8100351c30400ac6f6112581bb8425606f2103281d30401046f01125a1b70449646d8112581b784313c6d610c411b80425686e8109581bb0425386ea109361b98419686fa1064e1be040d6c6d4103591b6840d046e2103371b4840ca46e4100401db0400d876a100121d78449606ca10c4f1b20431046cc1094e1b40424d86ce112581b00431006c4103411b0840ca46c6100401da043d3469c109431a60424d46a81064e1c60419087141034f1a5840d3469a103351ae040cac6801031d1bc84010c68c100351ad0400ac67e1001d1bb04004c61a112581a70425046a0109351a984010469e100351ac8400ac67c1001d1ba843d306a21064c1c5840d6468e1034d1a4840134690100351ac0400746e810013186044964684112581a20424d06be1064e1c4840d64686103411a2840cd46b61004f1a08400d46ae100291af0400746e6100131858449686721125819d0431046761095a1a384256069a109361a2841968710103401d2040cd87361031c1d304016c6701004119e0400dc66e1001d1b904004472a112581988425606b8109361ad840d6072e103281d20400dc6281001d1b884496865a1125919584496065c10c4f1950431046601095a1ac0425606b41094e1ac8424d86ae1065a1c384193870c1035b194840d646581033718b040ca4678103281d1840c746f01005a1d90401387621001c1db04004875c1125919384496065010c4f19304310465e1094e1ab0424d86aa1064e1c28449646461125819284313866c109581aa0425386a6109341af84193870810359192040cd466a1032919d840ca07441004f1910401046601001d1b804004c61410c4f19084310464a1094e1a90424d86881064e1c1840d3c63e10341198840cdc62a1032919d040c746ee1004f18e84010465c100371898400746de100131848425306a21064c1c1040d3463c1032919c840134636100411968400746dc100131840431046481095a1a504256069a109361a18419686fe103401cb840cd872c100411960400dc6241001d1b684004472810c4d190043104646109581a70424d86841064c1c0840ca07401004d18c840104656100371888400746d81125819004310066c109581a60425306a01064c1c0040ca073e1004d18c0401046541003519a0400746d61125818f04259068e109581a48419606fc1005918b8401046521001d1b50400447261125818d842560690106641be840d6462e1032919c040100764100121d684499063210c4d18c043104644109641a304253069e109361a08419606f8103281ce840100762100361d804559062a10c4c19a842590680109401a2840d9072c103281cd84013462c100351998400746d2100111c904559462211564189843d3066010c5a19a04259067e1095a19f0424d06bc1065a1bd840d946241034d18a040cd46661032919b840ca07341005a1d804007076a100121d604559461e11564188043d3065e10c5a19904256867a109341ae8419686f41156618404559061210f4d18504319861810c6418684310861610966187040d98726103641ca040d08724103341ca84019875a1004c1d7040108758100281d78455985fc1156417f843d3460010f4c18084319860610c641820431086041096618284256060c10934183840d9871c103641c7840d0871a103341c8040ca07221004c1d50401087521125a1748449605d410c411758425685e4109361788419685ea1035b173840d645d010341176040cdc5cc10329177840c745e8100401da0400d876610f4c1758425905e010365172040d345ca103291770425605c61066417a840d645c010329171040c745e610f4d16e043d305ba1064c176040d905f61033417e0401087561156416b8418a05e81033417d04013075410c6416d040d905ec1033417c8431c05b210c4016d8425905bc1093416f840d005ee1033417c04013075210c4d1690431045a81093616a84010070a100361bd0431045a2100401ab0400d867a100281b404559459e1095a16a8401006aa100341ae8400a06ce1156516604559059a10f5a1670431685a21095a16a04013065e100281b3043d6c59610f4d1668431685a01095a1698401686381004c194040108620100281b2843d6459410f4d16604310859e1004c19384010861e11564165043d3059c1095816904013064c100401990400a06c81125915e0425385881065915e84193c576106411600418a45861034e164040c7858e1004115f0400d45821001f15d043d3054c109411528424dc542109351540418a855e1034d151840d045481032b150040c7455a1125814d84315401210c4114f0431005501094c15504193055c10628158040d645321034d14d040d0453e10329154840c745581031c1640449605261032816304259052c1095a14a8424d052e1034c162840134522100411490424d451a1064114604496450e1125814404313c50c10c4114484253851e109361470419385441094e14684193c50a10c411428425305181156514184559050810f4c1448431685141095a1458424d05201065a14c0449604f810329140040100768109641408424d05041036513d040d344f61033513e840ca44fe1004c1d9840048756112591360449604dc10f4e138042554010109351398424d04f01064e158040d644da1034f135840d044de1033513a040c7452e100351388400a44ea1001d14104004c428112591318449604ca1093613b8424d04f01064e157840d644c81034f131040d044cc1035912c840d044be10329135040c7452c100351300400745021001310984315400e10c4112e8425904e01064c157040d944ae1035912c040d044bc10329134840c7452a112591288449604a410c4f1280431044a81093613304193855a1031c1630401044a61001d14004004456a1156512604559049a10f4c12a0431684aa1096412c8425684ae109341378419685581034c15f840cd05841004d12704010449e1001d13f8400445681125912204496048c10f550030431384961094e13b0424d04f21064e155840d6448a1034f121840cd44921032912b040c74528100411238400744fc1001310904496047610c4111f043100494109641380419305541035911c840d0447e1032912a840ca05881156511b04559046e10c4c1210425904d41095a1348425004de1065a154840ca05841004d11c0400d44801001d13e8400445661125911904496046810c4e1250424d04f01064e154040d644661034f118840cd44841032912a04496045e10329129840070768100121d504313c45c10c431128431044681094e1340424d84ca1064e153840d3c45810337111840ca44a41031d14984013c454100411178400744f81001310884496444e10c4f113043104466109361320419385461033615c84313445a10c431120431044641093613184193054c10359113840cdc4441032912884496045a10c421240431004941064c152840d6444c1034d114840cd44821032912804559044e10c4d114843104462109361310419305481033615c04313445010c411180425304ce109361308419605441156511204559044a10c5a1240424d04ee1065a1508455944441156411184316848210c4c1210425004cc1065a150040d905721035a15c0425904c01093413a840d944401034d110840cd448010329127840ca05821031d1490400487521156510e84559043c1125600204316847e1096412f8425684bc1093413a04196853e1036415b840d6856c1032815f840c7058a1004d10f8401044421001d13d8455944361156410e04316847c1095a12e8424d04e61065a14f0455944321156410d04316847a1095a12e0424d04e41065a14e8424d04e21036510c040d3443e1033511c040ca449c1032815f040c745221001c1d9843d3443810f4c11a0431684781095a12d8424d04dc1065a14e040d6c42e1034d10f040cd446e1032912684559442a10f60008043d3046610c5a11c8425904b21095a12c0424d04da1065a14c840d3056e1004d10c0401044401001d13d04004456410f4d10d843d3046410c5811d8424d04d81065814d840d9442a1034d10e840cd446c10329126040ca05781187010a843d304621096412b8424d04d61065814d040d3056c10f4c1180431604741095812d04199053011564108840cd056a1004c1d50431c042610c4010a04196043e10370159040d005661033415a040130752100281d58431044141095b104042564412109411060424dc40e1065a1080418a841e103361608400a873010c410fe8419643f8106410ff0418dc3f6106290ff84007860e10c410fb0425304041064d0fa8419043f0106370f88418a43f41001e183042560400106590f90419043ee106290fc8418a04201001e1828455983d610f4d0f6043d303da10c660f78431903e010c420f70424d03fe106421068418d041c1034214904007072210c410f30425684021094c10104196c3c4106590f18419043d2106370ee0418a43e010336130040078608112580f2042560400106650ef8419643c0106410f40418a43de1001e1818419943ba1064d0ef0419043ce106290f7040cd04ea1001e1810455983b0115640ec843d343b410f4c0ed8431983be10c640f18431083bc109660fc8425603f4109340ff841930416106421030418a041c1034c129840d0849e100281b1840070720112580eb8431083d4106590eb04190c3aa106350ed8418a43da103421238400a06c41001e1808455983a4115640e9843d343a810c660f40431903d210c420f38425983ee109580fc0424d03fc1066610204199040a10634105840d08442100281b08431903cc109580fb0424d03fa106650e88419343a8106350ed0418d0414106290f604007860010f4c0eb8431683ca1095a0fa04196c3a01064d0e98418d43b21034c117840168634100281b00400785fe10c580f204196439e1064d0e90418d43b0106290f58400785fc10f4d0e8843d303ac10c660f08431903c610c420ee8425983e6109580fa8424d03f81064c1028419084061034211004007071e115640e78431c03be10c640f00425903e41064c10204007071c112580ea0431c03b810c4c0ef0425903e2109340fd8419c0406106341030418a041a1034012004007071a106590df841934382106350e384007c37010011108040040750109410e18424d43881064d0e00418d438c1062b0df040ca859010c4f0dd0431043761095a0df84190039a106360e6040cd858e100410de0400dc3721001d0e404004441e100101d3843100354103401630401043521001110704004074c1125a0d204496034a10c410d304256835c109580d78424d835a1065a0d9840cd858a10f4c0d304313034e109640d6042568356106280e58401343461001110684496430e10c4f0c30431043101095a0cd84256033a1094e0ce04196838e1064e0e30418a039a103361600400dc2f01001110604004074a112580c204310430a109580cd04193038a1033615f8400dc2ee1001d0d1040044416100101d2042564306109370c10418a83781033615f04496430010c4e0c60425643021094f0bf8425043101064e0e20418a83761002b0ba840044414100101d10449642f810c4f0bd843104302109400ce8424d83261065a0e104193838010356007840cd857a100410c18400dc2ec100290c7840044412100101d08431342fc10c410c00425642f8109410c38424dc2f41033615e040040740112580bf043100318109590bd8425342fa109410c30424d43161064c0e18418a83741033416204004073e115640be0431342fa10c410bf842500338109360c9040cd8576109400cd84199037e106580e08400a431c1001110404004073c115650bd043d3031010c5a0c58425903261095a0c904196837c106280e6040cd0586100410c10400d4314100290c684004440e100101ce0455902f210f4c0c2842590322106580de8418a0396103341610400d43121001d0d084004440c100101cd8425942ec1094d0bc0424d43141062a0dc840d005821002a17e843d342ea109660c704259031e109420c6841998370106280e4040d085741004217e840040730112590b4043d2800610c4f0b38431042da1095a0cb8425603341094e0cc0424d832a1065a0da8419383681064c0db8418a039410356007040cd856e100410b70400dc2c61001d0d004004440a100101cb8449602d4109580cb0419903661001d0cf840044408115640b40431342d210c410b60424d83281064c0db040cd856c115650b2043d302da10c5a0b78431302e4109640c88425683201065a0d8041960364106280e4840d305721004d0b304007433c1001110184004072c118700b2043d302d810c580b80431302e2106580d8840d3057010f4d0ab043d302ae10c640ac8431082b0109340b1040040722115660a504559029610f4d0a6043d3029a10c660a88431902aa10c420a80425982bc109580af8424d02c41034c15a840d085681006617c8401305f41004217c0400a05f8100101c8043d3428e10f4c0a48431982a610c640aa84310829e109660ae0425602ba109340b08419302dc10362006840d085641002817d84004071e115640a28431c02a210c640a90425902b61006417b04004071c10c700a70431302a0109640ad0424d02c0103401598401005ee100101c68424d426a1064d0980418d427c1062b08e8400ac2341001f00e0400444041093509a0424d0288106410970418d427a1062b08e040d34258109350998424d02861065909584190425a1063509e0418ac2361032a1570419642501064d0948418d42761001f00d840044402100101c60419642481064d0930418d42741004d0928400d426c1001f00d040044400100101c584250425e109350990400407141064d0910418d4272112580900424d02801065908f8419042461063509c040d9423c1033509b840cd055e1032909f840ca05601001216a84004071210c4108c8418d83961003708c0400742c4100110ff84310422c106580e50400dc228100110ff04196422a1064108b0418a42321001f00c8400443fa10c4108a841900394106360e48400dc2261001d0b08400443f810f4c08b041990392106280e58400d422e1001d0b00400443f6106650898419342281063508b8418a42301001e16f84310421c10c40089042530260106400e28418d837a100410880400dc20e1001d0af8400443f4112580858425602481006508404010421e1001d0af0400443f2100101c404496021410c4d08484310421a10c4008884253025610936091840d0055a10336156042538288109360a104190420c1063707f8418a42241003707e04007c03010f4c082043104206109400a18424d82821064d0800419042021063707f0418a42221033707e840cd855610c4107a84256827a1094c09f0424d82721064c0db8418a038a1004107b0400dc1a2100110fc0449601e41095809d041990366100650778400443ee112580788431341e010c4107a0425302781093609c0419603681064c0db040cd853e112580760431341d610c410770424d826e10364151040cd853a100101c28431041d41064d0748419041ec1063706b0418a42201095809b0419641cc106290878401905ea1095a09a04253026a1064d0728419041ea1063507d8418a421c1035b0710401041d41001f00b8400443ec1125807184313020410958099042530266109340a00419641c01064d0708419041e81063507d0418a421a106280e2040d941be10341077040d005501001216a04004070810c4107284310020c1095a0970425302601093609104190036e106360d90401041d2100370680400742ba100110fa8431341bc10c4107204310020a1094c0988424d82421064d06e8419041e61063706a8418a42181035906d040d041da10340153840cdc1a61033614e0401641b21004107404007c02c100121698400443e8100101c18419041e41062908584004070410c41071843100208109360900419341b8106410788418dc1a810629085040d041d810340153040cdc1a41033614d84004070210c4008104253025e1064d06d8419041e01063507c8418a4212106280e1840d641b010341075840d0054a1033507c040cd05541001216904004070010c410710425602581125806e0431041c210c40080842530256106400db0418d836210340152040cd85341095809384190036a103540060401041ce1001d0ae0400443e6100101bf8425602481006506b8401041cc1001d0ad8400443e4100101bf0449601b810c4d06d8431041c010c4008004253025a1093608f841900368106360d8040d005461033614c84256024c106400d984256024a1065906b8419041de106290840401005ea10c4d06c0431041be1093608f040d005441033614c043d301ea10c4c07d8425982381095808e841960364106280de8401341ac1003507b8400742b4100110f88455901a810f4c07a0431601f210c4c07d04256023610940091841990360106580d8840d30540103341548455901a410f4c0770431601f01093409f840dc05301034c14e8400406f410f4c075042560234106590680419341a21063507b8418a420e1001e16f043d3019e1004c17a0431041901095a09404190035e106360d6040cd852c100370610400742b2100110f80400406f210c6506184310418e10c400670418d83561033614a84496018a1095809304190035c10059062040104194100110f784496818610c4006604190035a1033414b840104192100350658400742b0100110f704496018210f4f06004313819c10c42066841908350106340d5040d085281004305f0400a419e1001d0ab8400443da1156605e043d3417a10c66065043108192106420d18418d0352103421488401985e61002817a043d6817e10c6406404316818e10c400660424d02321064c0d304190034e1004d05e8400742ac100110f6043d3018210c5a06304193034a1034c1498400406ee10c580628419303481004d05e0400443d610f4c05f8431c018610c640620401305e61125805e8431c018410c400658424d02301034c14904310417610340147840cd8516100101b40455941721095a08f040d0051c103341480400406ce1156505b04559016e10f5a05c0431681761095a06f840d30512100101b3043d6c16a10f4d05b8431681741095a06d040d30510103421420400406ca10f5905a043d3416c10c4205c840d3050e1034214184559016810f4c05c0425601b01034c143040d00514100101b204310415e1065b055841964158106410590418dc14a103361408400d85e01125805684256024a10665054041964152106410588401005e41094800e84199414c1064d053841904160103341410401005e21156605084559014410f4d051843d3014810c6605404319015810c420538425982101064c0d10419083421034c140040d084fe1004c1778401085dc1001c17e0400406c6112580500431081661065904f84190c13c106350520418a419e1034213f0401085da1001e16e8400406c41156604d84559013810f4d04e84319816210c640590431081601096607784199833e106640d00418d03441034213d8401305d8100421728400406c210c640578419941341064d04e8418d41461004c1758400785b810f4c05004316815c1095a06c84196c1321064d04e0418d41441034c13e0401305d4100101b004316015a1065904c041934136106350508401305d210f4d04d043d3013e10c6605504319015810c42053041930340106420cf040d880161034213d0401305d0100421720400705f61156404c0431c015010c640548425901ae1064c0cf8401305ce1125804e8431c014a10c4c0538419c033c106340d0840d004fa100581730425002861064d0490418dc10e10629067040cd84ec112590470449601201094e0a08425302841065904784193c11a106410488418a419a1033504b840cd04f21003504b0400a41661001f00a8400443d4112590448449601161094e0a00419641141064f04404190411810629066040cd04f0100101af84559410c1095a09f840d004e4103281480400406ba10665041841934108106410428418a41961033413a8400785b610c410400425682761094c09f041968332106580cd0418a035e1033612f8400dc0b6100290590400443d2100101ae043d2000410c6503d8431040fe1094c09e0419603301033612f0449600fa1095809d04196032c106280d70401640f8100290588400443d01156503c8455900f41125a03d843d580021095a09c042560272106640ca841968328106280d6840cd04e8100410408400d410a100290580400443ce100101ad8431040f01034c133840cd84b8103281478400406ac1156503b04256826e1035a130840cd04e4103281470400406aa1125803a04256026c106650388419640e4106290650401605c6100281790419940de1064d03804190410210629064840cd04e2100281788449640d810c4e0498425382641094c09a8419640d6106410400418a41901002905784007c028100110f30400406a8115640360431301281094c0998419940d2106590350419040fe10629063840d340da1034103c040ca4176103281468400485a2100101a98431340d010c4103704310012a1094c0988419640c81064103f0418dc0ba10629063040d340cc1034103b840d004d01033702e040cd84b61032905d0401340ca1004103a8400a415c1001f0098400485a0100110f28400406a4106590318419040fa106290628401040e81002905684007c024100110f20400406a211258033843100128100101a80431040da10340133840cd84b410c4d0338431040d8100101a70431040d61095a095042530260106400cd0418d83221033612c8400dc0b4100290560400742aa100110f184004069a112580338431001261094c09784004069810964094042560252106400cc8400a41561001d0aa0400443c4100101a58431940c410c410350431001241094c096841900330106360c8040cd84b01095809384190032e100410398400a41541001d0a98400443c2100101a504256024c106400cb0401040e4100290548400742a4100110f0040040692109580928419940c21064103e0418a4188100401718400785b4106590310419040f610629061840cd04e010c410348425302561033612b8449600c6109580920401640c2100410388400a41501001d0a88400443be100101a38455940c010c4004604256824610340133040cd04de100410380400d4108100290538400742a0100110ef04004068a10c400458425682421065b02f8419040f410340132840cd04dc100101a20455940bc1125a0310431001141095a08f842560244106400ca840d004c8103341368401040de100350418400a414c1001d0a78400443ba100101a1843100112109580900419940bc1064d0300419040f21034103b040d004c610335043040cd04d81032905c84004859e100101a10461c00bc10c4004404190032810340131040cd04d61096408f040d004c210f4c04004256023a106640c88418a0358103341350400d41041002905284007429c100110ee04004068010f4c03f842560236106640c80418a035610334134843d300f01035812d040d304b81032814584004067a1095808d0419940b41064d02d8418d410410629061040d004c0100281780400785b21125902c0449600b210f4f02b8431081221094e088842530224106280d5040d084ac1004302a8400a41481001d0a68400443b6115660290455900a610f4d02a0431980e210c4203804259821e109580880418a03521034c129840d0849c100661710400a05de1001c17d0455940a011564028843d680ac10c640358431680d210c4004604256821a109580870424d02321064c0c2840d304a81004d02a0400a41461001d0a60400443b41001019d843d6c09e10f4d028843d300b210c5a0320425682181064c0c20419082f21034c129040d0849a1005b0268401340a610029051040074296100110ec84004067410c580318425602161004d0290400a41421001d0a50400443b01001019c843d6409c10f4d028043d300b010c420300425602141034c128840d0849811564027043d300ac10958084840d304a01034012a8431900c2109700840401305c41001c17c8449600a810c7002d043100108109640838424d0230106580bb8419003121034c1278400a05dc1001c17c043d3c08e10c4e04a8431081201094e08284193c0861064301d8418d40b210629060840d0c0721034212304013c0841002905004007c022100110eb84496407c10f4f01e84313812410c420478425382001094c0830419082e81034212284010c06e1002904f840074292100110eb043d3408c10c420470425302081065901f04190c0741063502c040d0c0701034212204496008c1094c08184196407a1064d0208419040981063502b8418a418010341025040d004961125802204316012610c4c04a0425302041065901e041934080106410258418d40ac106340c60418a417e1034d01f840d0409210340125040ca41701001216704004066c1156401f043d3408210c42046842530202106420b9840d084861156501d04559007610f5a02604316810e10c4c0488425681fc1095807f8419902e81065a0b98418a0350103401248401040901002904f040074290100110ea8455940701156401c843d6809410c4004b8425681fa10c4004b0425601f81066501b8419040901063502a8418a417c1034c1238400a05da1001e16c04559406a1156401b0431001181095a07d0425601f6106640b90419682e2106280d3840d304841001019a84559006610f4c0258425601f2106640b78419602e01034c12084559006210f4c0248425601f01035811d040d3047a1032814504004066410c700410431301081096407b8424d022e106340c4840d004801001c17b84495000a10c420408425601ec106640b7040d0843e1002817604559405e11564018043d6809610c640400431680fe1095a07a0425601ea1093408b0419902da1065a0b60418d030a106280d30400a413a100110ea043d6c05c10f4d0180431680fc10c4203d0425681e61065a0b58418d0308106280d2840d0843c1005b0160400a4138100110e984004066210c5803e8425601e4106580b50418a03481002904d8400443a410f59016843d3405e10c4203c8425601e2106640b4040d0843a1156401684495000010f4c0258431c00f6109580780419902ce106580b4840d0047e10c6403e0425c01de1156501504559005610f5a0248431680f01095a077040d684601032814484004065e10f5b014843d3405610c5a03b8425681da1035a115840d084341032814404004065010f59014043d3405410c4203b0425601d81034210c840ca050e1001019384559005010f4c0248425601d610358114040d0047a1032814304004064c1095807504199404e1063502a0418a417a100281758431680ea1095a07404196c04c10635029840d3045e1005a1708400a05d41001e16b8431600e8106590128418d40a41062905e0400a05d210f4d0138431980e610c420378425981ce109580748419302dc106420b3040d880141034210c0400a05d0115640128431c00e210c640390425901cc100641700400a05ce10f5a0228431680dc10c400458425681c81065b0120419340601064101b0418d40a21035b011840d340561034c11a040ca416e1001216684004064a11565011043d6807810c640358431680d410c400450425681c0109580728424d022a1064c0b68419002e41034c11984013404e1002904d04007428e100110e884004064810f580220431900d810c400448425601c61066501104193405e1064101a8418d40a0106340c0040d340541034c119040ca416c1001216604004064611870011043d6008010c64034843100110109580708419302d8106400b8840d3046210f5801f8431600da1096406f840d3046010f4c0228431600d01095806f0419640421064d01704190406810635027840d6403e1034d014840d3045c10341019040d004781032905a84004859610010190843d3008810c580338419640401064d016841904066106350270418d02fc1034d014040d3045a10341018840d004761032905a04004859410010190043d6404210f4d012043d3008610c640320431080be1095806e8419302d6106420b2840d304581034210b84016403c1004d0130400a41321001d0a30400443a01001018f8431900c61064c0b504013404a1002904c04007428a100110e784004063c10f5900f843d3404610c580330425901b41034c115840d0842c1001018e043d3008410c580328425901b21065900f04193405810635026840d304541004c1708400785ac1001018d04559004010f4c0200419302d2106400b8040d3045210f4c01f8425601b01034c114040d0047410f59010043d3404410f4c01f0431080bc1095806e0419302d0106420b2040d3044e1034210a84559004010f4c01e0431c00c41095806d8419302ce106400b7840d3044c1034011c8431c00c21096406b8401305c01001c17b0431300e01096406b0419c02cc106280d1840d004701002817304496006010f6601a043d6006c10c6602e8425981aa106660b28418d02f210358111840d0046e1001018a84496005e10f64019843d6006a10c4c0300425901a8106700b2040d604441034011b04496005610f660190431980b810966069840d9842c1035810d040ca05081001018804496005410f6401884310010c10964069040d604321032814184004061e10c7002d84310010a109640688424d0228106700b18418d02ee1034c1108400a05ca112580138431c00b410c400418425901a0109340898419602c61034c1100400a05c810f4d00c8419902c2106420b00418d02c41004216f84004060e10f4d00b843d3003010c5800e0425301ec106580ae8419082b4106340af8401085bc10010183043190034106640ad8418d02bc10010182843d3402810c6600d843160038106660aa0419902aa106420a70418d02b2103421098401085b21001018204559002410c6400d0419c02a2106640a90401905b410010181842530102106700a78419602a0106340ac040d004281004016d84004060411564008843d3802a10c5800c0424d019e106640a4841938290106400a68418d02ae1034e1090401385b01003416e84004060210f7000a04319002e10c4000c8419c028e106400a60418d02ac1003416e04004060011258008843d9802610c6600b04199828c106400a5840d604221006616b0401605ae1001017f843d90024106640a28419002941001017f0425900181064c007040d3401410329005840c7401a1004011a84319800e10c400040425980121001c15884496400010f58001043d38002109640018419380081001c0e70400405921 6 (unpack 0xa4da40a38a30a2ca19a14a0fa009f99f19e59d69cf9ba9b39a499598d98297896e96695f95594b93b9349259149069018fc8f68f28ef8e88e38df8da8d38cb8c68c08b58ac89f89d89789588e88c88a88388087886886085985084683882982081480b8077f97f37eb7e37dd7d87d37cb7c27b37ad7a779f79578877e77877477176976075a75374d74273873172b71a7117036fa6f06ea6de6d86ce6c86c26b76b26aa6a369668d68967f67166a66065a65464763d63762e61b6166106025fc5f65e55d85d25cb5c45be5b75b15a95a65a459859358f58f58a58457e57957056956155a55054754253a53352e52a5205105054f14ee4e24d44d24ca4c34bd4b34b14ac4a749d49348c48548347a47546f46745c45344944444043e43c43743342e42742041b41540e4084023f23e83da3d43cb3c63ba3b43ad3a839a39138c38637b37536e35f35a35434d34733c32f31a31230f30c3092fe2fa2f32ec2e52de2d82d42d12c92be2b72a929d29829628c28728227a26e26125124223b23422f22b2212132071ff1f61e61e01d11cc1c31b91b31ac1a519f19118417e17817016e16615e15715014b14313e13412e1201101020fa0f60e70d90c90c20bb0b10ac0a809f09709308d08307b07306c06405c05604d04903f03903202601e01501100b007000 12 i) (unpack 0xa4da40a38a30a2ca19a14a0fa009f99f19e59d69cf9ba9b39a499598d98297896e96695f95594b93b9349259149069018fc8f68f28ef8e88e38df8da8d38cb8c68c08b58ac89f89d89789588e88c88a88388087886886085985084683882982081480b8077f97f37eb7e37dd7d87d37cb7c27b37ad7a779f79578877e77877477176976075a75374d74273873172b71a7117036fa6f06ea6de6d86ce6c86c26b76b26aa6a369668d68967f67166a66065a65464763d63762e61b6166106025fc5f65e55d85d25cb5c45be5b75b15a95a65a459859358f58f58a58457e57957056956155a55054754253a53352e52a5205105054f14ee4e24d44d24ca4c34bd4b34b14ac4a749d49348c48548347a47546f46745c45344944444043e43c43743342e42742041b41540e4084023f23e83da3d43cb3c63ba3b43ad3a839a39138c38637b37536e35f35a35434d34733c32f31a31230f30c3092fe2fa2f32ec2e52de2d82d42d12c92be2b72a929d29829628c28728227a26e26125124223b23422f22b2212132071ff1f61e61e01d11cc1c31b91b31ac1a519f19118417e17817016e16615e15715014b14313e13412e1201101020fa0f60e70d90c90c20bb0b10ac0a809f09709308d08307b07306c06405c05604d04903f03903202601e01501100b007000 12 (i+1)) token

def hintsAt10 (i token : Nat) : Nat :=
  kwHintFind 0x125a09804496425c1125809884313c25a10c410990425682701095809d0425382721093609b8419682801064e09f840d6c25810359097840d0426a10337094840ca426c103280a0840c7427c1005b09584013c2541004109a0400dc2501001d09e84004c24c1156508c04559023210f5b08b843d3423410c5a08e0431082361095a08e840130266100420938400a027810c410878425382221064f0870449641fa1125807f84313c1f810c4307c8431042021093608484193822a1035907f040d3c1f61033707c040ca420c1031d0898401042001001d08604004c1da115650780455901e410f61000843d341ea10f4c0808431682061096408404256820e1093408504196822810365078840d6c1de1034d07b040cd420410329082840ca022c1031d0890401341e61004107b840074216100130760455981bc1156406f843d341c010f4c0710431981ca10c640730431081c8109660740425601d21093407504199c1b81066506e8419341c21064306d8418d41c6106340758418a41ce1034c080040d081ee1002809d84007824a1125906784313c19c10c4106884256c1981095906804253c19a1094106a0424dc1961065a06d0419381b21062a06c040cd822c100410690400dc1921002b0640400441d6100100a084310416410659058841904168106370580418a416a100410598400dc15e1001f0060400441d410c410518431001561095a05e04253017a1093605b841934142106410548418dc12810629057040d6c138100410528400dc1221001f0058400441d21125804f8425601721066504b841964132106410540418a415a1062806d04019412c1004105204007c014100110740400402801125804f04313413a10c410510431001541095805c0425301761093605b0419641301064d04d84190414e106370498418a41581062806c840d9412a10341053040d0022a10337049040cd82281001208e84004027e1156604384559011010f5b043043d3411210f4c04584319811a10c6404784316811c10c4204604259812e1093405a8419301ac1064206a8418d01ae1034c089840d0822410067042840134114100430420400a41201001d0610400441ce1001009f0455940fe11564040043d6c0fc10f4d04084316810610c4204104256812a1034c088040d0821a1001009e0455980ea1156403b043d340ee10f4c03c8431980f810c6403e8431080f61096604b04199c0e61066503a0419340f0106430390418d40f410629048040d3021810342085840130248100420918400782421001009d8449640bc10c4f02e0431040c81095a05d0425381701094c05e84196c0b61065902e8419040d8106370268418a411e103360840400dc0941002903e84007c012100110730400402741156402f0431940ac10c4d0300431040c610c400388425301761066502a8419640b4106410358418dc09810629047040d340be10341034040cdc09610336083840ca4106103280888400482381001009c8449600c21095805c8419940a81065902c0419040d4106290468401640ae100410330400a40f81001f0040400441ca1001009c0455940a0115640290449680ac10c4003784256816c1095805b8419940a21065b0278419340a6106410348418a41181035b027040d040ce10340084840cd40dc10334085040ca4104100410328400d40da1002903d84007c00e1001208d8400441c81001009b84559808a1156502204559008c10f5b021843d3408e10f4c0248431980a810c6402e8431680aa10c4202984259815a1095a05604256015c1093405a8419301a6106420650418a01ae1034c083040d0820a10067021040134090100430208400a40f41001d0608400441c61001009b04496407c11258020043d3c07a10c4e0388431080e01094e0550425301561065901f84193c0761064301d0418d409210629045840d0c0721034208204010c0701002903c84007c00c100110710455980601156501784559006211256000043d6c05c10f4d0190431980d410c640360431680d610c420348425981501095a0538425601521093405a04199818c1066406384196818a106340698418a01ac1034207b04019c05a1004d01984010c01c1002903c0400441c21001009a84559405411564015843d6c05210f4d0160431680d010c4203384256814c1035a07d040d081e8103280880400402661156601304559004e10f4d0140431980cc10c42032842598148109580528424d01661066701204199404a1064d01984190c026106350240418d01a410629045040d3020010342079840198244100280920400782401156501084559004610f5a01e0431900c810c5a0318431000de1095a051042560146109340590419940441065b0100419340641064101b8418d408e106340688418a41121035b00f840d340581034c080840ca4102103280878401340501002903b84007c00a1001208d0400441c010010099043d6c03c10f4d011843d3008010c5a0310431080a41095a05004196c0381064d01884190c024106350230418a41101035b00d040d340561034c07f840d0c02010342079040ca41001005b00c84013404e1002903b04007c0081001208c8400441be100100988431600c21095804f8419640361064d0180418d408a1062904384013404c1002903a84007c0061001106f0400402601156500b043d6c02a10f4d011043d3007e10c6602c8431900ba10c5a02d0431080a21096604d042568130109580508424d01621064c06384190818810362001040d301fc1034207884013404a100430068400a40e81001d0600400441ba10010097843d6403a10f4d010843d3007c10c6402f0431080a01095804f04199402c1064d01784190c022106350220418d019e1034d015040d301fa10343007840d081e01032903f8400482301001009704559003a10f4c01e0431c00ac10c6402e0431600c01095804e84199402a1065900c04193405c1064101b0418d4086106340670418a410c1035900b840d340521034c07e040d0406a10340081840ca40fc1001208b84004025a1156400d8431c00a810c6402c0425c012e1096404c84193018c1006500a0401340481002903984007417e1001106e04004025810c6402b8425c012c1066500a04193405a106350210418a410a1004c09104007823e1187000b043d6403010f4d010043d3007610c6402a84310809e1095804d84193018a10642061840d301f610342077843d6402e10f4d00f8431600be10c4202704259012a1034c07d040d081dc118710088461c002411258019043d9806c10f5801b8431c009a10c660260431300a610966049842590128109340580419c0188106660618418d01941062806a840d601f0103400810401640261004101a0400a40e41001d05f0400441b6100100948461c401e1187000804496005810f6601a84319809610c4003704259812410366077040d601e81032808684004024e112580140431c009410c40036842590122109340578419c401a10659007041904068106350208418d019210629042040d301ee1002809184007823c118720018461c00081125900284496000c10f72004043dc001210f4e0038431c801410c64005843100018109580198424d01201067205f8419c01801064e05f04190018210634061040d601da1034e0760401c823e1005809004013823c1003409084004024a1 6 (unpack 0x9ca5a9424d8fa29852037e9ec781cc6d5ab65d865cd6753d3548d093f8ea33cb72b09520c6e1885a13c480c42606000 10 i) (unpack 0x9ca5a9424d8fa29852037e9ec781cc6d5ab65d865cd6753d3548d093f8ea33cb72b09520c6e1885a13c480c42606000 10 (i+1)) token

def hintsAt11 (i token : Nat) : Nat :=
  kwHintFind 0x55980161156500484559001810f5b004043d3401a10f4c00884319802810c6400b04316802a10c420098425980361095a00d0425600381093400e84199c00e1066500504196c00a1064d00804190c006106350090418d003c1062900c840d6c0081034d007840d3004210343001040d080401032900c040ca00441006700304013401c100430008400a402e1001f0000400480461001100f8400400481 7 (unpack 0x940 6 i) (unpack 0x940 6 (i+1)) token

def c0b0Hints : Nat → Nat → Nat → Nat
  | 5 => hintsAt5
  | 6 => hintsAt6
  | 7 => hintsAt7
  | 8 => hintsAt8
  | 9 => hintsAt9
  | 10 => hintsAt10
  | 11 => hintsAt11
  | _ => fun _ _ => 0

noncomputable def rootCheck (token : Nat) := kwClosed c0b0Maps (c0b0Levels 11) (c0b0Memo 11) (rootState c0b0Stock 11 token)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart0 : treeBlock 0 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart32 : treeBlock 32 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart64 : treeBlock 64 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart96 : treeBlock 96 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart128 : treeBlock 128 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart160 : treeBlock 160 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart192 : treeBlock 192 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart224 : treeBlock 224 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart256 : treeBlock 256 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart288 : treeBlock 288 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart320 : treeBlock 320 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart352 : treeBlock 352 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart384 : treeBlock 384 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart416 : treeBlock 416 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart448 : treeBlock 448 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart480 : treeBlock 480 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerified : treeBlock 0 512 rootCheck = true := (@treeBlock_merge 0 256 256 rootCheck (@treeBlock_merge 0 128 128 rootCheck (@treeBlock_merge 0 64 64 rootCheck (@treeBlock_merge 0 32 32 rootCheck rootVerifiedPart0 rootVerifiedPart32) (@treeBlock_merge 64 32 32 rootCheck rootVerifiedPart64 rootVerifiedPart96)) (@treeBlock_merge 128 64 64 rootCheck (@treeBlock_merge 128 32 32 rootCheck rootVerifiedPart128 rootVerifiedPart160) (@treeBlock_merge 192 32 32 rootCheck rootVerifiedPart192 rootVerifiedPart224))) (@treeBlock_merge 256 128 128 rootCheck (@treeBlock_merge 256 64 64 rootCheck (@treeBlock_merge 256 32 32 rootCheck rootVerifiedPart256 rootVerifiedPart288) (@treeBlock_merge 320 32 32 rootCheck rootVerifiedPart320 rootVerifiedPart352)) (@treeBlock_merge 384 64 64 rootCheck (@treeBlock_merge 384 32 32 rootCheck rootVerifiedPart384 rootVerifiedPart416) (@treeBlock_merge 448 32 32 rootCheck rootVerifiedPart448 rootVerifiedPart480))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Roots : kwCheckRoots c0b0Stock c0b0Maps (c0b0Levels 11) (c0b0Memo 11) 11 = true := rootVerified

noncomputable def checkAt4 := kwCheckNodeIn false c0b0Stock c0b0Maps levelsAt4 (c0b0Levels 3) emptyTable (c0b0Hints 4) 4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified4Part0 : treeBlock 0 2 checkAt4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified4 : treeBlock 0 2 checkAt4 = true := verified4Part0

noncomputable def checkAt5 := kwCheckNodeIn false c0b0Stock c0b0Maps levelsAt5 (c0b0Levels 4) emptyTable (c0b0Hints 5) 5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part0 : treeBlock 0 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part8 : treeBlock 8 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part16 : treeBlock 16 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part24 : treeBlock 24 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part32 : treeBlock 32 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part40 : treeBlock 40 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part48 : treeBlock 48 1 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5 : treeBlock 0 49 checkAt5 = true := (@treeBlock_merge 0 24 25 checkAt5 (@treeBlock_merge 0 8 16 checkAt5 verified5Part0 (@treeBlock_merge 8 8 8 checkAt5 verified5Part8 verified5Part16)) (@treeBlock_merge 24 16 9 checkAt5 (@treeBlock_merge 24 8 8 checkAt5 verified5Part24 verified5Part32) (@treeBlock_merge 40 8 1 checkAt5 verified5Part40 verified5Part48)))

noncomputable def checkAt6 := kwCheckNodeIn false c0b0Stock c0b0Maps levelsAt6 (c0b0Levels 5) emptyTable (c0b0Hints 6) 6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part0 : treeBlock 0 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part8 : treeBlock 8 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part16 : treeBlock 16 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part24 : treeBlock 24 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part32 : treeBlock 32 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part40 : treeBlock 40 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part48 : treeBlock 48 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part56 : treeBlock 56 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part64 : treeBlock 64 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part72 : treeBlock 72 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part80 : treeBlock 80 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part88 : treeBlock 88 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part96 : treeBlock 96 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part104 : treeBlock 104 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part112 : treeBlock 112 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part120 : treeBlock 120 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part128 : treeBlock 128 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part136 : treeBlock 136 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part144 : treeBlock 144 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part152 : treeBlock 152 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part160 : treeBlock 160 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part168 : treeBlock 168 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part176 : treeBlock 176 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part184 : treeBlock 184 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part192 : treeBlock 192 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part200 : treeBlock 200 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part208 : treeBlock 208 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part216 : treeBlock 216 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part224 : treeBlock 224 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part232 : treeBlock 232 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part240 : treeBlock 240 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part248 : treeBlock 248 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part256 : treeBlock 256 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part264 : treeBlock 264 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part272 : treeBlock 272 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part280 : treeBlock 280 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part288 : treeBlock 288 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part296 : treeBlock 296 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part304 : treeBlock 304 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part312 : treeBlock 312 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part320 : treeBlock 320 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part328 : treeBlock 328 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part336 : treeBlock 336 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part344 : treeBlock 344 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part352 : treeBlock 352 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part360 : treeBlock 360 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part368 : treeBlock 368 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part376 : treeBlock 376 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part384 : treeBlock 384 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part392 : treeBlock 392 7 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6 : treeBlock 0 399 checkAt6 = true := (@treeBlock_merge 0 200 199 checkAt6 (@treeBlock_merge 0 96 104 checkAt6 (@treeBlock_merge 0 48 48 checkAt6 (@treeBlock_merge 0 24 24 checkAt6 (@treeBlock_merge 0 8 16 checkAt6 verified6Part0 (@treeBlock_merge 8 8 8 checkAt6 verified6Part8 verified6Part16)) (@treeBlock_merge 24 8 16 checkAt6 verified6Part24 (@treeBlock_merge 32 8 8 checkAt6 verified6Part32 verified6Part40))) (@treeBlock_merge 48 24 24 checkAt6 (@treeBlock_merge 48 8 16 checkAt6 verified6Part48 (@treeBlock_merge 56 8 8 checkAt6 verified6Part56 verified6Part64)) (@treeBlock_merge 72 8 16 checkAt6 verified6Part72 (@treeBlock_merge 80 8 8 checkAt6 verified6Part80 verified6Part88)))) (@treeBlock_merge 96 48 56 checkAt6 (@treeBlock_merge 96 24 24 checkAt6 (@treeBlock_merge 96 8 16 checkAt6 verified6Part96 (@treeBlock_merge 104 8 8 checkAt6 verified6Part104 verified6Part112)) (@treeBlock_merge 120 8 16 checkAt6 verified6Part120 (@treeBlock_merge 128 8 8 checkAt6 verified6Part128 verified6Part136))) (@treeBlock_merge 144 24 32 checkAt6 (@treeBlock_merge 144 8 16 checkAt6 verified6Part144 (@treeBlock_merge 152 8 8 checkAt6 verified6Part152 verified6Part160)) (@treeBlock_merge 168 16 16 checkAt6 (@treeBlock_merge 168 8 8 checkAt6 verified6Part168 verified6Part176) (@treeBlock_merge 184 8 8 checkAt6 verified6Part184 verified6Part192))))) (@treeBlock_merge 200 96 103 checkAt6 (@treeBlock_merge 200 48 48 checkAt6 (@treeBlock_merge 200 24 24 checkAt6 (@treeBlock_merge 200 8 16 checkAt6 verified6Part200 (@treeBlock_merge 208 8 8 checkAt6 verified6Part208 verified6Part216)) (@treeBlock_merge 224 8 16 checkAt6 verified6Part224 (@treeBlock_merge 232 8 8 checkAt6 verified6Part232 verified6Part240))) (@treeBlock_merge 248 24 24 checkAt6 (@treeBlock_merge 248 8 16 checkAt6 verified6Part248 (@treeBlock_merge 256 8 8 checkAt6 verified6Part256 verified6Part264)) (@treeBlock_merge 272 8 16 checkAt6 verified6Part272 (@treeBlock_merge 280 8 8 checkAt6 verified6Part280 verified6Part288)))) (@treeBlock_merge 296 48 55 checkAt6 (@treeBlock_merge 296 24 24 checkAt6 (@treeBlock_merge 296 8 16 checkAt6 verified6Part296 (@treeBlock_merge 304 8 8 checkAt6 verified6Part304 verified6Part312)) (@treeBlock_merge 320 8 16 checkAt6 verified6Part320 (@treeBlock_merge 328 8 8 checkAt6 verified6Part328 verified6Part336))) (@treeBlock_merge 344 24 31 checkAt6 (@treeBlock_merge 344 8 16 checkAt6 verified6Part344 (@treeBlock_merge 352 8 8 checkAt6 verified6Part352 verified6Part360)) (@treeBlock_merge 368 16 15 checkAt6 (@treeBlock_merge 368 8 8 checkAt6 verified6Part368 verified6Part376) (@treeBlock_merge 384 8 7 checkAt6 verified6Part384 verified6Part392))))))

noncomputable def checkAt7 := kwCheckNodeIn false c0b0Stock c0b0Maps levelsAt7 (c0b0Levels 6) emptyTable (c0b0Hints 7) 7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part0 : treeBlock 0 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part8 : treeBlock 8 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part16 : treeBlock 16 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part24 : treeBlock 24 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part32 : treeBlock 32 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part40 : treeBlock 40 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part48 : treeBlock 48 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part56 : treeBlock 56 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part64 : treeBlock 64 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part72 : treeBlock 72 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part80 : treeBlock 80 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part88 : treeBlock 88 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part96 : treeBlock 96 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part104 : treeBlock 104 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part112 : treeBlock 112 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part120 : treeBlock 120 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part128 : treeBlock 128 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part136 : treeBlock 136 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part144 : treeBlock 144 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part152 : treeBlock 152 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part160 : treeBlock 160 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part168 : treeBlock 168 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part176 : treeBlock 176 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part184 : treeBlock 184 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part192 : treeBlock 192 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part200 : treeBlock 200 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part208 : treeBlock 208 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part216 : treeBlock 216 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part224 : treeBlock 224 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part232 : treeBlock 232 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part240 : treeBlock 240 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part248 : treeBlock 248 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part256 : treeBlock 256 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part264 : treeBlock 264 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part272 : treeBlock 272 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part280 : treeBlock 280 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part288 : treeBlock 288 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part296 : treeBlock 296 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part304 : treeBlock 304 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part312 : treeBlock 312 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part320 : treeBlock 320 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part328 : treeBlock 328 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part336 : treeBlock 336 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part344 : treeBlock 344 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part352 : treeBlock 352 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part360 : treeBlock 360 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part368 : treeBlock 368 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part376 : treeBlock 376 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part384 : treeBlock 384 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part392 : treeBlock 392 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part400 : treeBlock 400 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part408 : treeBlock 408 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part416 : treeBlock 416 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part424 : treeBlock 424 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part432 : treeBlock 432 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part440 : treeBlock 440 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part448 : treeBlock 448 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part456 : treeBlock 456 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part464 : treeBlock 464 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part472 : treeBlock 472 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part480 : treeBlock 480 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part488 : treeBlock 488 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part496 : treeBlock 496 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part504 : treeBlock 504 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part512 : treeBlock 512 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part520 : treeBlock 520 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part528 : treeBlock 528 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part536 : treeBlock 536 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part544 : treeBlock 544 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part552 : treeBlock 552 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part560 : treeBlock 560 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part568 : treeBlock 568 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part576 : treeBlock 576 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part584 : treeBlock 584 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part592 : treeBlock 592 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part600 : treeBlock 600 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part608 : treeBlock 608 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part616 : treeBlock 616 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part624 : treeBlock 624 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part632 : treeBlock 632 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part640 : treeBlock 640 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part648 : treeBlock 648 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part656 : treeBlock 656 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part664 : treeBlock 664 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part672 : treeBlock 672 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part680 : treeBlock 680 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part688 : treeBlock 688 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part696 : treeBlock 696 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part704 : treeBlock 704 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part712 : treeBlock 712 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part720 : treeBlock 720 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part728 : treeBlock 728 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part736 : treeBlock 736 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part744 : treeBlock 744 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part752 : treeBlock 752 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part760 : treeBlock 760 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part768 : treeBlock 768 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part776 : treeBlock 776 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part784 : treeBlock 784 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part792 : treeBlock 792 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part800 : treeBlock 800 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part808 : treeBlock 808 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part816 : treeBlock 816 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part824 : treeBlock 824 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part832 : treeBlock 832 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part840 : treeBlock 840 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part848 : treeBlock 848 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part856 : treeBlock 856 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part864 : treeBlock 864 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part872 : treeBlock 872 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part880 : treeBlock 880 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part888 : treeBlock 888 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part896 : treeBlock 896 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part904 : treeBlock 904 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part912 : treeBlock 912 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part920 : treeBlock 920 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part928 : treeBlock 928 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part936 : treeBlock 936 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part944 : treeBlock 944 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part952 : treeBlock 952 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part960 : treeBlock 960 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part968 : treeBlock 968 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part976 : treeBlock 976 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part984 : treeBlock 984 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part992 : treeBlock 992 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part1000 : treeBlock 1000 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part1008 : treeBlock 1008 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part1016 : treeBlock 1016 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part1024 : treeBlock 1024 4 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7 : treeBlock 0 1028 checkAt7 = true := (@treeBlock_merge 0 512 516 checkAt7 (@treeBlock_merge 0 256 256 checkAt7 (@treeBlock_merge 0 128 128 checkAt7 (@treeBlock_merge 0 64 64 checkAt7 (@treeBlock_merge 0 32 32 checkAt7 (@treeBlock_merge 0 16 16 checkAt7 (@treeBlock_merge 0 8 8 checkAt7 verified7Part0 verified7Part8) (@treeBlock_merge 16 8 8 checkAt7 verified7Part16 verified7Part24)) (@treeBlock_merge 32 16 16 checkAt7 (@treeBlock_merge 32 8 8 checkAt7 verified7Part32 verified7Part40) (@treeBlock_merge 48 8 8 checkAt7 verified7Part48 verified7Part56))) (@treeBlock_merge 64 32 32 checkAt7 (@treeBlock_merge 64 16 16 checkAt7 (@treeBlock_merge 64 8 8 checkAt7 verified7Part64 verified7Part72) (@treeBlock_merge 80 8 8 checkAt7 verified7Part80 verified7Part88)) (@treeBlock_merge 96 16 16 checkAt7 (@treeBlock_merge 96 8 8 checkAt7 verified7Part96 verified7Part104) (@treeBlock_merge 112 8 8 checkAt7 verified7Part112 verified7Part120)))) (@treeBlock_merge 128 64 64 checkAt7 (@treeBlock_merge 128 32 32 checkAt7 (@treeBlock_merge 128 16 16 checkAt7 (@treeBlock_merge 128 8 8 checkAt7 verified7Part128 verified7Part136) (@treeBlock_merge 144 8 8 checkAt7 verified7Part144 verified7Part152)) (@treeBlock_merge 160 16 16 checkAt7 (@treeBlock_merge 160 8 8 checkAt7 verified7Part160 verified7Part168) (@treeBlock_merge 176 8 8 checkAt7 verified7Part176 verified7Part184))) (@treeBlock_merge 192 32 32 checkAt7 (@treeBlock_merge 192 16 16 checkAt7 (@treeBlock_merge 192 8 8 checkAt7 verified7Part192 verified7Part200) (@treeBlock_merge 208 8 8 checkAt7 verified7Part208 verified7Part216)) (@treeBlock_merge 224 16 16 checkAt7 (@treeBlock_merge 224 8 8 checkAt7 verified7Part224 verified7Part232) (@treeBlock_merge 240 8 8 checkAt7 verified7Part240 verified7Part248))))) (@treeBlock_merge 256 128 128 checkAt7 (@treeBlock_merge 256 64 64 checkAt7 (@treeBlock_merge 256 32 32 checkAt7 (@treeBlock_merge 256 16 16 checkAt7 (@treeBlock_merge 256 8 8 checkAt7 verified7Part256 verified7Part264) (@treeBlock_merge 272 8 8 checkAt7 verified7Part272 verified7Part280)) (@treeBlock_merge 288 16 16 checkAt7 (@treeBlock_merge 288 8 8 checkAt7 verified7Part288 verified7Part296) (@treeBlock_merge 304 8 8 checkAt7 verified7Part304 verified7Part312))) (@treeBlock_merge 320 32 32 checkAt7 (@treeBlock_merge 320 16 16 checkAt7 (@treeBlock_merge 320 8 8 checkAt7 verified7Part320 verified7Part328) (@treeBlock_merge 336 8 8 checkAt7 verified7Part336 verified7Part344)) (@treeBlock_merge 352 16 16 checkAt7 (@treeBlock_merge 352 8 8 checkAt7 verified7Part352 verified7Part360) (@treeBlock_merge 368 8 8 checkAt7 verified7Part368 verified7Part376)))) (@treeBlock_merge 384 64 64 checkAt7 (@treeBlock_merge 384 32 32 checkAt7 (@treeBlock_merge 384 16 16 checkAt7 (@treeBlock_merge 384 8 8 checkAt7 verified7Part384 verified7Part392) (@treeBlock_merge 400 8 8 checkAt7 verified7Part400 verified7Part408)) (@treeBlock_merge 416 16 16 checkAt7 (@treeBlock_merge 416 8 8 checkAt7 verified7Part416 verified7Part424) (@treeBlock_merge 432 8 8 checkAt7 verified7Part432 verified7Part440))) (@treeBlock_merge 448 32 32 checkAt7 (@treeBlock_merge 448 16 16 checkAt7 (@treeBlock_merge 448 8 8 checkAt7 verified7Part448 verified7Part456) (@treeBlock_merge 464 8 8 checkAt7 verified7Part464 verified7Part472)) (@treeBlock_merge 480 16 16 checkAt7 (@treeBlock_merge 480 8 8 checkAt7 verified7Part480 verified7Part488) (@treeBlock_merge 496 8 8 checkAt7 verified7Part496 verified7Part504)))))) (@treeBlock_merge 512 256 260 checkAt7 (@treeBlock_merge 512 128 128 checkAt7 (@treeBlock_merge 512 64 64 checkAt7 (@treeBlock_merge 512 32 32 checkAt7 (@treeBlock_merge 512 16 16 checkAt7 (@treeBlock_merge 512 8 8 checkAt7 verified7Part512 verified7Part520) (@treeBlock_merge 528 8 8 checkAt7 verified7Part528 verified7Part536)) (@treeBlock_merge 544 16 16 checkAt7 (@treeBlock_merge 544 8 8 checkAt7 verified7Part544 verified7Part552) (@treeBlock_merge 560 8 8 checkAt7 verified7Part560 verified7Part568))) (@treeBlock_merge 576 32 32 checkAt7 (@treeBlock_merge 576 16 16 checkAt7 (@treeBlock_merge 576 8 8 checkAt7 verified7Part576 verified7Part584) (@treeBlock_merge 592 8 8 checkAt7 verified7Part592 verified7Part600)) (@treeBlock_merge 608 16 16 checkAt7 (@treeBlock_merge 608 8 8 checkAt7 verified7Part608 verified7Part616) (@treeBlock_merge 624 8 8 checkAt7 verified7Part624 verified7Part632)))) (@treeBlock_merge 640 64 64 checkAt7 (@treeBlock_merge 640 32 32 checkAt7 (@treeBlock_merge 640 16 16 checkAt7 (@treeBlock_merge 640 8 8 checkAt7 verified7Part640 verified7Part648) (@treeBlock_merge 656 8 8 checkAt7 verified7Part656 verified7Part664)) (@treeBlock_merge 672 16 16 checkAt7 (@treeBlock_merge 672 8 8 checkAt7 verified7Part672 verified7Part680) (@treeBlock_merge 688 8 8 checkAt7 verified7Part688 verified7Part696))) (@treeBlock_merge 704 32 32 checkAt7 (@treeBlock_merge 704 16 16 checkAt7 (@treeBlock_merge 704 8 8 checkAt7 verified7Part704 verified7Part712) (@treeBlock_merge 720 8 8 checkAt7 verified7Part720 verified7Part728)) (@treeBlock_merge 736 16 16 checkAt7 (@treeBlock_merge 736 8 8 checkAt7 verified7Part736 verified7Part744) (@treeBlock_merge 752 8 8 checkAt7 verified7Part752 verified7Part760))))) (@treeBlock_merge 768 128 132 checkAt7 (@treeBlock_merge 768 64 64 checkAt7 (@treeBlock_merge 768 32 32 checkAt7 (@treeBlock_merge 768 16 16 checkAt7 (@treeBlock_merge 768 8 8 checkAt7 verified7Part768 verified7Part776) (@treeBlock_merge 784 8 8 checkAt7 verified7Part784 verified7Part792)) (@treeBlock_merge 800 16 16 checkAt7 (@treeBlock_merge 800 8 8 checkAt7 verified7Part800 verified7Part808) (@treeBlock_merge 816 8 8 checkAt7 verified7Part816 verified7Part824))) (@treeBlock_merge 832 32 32 checkAt7 (@treeBlock_merge 832 16 16 checkAt7 (@treeBlock_merge 832 8 8 checkAt7 verified7Part832 verified7Part840) (@treeBlock_merge 848 8 8 checkAt7 verified7Part848 verified7Part856)) (@treeBlock_merge 864 16 16 checkAt7 (@treeBlock_merge 864 8 8 checkAt7 verified7Part864 verified7Part872) (@treeBlock_merge 880 8 8 checkAt7 verified7Part880 verified7Part888)))) (@treeBlock_merge 896 64 68 checkAt7 (@treeBlock_merge 896 32 32 checkAt7 (@treeBlock_merge 896 16 16 checkAt7 (@treeBlock_merge 896 8 8 checkAt7 verified7Part896 verified7Part904) (@treeBlock_merge 912 8 8 checkAt7 verified7Part912 verified7Part920)) (@treeBlock_merge 928 16 16 checkAt7 (@treeBlock_merge 928 8 8 checkAt7 verified7Part928 verified7Part936) (@treeBlock_merge 944 8 8 checkAt7 verified7Part944 verified7Part952))) (@treeBlock_merge 960 32 36 checkAt7 (@treeBlock_merge 960 16 16 checkAt7 (@treeBlock_merge 960 8 8 checkAt7 verified7Part960 verified7Part968) (@treeBlock_merge 976 8 8 checkAt7 verified7Part976 verified7Part984)) (@treeBlock_merge 992 16 20 checkAt7 (@treeBlock_merge 992 8 8 checkAt7 verified7Part992 verified7Part1000) (@treeBlock_merge 1008 8 12 checkAt7 verified7Part1008 (@treeBlock_merge 1016 8 4 checkAt7 verified7Part1016 verified7Part1024))))))))

noncomputable def checkAt8 := kwCheckNodeIn false c0b0Stock c0b0Maps levelsAt8 (c0b0Levels 7) emptyTable (c0b0Hints 8) 8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part0 : treeBlock 0 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part8 : treeBlock 8 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part16 : treeBlock 16 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part24 : treeBlock 24 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part32 : treeBlock 32 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part40 : treeBlock 40 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part48 : treeBlock 48 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part56 : treeBlock 56 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part64 : treeBlock 64 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part72 : treeBlock 72 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part80 : treeBlock 80 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part88 : treeBlock 88 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part96 : treeBlock 96 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part104 : treeBlock 104 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part112 : treeBlock 112 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part120 : treeBlock 120 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part128 : treeBlock 128 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part136 : treeBlock 136 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part144 : treeBlock 144 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part152 : treeBlock 152 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part160 : treeBlock 160 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part168 : treeBlock 168 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part176 : treeBlock 176 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part184 : treeBlock 184 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part192 : treeBlock 192 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part200 : treeBlock 200 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part208 : treeBlock 208 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part216 : treeBlock 216 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part224 : treeBlock 224 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part232 : treeBlock 232 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part240 : treeBlock 240 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part248 : treeBlock 248 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part256 : treeBlock 256 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part264 : treeBlock 264 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part272 : treeBlock 272 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part280 : treeBlock 280 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part288 : treeBlock 288 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part296 : treeBlock 296 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part304 : treeBlock 304 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part312 : treeBlock 312 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part320 : treeBlock 320 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part328 : treeBlock 328 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part336 : treeBlock 336 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part344 : treeBlock 344 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part352 : treeBlock 352 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part360 : treeBlock 360 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part368 : treeBlock 368 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part376 : treeBlock 376 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part384 : treeBlock 384 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part392 : treeBlock 392 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part400 : treeBlock 400 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part408 : treeBlock 408 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part416 : treeBlock 416 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part424 : treeBlock 424 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part432 : treeBlock 432 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part440 : treeBlock 440 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part448 : treeBlock 448 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part456 : treeBlock 456 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part464 : treeBlock 464 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part472 : treeBlock 472 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part480 : treeBlock 480 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part488 : treeBlock 488 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part496 : treeBlock 496 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part504 : treeBlock 504 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part512 : treeBlock 512 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part520 : treeBlock 520 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part528 : treeBlock 528 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part536 : treeBlock 536 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part544 : treeBlock 544 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part552 : treeBlock 552 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part560 : treeBlock 560 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part568 : treeBlock 568 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part576 : treeBlock 576 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part584 : treeBlock 584 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part592 : treeBlock 592 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part600 : treeBlock 600 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part608 : treeBlock 608 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part616 : treeBlock 616 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part624 : treeBlock 624 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part632 : treeBlock 632 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part640 : treeBlock 640 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part648 : treeBlock 648 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part656 : treeBlock 656 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part664 : treeBlock 664 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part672 : treeBlock 672 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part680 : treeBlock 680 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part688 : treeBlock 688 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part696 : treeBlock 696 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part704 : treeBlock 704 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part712 : treeBlock 712 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part720 : treeBlock 720 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part728 : treeBlock 728 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part736 : treeBlock 736 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part744 : treeBlock 744 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part752 : treeBlock 752 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part760 : treeBlock 760 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part768 : treeBlock 768 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part776 : treeBlock 776 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part784 : treeBlock 784 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part792 : treeBlock 792 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part800 : treeBlock 800 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part808 : treeBlock 808 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part816 : treeBlock 816 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part824 : treeBlock 824 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part832 : treeBlock 832 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part840 : treeBlock 840 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part848 : treeBlock 848 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part856 : treeBlock 856 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part864 : treeBlock 864 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part872 : treeBlock 872 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part880 : treeBlock 880 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part888 : treeBlock 888 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part896 : treeBlock 896 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part904 : treeBlock 904 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part912 : treeBlock 912 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part920 : treeBlock 920 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part928 : treeBlock 928 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part936 : treeBlock 936 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part944 : treeBlock 944 7 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8 : treeBlock 0 951 checkAt8 = true := (@treeBlock_merge 0 472 479 checkAt8 (@treeBlock_merge 0 232 240 checkAt8 (@treeBlock_merge 0 112 120 checkAt8 (@treeBlock_merge 0 56 56 checkAt8 (@treeBlock_merge 0 24 32 checkAt8 (@treeBlock_merge 0 8 16 checkAt8 verified8Part0 (@treeBlock_merge 8 8 8 checkAt8 verified8Part8 verified8Part16)) (@treeBlock_merge 24 16 16 checkAt8 (@treeBlock_merge 24 8 8 checkAt8 verified8Part24 verified8Part32) (@treeBlock_merge 40 8 8 checkAt8 verified8Part40 verified8Part48))) (@treeBlock_merge 56 24 32 checkAt8 (@treeBlock_merge 56 8 16 checkAt8 verified8Part56 (@treeBlock_merge 64 8 8 checkAt8 verified8Part64 verified8Part72)) (@treeBlock_merge 80 16 16 checkAt8 (@treeBlock_merge 80 8 8 checkAt8 verified8Part80 verified8Part88) (@treeBlock_merge 96 8 8 checkAt8 verified8Part96 verified8Part104)))) (@treeBlock_merge 112 56 64 checkAt8 (@treeBlock_merge 112 24 32 checkAt8 (@treeBlock_merge 112 8 16 checkAt8 verified8Part112 (@treeBlock_merge 120 8 8 checkAt8 verified8Part120 verified8Part128)) (@treeBlock_merge 136 16 16 checkAt8 (@treeBlock_merge 136 8 8 checkAt8 verified8Part136 verified8Part144) (@treeBlock_merge 152 8 8 checkAt8 verified8Part152 verified8Part160))) (@treeBlock_merge 168 32 32 checkAt8 (@treeBlock_merge 168 16 16 checkAt8 (@treeBlock_merge 168 8 8 checkAt8 verified8Part168 verified8Part176) (@treeBlock_merge 184 8 8 checkAt8 verified8Part184 verified8Part192)) (@treeBlock_merge 200 16 16 checkAt8 (@treeBlock_merge 200 8 8 checkAt8 verified8Part200 verified8Part208) (@treeBlock_merge 216 8 8 checkAt8 verified8Part216 verified8Part224))))) (@treeBlock_merge 232 120 120 checkAt8 (@treeBlock_merge 232 56 64 checkAt8 (@treeBlock_merge 232 24 32 checkAt8 (@treeBlock_merge 232 8 16 checkAt8 verified8Part232 (@treeBlock_merge 240 8 8 checkAt8 verified8Part240 verified8Part248)) (@treeBlock_merge 256 16 16 checkAt8 (@treeBlock_merge 256 8 8 checkAt8 verified8Part256 verified8Part264) (@treeBlock_merge 272 8 8 checkAt8 verified8Part272 verified8Part280))) (@treeBlock_merge 288 32 32 checkAt8 (@treeBlock_merge 288 16 16 checkAt8 (@treeBlock_merge 288 8 8 checkAt8 verified8Part288 verified8Part296) (@treeBlock_merge 304 8 8 checkAt8 verified8Part304 verified8Part312)) (@treeBlock_merge 320 16 16 checkAt8 (@treeBlock_merge 320 8 8 checkAt8 verified8Part320 verified8Part328) (@treeBlock_merge 336 8 8 checkAt8 verified8Part336 verified8Part344)))) (@treeBlock_merge 352 56 64 checkAt8 (@treeBlock_merge 352 24 32 checkAt8 (@treeBlock_merge 352 8 16 checkAt8 verified8Part352 (@treeBlock_merge 360 8 8 checkAt8 verified8Part360 verified8Part368)) (@treeBlock_merge 376 16 16 checkAt8 (@treeBlock_merge 376 8 8 checkAt8 verified8Part376 verified8Part384) (@treeBlock_merge 392 8 8 checkAt8 verified8Part392 verified8Part400))) (@treeBlock_merge 408 32 32 checkAt8 (@treeBlock_merge 408 16 16 checkAt8 (@treeBlock_merge 408 8 8 checkAt8 verified8Part408 verified8Part416) (@treeBlock_merge 424 8 8 checkAt8 verified8Part424 verified8Part432)) (@treeBlock_merge 440 16 16 checkAt8 (@treeBlock_merge 440 8 8 checkAt8 verified8Part440 verified8Part448) (@treeBlock_merge 456 8 8 checkAt8 verified8Part456 verified8Part464)))))) (@treeBlock_merge 472 240 239 checkAt8 (@treeBlock_merge 472 120 120 checkAt8 (@treeBlock_merge 472 56 64 checkAt8 (@treeBlock_merge 472 24 32 checkAt8 (@treeBlock_merge 472 8 16 checkAt8 verified8Part472 (@treeBlock_merge 480 8 8 checkAt8 verified8Part480 verified8Part488)) (@treeBlock_merge 496 16 16 checkAt8 (@treeBlock_merge 496 8 8 checkAt8 verified8Part496 verified8Part504) (@treeBlock_merge 512 8 8 checkAt8 verified8Part512 verified8Part520))) (@treeBlock_merge 528 32 32 checkAt8 (@treeBlock_merge 528 16 16 checkAt8 (@treeBlock_merge 528 8 8 checkAt8 verified8Part528 verified8Part536) (@treeBlock_merge 544 8 8 checkAt8 verified8Part544 verified8Part552)) (@treeBlock_merge 560 16 16 checkAt8 (@treeBlock_merge 560 8 8 checkAt8 verified8Part560 verified8Part568) (@treeBlock_merge 576 8 8 checkAt8 verified8Part576 verified8Part584)))) (@treeBlock_merge 592 56 64 checkAt8 (@treeBlock_merge 592 24 32 checkAt8 (@treeBlock_merge 592 8 16 checkAt8 verified8Part592 (@treeBlock_merge 600 8 8 checkAt8 verified8Part600 verified8Part608)) (@treeBlock_merge 616 16 16 checkAt8 (@treeBlock_merge 616 8 8 checkAt8 verified8Part616 verified8Part624) (@treeBlock_merge 632 8 8 checkAt8 verified8Part632 verified8Part640))) (@treeBlock_merge 648 32 32 checkAt8 (@treeBlock_merge 648 16 16 checkAt8 (@treeBlock_merge 648 8 8 checkAt8 verified8Part648 verified8Part656) (@treeBlock_merge 664 8 8 checkAt8 verified8Part664 verified8Part672)) (@treeBlock_merge 680 16 16 checkAt8 (@treeBlock_merge 680 8 8 checkAt8 verified8Part680 verified8Part688) (@treeBlock_merge 696 8 8 checkAt8 verified8Part696 verified8Part704))))) (@treeBlock_merge 712 120 119 checkAt8 (@treeBlock_merge 712 56 64 checkAt8 (@treeBlock_merge 712 24 32 checkAt8 (@treeBlock_merge 712 8 16 checkAt8 verified8Part712 (@treeBlock_merge 720 8 8 checkAt8 verified8Part720 verified8Part728)) (@treeBlock_merge 736 16 16 checkAt8 (@treeBlock_merge 736 8 8 checkAt8 verified8Part736 verified8Part744) (@treeBlock_merge 752 8 8 checkAt8 verified8Part752 verified8Part760))) (@treeBlock_merge 768 32 32 checkAt8 (@treeBlock_merge 768 16 16 checkAt8 (@treeBlock_merge 768 8 8 checkAt8 verified8Part768 verified8Part776) (@treeBlock_merge 784 8 8 checkAt8 verified8Part784 verified8Part792)) (@treeBlock_merge 800 16 16 checkAt8 (@treeBlock_merge 800 8 8 checkAt8 verified8Part800 verified8Part808) (@treeBlock_merge 816 8 8 checkAt8 verified8Part816 verified8Part824)))) (@treeBlock_merge 832 56 63 checkAt8 (@treeBlock_merge 832 24 32 checkAt8 (@treeBlock_merge 832 8 16 checkAt8 verified8Part832 (@treeBlock_merge 840 8 8 checkAt8 verified8Part840 verified8Part848)) (@treeBlock_merge 856 16 16 checkAt8 (@treeBlock_merge 856 8 8 checkAt8 verified8Part856 verified8Part864) (@treeBlock_merge 872 8 8 checkAt8 verified8Part872 verified8Part880))) (@treeBlock_merge 888 32 31 checkAt8 (@treeBlock_merge 888 16 16 checkAt8 (@treeBlock_merge 888 8 8 checkAt8 verified8Part888 verified8Part896) (@treeBlock_merge 904 8 8 checkAt8 verified8Part904 verified8Part912)) (@treeBlock_merge 920 16 15 checkAt8 (@treeBlock_merge 920 8 8 checkAt8 verified8Part920 verified8Part928) (@treeBlock_merge 936 8 7 checkAt8 verified8Part936 verified8Part944)))))))

noncomputable def checkAt9 := kwCheckNodeIn false c0b0Stock c0b0Maps levelsAt9 (c0b0Levels 8) emptyTable (c0b0Hints 9) 9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part0 : treeBlock 0 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part8 : treeBlock 8 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part16 : treeBlock 16 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part24 : treeBlock 24 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part32 : treeBlock 32 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part40 : treeBlock 40 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part48 : treeBlock 48 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part56 : treeBlock 56 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part64 : treeBlock 64 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part72 : treeBlock 72 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part80 : treeBlock 80 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part88 : treeBlock 88 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part96 : treeBlock 96 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part104 : treeBlock 104 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part112 : treeBlock 112 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part120 : treeBlock 120 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part128 : treeBlock 128 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part136 : treeBlock 136 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part144 : treeBlock 144 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part152 : treeBlock 152 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part160 : treeBlock 160 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part168 : treeBlock 168 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part176 : treeBlock 176 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part184 : treeBlock 184 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part192 : treeBlock 192 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part200 : treeBlock 200 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part208 : treeBlock 208 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part216 : treeBlock 216 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part224 : treeBlock 224 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part232 : treeBlock 232 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part240 : treeBlock 240 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part248 : treeBlock 248 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part256 : treeBlock 256 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part264 : treeBlock 264 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part272 : treeBlock 272 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part280 : treeBlock 280 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part288 : treeBlock 288 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part296 : treeBlock 296 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part304 : treeBlock 304 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part312 : treeBlock 312 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part320 : treeBlock 320 2 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9 : treeBlock 0 322 checkAt9 = true := (@treeBlock_merge 0 160 162 checkAt9 (@treeBlock_merge 0 80 80 checkAt9 (@treeBlock_merge 0 40 40 checkAt9 (@treeBlock_merge 0 16 24 checkAt9 (@treeBlock_merge 0 8 8 checkAt9 verified9Part0 verified9Part8) (@treeBlock_merge 16 8 16 checkAt9 verified9Part16 (@treeBlock_merge 24 8 8 checkAt9 verified9Part24 verified9Part32))) (@treeBlock_merge 40 16 24 checkAt9 (@treeBlock_merge 40 8 8 checkAt9 verified9Part40 verified9Part48) (@treeBlock_merge 56 8 16 checkAt9 verified9Part56 (@treeBlock_merge 64 8 8 checkAt9 verified9Part64 verified9Part72)))) (@treeBlock_merge 80 40 40 checkAt9 (@treeBlock_merge 80 16 24 checkAt9 (@treeBlock_merge 80 8 8 checkAt9 verified9Part80 verified9Part88) (@treeBlock_merge 96 8 16 checkAt9 verified9Part96 (@treeBlock_merge 104 8 8 checkAt9 verified9Part104 verified9Part112))) (@treeBlock_merge 120 16 24 checkAt9 (@treeBlock_merge 120 8 8 checkAt9 verified9Part120 verified9Part128) (@treeBlock_merge 136 8 16 checkAt9 verified9Part136 (@treeBlock_merge 144 8 8 checkAt9 verified9Part144 verified9Part152))))) (@treeBlock_merge 160 80 82 checkAt9 (@treeBlock_merge 160 40 40 checkAt9 (@treeBlock_merge 160 16 24 checkAt9 (@treeBlock_merge 160 8 8 checkAt9 verified9Part160 verified9Part168) (@treeBlock_merge 176 8 16 checkAt9 verified9Part176 (@treeBlock_merge 184 8 8 checkAt9 verified9Part184 verified9Part192))) (@treeBlock_merge 200 16 24 checkAt9 (@treeBlock_merge 200 8 8 checkAt9 verified9Part200 verified9Part208) (@treeBlock_merge 216 8 16 checkAt9 verified9Part216 (@treeBlock_merge 224 8 8 checkAt9 verified9Part224 verified9Part232)))) (@treeBlock_merge 240 40 42 checkAt9 (@treeBlock_merge 240 16 24 checkAt9 (@treeBlock_merge 240 8 8 checkAt9 verified9Part240 verified9Part248) (@treeBlock_merge 256 8 16 checkAt9 verified9Part256 (@treeBlock_merge 264 8 8 checkAt9 verified9Part264 verified9Part272))) (@treeBlock_merge 280 24 18 checkAt9 (@treeBlock_merge 280 8 16 checkAt9 verified9Part280 (@treeBlock_merge 288 8 8 checkAt9 verified9Part288 verified9Part296)) (@treeBlock_merge 304 8 10 checkAt9 verified9Part304 (@treeBlock_merge 312 8 2 checkAt9 verified9Part312 verified9Part320))))))

noncomputable def checkAt10 := kwCheckNodeIn false c0b0Stock c0b0Maps levelsAt10 (c0b0Levels 9) emptyTable (c0b0Hints 10) 10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified10Part0 : treeBlock 0 8 checkAt10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified10Part8 : treeBlock 8 8 checkAt10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified10Part16 : treeBlock 16 8 checkAt10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified10Part24 : treeBlock 24 8 checkAt10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified10Part32 : treeBlock 32 5 checkAt10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified10 : treeBlock 0 37 checkAt10 = true := (@treeBlock_merge 0 16 21 checkAt10 (@treeBlock_merge 0 8 8 checkAt10 verified10Part0 verified10Part8) (@treeBlock_merge 16 8 13 checkAt10 verified10Part16 (@treeBlock_merge 24 8 5 checkAt10 verified10Part24 verified10Part32)))

noncomputable def checkAt11 := kwCheckNodeIn false c0b0Stock c0b0Maps levelsAt11 (c0b0Levels 10) emptyTable (c0b0Hints 11) 11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified11Part0 : treeBlock 0 1 checkAt11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified11 : treeBlock 0 1 checkAt11 = true := verified11Part0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Certified : ∀ fuel ≤ 11, treeBlock 0 (kwTableSize (c0b0Levels fuel)) (kwCheckNode false c0b0Stock c0b0Maps c0b0Levels c0b0Memo c0b0Hints fuel) = true := by
  intro fuel cap
  interval_cases fuel
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact verified4
  · exact verified5
  · exact verified6
  · exact verified7
  · exact verified8
  · exact verified9
  · exact verified10
  · exact verified11


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0MemoCertified : ∀ fuel ≤ 11, treeBlock 0 (kwTableSize (c0b0Memo fuel)) (kwCheckMemo c0b0Memo fuel) = true := by intro fuel cap; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Lower : MonoLower 16777215 [4201487, 8413296, 229760, 3932672, 34321, 264354, 8921348, 5312576, 2244616] 4095 12 := by

  apply lowerKW c0b0Autos _ _ _ _ _ c0b0Roots c0b0Certified c0b0MemoCertified

  · simp only [c0b0Stock, List.mem_cons, List.not_mem_nil, or_false, Masked]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Masked]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · unfold c0b0Stock
    decide +kernel
  · simp only [c0b0Stock, List.mem_cons, List.not_mem_nil, or_false]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false, properWord]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def twinRows (i : Fin 24) : Fin 4 × Fin 5 :=
  ([(0, 0), (0, 1), (0, 2), (0, 4), (1, 0), (1, 1), (1, 3), (2, 1), (2, 2), (3, 0), (0, 0), (0, 1), (0, 3), (1, 2), (1, 4), (2, 0), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (3, 4), (0, 3), (1, 2)] : List (Fin 4 × Fin 5)).getD i.val (0, 0)

def twinBase : List (BitVec 24) := [4201487, 8413296, 229760, 3932672, 34321, 264354, 8921348, 5312576, 2244616]

end PEqualNP.Outside.L_meta_100287.Checked29932

namespace PEqualNP.Outside.L_meta_100287
open Checked29932 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (39287 : ℕ).testBit (5 * u.val + v.val)) 11) := by
  intro existsCircuit
  have lower := repLowerOnRows twinRows twinBase (4095 : BitVec 24) 12 _
    (by decide +kernel) (by decide +kernel) c0b0Lower 11 existsCircuit
  omega
end PEqualNP.Outside.L_meta_100287

namespace PEqualNP.Outside.L_meta_100287

namespace PromisePin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Ref := Option Nat

def rd (x : List Bool) : Ref → Bool
  | none => false
  | some i => x.getD i false

def args (a : List Ref) (g : Gate) : List Ref := g.inputs.map (fun i => a.getD i none)

def legal (g : Gate) := g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

def drop : GateOp → List Ref → Option Ref
  | .and, [none] => some none
  | .and, [none, _] => some none
  | .and, [_, none] => some none
  | .or, [none] => some none
  | .or, [none, x] => some x
  | .or, [x, none] => some x
  | _, _ => none

def wired (g : Gate) (as : List Ref) (lim : Nat) : Gate :=
  ⟨g.op, as.map (fun x => x.getD lim)⟩

def plan (lim : Nat) (a : List Ref) : List Gate → List Gate × List Ref
  | [] => ([], a)
  | g :: gs =>
    let as := args a g
    match drop g.op as with
    | some z => plan lim (a ++ [z]) gs
    | none =>
      let res := plan (lim + 1) (a ++ [some lim]) gs
      (wired g as lim :: res.1, res.2)

def step (x : List Bool) (g : Gate) : List Bool :=
  x ++ [g.op.eval (g.inputs.map (fun i => x.getD i false))]

def valid (a : List Ref) (lim : Nat) := ∀ i, some i ∈ a → i < lim

private theorem arg_sem (x : List Bool) (a : List Ref) (g : Gate) :
    g.inputs.map (fun i => (a.map (rd x)).getD i false) = (args a g).map (rd x) := by
  simp only [args,List.map_map]
  apply List.map_congr_left
  intro i _
  by_cases h : i<a.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h]
  · have hh : a.length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none,hh,rd]

private theorem drop_sem (x : List Bool) (op : GateOp) (as : List Ref) (z : Ref)
    (h : drop op as = some z) : op.eval (as.map (rd x)) = rd x z := by
  revert h
  fun_cases drop op as <;> simp_all [GateOp.eval,rd] <;> rintro rfl <;> simp

private theorem drop_mem (op : GateOp) (as : List Ref) (i : Nat)
    (h : drop op as = some (some i)) : some i ∈ as := by
  revert h
  fun_cases drop op as <;> simp_all

private theorem getRef_mem {a : List Ref} {j i : Nat} (h : a.getD j none=some i) : some i ∈ a := by
  by_cases hj : j<a.length
  · have hz : a[j]=some i := by simpa [List.getD_eq_getElem?_getD,hj] using h
    exact hz ▸ List.getElem_mem hj
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : a.length ≤ j)] at h

private theorem args_valid (a : List Ref) (g : Gate) (lim : Nat)
    (h : valid a lim) : valid (args a g) lim := by
  intro i hi
  obtain ⟨j,_,he⟩ := List.mem_map.mp hi
  exact h i (getRef_mem he)

private theorem wired_sem (x : List Bool) (op : GateOp) (as : List Ref) :
    op.eval ((as.map (fun a => a.getD x.length)).map (fun i => x.getD i false)) =
    op.eval (as.map (rd x)) := by
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  cases a <;> simp [rd,List.getD_eq_getElem?_getD]

private theorem prefix_rd (x : List Bool) (a : List Ref) (v : Bool) (h : valid a x.length) :
    a.map (rd (x++[v])) = a.map (rd x) := by
  apply List.map_congr_left
  intro k hk
  cases k with
  | none => rfl
  | some i => exact List.getD_append _ _ _ _ (h i hk)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem plan_sound (gs : List Gate) (a : List Ref) (x : List Bool) (validity : valid a x.length) :
    gs.foldl step (a.map (rd x)) =
      (plan x.length a gs).2.map (rd ((plan x.length a gs).1.foldl step x)) := by
  induction gs generalizing a x with
  | nil => rfl
  | cons g gs ih =>
    let v := g.op.eval ((args a g).map (rd x))
    have eq : step (a.map (rd x)) g = a.map (rd x) ++ [v] := by simp only [step,v,arg_sem]
    cases hd : drop g.op (args a g) with
    | some z =>
      have vz := drop_sem x _ _ _ hd
      have va : valid (a++[z]) x.length := by
        intro i hi
        rcases List.mem_append.mp hi with ha | hz
        · exact validity _ ha
        · have he : some i = z := by simpa using hz
          subst z
          exact args_valid a g _ validity _ (drop_mem _ _ _ hd)
      simpa only [List.foldl_cons,eq,plan,hd,List.map_append,List.map_cons,List.map_nil,← vz] using ih (a++[z]) x va
    | none =>
      let y := x ++ [v]
      have hy : y.length = x.length+1 := by simp [y]
      have gate : step x (wired g (args a g) x.length) = y := by
        unfold step wired
        simp only [wired_sem]
        rfl
      have mapped : (a++[some x.length]).map (rd y) = a.map (rd x)++[v] := by
        simp [y,prefix_rd x a v validity,rd,List.getD_eq_getElem?_getD]
      have va : valid (a++[some x.length]) y.length := by
        intro i hi
        rcases List.mem_append.mp hi with ha | haz
        · have hi := validity _ ha
          omega
        · have hi : i=x.length := by simpa using haz
          omega
      have next := ih (a++[some x.length]) y va
      rw [mapped,hy] at next
      simpa only [List.foldl_cons,eq,plan,hd,gate] using next


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem plan_size (gs : List Gate) (a : List Ref) (lim : Nat) :
    (plan lim a gs).1.length ≤ gs.length := by
  induction gs generalizing a lim with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    cases hd : drop g.op (args a g) with
    | some z => simpa only [plan,hd,List.length_cons] using (ih (a++[z]) lim).trans (Nat.le_succ _)
    | none => simpa only [plan,hd,List.length_cons] using Nat.succ_le_succ (ih (a++[some lim]) (lim+1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem plan_legal (gs : List Gate) (a : List Ref) (lim : Nat)
    (ok : ∀ g ∈ gs, legal g) : ∀ g ∈ (plan lim a gs).1, legal g := by
  induction gs generalizing a lim with
  | nil => simp [plan]
  | cons g gs ih =>
    have tail : ∀ k∈gs, legal k := fun k hk => ok k (List.mem_cons_of_mem _ hk)
    cases hd : drop g.op (args a g) with
    | some z => simpa only [plan,hd] using ih (a++[z]) lim tail
    | none =>
      simp only [plan,hd,List.mem_cons]
      intro k hk
      rcases hk with rfl | h
      · simpa [legal,wired,args] using ok g (by simp)
      · exact ih _ _ tail k h

private theorem must_drop {op : GateOp} {as : List Ref} (hop : op=.and ∨ op=.or)
    (sz : as.length≤2) (hz : none ∈ as) : ∃ z, drop op as=some z := by
  cases as with
  | nil => simp at hz
  | cons a t =>
    cases t with
    | nil => cases a <;> rcases hop with rfl|rfl <;> simp_all [drop]
    | cons b t =>
      cases t with
      | nil => cases a <;> cases b <;> rcases hop with rfl|rfl <;> simp_all [drop]
      | cons c t => simp at sz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem plan_strict (gs : List Gate) (a : List Ref) (lim p : Nat)
    (validp : p < a.length) (pinned : a.getD p none=none)
    (ok : ∀ g∈gs, legal g) (used : ∃ g∈gs, p∈g.inputs) :
    (plan lim a gs).1.length < gs.length := by
  induction gs generalizing lim a with
  | nil => simp at used
  | cons g gs ih =>
    have tail : ∀ k∈gs, legal k := fun k hk => ok k (List.mem_cons_of_mem _ hk)
    by_cases hp : p∈g.inputs
    · have hz : none ∈ args a g := List.mem_map.mpr ⟨p,hp,pinned⟩
      obtain ⟨hop,sz⟩ := ok g (by simp)
      obtain ⟨z, hd⟩ := must_drop (by simpa using hop) (by simpa [args] using sz) hz
      simpa only [plan,hd,List.length_cons] using Nat.lt_succ_of_le (plan_size gs (a++[z]) lim)
    · obtain ⟨k,hk,hit⟩ := used
      have htt : ∃ u∈gs, p∈u.inputs := ⟨k,(List.mem_cons.mp hk).resolve_left (by rintro rfl; exact hp hit),hit⟩
      have go (z : Ref) (l : Nat) : (plan l (a++[z]) gs).1.length < gs.length := by
        apply ih _ _ (by simp; omega) _ tail htt
        exact (List.getD_append _ _ _ _ validp).trans pinned
      cases hd : drop g.op (args a g) with
      | none => simpa only [plan,hd,List.length_cons] using Nat.succ_lt_succ (go _ (lim+1))
      | some z => simpa only [plan,hd,List.length_cons] using (go z lim).trans_le (Nat.le_succ _)


private theorem lookup_map (x : List Bool) (a : List Ref) (i : Nat) :
    (a.map (rd x)).getD i false = rd x (a.getD i none) := by
  simpa [args] using arg_sem x a ⟨.or,[i]⟩

private theorem wire_count (gs : List Gate) (x : List Bool) :
    (gs.foldl step x).length = x.length+gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp [ih,step]; omega

def specialize (lim : Nat) (a : List Ref) (C : Circuit) : Circuit :=
  let w := plan lim a C.gates
  ⟨w.1,(w.2.getD C.output none).getD (lim+w.1.length)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem specialize_eval (C : Circuit) (a : List Ref) (x : List Bool) (v : valid a x.length) :
    (specialize x.length a C).eval x = C.eval (a.map (rd x)) := by
  let z := plan x.length a C.gates
  let y := z.1.foldl step x
  change y.getD ((z.2.getD C.output none).getD (x.length+z.1.length)) false =
    (C.gates.foldl step (a.map (rd x))).getD C.output false
  rw [plan_sound C.gates a x v]
  change _ = (z.2.map (rd y)).getD C.output false
  rw [lookup_map]
  cases he : z.2.getD C.output none with
  | none =>
    have hy : y.length = x.length+z.1.length := wire_count _ _
    simp [rd,←hy,List.getD_eq_getElem?_getD]
  | some i => rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem specialize_mono (C : Circuit) (a : List Ref) (n : Nat) (h : Monotone2 C) :
    Monotone2 (specialize n a C) := plan_legal C.gates a n h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem specialize_smaller (C : Circuit) (a : List Ref) (n p : Nat) (h : Monotone2 C)
    (hp : p<a.length) (pin : a.getD p none = none) (used : ∃ g∈C.gates,p∈g.inputs) :
    (specialize n a C).size < C.size := plan_strict _ _ _ p hp pin h used

def leOff (p : Nat) (x y : List Bool) : Prop :=
  x.length=y.length ∧ ∀ i, i≠p → x.getD i false=true → y.getD i false=true

private theorem gate_order (op : GateOp) (w : List Nat) (f h : Nat → Bool)
    (ok : op=.and ∨ op=.or) (asc : ∀ i∈w, f i=true → h i=true) :
    op.eval (w.map f) = true → op.eval (w.map h) = true := by
  rcases ok with rfl|rfl
  · simp [GateOp.eval,List.all_eq_true]
    exact fun hf i hi => asc i hi (hf i hi)
  · simp [GateOp.eval,List.any_eq_true]
    intro i hi hf
    exact ⟨i,hi,asc i hi hf⟩

private theorem step_order {p} {x y : List Bool} (ord : leOff p x y) (g : Gate)
    (ok : legal g) (unread : p∉g.inputs) : leOff p (step x g) (step y g) := by
  obtain ⟨hl,ho⟩ := ord
  constructor
  · simp [step,hl]
  · intro i hi
    by_cases lt : i<x.length
    · simpa only [step,List.getD_append _ _ _ _ lt,List.getD_append _ _ _ _ (hl ▸ lt)] using ho i hi
    · have hx : x.length ≤ i := by omega
      have hy : y.length ≤ i := by omega
      simp only [step,List.getD_append_right _ _ _ _ hx,List.getD_append_right _ _ _ _ hy,hl]
      cases h : i-y.length with
      | zero =>
        apply gate_order _ _ _ _ (by simpa using ok.1)
        intro j hj
        exact ho j (by rintro rfl; exact unread hj)
      | succ k => simp [List.getD_eq_getElem?_getD]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unread_order (C : Circuit) (p : Nat) (x y : List Bool) (h : Monotone2 C)
    (ord : leOff p x y) (unread : ∀g∈C.gates,p∉g.inputs) (out : C.output ≠ p) :
    C.eval x=true → C.eval y=true := by
  have go (gs : List Gate) (hx : ∀g∈gs, legal g) (hu : ∀g∈gs,p∉g.inputs) :
      ∀ a b, leOff p a b → leOff p (gs.foldl step a) (gs.foldl step b) := by
    induction gs with
    | nil => exact fun _ _ hh => hh
    | cons g gs ih =>
      intro a b hh
      exact ih (fun k hk => hx k (by simp [hk])) (fun k hk => hu k (by simp [hk])) _ _
        (step_order hh g (hx g (by simp)) (hu g (by simp)))
  exact (go _ h unread x y ord).2 C.output out


private theorem original_wire (gs : List Gate) (x : List Bool) (p : Nat) (hp : p<x.length) :
    (gs.foldl step x).getD p false = x.getD p false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,ih _ (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem needed (C : Circuit) (p : Nat) (x y z : List Bool) (h : Monotone2 C)
    (ord : leOff p x y) (yes : C.eval x=true) (no : C.eval y=false)
    (hz : p<z.length) (diff : C.eval z ≠ z.getD p false) : ∃ g∈C.gates, p∈g.inputs := by
  by_contra! none
  have hout : C.output ≠ p := by
    intro eq
    apply diff
    change (C.gates.foldl step z).getD C.output false = z.getD p false
    rw [eq,original_wire _ _ _ hz]
  have hh := unread_order C p x y h ord none hout yes
  simp [no] at hh

def ordB (p : Nat) (x y : List Bool) : Bool :=
  x.length==y.length && (List.range x.length).all (fun i => (i==p) || !(x.getD i false) || y.getD i false)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ord_of {p x y} (h : ordB p x y = true) : leOff p x y := by
  simp only [ordB,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨hlen,hall⟩ := h
  refine ⟨hlen,?_⟩
  intro i hne yes
  by_cases hi : i<x.length
  · have hu := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
    have on : x[i]?.getD false = true := by simpa [List.getD_eq_getElem?_getD] using yes
    simpa [hne,on,List.getD_eq_getElem?_getD] using hu
  · have hn : x.length ≤ i := Nat.le_of_not_gt hi
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hn] at yes

def validB (a : List Ref) (n : Nat) : Bool :=
  a.all (fun o => match o with | none => true | some i => decide (i<n))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_of {a n} (h : validB a n=true) : valid a n := by
  intro i hi
  simpa using List.all_eq_true.mp h (some i) hi

open PEqualNP.Represents

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pin_transfer {n m r c : Nat} (A : Fin n → Fin m → Bool) (B : Fin r → Fin c → Bool)
    (a : List Ref) (p k : Nat) (hp : p<a.length) (pin : a.getD p none=none)
    (validity : validB a (r+c)=true)
    (keep : ∀ i j, ∃ u v, a.map (rd (oneEach i j)) = oneEach u v ∧ A u v = B i j)
    (w : ∃ u v i j, ordB p (oneEach u v) (oneEach i j)=true ∧ A u v=true ∧ A i j=false)
    (diff : ∃ u v, p < (oneEach u v).length ∧ A u v ≠ (oneEach u v).getD p false) :
    RepSizeAtMost A (k+1) → RepSizeAtMost B k := by
  rintro ⟨C, hm, hs, hr⟩
  obtain ⟨u,v,i,j,asc,yes,no⟩ := w
  obtain ⟨z,t,hl,hd⟩ := diff
  have use := needed C p _ _ _ hm (ord_of asc) ((hr u v).trans yes) ((hr i j).trans no) hl (by simpa only [hr z t] using hd)
  have small := specialize_smaller C a (r+c) p hm hp pin use
  refine ⟨specialize (r+c) a C, specialize_mono C a _ hm, by omega,?_⟩
  intro i j
  obtain ⟨u,v,embedding,agree⟩ := keep i j
  have len : (oneEach i j).length=r+c := by simp [oneEach]
  have sv : valid a (oneEach i j).length := len ▸ valid_of validity
  have hev := specialize_eval C a (oneEach i j) sv
  simpa only [len,embedding,hr u v,agree] using hev

end PromisePin

open PromisePin PEqualNP.Represents

def big (u : Fin 4) (v : Fin 6) := (837103 : Nat).testBit (6*u.val+v.val)
def small (u : Fin 4) (v : Fin 5) := (39287 : Nat).testBit (5*u.val+v.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pin : RepSizeAtMost big 12 → RepSizeAtMost small 11 :=
  pin_transfer big small [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6, some 7, some 8] 4 11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.L_meta_100287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_100287 : (¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (837103 : ℕ).testBit (6 * u.val + v.val)) 12)) := fun h => PEqualNP.Outside.L_meta_100287.minor (PEqualNP.Outside.L_meta_100287.pin h)
