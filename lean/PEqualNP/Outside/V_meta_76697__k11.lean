import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_76697__k11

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

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff0000ffff0000ff, 0), (0xff000000ff00, 8)], [(0xff000000ff0000, 8)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf00ff00ff00ff00f, 0), (0xf000f000f000f0, 4)], [(0xf000f000f000f00, 4)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f00f0ff0f00f0f, 0), (0xf0f00000f0f0, 12)], [(0xf0f00000f0f0000, 12)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xc3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c, 2)], [(0x3030303030303030, 2)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcc33cc33cc33cc33, 0), (0xcc00cc00cc00cc, 6)], [(0x3300330033003300, 6)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcccc3333cccc3333, 0), (0xcccc0000cccc, 14)], [(0x3333000033330000, 14)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x9999999999999999, 0), (0x2222222222222222, 1)], [(0x4444444444444444, 1)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xa5a5a5a5a5a5a5a5, 0), (0xa0a0a0a0a0a0a0a, 3)], [(0x5050505050505050, 3)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xaa55aa55aa55aa55, 0), (0xaa00aa00aa00aa, 7)], [(0x5500550055005500, 7)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xaaaa5555aaaa5555, 0), (0xaaaa0000aaaa, 15)], [(0x5555000055550000, 15)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6, moveStage7, moveStage8, moveStage9]
def sBase : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def sGoal : Nat := 0x17fffffff
def s0Mask : Nat := 0xffffffffffffffff
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 2, 3, 4, 5]
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63], rfl⟩
def s0Sample : (Nat × Nat) := (0x180805c20160805420140804e20130804a201208046201108042201f8787c1e1e078741e1c0786c1e180783e1e1f8747a1d1e074721d1a874621d0f8747a1c1e070701c0f870761b1d06c721b1c06c3e1b0f8687019188643e191c0606e171b05c6a171a05c66171885c60170f85c68161805862150f8543e131804860101783c5c0f0f83c4804110084201, 62)
def s0Witnesses := unpackWitnesses s0StockWords [1326142, 1065008, 802856, 540708, 278562, 16417]
def s0Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xe7a8300000e6f1700000e6d8300000e6217e3f4600000e3495000000000000000e2a15e2804e2604e1999e04aae040100000e0381dff09dfe8100000dfe01df11adf002dee04ded02dec02de808de604de40400000de185ddc8a00000dd68c0000000000dd582dd501dd481dd205000000000000000dcf85dcb09dca81dca01dc9020000000000dc802dc781dc701dc485000000000000000dc284db59adb501db481db205000000000000000daf85dae0300000dad02000000000000000daa060000000000da88300000da78200000000000000000000da486d9b1300000d9a81d9a01d9589d928600000d8f86d8d05d8c81d8a05d8981d8901d8881d8801d7f910000000000d7d84d7d01d7c81d7a05d7981d7901d7685d7405d7381d7301d7281d7201d6991d55a8d5384d5203d50830000000000d4f82d4e03d4c83d4888d458600000d440300000d349fd3303d310400000000000000000000d2e85d2e01000000000000000d2b850000000000d2984000000000000000d1e96d1d03d1c81d1c0100000d1b810000000000d1a030000000000d18040000000000d160400000d148300000d1284d039ed0301d0183d008200000d0001cff81cfb8800000cf90500000cf704cf5830000000000cf501cf481ced8e00000ceb8400000ce984000000000000000ce40bce20400000ce00400000cde04cda0800000cd981cd901cd60600000cd40400000cd2040000000000000000000000000cd004ccf810000000000ccf01cc80ecc60400000cc404cc204cbd89000000000000000cbb84cba03000000000000000cb804cb7810000000000cb584cb50100000cae0ec9e9fc9e01c9d81c9d01c9a85c990300000c9881c95070000000000c9285c91030000000000000000000000000c8f040000000000c8d04c8c810000000000000000000000000c8a84c8a01c890200000c8881c880100000c86830000000000c848400000c771bc7504c7383c718400000000000000000000c6f050000000000c6416c4146c408100000c4001c3b89c3b0100000c3a81c2d9ac2b8400000c2905c2704c2504c200ac1f02c1e02c1c04c1808c1781c138800000c0d8c000000000000000c0b05c0a81c0a01c07850000000000c0682c0209c0181c0101000000000000000bff04bfe81bfe01bfb850000000000bfa82bed9abed01bec81bea05be981be901be783be701be308be085bde84bda09bd88300000bd68400000000000000000000bd484bd40100000bd381bcc8e0000000000bca840000000000bc88400000bc801bc10e0000000000bbf04000000000000000bbd04bbb83000000000000000bb984bb90100000bb20eba29fba084b9f82b9e82b9e01b9d81b9d01b9a06b980400000b9702b96810000000000b9601b9581b9286b908400000b8f82b8f01b8e8100000b8e01b8b06b8a02b8804b8781b8682b791bb7802b7683b73070000000000000000000000000b7006b6f0200000b6e810000000000b6c840000000000b6a84b6982b6901b6802b6702b5b970000000000b59840000000000b528eb5201b5181b5101b5081b4e05b4d81b4d01b4c81b4a0500000b4785b4682b44050000000000b4283000000000000000b4103b3f0400000000000000000000b3d83000000000000000b3c03b350e0000000000b33830000000000b3105b2f04b2d83b2d0100000b2b8300000000000000000000b27090000000000b25830000000000b2403b238100000000000000000000b1f09b1397b1282b1201b1181b1101b1081b0e05b0c83b0c0100000000000000000000b0a04b0981b088200000aff92aff01afe020000000000afc83afc0100000000000000000000000000000000000afa8300000af290af182af101af002ad83000000ad683ad50300000000000000000000ad304ad20200000ad18100000ad10100000ad0810000000000ace840000000000acd03abf9babf0100000abe8100000000000000000000abc0500000abb81ab7090000000000ab504ab206ab181aaf05aac85aac01aab81aab01aa291aa20100000a9f06a9e81a9e01a9b85a9a8200000000000000000000a950ba9304a91040000000000a8f040000000000a8d0400000a8b04a870800000a868100000a860100000a830600000000000000000000a800600000a7e0400000a7c83a7c01000000000000000a778900000a760300000a748300000000000000000000a7205a708300000a6f0300000a6d83a6a8600000000000000000000a688400000a6703a5b970000000000a5984a5901a58810000000000a5703a5485a5401a5185a5101a50810000000000a4e84a4e0100000000000000000000a4c830000000000a48090000000000a478100000a4701a3e91a2aa8a29030000000000a288100000a2801a2585a240300000a228300000a20840000000000a1f8200000000000000000000a1c86000000000000000a1a0500000a19020000000000000000000000000a1606a0c93a0b82a0b01a0a02a08040000000000000000000000000a06040000000000a0385a0301000000000000000000000000000000a008500000a000100000000009ff8100000000009f4969f401000009f3029f2819f2019f0839ee849ed039eb839eb019ea819ea019e7069e504000009e4819e3829e3019e2810000000000000009e0849df820000000000000009dd849dc820000000000000000000000000000009db039da81000009d50b000009cc12000009cb819ca039c9819c901000000000000000000009c7839c505000009c4819c3039bf0800000000009be02000009bd81000009bd019bb839b886000009b8019b683000009a71f00000000009a5839a50100000000009a2859a1039a0819a00100000000000000099e040000099d020000099c810000000000000000000099b03000000000000000000000000099983991900000000000991010000000000000000000098f0400000000000000098d830000098c0300000000000000098a0400000988040000000000986839779e97682974840000000000000009720500000000000000097181966969658296501963839618493ec693c849378a00000000000000093603933060000093183000009212191e8591b070000091885000009091f907049038700000902038ff06000008fc858fb03000008fa02000008f9028f802000008f28b000008f084000008ef038e2998e1828e0828e0018cea3000008cd82000008c80b8c7028c6818c601000008c4048c30200000000008c1838bc0b000008ba838a32f8a00689f8189d0589c8189a058948b89382891848908288c8888a84000008880588781887018848500000882848820188004000000000087d858788a85449850870000084e05000000000083e9f83c8483888836058308b82e050000082c048270a82485824018220481e0881c048180800000815858118880f8480c07809858078480603000007fd127ed9f000007ed01000007e58f7e2867e1827de867dc847db827db017da817d80500000000007d5857d5017d40200000000007d1857d1017bfa37be037bc047ba837b9037b587000007b4037b302000007b202000000000000000000007b004000007aa8b79e1979d02000007978b0000079584795017948179205000007900478f8178e820000078c8478c0178b0278a020000000000788837830b00000781040000077f040000077d8300000000000000077b05000007798300000000007780376f120000076d8376d010000076c8100000000007658e74e2f74d0274b83000000000074984746077438500000741840000073f0573a0a00000000007378500000737010000000000735830000000000734037310600000720a16fc496fb81000006fb016f6896f601000006f5816e89a6e7826e5846e4826e0886de846dc84000006da056d50a000006d4816ce8c6cc056cb816c7886c7016c485000006c2056c083000006bf820000000000000006bc866b313000006b2816ae096ab066a8856a8016a5856a5016a4816a40169b910000069984699016988169605682286800467e830000067d8267c03678086750600000673836641f662836618265f8400000000000000065d0565c810000065a05000000000065804000000000065781000006570164c1664a8364a010000064981000006480300000000006460400000644046351e6340263204631026300262f8162f010000062c0662a046290262881628016250662304622026218162101620816200161d8561c0361b81612920000061182611010000000000000000000060f040000060e8160b8660a8260a01609026070400000000006060200000605815f81b5f7815f6035f502000005f4815f088000005ee05000005ec045ea8300000000005ea01000005e9815e28e000005e084000005db0b5d904000005d7045d308000005d2815d2015cf06000005cd04000005cb040000000000000005c9045c88100000000005c18e5bf84000005bd84000005bb845b7095b681000000000000000000005b484000005b4015b1065a19f5a1015a08159e0559c830000059c0159b8159a82597075744657381000005730156e8956e010000056d815609a55e840000055c0555a045550a55402553025510454d0854c815488854605545810000053f8c53f0153c8553c0153b8153a03536085338552f0952d830000052b84000000000000000529845290100000528815218e000000000051f840000051d84000005168e0000000000514845051f503045020250181501014fe064fc04000004fb024fa8100000000004fa014f7064f6024f4044f3814f301000004f0064ef024ed044ec814eb824de1b4dd024db834d8070000000000000004d5064d402000004d381000004d184000004cf844ce824ce014cd024c19700000000004bf8400000000004b88e4b8014b7814b7014b4854b4014b3814b3014b085000004ae054ad02000004aa85000004a903000004a6854a4844a401000004a28300000000000000049e09000000000049c83491174900248f8148f0148c8548b0348a8100000000000000048884488014870247e1247d8147c820000047b0347a8100000000000000000000000004790347110459304588100000458010000000000000000000045585451090000044f0444c0644b81449054468544601445814450143c9143c0143b81439054380200000000004328b4308442e84000000000042c84000000000042a84426880000042601000004258100000422860000000000000000000041f860000041d840000041c0341b810000000000000004170900000415830000000000000004130541183000004100340d060000000000000000000040b0400000409833fe173ea283e88300000000003e8013e5853e40300000000003e30200000000003e006000003dd853d4133d3023d2813d1823cf840000000000000003cd84000003cb053ca8100000000000000000000000003c805000003c781000003c7013bc163bb81000003ba823ba013b9813b8033b6043b4833b3823b3013b28100000000003b0843af8200000000003a6923a484000003a401000003a3813a08639f8239d84000000000039d0139c0239b8100000000003998439882000000000039684395820000000000000000000039403393810000038e0b000003851238383383010000038085000003800137f810000000000000000000037e0337b853778800000376820000037601374833740100000373813720336f0636e810000036e0136c8335d1f0000035b8335b013598335901000000000035704000003560200000355810000000000354030000000000000003528334a900000034a010000000000000003480400000000003468300000344843359e312c63108430e8430a880000000000000003088400000306842fa192f9022f802000002f3892f2822f182000002ed09000002ec812ea052e589000002e4032e204000002e181000002e0032dd852d9092d8812d8012d408000002d0872ce84000002cc842cc0100000000002c68b2b71f00000000002b3872b1842b101000002af0400000000002a98b29a1f29883000000000029684000002948429401000000000029204000002910200000290812831b0000028183000000000027f8427e820000027e010000027c040000027a0400000000002798126c1b26b8126a0300000000000000026883268010000026604265810000025a172598100000258030000025781257010000000000255830000025384000002481724702000002450424206240830000023e84000000000023d8223c820000023b8200000000002360b234040000023283000002310322d87000000000022b0500000000000000022885000002280100000225850000022403213a100000211842100320d0600000000000000020b8320a82207862060320483203031ff871fd050000000000000001fa85000001fa011f7851f60300000000001f404000001f302000001f20200000000000000000000000001f0040000000000000001ea8b000001e982000001d9211b6460000000000000001b404000001b2041a5990000000000000001a384000001a1840000018caa000000000018a84188840000018703186020000000000000001808b0000017f0300000000000000017c0616d9d16b8416a03167060000016602000001648300000000000000016303000000000015d8b000000000015b840000015a03000000000000000157061489d1480100000000001468314601000001430614183000001410100000000000000013f0413e8113c0512f1a12e81000000000012c8412b8200000000000000012a03129810000000000128031210e1208100000000000000011f030000011c06000000000011a83000000000011a01118830000011801117810000011603113851069a000000000000000104840000000000102840000000000000000000000000000001010300000000000ff8300000000000f319000000f00600000000000ee0400000000000ec040eb81000000eb01000000000000000000000e80600000000000e68300000000000e5030e481000000e4010cf2a0000000000000000cd04000000c29500000000000000000000000000c084000000b6150b483000000b303000000b1830b101000000b0020af02000000ae020000000000000000a88b000000a7030a583000000a4030a10600000000000000009f040000009d830000009d0108d9f08c030000008a83089030860608404082830820100000000000808307d860000007d010000007b83000000000007a8200000079820000000000000000000000000078030000000000000000000000000076830710b00000070020000006e8305f1f00000000000000005d040000005b04000000000000000000000000005983000000580304b990000004886048010000004781000000458400000043840430100000042810000000000000000000003f8602aaa015aa000aa00001 0x431195009d6358043700300945250a8883d128220c38908824b1c22062000058d280946349420b0d0910e033e3a0b0cd8f0e03322a0b0ca8b0e0326020b0c7810e031a000c8c5009dc04e02518125069403e39a500c8a69402601a5006800d20080252195010dc31c0431816009d9250a887bd12821ec389087a4b1c21e62002750d34084e34a420a0d08e8283362a0a0ca8082831e003a8c50001a04e0275013510d804241a400f8f0d803639a400c8b0d802a29a4009810d801e01a400680034008aa76bd3ea9d2f4daa533d2ea942f49a8e73d16a214f44a276b13e89d2c4da253312e8942c49642e310d8e8ec3fa0e730e68214c389276a53e49d294d9253252e4942949542e250d4e8e93f4c2e24dd2e8e93390e724b6421492c7276993dc9d264d7253192dc9426491c2e190c6e8e63f142e18dc4e8e633042e18ac0e8e62770e71885c21462002768d3c09d234d02530d2c094234942098d0d068e33f3a098cdce68e3332a098caca68e32702098c7c068e31b00e70c540214314ac38810eb0de042ac3680feb0d603ea43880de90de036a43680ce90d6032943880ae50de02a9436809e50d60267438807dd0de01e7436806dd0d601a0438804c10de0120436803c10d600ea884c9428212f449084b0e1c21292c4209193910d264a3a091908f0d263e2a0918d8b0d2632020918a810d262600b59881068c34a39a30cf8a68c33201a30c98039a3140433803810cc00d00b18022a211250a0843d124210c38708424b1082064e3a081908a820636020818a8039862004338c7810cc31d00bc0c5110ca04e41a20128f0ca04239a200f8b0ca03629a200c810ca02a01a2009802ee008a94bbd22852ec48914ba521c52e648a9bd0d3286f434091bd0cd1c6f4328ac31bd36b0c4f49a881bd1290c6c4da43131268206c389431a53650c49499081a4b1d0c664d74311925c20662004318d3410c434900818c52a2c6042a8bc00fa82c6036a0bc00ca42c602a90bc0099c2c601e70bc006802c601200bc003aa38ef45a8813d1190b0c4363a1b0fe838ec39a08130e150b094353a1a4fd30b09374ba1a4ce438e92d908124b070b06431ba198fc50b063713a198cc10b062b03a1989dc38e62170811881081e34341a18cfce81e33739a18ccca81e32b29a18c9c081e31f01a18c6c038e31500810c52b0d0043ac3200fe90d0037a43200ce50d002b9432009dd0d001f7432006c10d00130432003c10c2009000100200d70318035b80601056c58040ab150af7c95803df19600d6c624042f80d010bc0302c2e809010ba018035a98900d680240c2049401080f440bfcb1382fd4c4a03fcb1080fd4c3e03ec30e14dd694a4b75a4f8aee492c1b7599284dd663e2b6598980d96625035998900ee462001f08cd40ea6331918a0c95c628319006b8c5010b6035042d00c4b0b2025042c806400220083bd324d00d643183bd2a4d161f0624387c0c900d623183bcca4d00d603183bc324d00d5e318042bbd500fea958042b2550ef489342c2a995010aa35403570c6010a805403f424c12db2630136c8cc00d5a3183acda4c12db0624136c0c900d58318130524c12b2263003f3989010a03304b6b8c9010a4c4c03f324f010a293403ef24c12daa63c2c2798d04daa33c04278cd00d54318a22b00d18d50c3c03f8a530109a9480bf2a4f00fca9306bf299214da663c4b6998c18fca3481b698cf04da633003540c60109693c042500900d4a31803520c600d46624042401004a2a0284a8a8070108e0105b2218c0108a33c4a8a8c90108831804218030eed2c4003f230f16c9293c3b2498f00d3c624042480d0108c0302c2100a0108401c034ea4c00d38930a05e98d0046a324041eb0f01078330034d98900d34624034ca4c010740403bae80d16eba028041c8070106e63c5bae98c0106c624041a8c601081250041fbd101044c4e0409b1282ff0c420bf4b0f80faec382bda25394dd493e2bb8a4b00f6864e1b7518f8ad94626036518940d2862403b8988281a033503a90cc4b07c325041f0c64e10e314041d80d410700312c1a00a4106801d000880200d2631803490c603064f5404193150103294803488c6010620540c178100105e0342c1700a0105c01c04168040304ef480413b120103c3480415312010420480413bd103048c38041324b0aee062003b80c5001ac00804123120103a348041181203042c480410a520103cf440c0eb0e0103a92c2bb798800ede314040e002010592500415bd102feac4d0c14b1283050c490c12b1203044c3803faa534105294a04142524104a948041124b0aeda62003b68c5007be04d04100128103e049040d812001a800803480c600d1e00c040cb160303094c040c2500af4e65803be98a00f4e3582bbe8ca00d1c318040b80a0301ec4c0407b100af6293403d898d00d1a62404000cd0301cc402bd824d00f60634034618900ffe334040a00d161f06304b741890e1f033013740c900d1631803450c6010229402c0398a0100e32803448c601008028034418900d0e624034318900d0a3180407bd10101cc380406a4b0af56642537498c8b0186262bb618800f563421b748cc810183262b648c680d9231903420c600ed831491898065c62600d006980200d066240c0500f01014030040480300f3831803098c60300e640040398d00f3432404030c70100601c034000300f3600c0c02190010086342c018c70100601c033f0030a01c62400070c900cfa31891890061c62400c033e0c600cf6318033d0c600cf200c04003d102ffec3803ffa4b00ffc6202bd48d094dce3324b738c98affa31a2bb58c500f520421b7380c84dce02603fe8068ad9000e036400340cf000c03b58020102b2500c09bd101026c380c09250830209410c05a5002fbc93e040924d810209350405a4d00fbc932040424b0af5064e2be199354dcc63e4b7318c8b00a62a2be218a4af5c62890059894aed462003d40d380f8634d1b730cf84dcc33204028ca80f8832903d70ca1c0163252b638c680d8e319033b8c600ed4314040100a8100202903fe00a0093402591888065c62200d006880200fd89304b6918c04da4330033b0c612cea930133a98c00cea6244b3a24c04ce8630033a18900feec4803fb01212ce662413398c900ce63184b390c604ce4018033900300fe8c403bd2a4d0af4a6344b3898900f4a33413388c900ce231803f980d18ce0930533818c12ce06241b380cc04ce032403380c612cde930133798c00cde62403fcc9400ff0f4403fab1380fe4c4a03f8b1080fe0c3e03f7b0e0ef4894e6372a4f8eed292c2bd219394dca63e5b6318992d8c6254b331890aed262003d20d386dca33e3b630c984d8c32513330c90ad8c31a03630c640ccc31803b48c5007b803503f700c6862002591880065c62000d006800212b4262412d08c900cca31803f631012b4462412d10c900cc831803f43100eb369342bf398d00fce334a22b80d18d5293003f1b120eb36948587c1920e1f034803f101200fc094012c898a12b2232803ef80a00fd525003f4bd100fccc4a03f2b1080fc8c3803f0a5380fbc94a03eea5098e7093e03ee24b12ef06352bbc98a5201e6252bb418804ef033503bc8ca4401e32503b40c52880803503ed80a4e672025006780200cc062403ba00a0aee801c032fa4c00cbc930032e98900fa8c3c032e0c600fa603003e88100ea2a0285a8a80700fa00100be718f00f9c630032418900f9a318032b98902f9633c03e58cc02f9204003e480d1c02c028900b00700fb12500bebbd100faec382bd125394dc693e4b71a4c8aece92c03d119386dc663e137198c8ad88626036218940cac62403b39882461c32571870c64019c31403eb01380faa04a0be901082f9e03e03e900d80f9e032032800a8af980292b2800780f9801d03e500480f9000e000880200d8631842cdb120eb369480127812001f06242b1d0c60002031803610c602f8cf5403e331500f8a95803e225500f8694803e119500d8231803e081502f74f4803dd31200f6294803cf19200f1434803deb1200f6664803d08d200f1e04813cc98d12dc03304b6f8c916e103185b8418a00f74f440bdab0e00f7292c03d698f82f4c63603dc18a80f4662003c90d094dc433203db8c98aecc31471b98076461a00d006680200f6ac4803d825200f3a64803c48d202f66c4803d9a520ac3834803c701200f62f440bd830e00f6092c03d798800f2234253708cc92dc23262b0e0c68aeca3149186003401980080bd618d04bd2628130b0c700f5401c03d624f04bd263c03ce0cf00f1003c0bd524f00f5463c01358cf00f3603c0bd6b1200f5a9480bd598d00f5662803cd0d20af2231c03c381200f5201c4b370c612cda31803d331200f4a94813cc99200f323484b350c600f0c0480bd1b1200f4694803cc19200f0a3480bd0b1200f429482b0e19200f1a0480bce18d00f3862803098c700f3601c4b360c60a58000c03cf3d102f3ac3803cea4b00f3463e0bcc98d80f3262a03cc18800f28342536f8cc92dbe32603cb8c500f2c01d9185003401960080aaba4f00aae63c03098cf0041403c03c9a4f00aae63c130b0cf0af0803c530b24f12c2c63c03098cf2452203c03ca3d20cf249480bc924f0af2464803c918f0af2234803c88cf0af0604803c180f02f1ec4803c7a5200f1c64803c68d21c6d032891858c6246140180bc418d00f1062871488c7004d601c4b358c602f0893c03c218f1c52233c010500f0a64631c03c53d102f12c3803c4a4b00f0e63e0bc318d80f0c62a03c298800f06342536f0cc92dbc3262bb20c50086c01d03c100340f0200803dfc9400f7cf440bde31282f76c490bdb31202f68c3803de25280f7694903db25200f6892c03d91928aefa64903d719200f5063e03d398f42f4863603d218a80f4462003d00d280f3e34903ca8d200f20342536e8cc92dba3262bb18c500f1804a03c581240f0004871b88076461200d006500200d8031803028c600d7e018035f18902efc34c03bf0d000efa32803be00412b4262412d08c900b4231800080c600ef494003bca4f04ef093003bc18f12da2630135e8cc00d7a3180bbb18f00eec63000021890002031803ba80600ca26242a8a00c00ee80280bb831200ee094803b78d200edc0480bb625000ed893403b298a00ed63284b3398902eccc4803b325200eca64803b20d200a2401070c798a1c25401803b019212db66300bae81000eba034702880702eb663c03ad98c1c27a62403ad0c600ee52500bb8bd100ee2c3803b6a5380ed494a0bb4a5082ed093e03b4a4d80ed093203b3a4b00ec664e536d18f92db463203b11881c32632903a88c940ec2319004e0c500ebe04e0baf00f80ebc03203ac00980eb802503ac80740eb001a709480380022008032a8c600eaa02491800061c60000c032a0c60a4a8018012a00300ca662403aa8cd244aa024712a80602ea0c4803a82520a01c64800070d20049e04803a9c9402ea4f4403a930e0aea292c03a89880093834a42020d08e80833691a78ca9c69e31e00df0c500e9e04e024d01282e9c042419c80f80e9c036399c80ca46a002a28040099c6a001e000400680e9a008042e494410b12500c29bd3c309cf4b0c20bd143066f440429b13c109cc4b0426310d8e6ec3f0420b0e41066c380418253c103494e040b252c0ff694a0bfd250c2fda9420bf5a4fc2fb493e03fd24dc0fda93603f5a4cc0fb493203eca4b40f8e92c2be0193caefe64e2bbd992cceee643537618fd4da063e2bbb98dd2dd86334b6818c8aee66212bab98800f8034f03bf8d380ef634b0bbb8d0c6dd833f1b680cf80eee33713760ccc4da033203660c6cad7231a035c8c640ca431803b98c540eae314025b013c093204b4201810d067003f3a0180dce67003303ab00ac07b202903aa009c0e9802591a6007e462a01b917f0065c698013718a803dc5fc00d00dd8024018e008035c18a00d6e6282b8a31500e28954035b24d00c5a65802de1950ae9403403a500a00e9201c03a400600d6a934035a24d02e532500394bd10cdd6c4e2b75b108ac9cc380b75a5380dd69422b65a4d80d969350359a4d00c9c92c0acf19382afc64a02cf19080afc63e029b9880a76e33501db8ca40a0e31d011c0c64018c3142ba300d40e8c02903a280740e8801900078020adc4934037118d00d6462802c90cd0adc0934037098d00e8262802c80cd00b3631c2b6fa4d00dbe634035818a00b223342b6f24d00dbc634035798a00b1e33403a13d50ae809542b6ea4d00e80654036e98d00d5c62802cc8d600e7e35402c70cd00e7c054035698a0eaf8330035618d0eaf63243aaca4c161c663438718cd00d5631c039e3130ae76934039d98d00d546283abc8cf00e7433402a58cc288a8034035498a18d4cc3c2b72a5300dca64c035418a00b2a34c039c0d210af033c3abc0cc18d4cf4c336e2530adb89406ac624d02db864c036e19018b18634035318a02b1834c02c60d000e6c33402a28cc0adb6934039a01000e66028128e00700e64010035118a00d4031c034f98a00e6033c4a8e0c904a38318039780300e5a04003960040adb4c40036d25000d3c93402c59900eab663c2b9880c00e62024039700700e56018034eb1000d38c40039381000e4c0345b1f00a00e4a01c034c24d00d2c628034aa4d00e4663c3b1f18c16c7c62403910c600e40040038f80700e5325003943d10ae26c4a33753108ac9ac380389a5282dd49422b6524d80d94935034a24d00c9a92c031199380b7464a0ace99082afa63e029b1880a76c33501db0ca40a0c31da0558c64e10a3142b9200c40e48025039080740e3c019000780200d86628036118a02e38f54038e3150ac72954036098a00e36054036018a000206280ac88d000b2233401e680400d7e328035f24d02e3264c038c99000e3063403070d600c3e31c038b8c600e2c01c0b8725300e1c940038124d00c3c628037a0ca02e1a9400380a4d00c3a62803798ca0ce149402b8524d02e14640038518d00e00628030c0ca0ac3031c2b7880a00de201c2b6c18d0adae62812bd8c900e20640038218a00df631c037c80700e16634033698a00c2c31c2b7900700e10318038418a00e1cf440386b0e00e1892c038518f8cdb2636038498a8ac98620030a8d082af833203838c980a6a31429da8075c45600d006280202e08640038218d00c3831c037c00702cda634033698a00c2631c01ad0070a43e31c03813d102e02c380380a4b00e0063e336c18d8adb062a037f98800c243420abd8cc80af6326029a0c50a76801d037f003401880080b7d8d000df6334030e0ca00dee0100b7c8d000df2334037c0ca00dee01029da18a0a766028711480302de4634037918a006b431c01b08070a6fe00c037a3d102de6c380379a4b00de263e336b18d8adac62a2b2598800de031d03778c500c200420abd00c80af4026026500380a66008038a49402e26f440389b0e00e2494a336aa508adaa9362b2524b02e226420b8799042e0c640038898d80e1e635038318d00e0a62a038198a40dfa628037e18800c1e34e031c0d342af233e02bc8cc80df431e031c8c740c3431c02990c50a764029037b00780dea01d03770071c45000d006180200d8c940135d98c00d7a62812ba8cc00cea94012ba18c00ce894012b998c04ada32412b60c604ad60180374b1000dc2934037418d00c1833412b50c900dce034633424c00ce06401ab48cc04ad232412af18c00dc801c033718a00cd8628033598a00dc4c480370a5200dc0648033518a00dbe348036f01218cd0c40036a19000cd063412a30c900cce934036d80904ae431812b88c604ae0018036c99000db0634036b98a04ade32403050c700dac01c0334a4d04a92318033825000da863052b70cc04adc31812b38c600b429343abb0c600dd725003753d100dccc4a0372b1080dc6c38036ea5380db893e036d24b00daa64a036999080da46362b6318d40ccc634036898a8ad9e6252b2498800c1234e0abc0cf8eaea32602c28c944aba32402980c500758035a1838094a76201d711300340184008035e24d0ab043182ac124d00b0463412c118a00d9ec40135da5000d7693412c498d00b1234002c50c700d9c3180b64a5000d929342b1d18a00c0c34c03038ca00d90028035e18912ad0324036280702d86c480361a520ac74648036101202d80640036018d00c0a31c035f80700b4263402bb0c900aee318035e24d04b0431871770ca1c4780180365c9402d94f44036530e00d8e94a0b6325080d8c936036224b00d8264e035f19282d7a6420b5d98f80d7a636035d98c80ca262003020d382aea33e02ba8cc80a5c31429d580a4077201d035d0064046e00d006080200d1a948030119300d70028035b80602d3af44034eb0e02cea942033aa4d80cbe92c0aba18f80ae8632029698800752329011b0c640180314035a80a40d68019000800200cdc628033698a00cd8628033598a00d64c48035899200cd462803580d200d5e04802b90c900ae231802ab98900d5a940035618a00ade33003558ca288aa0280353a4c00ce064003548cf02adc33002b70c900cd263402a48c900d4ec400b3419000cd063462c698a00a8c324035280d00d4201c035200400d4433003508c600d4000c0333a4d0eab8630035180900d3e01c034d80d00d2e028034d00700d30630034b98900d2c318034ebd100d38c38034624f82ce8936032f24b00bf26420ab998c80a5862001d40ca4046a31938430c500d32025034a807400200080b49b1200d26948034901202d20640034818d00bd634c02fb0c700d1e01c0b4425000d1093402fa98a00cf83280b43a4d00be8628033d8ca00ad8318034518d00d0431c034000700d10c380343a4b00d0c62002f78cd82ada32603428c680a56314011a0034017e0080b410cd00d04328033f80402d0033403400ca00cfe010011980300cf8c380b3da4b00cf6620033d0c500bda0360ab580980ad601a033c80380a540080346bd102d18c38034624b02d166360b4498d42d08634034598a80d12629034218a00d0662002f60d080c6a3410ab50cc80ad432603408c780c6c31d02f90c700a52314033f00780cfa01d033c0070046400d005f00200cca62402b38c900acc62402b298900ac831802b180300ce6934033698a00bd232802b10c600ce4028033498902ac232402b08c600ac0624033724f00cda63c03360cf00cd603c02a40c600cd293402a38c600ceaf44033a30e00ce293e033824d80cde92c033519080cd0632033398800bce3420ab48cc80ad031a02c20c640abe31802940c50074a029a1840064046200d005e80200aee3180332a4d04b043180b318cc00cc6324033100300cc201c0b2d18c00cb4624032c8c600cbef440b2f30e00cbc92c02f299082abc63202af18980a4e62001180c640178314032e80f82cb8036032e00a80cb601e032c00740cae012000800200ca801801178030044800c032a0ca1c478018035b3d140d66f440b57310c2d54c3f0b4f30e42d28c380357250c0d5493f035424dc0d4c933034f24b40d2892c0348990c0d1c63f033b98f82cec6370b3318d82cc8633033b18ac0ccc62a0332189c0cc0621032b18800c6834302f20d080b8633f0ad00cdc2b063330aae8cc80b4032b02c18c9c0aba326029e0c540a443140258010c093003f420100dd066e0333a0100ace66e027032a807c074601d0329806c0a12013027f003c045c00d00dc00240172008428e24f0ea3893000ec80900ca29342a9c80c00ca001c0b2625000c9893402f118a00c9632802ae18900c88028032400300c8c01c032218a02c84040032100d1c27a028032080702c7c93c031f24c1c072324032749402c9af440326b0e00c9494a0b24a5080c929360323a4b00bc264e02dc19282b106420aad98f80b1063602ad98c80a4262029d80ca40a0231d70be0c640136314032281282c86042032180d80c7e02a032000940c7e01e031e8075c286012000780200c6e628031d18a02c6ec48031ba5200c6c648031a98f00c66048031998a02c76f54031db150ac729542b1c25200c72654031c19200c6862802e10d200c64054030198a02c60040031800d00c5e0100b14bd200c52c482b0f25200c3c648030118a00bb034803008c700c58c482b1119200c4434803000c700bc00482b0598d161c662803058cd0e1c632802ff8c700bfc62802fe98a00bf83280314bd102c4ac38031424b0ac3263e330698d8ac4e62a2af198800c3233e0b068cd80c4e32a2b040c780c1031d02fd8c700bc631429d000740740011005c00200bf46280312b120ac3a948030e99200bf262802eb8d200c48048030a0c700c2631c0b1131200c44948031099200c2431c02ef81200c0a62800718ca00c3cf440b0eb0e00c3a92c2b0c18f8cc146362b0518a8abc4620030e0c740c3631429cf8074016e0080b0b8cd04aac328030a0c700c220100b0b0cd00c2c32803098c7006c2010030ba4f04aac63c030b0cf00bac03c0b0a24f00c2863c03098cf00baa03c0b08a4f00c2263c01b08cf0040c03c0b0cb1200c32948030c19202c2a334030a8ca00c2431c02ea01200c2001002f50ca00bd03280306b1200c18948030599200c1434802f38ca00ba60480b0431200c10948030399200c0c63c03028d200ba40480aff30f00bfc93c02fa98f00ba233c0300a4f00bf033c02ef00f00bd032802ff30e02bf492c02fe98800be23320af50ca80bf831e02f30c50073a011005b00200bf493c02fa18f00ba033c0afc24f00bf063c02ee80f00beac380afa24b00be862002f98c50016a0080af80ca00aa831c02f700400be063002aa0cc00b9e0300af718c00bdc330010200c02be293c02f898f02bde32802f78c700b9c03c02f680400bd493c02f498f00bd033c02e680f02bcc93c02f318f00b9833c0301bd100c04c380b0024f82bfe93d0afda4f02bf292c030018f80bfe63d02fd98f00bf262002fb8cf80bec33d02f90cf00bd833202f58cc42bce32a02f38c780bca31402ee00f80bb403d02e580f00736011005a00202bc6c4802f1a5200bc464802e50d200bbc31c02ea8c702bbc93c02ef18f00bba33c0af031200bc09482aef99200bbe34802ee0c70073431c02ed18a0a73232801cc8c70a018028000600700ba262802e818a02bac33402eb0ca00baa31c010300400b9a3280ae78ca00b9e31c010200400ba2c380ae824b00ba062002e70cc82b9a32a02e68c780b9831402e480440b8e00802e48c700b8e31c02ec3d102baec3802eba4b0aba863e32e998d8aba662a2ae518800ba833e0ae98cd80ba632a2ae90c780ba431d02e58c700b943142ae400740b9001102e300200c5d2500316bd102b32c4d0b15b1282c54c490b1331202c46c3802cca5340c5694a031525240c4c9480311a4b2401a64d2b101928ac3e6492b0d1920ac1e63e2b0718f4cc126362b0498a8abc262070068d340c4034a030f8d240c3434803078cf80c1c33d0b048cd80c1232a2b020c780c0831d02f20c700bc2314025701340bb604a02ec81240b8a04829cc00740730011005900202b8234002e08cd00b7e01002e098a00b7e32802e1a4d00b846580ae00d300b8034002df00402b6864c02da19000b5031c0ad999000b4e31c02dd80702b6264002d898d00b4a31c02dc80700b6c34002d580400b68f4402d9b0e00b6492c2ad898800b62314005880202b5e03c02d780c0ab5c02402d700600b5a00c0ad581000b5603402d43d102b4ec3802d3a4b0ab4a62002d30c500b4a00802de49402b74f4402dd30e0ab7092c02dc18802b6e3420ada8d042b603400aa58cf80b6e33602da8cd40b6033402a58cc80b5831402d500480b5201102d2004003fe00d005780200b4263402c10c900aee31802d098d00b023242ad125000b4464002d018a00b0033002ce3120ab3664802cd8d200b3404802cc31000b22934587198d0e1c633402cb80d00b1a93002c931200b229482ac819200b2034802c781200b1ac40100818d00b3d25002cebd100b32c4e02cb31280b2ac4202ca30f80b26c3802c725380b1893e02c5a4b120226352ac518c4ab126252ac41880402233502c50cc40b1232502c40c50e80203502c380c6866c025005700200b0893402c224d00b0263402bb98a00aee6282ac124d00b0463402c098a0ab0ac4002c2a5000b0693402c019012ae8c4012ba25000ae89344ab9b1004ae694002b9a4d12ae46284ab898a12ae06284ab7a4d00af864012bd98d00af662802ac8c700af401c12b4a5000ad26404ab718a06a8c33002bb98a12ad093402bb18d00acc93402b2a4d00ae493402b898a00aae32802b800a00ac263402a48c900ada63402b618a00aac31c02b580700ac26340aa38c900ac862802aa0c700ac601c02a40c600accc3802b2a4b00ac463202b098a80ac062002a98cd80a8e32602a20c50072c01d00fe8034015a00802ba3d100ae6c3802b7a4f80adc9363aae24b00ad463e02b498d80ad062a02b398a40abe62802af18800aa434202a30cc80a8631439cb80a4072a01d00fe0034015800802ae24d12ab062812ac0ca00ab031c4aab98a00aaa31c02aa98c00aa833002a880c00ab093c02ab98f00aac33c02a98c700aa003c02a88c712aa062812a80ca00aa031c02ad3120eab29482aac99212aa462802ac8d204aa432802a90c700a9e04802a68d000a9801002a418a00a9062802a4a4d02a8e63402a398a18a8cc4052a325012a8c9341aa319004a8c63402a318a00a886284aa1a4d04a8663402a198a00afd25002bebd10eaf2c4a3abc3108eab6c382abca528aaf09425abaa4d92aea9354aaea4d0aab692c02bc99280af06423aba98d84aea63512ae98d0aaea62a02ba98a40aba62802ad98800a9c34e02a58d280a9434202a28cf80a8431439ca00d4a72802901ca00740a8201100fb803401560080a9f80d00a7e028029f00400a7a0240a9d81000a76034000800a0000801c029d00400a789342a9c80c00a720240296a4d00a589340a9a99000a6a634029a18a00a6631c029418d00a62030029780902a56634029598a00a5431c0a9280d00a4a028029200700a5af440a9630e00a5892c029498f82a50636029418a80a4e62001c98c740154314029001082a32032028c80980a4c01a029180640a1a00e000800200a4031c028eb0f0aa38630028e0cc00a36030028c98a00a30040028b80402a2a040028a80d0a77c0100a8981000a26034028900a00a2201c0a878cf00a1e330700c0c924030318028698a02a18040028600d00a6f2500a9b3d100a6cc382a992528ca609422a9824d8aa4292c029919282a60642029818d8aa5c62a029718a40a4462802909880a72232901c88c740152314028f81380a3c04a0a8d01082a2c03e028d00d80a2c0322a8a0098aa20025028a00680a20019028700480a1600e00078020069c628027e8030a7ae934028498d007ae628027e00302a0a640028298d0a01862800060c70079a01c00048c700a0f2500a833d100a0cc382a80a4b0095c64e0282192908026420a8198f8e802636028198c8a01462a912118980a0462000050c75c48431902808c50095204e419b00f8e66c0322a8000980a0000e00db80200720328027e8c70044831c011e18a009fa328291e0c7009fc93429c78cd0071e328027e0c700e8f25103a1c9402e7af4f0b9cbd2c2e54f450b8ebd100e7ac4f039cb12c0e6ec43039ab0fc0e54c39038eb0e0ae3494f2b8aa52cadda94a3376250ccda09423366a4fcadd89372b6824d8ad9a9332b27a4b4ac7892c038d193c0e2a64b037699282dd86430b6819082d9a63f037618dc0da0636036698cc0d9862b2b5c98a80d72629032918a00c9e621031e18800c6234f02e20d380b7a34b02d18d282b3e3430ac30d082afe33f0aa00cf80b3e33702c30cd80afe33302a00cc80a7031502850c50095004f024a812d0800043419a00fce800037399a00cca77002b29c700a645f602701dc007c071c01d717d806c0a10013027f804409f600f00f9003403640090052002109c6c483a71a520a9c664800070d2109c4f543a713150a9c49540271195002e804c427c8100e9f20342a7c80a009f201c0277004069ea040127a80d009ea02800e4bd12a202c38a080a4b24202620701e8c5002180081a79010049e4034027900a00391250a87fbd1281fec38907fa4b1c1fe62002488d28090c34941c38d08e70e33629c38ca8070e31e00858c50003404e027b813509ec042427a010509e6040427880f8e9ec0363a7a00d4e9e60343a7880c8a9ec02a2a7a00a4a9e60282a78809809ec01e027a007409e601c0278806802c601202780044001a00842683120e9a09482a68192009a034800020121099ef543a67b150a99e95402679950092034800bc015009dc01042673d20e99cc482a672520099c64802528d20039125041fdbd3509c2f4a426a3d25099af48a87f3d10e7f6c4d3a70b128e9a8c493a66b12281fcc3829fda534a9c294a2a6a2524a99a948907f24b007f664d0270992809a864902669921c1fc62041c30d08e70c33629c30ca8070c31e00d60c5009d404a0276012409d601102750038001a00842703120e9c09482807192009cc3481a74315109bec4812742550e9be94802741950a9be64802728d2069ccc481273252009cc648426e3d50e9b8c542a6e255009ca65801b6807006f60101a71810049c6034027180a1c1e401c0268004069b6f48126db12009b69480a70312009c09480a6f312009bc94829b700a0a6f801c026dbd12a1fac38a07ea4b0a9b2620026c8c50091e03e41c280d8e70a02a2a6b807809ae01200d5802069b2c48126ca52009b2648701e812069aec48126ba52009ae6480271494009c2f441a6fb13469bac4a1a6e312469b4c48a87e30e049be94d126ea52849b8949126d252281f892c026f993409ba64a026e192409b4648907e188009b0314024700f8090a03d41c200d8e70802a29c2007809ac01200d5002006d632801bd0c71c49e324025a0c6006cc31c026a4942a1f6f44a07db0e241f692c725d9939c62e64a1a5b9908696663e125b98d84966632025b98a8096662670e29880097e34e70058d2869a63421a560cf849a633612560cc809a632a02560c9809a431402468129070604239c180d8a70602a01b60078071201d01b28071c558019721c0048071601101bc8040001000d00d48020091834802680042a1f4f44a07d30e241f492c02631881070434239c10cd8a70432a721b8c78035031402670044001c00802658c60a70002829bf8070a6fe31c026598a0a6fc028026500700992010721a0c71c26200c1a6280d0498a02802628070098cf44a87cb0e281f292c907c9880091633e41c08cd8e70232a29c08c78034e31402620034001c0081a613120498494802611920099ef450266bd11097ac43aa5030fea38cc39a87bb0e0e97a943a25024fd8972937625aa4ce838c92da07ba4b0a97a643925018fd4972637525a98cd297262b4a5a989e438c621907b9881c532343718b8cfc69983371a640ccc499832b12640c9c099831f02640c6c098e31502618c500982043024a00fc091203e41c680dd06fa036419980cce71a02b39be80a8e66602729c6807ca6fa01e2999806dc8e601372198049c55800f00d70024034c008a904b122841294891049920001c3487007012006c801001b18040297cc48025f25224412648025e012006c4010294880406978c48125e25200978648014d0d21c6c001001c64960097f2548a5eb150697ac48825ea550497a948725e9950097a648725d8d20097605401af8040096431801b980a0a01c62400070c90096231801b900a0095a31801b400a02972f54025cb15007be958025c2550a96e654025b8d50096031801b880a0096462829af00a006bc01c02558040096862871278c70a6ba02801ae0070095401001ad807006b401c0a593120096494802589920095a34801ac8070295ec480257a522449e64871278d2006b001c025698a0a6ae02801ab8070079a0100a55b12009569482a551920079a34802550120296af54025ab150a96695402599950096062802570d60095835429ab00a006ac01c0254804009f12510277c94009daf450274bd1109cec4f41fa313509c8c4b426ab12909a2c49426031210974c43aa4fb0fea386c39a87830e0e9ce94f39fa2534e9c894b3a6aa528e9a29493a602520e974943a24fa4fd896c937625424ce838692da07824b0a9ce64f29fa1934a9c864b2a6a9928a9a26492a601920a974643924f98fd496c637525418cd296c62b4a54189e43866219078188009ce34f01fa0d3409c834b026a8d2809a234902600d200974343724f8cfc696c3371a540ccc496c32b12540c9c096c31f02540c6dc38631570780c50092603f024400f8090803d41c400dd06aa036419900cce71002b39aa80a8e66402729c4007ca6aa01e2999006c071001301aa8048066400f00d68024034a0080248196108be34c3a2f8d00a8be334022f8ca0084e01800b1804108bc64c3a2f1900a8bc634022f18a0094a01ca877c94281def449077b0e1c1de92c41969928e65a63e299698c8065a62600d09881090434e42388d3508ba34c412f8d28e9043423a388d04e8ba340392f8cf8a9043362a388cd4a8ba334292f8cc8090432a02388ca408ba328012f8c9803943140251807809480190251804809440110005802108b80403a2e00d0a73c02871be00706940f54125031500940954018b8d5108b60403a2d80d0a8b602871bd8071c64a318422d0100e8b403491b900a008fa01c1a4f1930493c640024f18d00658324723e0c7108b004c3a2c0100a8b0034023e00a0090201c0197806108ae3403a2b8cd0a8f4328023d0c70049e0100a4d81000936034012380a0a48e01c024c1890093833091818c91c606318422b0130e8ac040024000d009340302a3c80a008f201c01168c6108aa0403a2a80d008f0028024b8070041400c280618a0092e32800060c700412018024c24d00450318422a0130e8a80402a3b80d008ee028024b007003fe01842250100e8940342a2500a0050801c424a3d50e928c542a4a2550092865442248100e8920342a2480a0089201c42240d00e8903342a240ca0089031c024900410918f483a463120a91894802461921088e3403a238cd0a88e32802238c71088c0343a2300a0a88001c02200040691ec481247a520091e648422280d0e88a0282a228070087e01042220100e8880342a2200a008ea01c7142004108863403a218cd0a886328013a0c7108843343a210ca0a88431c02463d12a1dcc38a07724b241dc62002458c5108ec036423780d508820343a3b00a8e8de0293a2080a0a8ec01e2a378074a88201c0245004808dc01101390040084a0080248c9400920f4442473129091ac494244b122a1dac383a472528e91a9493a44a52281da92c2a471928a91a6492a44992241da62002470d28091a34902448d21c1da314423a00d908da035421d80d0e8e802a3a3680a4e8760282a3a0078a8da01d2a1d807008e801202368044087601002118020090e01002434941090af4aa8763d10e90ac4aa07630e0a90a94a907624b0090a64a70761880034831442360104e8d80352a3600a408d801d02108020062e324018f0c6108d404c3a350100a8d403402180060052e324018e8c62a6e4640a1b918d246e462800060c71c01801c018e003008f031801278092460a0187182803008f632829238c7006363187148803068fa340123e8cd008fa3287149806007ca01029238c9008f6318023d0092460801871438030045400c023c18a0045200c1a3b312048ec948023b1921c508348023a8120055a00c02414942a1d6f44a075b0e241d692c70069938090264a1a40190868fe63e124018d848fe632024018a808fe626023f1881c6f634e023e0d2868f23421a3b8cf848f2336123b8cc808f232a023b8c99c382314023a0139065603e399580c8a6560260005007408e601a014c0064052a01801a98044064000e01980034063400c00d0002068ce34c12338d0008ce3341a330d0048cc33402330ca1c0980101a3280d048ca0282a32007068c8034123200a008c801c1a37b12048de9480237992008dc3481a3180d048c60280231807068c4040123100d008c4028298c0090a63e0180a34810008d20340a32a4f008ca63c2a320cf008c803c0233bd12a1d4c38a07524b0a8cc62002330c5008c6042419500c8e6540262a31006808c400e00cf802008e3250a874bd1281d2c389074a4b008e062002368d3808d834d41948cf8e65233229948c9808d631a00cf0c5068d40421a34010468c2040421880f848d4036123400d448c20343a1880c808d402a023400a408c20282a188098085600802238d30085000ca8743d1281d0c38907424b0089c62041940cf8e65033229940c98086e31a00ce8c5008bc00d0006002028b8c48022e2520073c348298c0120a64c01829488c6028b4640022d18d1c6e431c2992809008b201c022a989008ae030b9830092c60c0184916006008aa9344915806008a231802298090a648018021b0030a64600c022898a0a64400c021a8c61c29a0101a268cc0489a32402268c60089cf44a873b0e281ce92c90739880087834241938cc8e64e32629938c6803383140226004400180081a25312048949480225192005083481a21b0f0488693c022198f004e833c0a2324f0088c63c022000f00886c38a87324b281cc62002210c50087a0081a2024f0488063c02200cf0687a93c121e98f0087a33c02243d10088ec381a22a4f8688893d1a20a4f2a1ca92c122298f8488863d122098f281ca62002228cf8088833d02208cf241ca314021f80f8087c03d013900f008780081a1d01004874034021d00a0050431c29918030086ef44a87230e281c892c90721881c6d233e1a1b0cd8486c32a021b0c78086a31401468109064403239910098a64401a021a002008bef45022ebd1068b6c431a2c30fea384c39a87130e048b6943122c24fc88ac937222a24ce838492da07124b008b6643022c18fc28ac6370a2a18cc08ac62b022a189e438462190711881c6f634371f20cfc68a43371a280ccc48a432b12280c9c08a431f02280c6c089e31502258c500892043021d8108087203f41aa00dd0662033419080c8e6a802b3998809ce64202629aa007ca66201b2990806806a6013021c003c086600e00d1802403360081a178100485e0341a170100485c034021700a0285e040021780d0a01802802170070686234c12188d00086233402180ca0685a04c12168100085a034421500f0e8540302a150091c1b401802140030685434012150cd008543280006004108503403a140cd0a85032802140c70000801042158d30e8563402a158cd0085632800b5015108520483a1480f0a85203002148090084e0184212b120e84a9482a129920084a3480212012008440481a0f98f0483e630020f9890683833c120e0cc0083832400e5bd12a1c2c38a070a4b241c262000870c51c09800800e54942a1bef44a06fb0e241be92c706f9880084634e02108d35063233e398c8cc8a632326018c8c68021a314000c81280840049420f0109083a03e420d80f5083403c3a0f00d8e83a0323a0d80c4e8340302a0f00a8a83a0262a0d8094a834024020f0078083a01a020d8064083401800bc0038083200d00058020094d2510250c941093ef4f424ebd2ea37ef45a86c3d10e93ec4f3a4eb12d8932c43624ab0fe837ec39a06c30e0a93e94f2a4ea52d4932943524aa4fd29329374a4aa4ce437e92d906c24b0093e64f024e992c69326431a4a98fc4932637124a98cc093262b024a989dc37e621706c1880092634f02440d38090834d41a90d0d065c33f418b0cf8e6a433739970ccce62c33229a90caca65c327298b0c9806a431f01970c6c062c31a00d10c5403343144241810d08e4042423001050864040421600fd04ac03e3a4180dce8e40363a3000d4e8640343a1600cce4ac0322a4180aca8e402a2a3000a4a8640282a16009ca4ac0260241807c08e401e02300074086401c0216006c04ac01a0213002408300080175803005d400c01fda56007e095471c31960070c35801748c60082c028020a8091c828018020a003005d031801738062a1af250a06bbd1241aec3819f0a53867aa94a11f0a50847aa93e01f0a4d807aa93201e224b0676e64a11db98f8076e63270cc1881062834a398a0cf8a628332717c8c6805f231901730c600330314020900a4082202572080064082000d0005002246e66280172803246e4628287c0c62401c0180172003246d062801718030281cf540207315007be6580206995246e262872060d5008180540171003007a862401da8c90a60c02401708032449e62401da0c60a60a01801700030a50e62401e68c9007a63180204009007660180a052530081494001e918c0081262801e61890076433072038ca0a606030020380a005bc00c016e8030080493001ee1900080a63c11e898c007a262472020cf0476233001d88c90080803c398080c0a602024016e0031274a63401e51890072e3244913809005b600c016d00300804c4059d619012758634020098a0079262401ca0c91244c024016c803005b000c19ffbd5047fec5401ffa55007e6648016b803067fa04011fe80d007fa0287079007001e401019fbbd2047eec4801fba52027f4c4801fd252007eef44a86b30e281ac92c01fb1881c32e31400cb802007f925001fdbd1067bec4d19fcb12867f0c4919fab122a1a8c3811efa53447f294a11fc252447ea948a06a24b007be64d01fc992807f064901fa992241a862070cb0c50032c008016b003007e695819f9193047e464001f918d1c6e835801a98c7006e805871a9807005aa00c19f6253047d894001f624d1c6f462801bd0ca005a8318287c0c90075c31890070090a6240180169803005a400c09f7190007dc63471f30c7007cc01c0168803005a031801678c60059c00c01f63d12a1a6c38a069a4b007d662071bb0d08675e33211d78c99c7d431a70ca8c5006ec042418980c8e62602601f50069c5f000e017c0034059a00c00ca8020059831819f400f047d003001f4009006d400c0147003067cc34011f30cd007cc32801b4806007ca01001f84942a1a2f44a068b0e241a292c19f7990867da64119f49900679863e11f798d847da63511f498d0479863201f798a807da62901f498a0079862601f39881c6ea34e71c50d34675a33e11d68cc8075a32671f20c79c71631d71bc8c71c01631970ca0c5006ea04e01c50135062203e398880c8a62202601f20078071601d01bc80700016019717b803805ee00d01648030032800801ec1890075432429800090059000c01d49890a58e32401638c6027c0c4801f02520074e31829630060058c00c09ef250007bc93491b918a1c6e432801d30c6006e402829628060058a00c49d29890474a32401d28c60e58802429620060058800c01d21890a58632401618c6007c3250a8683d1281a0c3801efa53807ba94a09ee250827b693e01ee24d807b693201ed24b246e264e51d618f9275863290c99881c6e234e19d60cf8475833201d58c68a75631901d18c61c32631401b88139062003e398800ca45ec01a297b0064a578018717b003805ec00d015e0030032600801a70c60a4a8018015d8030069c628291e003007b093401eb8c60a4aa018015d003027a894001ea24d2449e62871e98ca007a602801e5189027a0c4801e82522449e648287c0d22401c04809e71900079c63429238c70079a01c01e524d0002031801eac942a19ef44a067b0e007a494a09e8a50807a293690df24b0079e64e01e61928279664209e498f8079663601e498c8079062001e38ca5c6a031d00078c65c32431429a780a406a001d280400640324008015b8c60028201c70a08040056c624015a8c60278293c01e0a4c0056800c09df8100077e034280b0070077c01019de0cf0477833001de0c90030831801e24942a19cf44a06730e2419c92c71b79938674263e11d098c807426267048988006de34e41870cf8e61c33229870c99c5e831a017a0c64056031800488c50078604e01e10128678004219de80f8478003611de80c8078002a01de8098002e01e71dd8075c02e01201dd8044001400801a718a1c44600c29d5a4d0077263471768061c44400c01d4a4d0044231801d424d2815831801100030043e00c09daa500076a93401da18a0073e32801d980a0043c00c01d298d0072e32439810090043a00c90be8c624288010010e0030043600c09d79900075e63401d718a0073c31c01ae0070043400c01d298d0472a324395e8090043200c91770060043000c010b8030042c318a0568c60042a00c09d398d0074e62801ce0c7006b401c010a0030072c318395f0060042600c01090c600752f4409d430e0075092c01d318f8274a63601d298a8074862001cd8d08272a33201ca8c98072631401ac8109061003239840098072000e01128034042200c00c78020042031801d10070073a31c09cea4f0073a63c01ce0cf0073403c01cd0c702740c4801d02520073e64801cf0d20073631c01cc8120072c62800fd803003f400c01cb18a003f200c01cba4d0472a63401ca98a003f000c01c998a0072401801c818a0076f25009db3d10076cc3801d92528276294201d8a4d8076092c01d69928275864201d618d8075662a01d518a4074662801d09880073034e09ca0cf8072833201c88c5006ac04e418380f8e60e03201a680a645fa02601c78038044400d01078030031c00801798032a49ec48a127a522449e64800070c61c55a00c00048030671af5411c6b150071a95401c61960071665401c519200712354017900306704f4811c13120070494801bd192006d634809c2b120070a94801be0d2006dc04829b40ca006ba02401ab806006fe00c01bf8c700704f44a866b0e2819a92c01c0988006f033e19b98cd846e632a01c00c7806e031401b1010866bc03211af009806fc01a70c8802066f8c4811be252006f8648714b012006f4f44a86630e2819892c9066188001c031401b0010866b803211ae009806b801a714b0039c03c00819bb8cd046ee32829358c70a52201009bba4f006ee63c29358cf006d403c19bc312046f094801bc192066ec33411bb0ca006ec31c01b48121c6c001001ad803006b400c09b9b12006e694801b91920a6d034801b4012006b200c19b8312046e094801b8192006ce34819b7312046dc94801b71921c52c34819b50cd046d432801b50c70051c01001ac003006d6f44a865b0e2819692c9065988006d233e19b40cd846d032a01b40c7806ce31401b2010866ae03211ab809806ae01a01b30020640e93c110398f0040e33c014700f026c693c01b198f0040e33c294880f066c293c11b098f006c233c014700f006c8f4889b1252066c493c81b1192046c463c71b10d2006c433c71b0012006c003c01ad8c7026b693c01ad98f006b433c01ac00f006b031c09af312006bc94801ae992006b834801ac8c7006ae04801c3c940070cf4419c231286706c4919beb122a194c3811c22528470694911bea522819492c01c21928070664901be9922419462001bd8d29c6a634901bc8d2006ea33e01ba0cf466e233611b88ca806e231e01b78c5006da04a01b6012406ca04801af810866ac03211ab009806ac01a70c8002005e200c0141003005e031819aa013046a804001aa00d006a601c01a70c60a4a8018012a0030001200c01120030069c6280111803006a263401a818c0a69e62401a78cc0069a3242977809005de00c0209c944081f2501a05bd3c680cf4ba8ddbd16a18ef441205b13c480cc4b2201b10c8800c3fa0ddb0e6818ec380205a53c080c94b0a01a50c280093f0201a4dc080093390dda4b6418e92c01ff193c07e864e01f8992c07c664a19f1190c67b264219eb18fc678c63e11f118dc47b263611eb18cc478c63201f118ac07b262a01eb189c078c62601e29884077462071c40d3dc6aa34e71a90d2e269834319dc0cfc671c33e81a60cdc477033311c70cc9c69832b01dc0c9c071c32670cc8c55c31631401c4013c06aa04e01a9012c6698043418a80fd05fc03e11a600dce62a033397f00c8069802b298a809ca5fc026017d003dc5d800e01760034055e00c00cc8024031600801758c7005d431c7196a550065a654017498a00546358012f8d51c69402801a50070069201001a4003005d0628017398a2a18d250a0633d12418cc38898a253a0628942718a24d9c31092c198a19384628642018a18d9c5f262a017c98a405cc62800c4188064a234e191c0d2844a2342111c0cf804a2336011c0cc803da31471a300a4068c01d01a28044068800d00040021c61a62801868ca005ca31c012400a1c61662801860ca0068231c012300a0049e010718518a0061432801718c70048e02809a13d500684c5471a01951c61262801a00d50061232801710c70049c058019f8150048a02801708c72445602401700ca2445201891049890a1c6328900600a005be010099ea530067a940719e18a00678328016f0c724450030019d80a003fe024016e8c70066e930718819000620340016e0c700496040019c80f2844c03091130091c61063401840cd005b631c012200d123f8024016d0ca0066ec4081839901c60e634719b18a0460e34001838cd0066c328016c8c704486040012180d0066a02800fb809005e631c1999bd504666c540199a551c55865401790c7005e231c00048c70648e040112380d0048e028017818a0666234c11988d00066233401980ca00516058014c0040065e00c199419304650640019418d0063a628014b8c72264a640819298d1c64a62819928d00464a33401928ca0063831c01498071c52601071828ca1c60831c29148060265434001950cd0063e31c018c0040264c33401930ca0058231c01488040064600c01918c700650f44a862b0e2818a92c01939880064a33e89830cda060c32a01920c79c30e31401480108645603211158098064401a00f60020663e340118f8cd0063e328014b0040658233411608ca0058231c01470040063af44a86230e2818892c90621880063833e89828cda060a32a71828c78063631401468108645203211148098045201a00f580206630040118c00d00630028014b0070065b250a861bd128186c389061a4b0065864a8981990a0606636718198a9c30c62019958d08665234119908d00465633611948cd4464233401958ca8065232901908ca0064031e018f0c74063431c018c8c50051804e01558134645003e111400c80450026018b80480558011014a804003d4008017b18d0a5da32401778c70a444024016398d0a442324290e0060a43600c0989a5000626934018618a00624328014480a0a434018018418900588334390c8090a43201829080c90061e01001610c70058031c0986b120061a948018619200616348015f8c700614048015f0ca123f2018018424d00604334015e8ca0a3f001829100030a43e00c09830d00060c33401828ca0060831c290f0060050e010015f18a0a3f600c016218d0060432411138090a43a00c290b803004a8628911180300629250a8613d128184c380188a5282620942018824d8061c92c01849938260e63e018398ca431c62001818d28260234201808cd8060032a717b0ca40578328017f8c79c5fa31970c28c50050c04e191300f8444c03291110068047e0192907806003d0008017718a1c47800c711e18a00478328291e0c7005fa934297698d005da62829208ca004820340121004005f800c197c190045f0634017c18a1c55a31c01418130050801c01770c60044a018017a804065e6c481179a52005e664871568d2065e234011788cd005e23280141004004a832801118060044800c017718a0a47800c017cc942a182f44a060b0e2418292c017b992865ec642117b18d805ec62a017a188005e434e01780d2865de34219768cf845de33611768cc805de32a01768c98031431401408138644403e111100c8044402600f3002005a8648013f8d3005d601c01750032a180f44a06030e2418092c19639908458e636016398a8056c62019108cf8444233201108c9803ca3140174007405ce00d00048020058431c01608c70058031c0972b12005ca94801720d20057e31c017181200440018010f8030040e3180970990005c263401700c70043c024016f807005b662401620cd005ba030110e8090043a018015f0ca003f6018016da4d0457a334015e8ca005b431c00fc006065b0c48116c252005b0648196b0d0045ac334016b0ca004da04c013a804065a0640116818d005a0628013a0c70043600c09690cd005a43280165804005a0c38a85fa4b2817e62001678c5004de036190e0098443801a0167003803c8008196580d045960280165807005a8f44a85f30e2817c92c905f188065a633619688cd4659a33411698ca845a232911668ca005a631e01688c74059a31c01660c5004dc042015401046434032110d0098043401a0165004805520110139004003c6008015d8c60042e018010b0c60042a00c096318d0058c62801608c7004d601c010a0030057c31811098060042600c01090c60258493c016118f0058233c016000f003f400c015f18a003f200c0163bd12a17ac38a05ea4b0058a63e096218d8058862a01619880057e342095e8cc8057a32690c78c5004d2042190c80c84432026010c0038047c00d0108803003c4008011200300576628291e00306572030115c80900572018015c0040656433011590c900564318015b3d12a178c38a05e24b2417862001338d08642033211080c98042031a003c0c50056a03e195a00d8456802a015a007805660120158804400120080174bd1405ccf441971310c65bcc3fa8dc30e6a172c381171250c45bc93f216e24dc85b2933a0dc24b6817292c0171190c05bc63f096e18dc25b2633016e18ac05b262790dc18864172620016b8d0c05aa33f01648cf86590337195e0cd8657433311640cac457832a115d0c9c059031f015e0c78057431b015b8c5405603140153810c04cc042013200fc64a6037191e80cc641e032112980ac447a0271107809804a601f011e806c041e01a00f7802403bc00801550c70055a31c19553120455494801551920055234801540cf0655cf5411573150055c95471561951c55664801560d50055634801538c7004c604801400c70654a040115280d0054a028194fbd20453ec48014fa521c52e648014b8d2004fe31c013f00402544c4801512521c536348014d812004fa01071440ca0a1c631c014400a2401801c013e004004f631c013d0c7004f201c014fbd12a170c38a05c24b0053c620714a0cfa251433681450ca9c53a31e70c10c50052803e194500d8451402a014e8079c50a0120142804404f001000c10020051e010014700406536c48114da5200536648014d0d20051a01001410c70001801c014bbd12a16ec38a05ba4b2416e62071498cfa250e33681438ca9c50e31e70100c50052c011008000206524034114900a0a40c01c014780406522034114880a0052201c01470040252493c014918f0a40c33c014880f0651e93c114798f0051e33c014700f06528c48114a2520052864801498d206520034114800a0052001c0146804004d801c013500702514c4801452520051264801440d20050e04801348070650ac481142a520050a64801420d20050633c0141012064f6c3c113da4f004f663c013a0cf024fc93c013f18f004ee03c0135007004f6c38a85b24b2816c620013d0c5004e2032193600a844d801e013c804804d0008193ba4f044ee63c013b8cf004e8c38a85aa4b2816a620905a8c5004e6008193800a044e001c0102004024e063001380cc004080301938a4f044e263c01388cf064de0281137807004de010093624f004d863c01358cf004d403c193424f044d063c01340cf00500f44013fb0e064fa93e193e24f464f093ca85a24b044fa63e113e18f444f063ca05a188004fa33e013e0cf404f033c905a0c5004ec03e013a80f404e403c013700c804da031193480a844d201e0134804804ce008015249400546f44192731346542c4a195031246538c48a85930e0449c94d1150a5284540949114e2522816492c01271934054264a01501924053864890591881c01a34d714c8d29c530349714a8d21c51833e71458cf6250c33681430ca9c50c31e70c08c50001a04d014c81280530049014a8120051803e014580f4650c036114300a8050c01e7140804805020110133004003020081931010044c4034013100a004c431c013218a004c63581930813044c2040013080d064b634c112d8d0004b6334092e810004ba034012dbd12a162c38a058a4b004b462070c00c500300008192c00f044b0030012c0091c1b4018006d003004bf250a857bd12815ec389057a4b1c2fe62000bf8c5064bc042192e010464b204018ff80f844bc036112e00d444b203410ff80c804bc02a012e00a404b202800ff809804ae008012a0ca004780180112003004a8328011d8061c4aa634012a8cd004a631c011d009024a0c4801282521c49e34801278120249a9400126a4d0048e62828718ca24018028012218902490c4801242520048e64871230d20048c048012224d0a0123280128c942a15cf44a05730e0049c94e012625282496942092524f80496936012524c8049292c01229938248663e012198ca436e62000088ca5c48432571208c65c2fc314280500a404840250120806402fc008011f18a0047c628011d8ca0044831c01120c71c478628011e0ca0047631c711fa4d0047e634011e98a00474334011b24d0a442634011098a0a43032871118c70042c628a05698a02468634011a18a0046631c01060070042632800fe8060046cf44091ab0e0046a92c011918f82462636011898a8046062001168cf8244e33601138ca8045e31e01128c74042231c00be8c50041604208fe00c803f802600fb0020245833401160ca0045431c01050040045831c01150c70045a62809158d00045633429148ca0045231c01048040042632838fd8060a432634010c8cd0044e31c38fc0090044831c011298a00446328010b18a02440634011018a0043e31c01038070042632800fd80602438334010e0ca0043631c01030040042632810fc8060242a328010a8c70040801000fd0030042cc38a856a4b2815a620010a0cc8242632a01098c780424314010180d823f202600fc806803ea0080110bd12a158c38a05624b0043c63e090e98d8043a62a90be9880043433e090c8cd8043232a010c0c78042e31d01088c7004203140101010823f003200fc009803e800801068c70a41001c01040040040a0100906a4f0041a63c01060cf0041403c01018040041431c01028040240a63001028cc00408030090424f0041063c01038cf0040c03c01018040241cc4801072522441264871048d20041631c01048120a40401c010100402400040010000d003f431c00fe98a0e3f632800fc8c7003f431c00fd0c7003f662810fc8ca003f231c48fe24d043f863400fe18a0e3f033428fc0ca003f031c00fa8c7003ea31c00fb18a0a3e832800fa0c700471250a855bd128156c389114252a644c942911324da42f892c71141929e44c642711318d8a46e62a011b98a4045c62870be1880045034a09130d08044c33691110ca8a44432929078ca1c44431e01110c74041e31c00be0c50040204e00ff812823fc04208fb80f803fc03600fb80c803e600818f880d043e202800f8807003e001800f798a002500247094006003ca62818f60d0043d833400f60ca003d631c00f10ca003d202400f3806063c833410f20ca003c831c18f000d043c002800f0007003caf44a85530e2815492c9055188003c633e18f10cd843c432a00f10c7800f031400ee810863ae03210eb809803ae01a00f0803803be00d0004802003ba01008ed24f003b4930280c0c9003b202400eb8c7023ac04000eb00d063a804010ea00d003a802800c6807003db250a854bd128152c389054a4b1c3d464a88f4190a03d063670f418a9c12462000f50d2863d034210f40cd803d032a70f30c7803cc31d00ef0c70012431400ee013803b604a18ec010863aa03e10ec00d843aa03200ec00a803aa026000a8069c3a6019700a803803a600d00040020068f25101a1c940667cf4f199d3d2ea364f45a8523d10467cc4f119d312c8670c43219a30fe8364c39a05230e0067c94f019d252c2670943099a24fc0670937019a24ce436492d905224b1c66464f7197192dc62c64a898a990e25fc642897d98fe062a637817f18da05f6633718a98adc5fc62a717d989dc31262170bd9880066434f01970d2c062c34a198a8d0c65fc342197d8cfc462a337117f0cd845f6333018a8cac05fc32a017d8c9c05f431f71760c7805d831d01578c70031231500bd8c50054c04f0132813804c004b012b012864a404319200108647203f18f900f844a4037112000d8447203310f900c804a402b012000a8047202700f9009803dc00900e90022a1b403ca06d00c241b4024706d0062a1e4040a07900d241e402870790070035865800d0995002ee35800b58d5000d201c003a806003a001000e78031039634838e58cf0a39633000e58c91039204c38e48100a39203400e480a2a147250a051bd124146c387051a4b1033064e40c41928e33064238c418f8a33063628c418c8033062a00c4189902ba34e40998d28e2ba34238998cf8a2ba33628998cc802ba32a00998c98039a01d00e60064039401100e40034000e00800c88c700264018000f0c70026201818e33d50438cc5400e32550032c35800e28d50032031c00ad8160038805400980060030e31800a78070004031800a68040638464c10e11900038463400c30c90038231c00bf8c60029802800e00070024801800dd0c60037262408de8100037a034000b00a0a02c01c00dc1890032633400df0cc0a30a32400c28c6002b003400de00c0a29202800a48070237403400dd00a0026e01c00c78ca002fa31800dc8090036801c00da8ca0236a33000da8c90026e31808db18f0036c630000c18900368328280c0c60037093428c70cd0031c32800db8c7002f8318289780c0025e02400d98070022801800c68c70030831800c618a0030662470120ca1c0ae3240012007000ae01800d88040036000c40d73d50e35cc5428d72550035c65400d20d20003205400ba01310350f4838d43120a35094800d419206356c4810d5a520035664800b28120028c01c00d43d12a144c38a05124b2414462000d38c5002ca03e40a400d8e29002a28a40078028c01200070020021725000d63d11032cc4d40d531290352c4940d33122a140c3838cb2534e35494a38d4a524e34c948a05024b0a32c64d28d51928a35264928d31922414062000cb0d34035434a00d48d24034c34870500c5002c804a00b4012402f404100b200f9028a03638a280a8a28a01e00a28048001a00800d21961034634c38d18d00a34633400d18ca002d4054000d0041033a64c38ce9900a33a63400ce98a0025a00c18cf8d00433e33400cf8ca002e601000cebd12a13ec38a04fa4b2413e62000ce0c5002e6042409700c8e25c02628970068025a00e000600200343250a84ebd12813ac38904ea4b1c13a62040d00d09033c34140cd8d0102fe33e38d00cd8e33c33538cd8cd0e2fe33228d00ca8a33c32928cd8ca0a2fe32600d00c78033c31d00cd8c7002fe31a00868c5002e404e00b70125025603e389580c8a2560260095806802e401200b80044001600800c50c60002a02400a08070632ec4810cba520032e648001e8120632a64010ca98d0032a628000f0c70031e31818c8b120432294800c89920003c34800c798a0a25402400c680400331250a84e3d128138c38904e24b0032c64e00ca1928632664218c918f8432663610c918c8032662a00c91898012262000c80d38631c33e10c70cc8031c32600c60c5002e204e409480f8e25203228948098022601a0093806402be01100898038001400800c518a00250024000b8040630e64010c398d0030e62800100c7002fa31828a20070030800c18c13120430494800c11920004034818c00d00430033400c00ca0009801000be98a00311250a84dbd128136c38904da4b0030c64a18c29908430a63600c298a8030662000c08d3802fe34a18bf0d0862f833e10bf0cd842f833200bf0ca802f832600490c5002d204a40a18108e28603628a180a8028001e009e00640280012009f80440010008009ebd20003a35400bd0d3002da04818bb0d0042ec33400bb0ca00008f4840b980d0e2e602828b9807002e601000960d2002f125000bbbd1102b6c4d40bab126a134c3838ada534e2ea949a04d24b0a2b664d28ba9926413462000ad8d3402ea349704d0c5002e404a0005812402e804100b900f902e203638b880a8a2e201e00b8804802e0008009e807002dc65400b68d60003e01c00020040028e01018b398f042ce63000b3989102cac4838b2a520a2ca64800b28d2002d7250a84cbd128132c38904ca4b1c13262000b20d3802d434940b48cf8e2d233228b48c9802d231a00b40c5102cc042409200f8e2cc036389200c8a2cc02a2892009802cc01e00920068001a01200b2004402c600800b00c70027601818b00cf042c033000b00c90027a31818b0a52042c293c00b0a4c0003632400af8c70027401818aa252042a893c00aa24c062b8c4810ae252002b86487007012022b293c00aca4c00294328280b0c7022ac93c00ab24c002a8f44a84c30e2813092c00a9988002a233e18a58cd8429632a288c0c79c04a31400a10044a07200818a80cd042a0328288e0c70029c01008a80cc002a0324288e0c60629c03010a70090029c01818a898f042a263000a89890629e34010a78cd0029e32800a68040229633c00a58cc0a02c32400a50c60028801818a43120429094800a41920028e34800a30120028832818a10cf0428433000a10c90000831800048031007263c381c98c0a07262400aec942a12cf44a04b30e2412c92c00ad993802b464a18ac190862ae63e18aa98f462a463c10ac18d842ae63210aa98c442a463000ac18a802ae62600aa989402a4624700a9880029834a18a48d08429233600a48ca9c04831400a28138628603e10a180c8028602600a00068001001900a08044028000e009f80206272040109c80d00272028009e80706270034109c00a0026e01c189d98f04276630009d9890626c040109b00d0026c028089c0cc00270324009b8c600272318009b00700278624009d0ca0626a04c109a8100026a034000e0070623e34c108f8d00023e334188e80d0423a028008e00706236034108d80a0023601c189931204264948009919200262348188d00d04234028008d00700254328188c81004232034009180a0a03001c18970d00425c33400970ca0025a31c009600400254318188b8100422e034008b80a0001201c0002004100a2040382880d0a0a202818928100424a034009280a1c018010280c0c900246318089081000242034088ea4f0023a63c008e0cf0023603c008fbd12a12ac38a04aa4b0023c620008d0d082232332008c8c98023031a702c0c50022e00d28288020222a040008a80d00267250a849bd128126c389049a4b0026064e189798f8425e63200979899c0ae62000958d28625234210948cd8025232a00898c78025031900938c50024c04e00920128624404218900104622c040188a00f84244036109000d4422c034108a00c8024402a009000a4022c028008a0098001401200898045c02e00800e74944038f25040e1bd3d037ef4b40d7bd16a120f4438e1b13ce37ec4b60ddb10d8364c3f38d7b0e68120c3828e1a53ca37e94b50dda50d436493f48dda4dd236493328d7a4b6412092c00e1993c037e64b18dd990c636463f10dd98dc436463300dd98ac036462700d79885c12062000d68d3c034a34e00d10d2c033434a40cc8d0d031634240c48cfd02f633e38cc8cdce31633638c48ccce2f633228cc8caca31632a28c48c9ca2f632600cc8c7c031631e00c48c6c02f631a00bc813c02de04e00b6012c02c404a40af010d027c042409a00fd022403e38af00dce27c036389a00cce22403228af00aca27c02a289a009ca22402600af007c027c01e009a006c022401a40870cf0e21c33028870c90021c31840860100e218034288600a0021801c407f3d3501def494047bd10e1fcc4d3877b124e11ec38287f2534a1de9492847a4b001fc64d00779924011e620003a0d3400de34900098c510220042408780f8e220036388780c8a22002a28878098022001e00878068021a01200858039020e648388398f0a20e63000839891020a04c38828100a20a034008280a10146f4540473d1181aec43606330fce146c39384730e141ae943506324fd21ae937486324cca14692d284724b061ae643186318fc41ae637106318cc01ae62b0063189c01466210047188100ce34340248cfce0ce33738248ccca0ce32b28248c9c00ce31f00248c6c004431500090c510212043408400fce212037388400cca21202b2884009c021201f0084006c020c0130082003c0206009000180206202040108080d002020280080004061f4f48107d312001f494800798d2021fac48007ea52001ec04800658ca0019831c007d3d11011ac383846a4b001f262000770cf8619a33610668ca8a1c831e00510c50008c00d007c002061ecc48107b252001ec6480079bd12a118c38a04624b2411862000508c5001e4008007fc94001fcf44186a313461f8c4a187db12461eec484045b0e041a894d107e252841f6949107ba520e11692c006a193401f864a007d992401ee6482845988001da33e00760cf4619433610650ca8019431e00500c5000c604d007a812801e804900788120008a00d7006802061d064c1074190001d0634006d8c7061cc33410730ca0016a31c1877312041dc9480077192061ca33410728ca001ca31c005b8c90018831808750d0001d4334006f004021cc93c007318f0016a33c00743d110114c38384524b001ce62000728d08618a33210628c9801c831a004f8c5000a80110071802061c203c107080c001c20240070003061bc040106f00d001bc028006dbd12a112c38a044a4b24112620006d0c50013c0080077c9410110f44384430e0a11092c0076993801d864d186198f8418663200619898013a62018758d0861d234118710d00615e33e10758cd841d233510710cd0415e33200758ca801d232900710ca0015e326006f8c5000a601d006e804801b8011006c8040007400d700580200180624086b312001ac948006a8120017e3180869a50001a6934286618a00198328005f0c6001a4028485e9890417a324005e8c6001786240866b120019a948006619200196348005d8c600174624086481000192034282880a000a201c006bc941010ef443843b0e001a894e0068a52821a09420867a4f801a09360067a4c8019c92c28651939418463e486118c8a13862000650d38618433e10610cc8a18231a00608c640172318004e0c5000c002900640094a09e01d002780440022008006024d0218a640006298d00188628005b8c70017a63410560c90217e634005f98a0016a31c00568c602176034005d80a0005401c00603d11010cc38384324b0017c63e085e98d8017a62a005e1880016834208560cc8015832600550c500174019005300440020008005b0c70216c93c005b18f0016a33c085c31200170948285b9920016e348005a0c70016604808588d00016233400580040015a628485624d04158634005618a0015462800538ca0214e33000538c900054318085418f00150630281c9890014c328001c8c60018d2504042bd10e10ac382861a528c184942286124d8a13692c006199282184642006118d8a18262a006098a40172628004d9880016434e00578d28215c34208558cf8015c33600558cc8015231428220094008801900528044004c00d000780206144c4810512520014464800508d20613e640104f98d0013e628004f0c70213093c004c24c0012e024084a8100012a034004a0040014725040423d10e108c38284224b0014064e004e99286138642184d98f84138636104d98c8013862a004d9898009a31d00218c65c00e314004d0138013204a184b0108612603e104b00d84126032004b00a8012602600490048012200e1841bd104106c380041a4b1c00c62000030c50000a0080846b120011a94870460d20011804808451900011463470448c70011201c00431890010c9340041bd102104c38004124b0010262028028c50000a008083fa4f000fe930003f0c9020f8040003e00d000f601c003c003000f031c0047bd14011cf441845b10c6110c3f184230e46100c381045a50c411093f2043a4dc810a933104224b4410092c0045990c011063f084398dc210a633004398ac010a62700421884010062000388d0c00dc33f40328cdd008e33338328cace08e32728328c7ca08e31b00108c55c0063147038810dc0dc03f183e80dc60f4033103e80ac40f4027003e807c00f401b003c804c00ee00f70108024000600818398d0040e633400398ca00098010003ac94000e8f444031b13500e4c494038b0e0e0c694d38392524e0e292c28319934a0e46492838988000c634d00390d2400e2314003680f800d803d402580d8e09602a282580780096012000d002060d663c103598c000d6624001e806000df25040373d10e0dcc38283724b000dc62000368d3800d834d40210cf8e08433228210c98008431a000c8c5100d4042401d00f8e0d4036381d00c8a0d402a281d009800d401e001d006800d2008182e252040b893c002e24c060b693c102da4c000cc0241832312040c894800321920009801c0830a4f000c293000280ca000a231c082f24f000bc930002e3d1020b6c38002da4b000b4620002b0cf860a433610290ca8a05a31e00270c50007e00d000c002060b0040102c00d000b0028182a8cd040aa32828180c7020aa330002a8c90a060318182b18f040ac630002b189060a8340102a0cd000a832808290cf000a433000288c9000a0318182718f0409c6300027189000983480033c94060caf441032b0e000ca92c0031993800c464a1830190860be63e182e98f460b263c103018d840be632102e98c440b2630003018a800be626002e989400b2624002b988000a634a18278d08409e33600278ca8009a31400258139008203e382080c8a08202600200038007c00d000b8020606834c101a0d00006833418198d004066334002400406062034101880a0006001c18233120408c94800231920605e034101780a0005e01c18170100405c034001c00a0007201c18160d00405833400160ca0007a010181580d0405602800150070607e63c101f98c0007e624181481004052034001480a0007a048181d81004076034001d80a00072324001c0c60206c040001b00d0206293c001898f0006033c08158cc0005632400150c600068f440819b0e0006692c00191880005e34208170cc8005c32600168c68005831400148044002c00808138100004e03418128cf0404a33000128c9000932501823bd10408ec380023a4b0008a64e182218f8408863200221898008662000210d28608234210208cd8008232a00200c78007c31d000a8c50007804e001d0128606e042181a81046050040181300f8406e036101a80d44050034101300c8006e02a001a80a4005002800130098004800840103120e040948281019200040348400f0d00e03c334280f0ca0003c31c180c18f04030630000c1890602c040100b00d0002c028001149410042f443810b0e0a04292c00109880003e34e000e8d290038342400d8cf8e038336380d8cc8a03832a280d8c98003831e000d8c68003404e000c8129002e042400a80f8e02e036380a80c8a02e02a280a8098002e01e000a806aa00cf44a00330e2400c92c70031880000c314000200200020318000818a1001cc4838072520a01c64800070d210018040380600d0a01802800060070001200c00048c70000cf444002b0e0e00a92c28029880000a314000200200026f4500093d12a01ac43a805b0fea00ec39a801b0e2801a943a005a4fd80229376007a4ce800e92da001a4b2401a643900598fd4022637500798cd202262b4807989e400e62190019881c01a34370058cfc602233718078ccc402232b10078c9c002231f00078c6dc00e31570018c50001a043000580fd0014037400400cce01402b3804009ca01401f2804006c00140130004003c000e009000180200214f4500813d1101e0c43406c30fd0120c39403b30e0e1e0943386c24fd818e937605224cce12092d383b24b0a1e0643286c18fd418e637505218cd218e62b4852189ca120621283b188001e0343006c0cfc618e33718520ccc418e32b10520c9c018e31f00520c6c0120315003b0c5000e0043003400fd0094037401180cce09402b3811809ca09401f2811806c00940130011803c00280090001002010d4f4504303d12a94ec43aa0bb0fea222c39a800b0e2894e943a20ba4fd8e96937627d24ce822292da000a4b2494e643920b98fd4e96637527d18cd2e9662b4a7d189e422262190009881c94e343720b8cfc6e963371a7d0ccc4e9632b127d0c9c0e9631f027d0c6dc22231570008c50094e043020b80fd069603740e880cce69602b38e8809ca69601f28e8806c069601300e8803c022200900008020000003f 20 7 13 12 5 7
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 12 25 0x270d631a8700094358c721b801f0d601e86c007435bd14004c4d0d201386118f4328c761940550ca00f8611a6c310d261880130c2f4400101a42e80c21740310bb25174c01ac2c80c61640330b325074c7aa42a25521506a90a8054854627ba6313213d26909e33085019a427b12dd3129109ac4374c49e425009212806908404084700842380c21086790863188430064218072109872e992508347a241a0c660d187907833083c01ac1a01020e403907203183431e41a98920d463106a01d83461c3a631520c40a906294f74c01a41680720b402105b25081b7a240db1220a929503694981b7a241324b2099291036c48823024411a4b206d29104204a81b024c0dbd1207125903800881c02440da539d318b102e94081701440ba52dd324a0ff803481461c3fe24d9ff12810229357fc7a240630e203125901832680c49a3fe00c202401901292c7fc31a4030c72018654ff863480300e40180a9ff0052ff8f447fd4963fe9881ff4034ffa0287fc4a53a624ddd324a0fdcf447ee6243fb0121fd989cfdcc407f301a3f9b129fb9884fdcc3e7ee61c3f700c5fb926ce98c407ec499ba64941f6de88fb6c407e719a3f3b129f6d884fb6c387db6243f10121f8929cfb69407df0143efa529f6d284fb692c7db014beda4c9d3125ae992507c861c3e40139f20094f90c3c7d30183e980d9f20080fa00107d00193e418c1f34630f9a01d7c81983e58049f20068f9200e7c84963a63151f052b0f829547c14a43e09951f040a8f8234f74c9283c03d11e01890f7a94a7804a4bc03d11edd258f6e62a7b71933dba521e01890f6a92c7804a43d99929e01e88f5e92c7af3103d79921e01290f5293c7ac3143d498f1ea8038f5263e78031ebc03121e95290f4a62a7804a43d19881e01290f4234a7801a4bc03d11e59258f2c62879b00e3cd98f9e58c54f2c62079618a3cb0075e58690f00f4879149e3c998f1e44678f223427804a43c69921e34690f1a04a780024bc03d11e05258f0262878831f3c098a9e04c40f0263c7841a13c08035e04010f020487801a73a60d01df0650ef801077c1a5ba62501de1278ef063c77819bba618c1dd4030eea02877418aba64941d61870eb094876e1a43b70121db929ceb093476b1943b5a529d6126ceb09327584963ac2521d90c90ec83487643273ac1881d60632eb06487600273ac00c9d60068eba0257583183ad0c61d6803aeb001a75818a3a600add30668eaa02774c9283a6b0e1d34c40e9a9487500273a680d9d34010e9a02574c18f80080a1d20038e90018748928a7d80a5d1003ae8801974492827dbd51cf8c50e8265473e1aa39f0151cf989e9f6c4c73a31a39d0cd1ce98969f6348738621a7d8cd1cd987e9f60407320143990041cc8048e5633c72f0063978071cac080e5801072c00c395b0e53ee4a0e3cf4471e02039280d1c94038e4a02571e31e3910c61c8803ae3c04071f00e38f8065c798709f6c5471b02a38d993d3ecc80e2c63471618c38b0071c58c969f72506ee61c3772529bb8c6cddc64071031ab773d11c1d870e0e92c70731a38598f9c1cc54e0e62870819338398d1bb8c54ddc634704314b773d11bf9258dfc63e6fe31037f0035bf8c50ddc6206ee19a37d8c79bb8668dee3286f700837b8079bb803addcf446ef49637798a1bc8c7cdde31d6ef18a3778071bb8c949f66374fb928368bd11b45880dce6346e701a373b129b45884da201c6e461c368b121b79290dbc6486de1a436f0121b7929cda293e6d101236da4b1b44c80dac6346d631436b0071b58c94da26306d432136898d9b44c54da26364fb6203670c61b38c669f662b4fb92835d30e1ae9268d900286c84a535d24d9ae8038d8a92c6ba4a43610121b08c9cd746346bf00e35f9929ae8c6cd749346bc31935d0065ae8c529f60286b700c35bbd1594c052d680196b47a2329b121abcc90d5e3486af024357a50d94d280d566286ab194355a4fd94c678d52937653620353a4cd94c068d480106a401234f8cc1a80630d4000c6a000e34fa4b594de88d2ac3869501a34d0071a6804ad2a63069631234b0c61a5803ad2a92c6534a43490121a48c86ca663468f00e34798fd94de88cf092c67831533c18d1a28c52cf0c386854963429881a14634d0a62867831033c0ca1a0863ccf032867f00833f80799e003acf0c3867931033c8c519e401ccf201c67831f32998ad94de88ccec3866749a33900a19c927ccce936667496333a4f19acc78cd633c66b01e335990999d268cd263266731033398a994d268cca6276531923310031988038cc26216537a232ba4b195c07ccae02a65700f32b9891964630cb201d65700932b988194c03eca632865400db2998a13ed268ca001c650310a7dc9418f5870c7a93464b194325a5298f526cc7a00c64849631e8071918094c7a62864401b31e80d1904038c8202563d00f31ea4c18f803ac7a6204fb62a31918a18e8ca8c646486324a431a99218d4c78c6a62863231431981518c869e9f603462f008317c941715e88b8ac4862c4a52e2a525715e88c4e92c627195313a521715890c480486244962e2a521884c90c4234a5c51a4ae2bd1186d258c3631d61b18a30d8d21715290c2064861049e30b0cf1858650c2063c61319e3098c71840c78c2201061019f2e28cf5715890c1494860a3243050d21828654b8a94860532430298f1814690c0a31d5c57a22f2b0e1795278c0263e5e531eaf2b0e17f0c40bf831e5fc31e2f2a4f17e8c40bca63c5f819f2f28cf5795870be66205f318a2f98cf1794c78bda6305f018e2f68cc17b8020bda3325e5198af2a4f17a0c78bd033c5e818f2f298f1798628bca31c5c54a42f11921788628b8a9485dc1a42ee18f1774678bba31c5dc0252e298a1768092b8af445c64962e30ca1754638baa33e5c61952e30c75719870b986205cc18e2e78cc973063cb983145cc18e2e30c51718638b920115c618e2e38021718090b8a34e4fb49a2df19616f8c50b823405be1942df80416f86969f72505a400e2ddb0e1690038b726205a419b2d20d016d866ab48f445b161c2d8a4b16c4628b623345a40182d680616b4018b5a3145a401a2d58049690022b48f445a54962d28c51694010b4a0105a41a527d9901680c68b426285a019ba7dc94161de88b0ec4859a1a42cd012166989cb0ec4059701a2cbb12961d884b0ec3e58761c2c3b12163d290b1e34858f0242c7a53961d880b1a93e5874962c38cc561c64ab0e314587018ac38cd93ed280b0093458449a2c018d1604c50b02640580199a7dc941505e88a8264057a3142bd00715e8c94a826425413142bb98d15d8c52a82f4455e61c2af24d15c0c50ae002857049f2af24d9578c68ad662856b00e2b598f9578c6cabc62a55e314aaf30e1581258ac062856300e2b198c9580c54ac06205603142af1881578c50a8293455c3102a0b12153c690a9e93c55331e2a98cf154cc60aa833055418e2a98c7153c638aa231c5500242a78d39504680a9801054c1a52a08d09505268a8e6285483142a398a151867ca826285443142a18c51504022a823324fb01429f00414f8048a7a93453901a29d00414e8048a723154fb928285b0e142cc68a6662853318e299992942c060a6263650b01229798a542de88a4692c5233142950c714a8c7ca4662a523310291806948c050a4801c52400ca9198a142cc40a1631c520027285812942d878a3633051b01828d80d942cc50a2e04051700828b80c942c068a2a01a50b01a28880a1444038a2201950b198287804942cc50a1803450c0072858c513ecc68a120134fb92828030e1400c68a0a64a5003192801881400628a0000e500008a7da4d13f06509fa31c4fc007a7d8c6c0040389f32514a8026a7800793c00509ea01d4f000e27800a13c80349e00114f092825400413b9e8a9500494ea008a7500393a9e889506544e81a7a541921398cb09ca34b4a8014271c941359e889ac9484e0326a6b2521378c949ac6494d67a226d9921358c909b23144d632426b80493586949512504d21952690c513486929500104d07a2a608045339e8898231f4c1314264807132402099231b4c118aa60bd1131003898a00d4c418a26099213080869823484a892a25da5212f8c909766484bc02a25d8d0d2a18a896e9544b71aa25b8c7d2a18a89526284b432a254a5212c4c909626284a94a42578d612a4c5095a3544a94a425501212a802095231b4a8021800c94506003894a0194a2009251004528a4a08309544a0327a0c18d1278c9683033049a01a24d80c1268c5683093449619424b8071258c4e8306544941a7a0c004124a4a0912f444893242478d29224692912f4448a18a245004922869091234e418008243c941214c9490a34d41800fa0c49411ccc948e662a47331323998811cc6508fa34a47318c23d00911e86548e662847819323999211d40908ea04e47300d23980790624a08c26204613242370d211b869c8c234d46118d23080a91840688d20294617a22310c51188c788c803c46402123100391880508c201d4187a2a198035179e8886694845c321a1998d11640388b263f43301822b98ad0cd2688aa6274330122298c7d0ccc508a231b43318aa19bd1113063089a01144c18a2199921128086866f4443c61c21e18f111867c87833d43c61c2210c5110867887833c44001f21e00f50f067887a00843c02121980a10e807e86600f4337a221a0c790d0628868008434007219807106066885a32842d01a21700710b806885a01b4181942138ca10a804884e31c42800c21380250606908480484241a720c812108869a83204941931220f807906403483232441c00ca0c806106401a83200841801f80080a105004882800c4149289a600a504004a82000d4109281a63151030ca881805440c4a79a6250101cc5080e024408014203a52cd30c7880803c40449b9a63101004c5080293334c4aa1ff993cd300507fb2503f57a21faa520fe8c947ea6493f57a21fb1880fd8c907ea64e34c4ac1f918d0fc8c966992503e43151f218d0fb8c527c8f443ea3101f50068fa8c507c80243e83101f20ca0f940207ca01e3e43251a618acd324a07b49483e04a71ed24d0f792947b49363da4991ed24b0f68c546989343d718c1eb989cd324a078e9343d30141e9a528f1d26c78e9483d03271e398d0f3403879a64a3c731b1e3a4d0f28c6478e6203c71949e39898d30c426992503bb0271dd8128eed26078202a3bb01a1df0040ef804c7763243bc0089dd9880d30c6877232734c9281c7b0e0e3d2687666283b30141d9a528e3d26c71e92c38f31a1d718a0eb8c9471e63638f3151c798a4e3de8874892c3a43141d398f8e90c547486203a43141c78070e88c4071e9483993241cc8d20e64c7873833c39c18e1cc8c70e6809073234e38f49a1ca98a0e58c5072a33238f3141c90060e4862871e6283900071c78c98d312a871265838932a1c49920e246a871204f34c9281ab3d10d5929070a64a3563249ab3d10df8c406fc31e37e18e1bf8068df8c906ac64837c1a51ab3d10de86906ac64837631e1bb8c70dd867c6ac33d3564a41b91920dc863c6ac64837018a1ab1920db80946ac0493567a21b30c70da867c6cc31e36618a1b30020d980906acf4836031e1b18cf0d806786c203c3600211ab2520d5cc906ae34835731e1ad0cf0d686386ae31c3580241ab8068d5809c69803435300e1a9812cd30c6869a63034d1981a698a0d3864869a02b34c0098008070d2002069000c3489288e90074d1002268800d3449280e93150cfc63868235433f02a19fa53c74928067632833b01419da52c7480786729371d262019a8ca0cd405066a9331d24aa1998d3c74866865e32832f0061978d2c74a4a062e64a31719518b8cd0ca865262ef443223101910ca0c9867c64431e32218e1918068c8865062e31e31719418f8c74c5de8863633e31b18a18d8c70c5c62862e02831800918b8d287486563a52502ff49a1890ca0c492945fe9362ff008187a4b0bfd29061464830a1a41850120c28c9c5fe93430831917f8cd0c1065060831c3041a517f8c90c0866c5fe32a2ff18f17f8ca87492685f800c2fc1938e90c7c74a4a05da6282f832517698a8bb40205ea6202ed3241798d38bb46505e234a2ed19517698a0bb864c5da31d1d200e1750030ba9e8a56001d2e7006973bd10ac12905c63482e3024171990cac0c685be31c2df00e16f98fcac00605ba62b2b049a16d0c70b68c4e5606482d81a19580ca0b5867e560f442ca18f1650ca0b4863a594c382ce18a1670038b386385943142ca00e1658048b2867c56031f2b07a215e98a0b18c7c57a62a2bd31015e98f0b0067858003c2c01a115e98a0af864c57a31e2b031415d8c6cac00305720102b818a9583d10ac407c56201e2b10091588c60ac80225623142b018e0e92550a9c63855a3542a71a41539920aa069055033c2a818e153813c74805054b2502667a21332520a88c944cc6492667a214e9880a7403c53a64826632414d0d20a680944cc0492667a214b0044a580904cc64828d1a414698f0a4407852201c28d19e14700f0a3802051a03e26601e9332520a1cc9050e3482870241438078998c9050434828219e1410120a080224ccf4426761c13398f09f867c4ce33d26761c13c8c509e40244f233c26719e13b80f899c07a4cec3827300413980f099c6784de33027000813780c899c0624ce63c26a19e13500f09a80244ce33c268004133804099809c3a46282611ac1308c709880684c204b1d292812b80a895c0684ba0292577a212d18809680504ae02425800412b81287486684a632825418e12980ac74a4a048294824f024127a53890526849a94a24149b120a4c89052584829482463241230120918c9c482934244319120809490403248202a1d231a11d18a08f8c5047432823b18e11d8cd08e804e3a52501f33148f9bd108bd25845e62823318e11998f88bcc5445e62022f18f11798a07ccc5045231c22c19a1148c708a863845234a1f318e1138cd87ccc5044631c2241941118c747cde8842062821f18e10f98f8840c5442032821b18e10d8cf884065442031e21018e90830e084863842a33221218f1090c5084863842031421018e0f9a520808c7841833c20c18e1010c7082809040463c20319e10180f080c660408030204008101804080809c3e60342000250f980d87ccc503fa6281f83140fc8c707e86383f231c1f80190f998a07d06383ea31c1f40040f980987480383e20181f03140f7802474a4a03a63281eb18e0f58d2874c0483d232a1d300c0f38c7474de883be31c1e419f0ef8c7877c01c3be01c1e00068ef8c7074c0203ba04e1d30250e9a4c07640483b202a1d318e0eb00d075804c3a60281d40068e9802074801e0020101cf0060e7c94444803a3900191c81920e5804472005039200d1c892808925507106a83880541c432788918d070063838001c1c03258890cc06f006837a0301bc31588900a06e80483729341b318e0d998c06d064836a3281b400e0d9989c44802036000c1b031088919506b869e224f441a63240d58d2869869234cf441a718a0d38d2069869c2246581a31940d18d2c44a4a033631e19b1940cf8c7466de8833831419c18e0cd8d2844863e22525018c3240cb9938630c5032a64a18c3150c61898630c9032234e18c3140c78c9863002031a31418c18f08918a062863622525017c3140c399285f0c542f800c1843100be192060869c2f83281801a50be0ca85f0c502fa32617c18d0890d305e809e2252501707a20b80ca05d86922e00411700080b980f85c00242e000817002708919505b46b02da04b1129280b18d2458c6342c63141633120b3807858c6902ca0111630040b181284492602be32416018e0af807c44a4a027e64815c32709f99284fd2602b262a13f31309fa4c0558c4a27ef441533100a998904fcc4829a3241501940a6806053802029a34a13f1980a50c6052865427e6481461a40a3012051809c27e32814401309f8c9050802227e00e13f00409f807844803827a62413531209d8ca04d463026c32413718c09b80704d806826a01b11292808999204c469026264e1133130898ca04b063825801012c1a50898c604a865422631911318a089813844c05024a04a11318c09180a844c0682420291137a208b988045cc7823633c11b01e08d8d0845c64c22e31a11700688b80a044c06822a026113008889806844801200201e10b00d0858c6043802421601c10c007085bd1400803e20601b103312083804c40c05020a00f103004881bd10008050200010100928078bd103c52901fa64a0f1324878bd103e0c401f00080f832407899203d80941e20490f17a207900203c80901e234300292806c99203b8c9c1b264d0d919506c8cd03a86521b2f440e331007198f03986841c631a0e30040718ca03640481c000c0e018a06c80a03780241b20110d97a206d0c503680201b233f00292806425203540901aa94e0c849a06900a03492941909360c849906424b03212901966480cb1a40658d383200681920250c818f8014940294c681886280c432505298d8294c5214af440ba31405f98f82e8c541746200ba01405d80642e8c5014a9480b31a405998f02d467816a31c0b30240598d382946681600100b01a50528cd8294c5015a6280ac19905298a02a862814a6300a61920538ca029802214a31b002928048992028469014264e09131404f0c70278c9412262a091313048813824409412293009701204b80a8244068128010094013048804824401c1223150027a283bbd101dd29011804808c32183b98d022403811263f07731583ba4d0218c4e0ee6210777a2040a4b0204c4010262007749803f0c901f803e0ee03407b00e03d806c1dc0260ee31c07800783b8c5000a4a00e2f440711940398d241c46280e204300292803498801a469c0d234d06931203580781a40100d203f0029280258090199258096648064327025992812d2600c262a04b313025a4c0178c4a096f4405a49602d1880168c4809602805831002598901506480aa3280541a50258cc01406480a0318050195025989013862809634804c027025804c00a4a00480100484960121920118c9c0486260243100120d2809065404831e02431201f8c7409009007a04e02401401d812809064807031803801501200d00d8052048f4402949601498800a4c7806033c0301a10148c980a46340523140291920150c600a802205202802401a013809809064804a0080240078014940054c4002a3480201a700a8c7007869402a31e01518d00a813805409402a62401800f00a80a005803402a0090027a2801bd1000c63e00662801018d8018d2003808600601c00c01f801804c00c63801200f003004801bd10010628008008004004001802000801000203f000 i
def s0Tags := dagTraceTags s0Mask 62 (dagTagBases s0StockWords 0xfff0000000000000003ffffffffffc0000fffffff8000e0003ffff801ffe3c000ff001f87fe6e800003f87ddfe739 0xffffefdde6ff73de003ffffffffffc8780f9f3ffd808ce19e397ae865e333c566d582399648ce8156077cd6d5a729 62) 10 s0Data
def s0States := dagTrace s0Mask s0StockWords 10 s0Data
def s0Move0Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 3, 5] 0 i.val)
def s0Move0Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 3, 5] 0 i.val)
def s0Move1Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 3, 2, 4, 5] 0 i.val)
def s0Move1Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 3, 2, 4, 5] 0 i.val)
def s0Move2Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 4, 2, 3, 5] 0 i.val)
def s0Move2Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 3, 4, 2, 5] 0 i.val)
def s0Move3Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 3, 4, 2, 5] 0 i.val)
def s0Move3Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 4, 2, 3, 5] 0 i.val)
def s0Move4Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 1, 3, 4, 5] 0 i.val)
def s0Move4Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 1, 3, 4, 5] 0 i.val)
def s0Move5Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 1, 4, 3, 5] 0 i.val)
def s0Move5Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 1, 4, 3, 5] 0 i.val)
def s0Move6Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 1, 2, 4, 5] 0 i.val)
def s0Move6Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 3, 1, 4, 5] 0 i.val)
def s0Move7Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 4, 1, 2, 3, 5] 0 i.val)
def s0Move7Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 3, 4, 1, 5] 0 i.val)
def s0Move8Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 3, 1, 4, 5] 0 i.val)
def s0Move8Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 1, 2, 4, 5] 0 i.val)
def s0Move9Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 4, 1, 3, 5] 0 i.val)
def s0Move9Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 1, 4, 2, 5] 0 i.val)
def s0Move10Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 2, 1, 4, 5] 0 i.val)
def s0Move10Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 2, 1, 4, 5] 0 i.val)
def s0Move11Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 4, 1, 2, 5] 0 i.val)
def s0Move11Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 4, 1, 2, 5] 0 i.val)
def s0Move12Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 4, 2, 1, 5] 0 i.val)
def s0Move12Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 4, 3, 1, 2, 5] 0 i.val)
def s0Move13Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 0, 2, 3, 4, 5] 0 i.val)
def s0Move13Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 0, 2, 3, 4, 5] 0 i.val)
def s0Move14Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 0, 2, 4, 3, 5] 0 i.val)
def s0Move14Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 0, 2, 4, 3, 5] 0 i.val)
def s0Move15Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 0, 3, 2, 4, 5] 0 i.val)
def s0Move15Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 0, 3, 2, 4, 5] 0 i.val)
def s0Move16Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 0, 4, 2, 3, 5] 0 i.val)
def s0Move16Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 0, 3, 4, 2, 5] 0 i.val)
def s0Move17Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [2, 0, 1, 3, 4, 5] 0 i.val)
def s0Move17Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 2, 0, 3, 4, 5] 0 i.val)
def s0Move18Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [2, 0, 1, 4, 3, 5] 0 i.val)
def s0Move18Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 2, 0, 4, 3, 5] 0 i.val)
def s0Move19Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [3, 0, 1, 2, 4, 5] 0 i.val)
def s0Move19Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 2, 3, 0, 4, 5] 0 i.val)
def s0Move20Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [4, 0, 1, 2, 3, 5] 0 i.val)
def s0Move20Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 2, 3, 4, 0, 5] 0 i.val)
def s0Move21Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [2, 0, 3, 1, 4, 5] 0 i.val)
def s0Move21Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 3, 0, 2, 4, 5] 0 i.val)
def s0Move22Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [3, 0, 2, 1, 4, 5] 0 i.val)
def s0Move22Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 3, 2, 0, 4, 5] 0 i.val)
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [((moveSchedule moveStages [0]), s0Move0Map, s0Move0Inverse), ((moveSchedule moveStages [1]), s0Move1Map, s0Move1Inverse), ((moveSchedule moveStages [2, 0]), s0Move2Map, s0Move2Inverse), ((moveSchedule moveStages [1, 0]), s0Move3Map, s0Move3Inverse), ((moveSchedule moveStages [3]), s0Move4Map, s0Move4Inverse), ((moveSchedule moveStages [3, 0]), s0Move5Map, s0Move5Inverse), ((moveSchedule moveStages [4, 1]), s0Move6Map, s0Move6Inverse), ((moveSchedule moveStages [5, 2, 0]), s0Move7Map, s0Move7Inverse), ((moveSchedule moveStages [3, 1]), s0Move8Map, s0Move8Inverse), ((moveSchedule moveStages [3, 2, 0]), s0Move9Map, s0Move9Inverse), ((moveSchedule moveStages [4]), s0Move10Map, s0Move10Inverse), ((moveSchedule moveStages [4, 2]), s0Move11Map, s0Move11Inverse), ((moveSchedule moveStages [4, 2, 0]), s0Move12Map, s0Move12Inverse), ((moveSchedule moveStages [6]), s0Move13Map, s0Move13Inverse), ((moveSchedule moveStages [6, 0]), s0Move14Map, s0Move14Inverse), ((moveSchedule moveStages [6, 1]), s0Move15Map, s0Move15Inverse), ((moveSchedule moveStages [6, 2, 0]), s0Move16Map, s0Move16Inverse), ((moveSchedule moveStages [7, 3]), s0Move17Map, s0Move17Inverse), ((moveSchedule moveStages [7, 3, 0]), s0Move18Map, s0Move18Inverse), ((moveSchedule moveStages [8, 4, 1]), s0Move19Map, s0Move19Inverse), ((moveSchedule moveStages [9, 5, 2, 0]), s0Move20Map, s0Move20Inverse), ((moveSchedule moveStages [7, 3, 1]), s0Move21Map, s0Move21Inverse), ((moveSchedule moveStages [8, 4]), s0Move22Map, s0Move22Inverse)]
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 64 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 2162 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 10 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 2162 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 64 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 2162 s0States s0Moves s0Links 0) s0StockWords 10 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block16 : treeBlock 16 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block32 : treeBlock 32 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block48 : treeBlock 48 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block64 : treeBlock 64 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block80 : treeBlock 80 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block96 : treeBlock 96 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block112 : treeBlock 112 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block128 : treeBlock 128 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block144 : treeBlock 144 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block160 : treeBlock 160 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block176 : treeBlock 176 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block192 : treeBlock 192 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block208 : treeBlock 208 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block224 : treeBlock 224 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block240 : treeBlock 240 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block256 : treeBlock 256 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block272 : treeBlock 272 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block288 : treeBlock 288 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block304 : treeBlock 304 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block320 : treeBlock 320 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block336 : treeBlock 336 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block352 : treeBlock 352 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block368 : treeBlock 368 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block384 : treeBlock 384 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block400 : treeBlock 400 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block416 : treeBlock 416 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block432 : treeBlock 432 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block448 : treeBlock 448 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block464 : treeBlock 464 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block480 : treeBlock 480 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block496 : treeBlock 496 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block512 : treeBlock 512 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block528 : treeBlock 528 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block544 : treeBlock 544 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block560 : treeBlock 560 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block576 : treeBlock 576 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block592 : treeBlock 592 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block608 : treeBlock 608 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block624 : treeBlock 624 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block640 : treeBlock 640 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block656 : treeBlock 656 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block672 : treeBlock 672 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block688 : treeBlock 688 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block704 : treeBlock 704 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block720 : treeBlock 720 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block736 : treeBlock 736 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block752 : treeBlock 752 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block768 : treeBlock 768 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block784 : treeBlock 784 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block800 : treeBlock 800 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block816 : treeBlock 816 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block832 : treeBlock 832 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block848 : treeBlock 848 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block864 : treeBlock 864 11 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block875 : treeBlock 875 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block891 : treeBlock 891 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block907 : treeBlock 907 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block923 : treeBlock 923 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block939 : treeBlock 939 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block955 : treeBlock 955 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block971 : treeBlock 971 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block987 : treeBlock 987 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1003 : treeBlock 1003 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1019 : treeBlock 1019 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1035 : treeBlock 1035 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1051 : treeBlock 1051 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1067 : treeBlock 1067 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1083 : treeBlock 1083 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1099 : treeBlock 1099 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1115 : treeBlock 1115 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1131 : treeBlock 1131 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1147 : treeBlock 1147 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1163 : treeBlock 1163 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1179 : treeBlock 1179 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1195 : treeBlock 1195 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1211 : treeBlock 1211 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1227 : treeBlock 1227 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1243 : treeBlock 1243 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1259 : treeBlock 1259 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1275 : treeBlock 1275 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1291 : treeBlock 1291 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1307 : treeBlock 1307 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1323 : treeBlock 1323 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1339 : treeBlock 1339 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1355 : treeBlock 1355 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1371 : treeBlock 1371 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1387 : treeBlock 1387 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1403 : treeBlock 1403 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1419 : treeBlock 1419 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1435 : treeBlock 1435 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1451 : treeBlock 1451 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1467 : treeBlock 1467 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1483 : treeBlock 1483 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1499 : treeBlock 1499 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1515 : treeBlock 1515 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1531 : treeBlock 1531 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1547 : treeBlock 1547 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1563 : treeBlock 1563 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1579 : treeBlock 1579 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1595 : treeBlock 1595 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1611 : treeBlock 1611 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1627 : treeBlock 1627 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1643 : treeBlock 1643 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1659 : treeBlock 1659 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1675 : treeBlock 1675 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1691 : treeBlock 1691 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1707 : treeBlock 1707 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1723 : treeBlock 1723 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1739 : treeBlock 1739 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1755 : treeBlock 1755 11 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1766 : treeBlock 1766 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1782 : treeBlock 1782 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1798 : treeBlock 1798 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1814 : treeBlock 1814 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1830 : treeBlock 1830 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1846 : treeBlock 1846 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1862 : treeBlock 1862 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1878 : treeBlock 1878 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1894 : treeBlock 1894 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1910 : treeBlock 1910 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1926 : treeBlock 1926 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1942 : treeBlock 1942 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1958 : treeBlock 1958 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1974 : treeBlock 1974 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block1990 : treeBlock 1990 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block2006 : treeBlock 2006 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block2022 : treeBlock 2022 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block2038 : treeBlock 2038 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block2054 : treeBlock 2054 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block2070 : treeBlock 2070 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block2086 : treeBlock 2086 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block2102 : treeBlock 2102 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block2118 : treeBlock 2118 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block2134 : treeBlock 2134 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block2150 : treeBlock 2150 12 s0Check = true := by decide +kernel
theorem s0Verified : treeBlock 0 2162 s0Check = true := (@treeBlock_merge 0 1083 1079 s0Check (@treeBlock_merge 0 544 539 s0Check (@treeBlock_merge 0 272 272 s0Check (@treeBlock_merge 0 128 144 s0Check (@treeBlock_merge 0 64 64 s0Check (@treeBlock_merge 0 32 32 s0Check (@treeBlock_merge 0 16 16 s0Check s0Block0 s0Block16) (@treeBlock_merge 32 16 16 s0Check s0Block32 s0Block48)) (@treeBlock_merge 64 32 32 s0Check (@treeBlock_merge 64 16 16 s0Check s0Block64 s0Block80) (@treeBlock_merge 96 16 16 s0Check s0Block96 s0Block112))) (@treeBlock_merge 128 64 80 s0Check (@treeBlock_merge 128 32 32 s0Check (@treeBlock_merge 128 16 16 s0Check s0Block128 s0Block144) (@treeBlock_merge 160 16 16 s0Check s0Block160 s0Block176)) (@treeBlock_merge 192 32 48 s0Check (@treeBlock_merge 192 16 16 s0Check s0Block192 s0Block208) (@treeBlock_merge 224 16 32 s0Check s0Block224 (@treeBlock_merge 240 16 16 s0Check s0Block240 s0Block256))))) (@treeBlock_merge 272 128 144 s0Check (@treeBlock_merge 272 64 64 s0Check (@treeBlock_merge 272 32 32 s0Check (@treeBlock_merge 272 16 16 s0Check s0Block272 s0Block288) (@treeBlock_merge 304 16 16 s0Check s0Block304 s0Block320)) (@treeBlock_merge 336 32 32 s0Check (@treeBlock_merge 336 16 16 s0Check s0Block336 s0Block352) (@treeBlock_merge 368 16 16 s0Check s0Block368 s0Block384))) (@treeBlock_merge 400 64 80 s0Check (@treeBlock_merge 400 32 32 s0Check (@treeBlock_merge 400 16 16 s0Check s0Block400 s0Block416) (@treeBlock_merge 432 16 16 s0Check s0Block432 s0Block448)) (@treeBlock_merge 464 32 48 s0Check (@treeBlock_merge 464 16 16 s0Check s0Block464 s0Block480) (@treeBlock_merge 496 16 32 s0Check s0Block496 (@treeBlock_merge 512 16 16 s0Check s0Block512 s0Block528)))))) (@treeBlock_merge 544 272 267 s0Check (@treeBlock_merge 544 128 144 s0Check (@treeBlock_merge 544 64 64 s0Check (@treeBlock_merge 544 32 32 s0Check (@treeBlock_merge 544 16 16 s0Check s0Block544 s0Block560) (@treeBlock_merge 576 16 16 s0Check s0Block576 s0Block592)) (@treeBlock_merge 608 32 32 s0Check (@treeBlock_merge 608 16 16 s0Check s0Block608 s0Block624) (@treeBlock_merge 640 16 16 s0Check s0Block640 s0Block656))) (@treeBlock_merge 672 64 80 s0Check (@treeBlock_merge 672 32 32 s0Check (@treeBlock_merge 672 16 16 s0Check s0Block672 s0Block688) (@treeBlock_merge 704 16 16 s0Check s0Block704 s0Block720)) (@treeBlock_merge 736 32 48 s0Check (@treeBlock_merge 736 16 16 s0Check s0Block736 s0Block752) (@treeBlock_merge 768 16 32 s0Check s0Block768 (@treeBlock_merge 784 16 16 s0Check s0Block784 s0Block800))))) (@treeBlock_merge 816 123 144 s0Check (@treeBlock_merge 816 59 64 s0Check (@treeBlock_merge 816 32 27 s0Check (@treeBlock_merge 816 16 16 s0Check s0Block816 s0Block832) (@treeBlock_merge 848 16 11 s0Check s0Block848 s0Block864)) (@treeBlock_merge 875 32 32 s0Check (@treeBlock_merge 875 16 16 s0Check s0Block875 s0Block891) (@treeBlock_merge 907 16 16 s0Check s0Block907 s0Block923))) (@treeBlock_merge 939 64 80 s0Check (@treeBlock_merge 939 32 32 s0Check (@treeBlock_merge 939 16 16 s0Check s0Block939 s0Block955) (@treeBlock_merge 971 16 16 s0Check s0Block971 s0Block987)) (@treeBlock_merge 1003 32 48 s0Check (@treeBlock_merge 1003 16 16 s0Check s0Block1003 s0Block1019) (@treeBlock_merge 1035 16 32 s0Check s0Block1035 (@treeBlock_merge 1051 16 16 s0Check s0Block1051 s0Block1067))))))) (@treeBlock_merge 1083 544 535 s0Check (@treeBlock_merge 1083 272 272 s0Check (@treeBlock_merge 1083 128 144 s0Check (@treeBlock_merge 1083 64 64 s0Check (@treeBlock_merge 1083 32 32 s0Check (@treeBlock_merge 1083 16 16 s0Check s0Block1083 s0Block1099) (@treeBlock_merge 1115 16 16 s0Check s0Block1115 s0Block1131)) (@treeBlock_merge 1147 32 32 s0Check (@treeBlock_merge 1147 16 16 s0Check s0Block1147 s0Block1163) (@treeBlock_merge 1179 16 16 s0Check s0Block1179 s0Block1195))) (@treeBlock_merge 1211 64 80 s0Check (@treeBlock_merge 1211 32 32 s0Check (@treeBlock_merge 1211 16 16 s0Check s0Block1211 s0Block1227) (@treeBlock_merge 1243 16 16 s0Check s0Block1243 s0Block1259)) (@treeBlock_merge 1275 32 48 s0Check (@treeBlock_merge 1275 16 16 s0Check s0Block1275 s0Block1291) (@treeBlock_merge 1307 16 32 s0Check s0Block1307 (@treeBlock_merge 1323 16 16 s0Check s0Block1323 s0Block1339))))) (@treeBlock_merge 1355 128 144 s0Check (@treeBlock_merge 1355 64 64 s0Check (@treeBlock_merge 1355 32 32 s0Check (@treeBlock_merge 1355 16 16 s0Check s0Block1355 s0Block1371) (@treeBlock_merge 1387 16 16 s0Check s0Block1387 s0Block1403)) (@treeBlock_merge 1419 32 32 s0Check (@treeBlock_merge 1419 16 16 s0Check s0Block1419 s0Block1435) (@treeBlock_merge 1451 16 16 s0Check s0Block1451 s0Block1467))) (@treeBlock_merge 1483 64 80 s0Check (@treeBlock_merge 1483 32 32 s0Check (@treeBlock_merge 1483 16 16 s0Check s0Block1483 s0Block1499) (@treeBlock_merge 1515 16 16 s0Check s0Block1515 s0Block1531)) (@treeBlock_merge 1547 32 48 s0Check (@treeBlock_merge 1547 16 16 s0Check s0Block1547 s0Block1563) (@treeBlock_merge 1579 16 32 s0Check s0Block1579 (@treeBlock_merge 1595 16 16 s0Check s0Block1595 s0Block1611)))))) (@treeBlock_merge 1627 267 268 s0Check (@treeBlock_merge 1627 128 139 s0Check (@treeBlock_merge 1627 64 64 s0Check (@treeBlock_merge 1627 32 32 s0Check (@treeBlock_merge 1627 16 16 s0Check s0Block1627 s0Block1643) (@treeBlock_merge 1659 16 16 s0Check s0Block1659 s0Block1675)) (@treeBlock_merge 1691 32 32 s0Check (@treeBlock_merge 1691 16 16 s0Check s0Block1691 s0Block1707) (@treeBlock_merge 1723 16 16 s0Check s0Block1723 s0Block1739))) (@treeBlock_merge 1755 59 80 s0Check (@treeBlock_merge 1755 27 32 s0Check (@treeBlock_merge 1755 11 16 s0Check s0Block1755 s0Block1766) (@treeBlock_merge 1782 16 16 s0Check s0Block1782 s0Block1798)) (@treeBlock_merge 1814 32 48 s0Check (@treeBlock_merge 1814 16 16 s0Check s0Block1814 s0Block1830) (@treeBlock_merge 1846 16 32 s0Check s0Block1846 (@treeBlock_merge 1862 16 16 s0Check s0Block1862 s0Block1878))))) (@treeBlock_merge 1894 128 140 s0Check (@treeBlock_merge 1894 64 64 s0Check (@treeBlock_merge 1894 32 32 s0Check (@treeBlock_merge 1894 16 16 s0Check s0Block1894 s0Block1910) (@treeBlock_merge 1926 16 16 s0Check s0Block1926 s0Block1942)) (@treeBlock_merge 1958 32 32 s0Check (@treeBlock_merge 1958 16 16 s0Check s0Block1958 s0Block1974) (@treeBlock_merge 1990 16 16 s0Check s0Block1990 s0Block2006))) (@treeBlock_merge 2022 64 76 s0Check (@treeBlock_merge 2022 32 32 s0Check (@treeBlock_merge 2022 16 16 s0Check s0Block2022 s0Block2038) (@treeBlock_merge 2054 16 16 s0Check s0Block2054 s0Block2070)) (@treeBlock_merge 2086 32 44 s0Check (@treeBlock_merge 2086 16 16 s0Check s0Block2086 s0Block2102) (@treeBlock_merge 2118 16 28 s0Check s0Block2118 (@treeBlock_merge 2134 16 12 s0Check s0Block2134 s0Block2150))))))))
theorem s0Blocks : treeBlock 0 2162 s0Check = true := s0Verified
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 11 := by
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

theorem valueLower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6442450943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0x17fffffff
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s0Stock
  exact hcsLower (n := 6) raw goal 11 _ (by decide +kernel) (by decide +kernel) root t h


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def valueNet : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [15]⟩], 16⟩
theorem valueUpper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6442450943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨valueNet, ?_, by decide, by decide +kernel⟩
  simp [valueNet, FanInTwo]
end PEqualNP.Outside.V_meta_76697__k11

theorem PEqualNP.Outside.V_meta_76697__k11 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6442450943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6442450943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := ⟨PEqualNP.Outside.V_meta_76697__k11.valueUpper, PEqualNP.Outside.V_meta_76697__k11.valueLower⟩
