import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95969__k12_aux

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

def full : ℕ := ((65535 * 18446744073709551616 + 18446744073709551615) * 18446744073709551616 + 18446744073709551615)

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

def rowM : ℕ := ((16 * 18446744073709551616 + 72075190519988480) * 18446744073709551616 + 1153203048319815681)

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


def hcsBitsNat : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, x => (if x 0 then 1 else 0) + 2 * hcsBitsNat (fun i : Fin k => x i.succ)

theorem hcsBitsNat_lt : ∀ {k : Nat} (x : Fin k → Bool), hcsBitsNat x < 2 ^ k
  | 0, _ => by simp [hcsBitsNat]
  | k + 1, x => by
    have ih := hcsBitsNat_lt (fun i : Fin k => x i.succ)
    simp only [hcsBitsNat, Nat.pow_succ]
    cases x 0
    · simp; omega
    · simp; omega

theorem hcsBitsNat_testBit : ∀ {k : Nat} (x : Fin k → Bool) (i : Fin k),
    (hcsBitsNat x).testBit i.val = x i
  | 0, _, i => Fin.elim0 i
  | k + 1, x, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [hcsBitsNat, Fin.val_zero]
      cases x 0
      · simp [Nat.testBit_zero]
      · have hmod : (1 + 2 * hcsBitsNat (fun m : Fin k => x m.succ)) % 2 = 1 := by omega
        simp [Nat.testBit_zero, hmod]
    · intro j
      have ih := hcsBitsNat_testBit (fun m : Fin k => x m.succ) j
      have hdiv : ((if x 0 then 1 else 0) + 2 * hcsBitsNat (fun m : Fin k => x m.succ)) / 2 =
          hcsBitsNat (fun m : Fin k => x m.succ) := by
        cases x 0
        · simp
        · simp; omega
      simpa only [hcsBitsNat, Fin.val_succ, Nat.testBit_succ, hdiv] using ih

theorem hcsWitnessEval {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n))
    (C : PEqualNP.CircuitLowerBounds.Circuit) (f : (Fin n → Bool) → Bool)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (hEval : (C.gates.foldl hcsStep raw).getD C.output 0 = goal) :
    ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  intro x
  let r := hcsBitsNat x
  have hr : r < 2 ^ n := hcsBitsNat_lt x
  have hx : x = fun j : Fin n => r.testBit j.val := by
    funext j
    exact (hcsBitsNat_testBit x j).symm
  rw [hx]
  have hbank : raw.map (fun v => v.getLsbD r) = List.ofFn fun j : Fin n => r.testBit j.val :=
    beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le r) (Nat.zero_add _ ▸ hr))
  have hfg : goal.getLsbD r = f (fun j : Fin n => r.testBit j.val) :=
    beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le r) (Nat.zero_add _ ▸ hr))
  have hbits := hcsFoldBits raw ⟨r, hr⟩ C.gates hfan
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn fun j : Fin n => r.testBit j.val)).getD C.output false =
      f (fun j : Fin n => r.testBit j.val)
  rw [← hbank, ← hbits, ← hcsGetDBit, hEval, hfg]

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18446462598732906495 * 18446744073709551616 + 18446462598732906495), 0), ((4294901760 * 18446744073709551616 + 4294901760), 16)], [((281470681743360 * 18446744073709551616 + 281470681743360), 16)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12297735558912431445 * 18446744073709551616 + 12297735558912431445), 0), ((187647121205930 * 18446744073709551616 + 187647121205930), 15)], [((6148820867675914240 * 18446744073709551616 + 6148820867675914240), 15)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12297829381041378645 * 18446744073709551616 + 12297829381041378645), 0), ((2863311530 * 18446744073709551616 + 2863311530), 31)], [((6148914689804861440 * 18446744073709551616 + 6148914689804861440), 31)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([((11068046444225730969 * 18446744073709551616 + 11068046444225730969), 0), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)], [((4919131752989213764 * 18446744073709551616 + 4919131752989213764), 1)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18374687579166474495 * 18446744073709551616 + 18374687579166474495), 0), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)], [((71776119077928960 * 18446744073709551616 + 71776119077928960), 8)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12273903644374837845 * 18446744073709551616 + 12273903644374837845), 0), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7)], [((6124988953138320640 * 18446744073709551616 + 6124988953138320640), 7)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14757226376558555955 * 18446744073709551616 + 14757226376558555955), 0), ((225176545447116 * 18446744073709551616 + 225176545447116), 14)], [((3689292520605548544 * 18446744073709551616 + 3689292520605548544), 14)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14714328930390887475 * 18446744073709551616 + 14714328930390887475), 0), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6)], [((3674993371882992384 * 18446744073709551616 + 3674993371882992384), 6)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([((11936128518282651045 * 18446744073709551616 + 11936128518282651045), 0), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)], [((5787213827046133840 * 18446744073709551616 + 5787213827046133840), 3)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14106333703424951235 * 18446744073709551616 + 14106333703424951235), 0), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)], [((3472328296227680304 * 18446744073709551616 + 3472328296227680304), 2)])
def moveStage10 : (List (Nat × Nat) × List (Nat × Nat)) := ([((6148914691236517205 * 18446744073709551616 + 6148914691236517205), 1)], [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 1)])
def moveStage11 : (List (Nat × Nat) × List (Nat × Nat)) := ([((3689348814741910323 * 18446744073709551616 + 3689348814741910323), 2)], [((14757395258967641292 * 18446744073709551616 + 14757395258967641292), 2)])
def moveStage12 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14757395258967641292 * 18446744073709551616 + 3689348814741910323), 0), (0xcccccccccccccccc, 62)], [((3689348814741910323 * 18446744073709551616 + 0), 62)])
def moveStage13 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17361393124654452495 * 18446744073709551616 + 17361393124654452495), 0), ((264913582878960 * 18446744073709551616 + 264913582878960), 12)], [((1085086035472220160 * 18446744073709551616 + 1085086035472220160), 12)])
def moveStage14 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17361641477348724495 * 18446744073709551616 + 17361641477348724495), 0), ((4042322160 * 18446744073709551616 + 4042322160), 28)], [((1085102592318504960 * 18446744073709551616 + 1085102592318504960), 28)])
def moveStage15 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17298308644996116495 * 18446744073709551616 + 17298308644996116495), 0), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)], [((1080880403494997760 * 18446744073709551616 + 1080880403494997760), 4)])
def moveStage16 : (List (Nat × Nat) × List (Nat × Nat)) := ([((1085102592571150095 * 18446744073709551616 + 1085102592571150095), 4)], [((17361641481138401520 * 18446744073709551616 + 17361641481138401520), 4)])
def moveStage17 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18446744069414584320 * 18446744073709551616 + 4294967295), 0), (0xffffffff00000000, 32)], [((4294967295 * 18446744073709551616 + 0), 32)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6, moveStage7, moveStage8, moveStage9, moveStage10, moveStage11, moveStage12, moveStage13, moveStage14, moveStage15, moveStage16, moveStage17]
def sBase : List Nat := [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0)]
def sGoal : Nat := (528899689047086967 * 18446744073709551616 + 528952465605228407)
def s0Mask : Nat := (3472328296227680304 * 18446744073709551616 + 0)
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 3, 4, 5]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 7, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : (Nat × Nat) := ((((9 * 18446744073709551616 + 11840642028281805461) * 18446744073709551616 + 5585804570958255162) * 18446744073709551616 + 11316849060592531541), 11)
def s0Witnesses := unpackWitnesses s0StockWords [38989, 297549, 563292, 825452]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((154006826534408 * 18446744073709551616 + 13913909548386102917) * 18446744073709551616 + 12768309952703995905) ((((((((((15354645 * 18446744073709551616 + 3531001414455198592) * 18446744073709551616 + 6949498553945402440) * 18446744073709551616 + 8074116309412555798) * 18446744073709551616 + 14124005657820803730) * 18446744073709551616 + 15434496839191277882) * 18446744073709551616 + 2747550657472671129) * 18446744073709551616 + 10638683145512558789) * 18446744073709551616 + 4870820431414297825) * 18446744073709551616 + 9258318972481253472) * 18446744073709551616 + 2163982097004363791) 11 5 12 4 3 6
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 (((103532 * 18446744073709551616 + 5278575847019257872) * 18446744073709551616 + 11000431884165461568) * 18446744073709551616 + 11025344071027671160) i
def s0Tags := dagTraceTags s0Mask 11 (dagTagBases s0StockWords 0x5826da04a3 0x1d86efabeaa 11) 6 s0Data
def s0States := dagTrace s0Mask s0StockWords 6 s0Data
def s0Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 5, 4, 6] 0 i.val)
def s0Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 5, 4, 6] 0 i.val)
def s0Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [4, 1, 2, 3, 0, 5, 6] 0 i.val)
def s0Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [4, 1, 2, 3, 0, 5, 6] 0 i.val)
def s0Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [5, 1, 2, 3, 0, 4, 6] 0 i.val)
def s0Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [4, 1, 2, 3, 5, 0, 6] 0 i.val)
def s0Move3Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [4, 1, 2, 3, 5, 0, 6] 0 i.val)
def s0Move3Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [5, 1, 2, 3, 0, 4, 6] 0 i.val)
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0]), s0Move0Map, s0Move0Inverse), ((moveSchedule moveStages [1]), s0Move1Map, s0Move1Inverse), ((moveSchedule moveStages [1, 2]), s0Move2Map, s0Move2Inverse), ((moveSchedule moveStages [2, 1]), s0Move3Map, s0Move3Inverse)]
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 128 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 15 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 6 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 15 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 16 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 15 s0States s0Moves s0Links 0) s0StockWords 6 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 15 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 15 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 7 := by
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
def s1Mask : Nat := (3472328296227680304 * 18446744073709551616 + 3472328296227680304)
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 3, 4, 5, 6]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 8, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [26677, 272412, 530460, 797237, 1055309]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 8 := by
  apply essentialLift (witnesses := s1Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s2Mask : Nat := (17361641481138401520 * 18446744073709551616 + 0)
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 1, 3, 4, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 8, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [35911, 297543, 559693, 825436, 1087596]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 8 := by
  apply essentialLift (witnesses := s2Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s3Mask : Nat := 0xf0f0f0f0f0f0f0f0
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 1, 3, 4, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 8, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := []
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s3Sample : (Nat × Nat) := ((((((((3763396656 * 18446744073709551616 + 1010520470302314720) * 18446744073709551616 + 5794484584762810576) * 18446744073709551616 + 17309618213663474593) * 18446744073709551616 + 5852590976971539781) * 18446744073709551616 + 14006459103719066509) * 18446744073709551616 + 9286669513999002906) * 18446744073709551616 + 10161496666888494117), 27)
def s3Witnesses := unpackWitnesses s3StockWords [3079, 264711, 534556, 792604, 1055790]
def s3Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((1753202712780 * 18446744073709551616 + 1838366287756105779) * 18446744073709551616 + 459591571939023963) * 18446744073709551616 + 4854999169194292230) * 18446744073709551616 + 8126808203934691329) (((((((((((((((455 * 18446744073709551616 + 1020286743009567330) * 18446744073709551616 + 9457595267790930562) * 18446744073709551616 + 17472095512010760528) * 18446744073709551616 + 4623164390483529754) * 18446744073709551616 + 1297742821549296391) * 18446744073709551616 + 12754443820188369712) * 18446744073709551616 + 16455621332524937831) * 18446744073709551616 + 9965182610766706578) * 18446744073709551616 + 14299237427935691362) * 18446744073709551616 + 1741838249637484954) * 18446744073709551616 + 7145887031037295929) * 18446744073709551616 + 10205773943062145037) * 18446744073709551616 + 14159766379675124961) * 18446744073709551616 + 9258318972481253472) * 18446744073709551616 + 2163982097004363807) 11 5 12 5 2 6
def s3Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 ((((((868942474 * 18446744073709551616 + 10648535124532421573) * 18446744073709551616 + 289359045297607362) * 18446744073709551616 + 7062261325216531345) * 18446744073709551616 + 14087544893311353521) * 18446744073709551616 + 175923995071283505) * 18446744073709551616 + 67836092165980656) i
def s3Tags := dagTraceTags s3Mask 27 (dagTagBases s3StockWords ((1 * 18446744073709551616 + 817914333472793568) * 18446744073709551616 + 1480585586725906451) ((13 * 18446744073709551616 + 815702305055747061) * 18446744073709551616 + 9578133860485261804) 27) 7 s3Data
def s3States := dagTrace s3Mask s3StockWords 7 s3Data
def s3Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 4, 3, 5, 6] 0 i.val)
def s3Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 4, 3, 5, 6] 0 i.val)
def s3Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [3, 4, 2, 0, 1, 5, 6] 0 i.val)
def s3Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [3, 4, 2, 0, 1, 5, 6] 0 i.val)
def s3Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [4, 3, 2, 1, 0, 5, 6] 0 i.val)
def s3Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [4, 3, 2, 1, 0, 5, 6] 0 i.val)
def s3MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [3, 4]), s3Move0Map, s3Move0Inverse), ((moveSchedule moveStages [5, 6]), s3Move1Map, s3Move1Inverse), ((moveSchedule moveStages [1, 7]), s3Move2Map, s3Move2Inverse)]
def s3Moves := dagMoves s3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Autos : DagMovesOK s3Mask s3Goal 128 s3Moves := dagMovesOfCheck (by decide +kernel)
def s3Check := dagCheckNode s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) 26 s3States s3Moves s3Links s3Sample s3Tags
def s3RootAt (token : Nat) : Bool :=
  let s := rootState s3StockWords 7 token
  !dagAllowedRoot s3Witnesses s.2.1 || dagLocal s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s ||
  dagRef 26 s3States s3Moves s3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootBlock0 : treeBlock 0 32 s3RootAt = true := by decide +kernel
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 26 s3States s3Moves s3Links 0) s3StockWords 7 = true := s3RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block16 : treeBlock 16 10 s3Check = true := by decide +kernel
theorem s3Blocks : treeBlock 0 26 s3Check = true := (@treeBlock_merge 0 16 10 s3Check s3Block0 s3Block16)
theorem s3Known : Known s3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 8 := by
  apply lowerDag _ _ _ _ s3Autos _ _ _ s3Known _ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3StockWords; decide +kernel
  · decide +kernel
  · simp only [s3Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s4Mask : Nat := (2314885530818453536 * 18446744073709551616 + 2314885530818453536)
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [3, 4, 5, 6]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 5, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s4Sample : (Nat × Nat) := (((3715 * 18446744073709551616 + 5305470057309672730) * 18446744073709551616 + 9893742985296013925), 8)
def s4Witnesses := unpackWitnesses s4StockWords [10781, 268829, 535093, 793165]
def s4Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x9 0xf 2 1 4 1 1 2
def s4Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s4Tags := dagTraceTags s4Mask 8 (dagTagBases s4StockWords 0x30f30c4 0x471fb9e6 8) 4 s4Data
def s4States := dagTrace s4Mask s4StockWords 4 s4Data
def s4MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s4Moves := dagMoves s4MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Autos : DagMovesOK s4Mask s4Goal 128 s4Moves := dagMovesOfCheck (by decide +kernel)
def s4Check := dagCheckNode s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) 1 s4States s4Moves s4Links s4Sample s4Tags
def s4RootAt (token : Nat) : Bool :=
  let s := rootState s4StockWords 4 token
  !dagAllowedRoot s4Witnesses s.2.1 || dagLocal s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s ||
  dagRef 1 s4States s4Moves s4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock0 : treeBlock 0 16 s4RootAt = true := by decide +kernel
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 1 s4States s4Moves s4Links 0) s4StockWords 4 = true := s4RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 1 s4Check = true := by decide +kernel
theorem s4Blocks : treeBlock 0 1 s4Check = true := s4Block0
theorem s4Known : Known s4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 5 := by
  apply lowerDag _ _ _ _ s4Autos _ _ _ s4Known _ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4StockWords; decide +kernel
  · decide +kernel
  · simp only [s4Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s5Mask : Nat := (264913582817280 * 18446744073709551616 + 264913582817280)
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 3, 6]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 5, s5Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 6, 8]) s4Stock (by decide +kernel)
def s6Mask : Nat := (264913582878960 * 18446744073709551616 + 264913582878960)
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 3, 5, 6]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 6, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [3079, 264711, 543790, 793646, 1055309]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 6 := by
  apply essentialLift (witnesses := s6Witnesses) (cut := s5Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s5StockWords) (by decide +kernel)
  · exact s5Stock
  · decide +kernel
def s7Mask : Nat := (11574427654092267680 * 18446744073709551616 + 11574427654092267680)
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [1, 3, 4, 5, 6]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 6, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [2567, 272925, 530973, 797237, 1055309]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 6 := by
  apply essentialLift (witnesses := s7Witnesses) (cut := s4Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s4StockWords) (by decide +kernel)
  · exact s4Stock
  · decide +kernel
def s8Mask : Nat := (3472328295419215872 * 18446744073709551616 + 3472328295419215872)
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 3, 4, 6]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 5, s8Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 3, 9, 10, 11]) s4Stock (by decide +kernel)
def s9Mask : Nat := (17361641477096079360 * 18446744073709551616 + 17361641477096079360)
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 3, 4, 6]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 6, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [19495, 281127, 543790, 805429, 1071212]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 6 := by
  apply essentialLift (witnesses := s9Witnesses) (cut := s8Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s8StockWords) (by decide +kernel)
  · exact s8Stock
  · decide +kernel
def s10Mask : Nat := (4042322160 * 18446744073709551616 + 0)
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 1, 3, 4]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 5, s10Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 12, 8, 13, 14, 9]) s4Stock (by decide +kernel)
def s11Mask : Nat := (4042322160 * 18446744073709551616 + 4042322160)
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 1, 3, 4, 6]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 6, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [3079, 264711, 534556, 792604, 1055309]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 6 := by
  apply essentialLift (witnesses := s11Witnesses) (cut := s10Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s10StockWords) (by decide +kernel)
  · exact s10Stock
  · decide +kernel
def s12Mask : Nat := (17361641481138401520 * 18446744073709551616 + 17361641481138401520)
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 1, 3, 4, 5, 6]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 10, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s2Fact, s3Fact, s6Fact, s7Fact, s9Fact, s11Fact, s5Fact]
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s12Sample : (Nat × Nat) := ((((((((((((((((((252554386577306680 * 18446744073709551616 + 871168916263643220) * 18446744073709551616 + 2165395257265541360) * 18446744073709551616 + 4061169576992499027) * 18446744073709551616 + 12219455551025005281) * 18446744073709551616 + 7160917257197357894) * 18446744073709551616 + 11984756681701473181) * 18446744073709551616 + 10215961008660950287) * 18446744073709551616 + 397695914121128533) * 18446744073709551616 + 3140497285267929146) * 18446744073709551616 + 3249087139075584472) * 18446744073709551616 + 16885453527930196585) * 18446744073709551616 + 10717527211692844257) * 18446744073709551616 + 12156581147418920834) * 18446744073709551616 + 14067442278093229447) * 18446744073709551616 + 14078315196685031307) * 18446744073709551616 + 5684495705018223639) * 18446744073709551616 + 688984098950638117), 64)
def s12Witnesses := unpackWitnesses s12StockWords [3079, 264711, 534556, 792604, 1055790, 1317453]
def s12Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((((((((((((((((((((((((((((973197326 * 18446744073709551616 + 8138993641466160647) * 18446744073709551616 + 3474951300907561731) * 18446744073709551616 + 10960847687308556673) * 18446744073709551616 + 14703795880509054144) * 18446744073709551616 + 16575269977109302880) * 18446744073709551616 + 8287634988554651440) * 18446744073709551616 + 4143817494277325720) * 18446744073709551616 + 2045728275366954434) * 18446744073709551616 + 1013432028388631003) * 18446744073709551616 + 1646125070450262122) * 18446744073709551616 + 1391641292312055924) * 18446744073709551616 + 403701915793436697) * 18446744073709551616 + 7046460271279705100) * 18446744073709551616 + 6945398419074630414) * 18446744073709551616 + 1742969480642846851) * 18446744073709551616 + 295021788994744385) * 18446744073709551616 + 9370882931352148000) * 18446744073709551616 + 13908813502530849808) * 18446744073709551616 + 6954406750224979424) * 18446744073709551616 + 7963899109358470880) * 18446744073709551616 + 3963366811066253674) * 18446744073709551616 + 815251050504560820) * 18446744073709551616 + 981834202830545241) * 18446744073709551616 + 199343797515415659) * 18446744073709551616 + 4852657812129619028) * 18446744073709551616 + 16187640411127625369) * 18446744073709551616 + 7118240686896020523) * 18446744073709551616 + 12797913812527588681) * 18446744073709551616 + 2326186440206634316) * 18446744073709551616 + 6382238434832318465) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((74 * 18446744073709551616 + 63703831417084038) * 18446744073709551616 + 3549936035736641784) * 18446744073709551616 + 14125863699297141228) * 18446744073709551616 + 149223865158190208) * 18446744073709551616 + 1019050127608162483) * 18446744073709551616 + 1461358027814293836) * 18446744073709551616 + 4645745059660964784) * 18446744073709551616 + 17371162249213265585) * 18446744073709551616 + 153339055009990449) * 18446744073709551616 + 4928237764549350791) * 18446744073709551616 + 9842969122223299786) * 18446744073709551616 + 1204836549779534612) * 18446744073709551616 + 2409673090969123900) * 18446744073709551616 + 4756225682652023872) * 18446744073709551616 + 9323018665209128129) * 18446744073709551616 + 29282126029402369) * 18446744073709551616 + 18160642077468013571) * 18446744073709551616 + 16581160246374458631) * 18446744073709551616 + 14715575869283127055) * 18446744073709551616 + 4627582498833113117) * 18446744073709551616 + 14731533881028917306) * 18446744073709551616 + 5287735101012203555) * 18446744073709551616 + 3549793202160852147) * 18446744073709551616 + 2712584435665582304) * 18446744073709551616 + 14611478526968287505) * 18446744073709551616 + 9951997452985042704) * 18446744073709551616 + 4404944333875318284) * 18446744073709551616 + 5930785526357690368) * 18446744073709551616 + 2359647219225468569) * 18446744073709551616 + 12140795358335495424) * 18446744073709551616 + 16385815191772508453) * 18446744073709551616 + 11874070413214014666) * 18446744073709551616 + 14287192811002458506) * 18446744073709551616 + 1927713074893461820) * 18446744073709551616 + 3688880604600664186) * 18446744073709551616 + 2089814529882563844) * 18446744073709551616 + 12476526047534383328) * 18446744073709551616 + 8071027219794936787) * 18446744073709551616 + 1017277164040430981) * 18446744073709551616 + 15430786637977095235) * 18446744073709551616 + 6922135514596546071) * 18446744073709551616 + 1801640389508078605) * 18446744073709551616 + 18410021018169431) * 18446744073709551616 + 10674292662173227177) * 18446744073709551616 + 2757121240666286180) * 18446744073709551616 + 14198266793587434126) * 18446744073709551616 + 2059324670916093161) * 18446744073709551616 + 3685854798701856902) * 18446744073709551616 + 7944687506855136908) * 18446744073709551616 + 11264174063835424129) * 18446744073709551616 + 13341927954055579650) * 18446744073709551616 + 8230338839545940679) * 18446744073709551616 + 11837184000488180494) * 18446744073709551616 + 590631430787301403) * 18446744073709551616 + 1135092364822698284) * 18446744073709551616 + 2175670648767468120) * 18446744073709551616 + 2824110768940530960) * 18446744073709551616 + 8036395810580777344) * 18446744073709551616 + 15098324348705174593) * 18446744073709551616 + 10816534031632459074) * 18446744073709551616 + 7139357156548546565) * 18446744073709551616 + 11559662724235371018) * 18446744073709551616 + 12745278366027038227) * 18446744073709551616 + 11065512275730263076) * 18446744073709551616 + 189465767227482179) * 18446744073709551616 + 2801812033090709626) * 18446744073709551616 + 5405353566697369819) * 18446744073709551616 + 1551094918309749126) * 18446744073709551616 + 2309081862708576928) * 18446744073709551616 + 4473415355781088420) * 18446744073709551616 + 15862564510736648137) * 18446744073709551616 + 6933728964274162786) * 18446744073709551616 + 12707772225181455044) * 18446744073709551616 + 36089285217622026) * 18446744073709551616 + 13880179830675216397) * 18446744073709551616 + 9259440424899051583) 13 5 12 8 1 6
def s12Data : (Nat → Nat × Nat) := fun i => decodeNode 8 20 ((((((((((((((((((((((((((((((((((((((((((((((39469552327 * 18446744073709551616 + 881693507148002661) * 18446744073709551616 + 14106976336205710793) * 18446744073709551616 + 4348280989122582164) * 18446744073709551616 + 384539164571686440) * 18446744073709551616 + 5747583579151975299) * 18446744073709551616 + 8735916282724360239) * 18446744073709551616 + 135938395635614236) * 18446744073709551616 + 4044113451299904963) * 18446744073709551616 + 13962918180251873308) * 18446744073709551616 + 2000585154352497601) * 18446744073709551616 + 8519986977170663698) * 18446744073709551616 + 3639225321758187804) * 18446744073709551616 + 4039731550106882195) * 18446744073709551616 + 13902679187606530369) * 18446744073709551616 + 1036778854885028928) * 18446744073709551616 + 15869855796328937485) * 18446744073709551616 + 10574680834165657798) * 18446744073709551616 + 4615118422074461428) * 18446744073709551616 + 4664664936429959486) * 18446744073709551616 + 834116704518472544) * 18446744073709551616 + 12686090134922999818) * 18446744073709551616 + 10624177557652820137) * 18446744073709551616 + 3173352669694855682) * 18446744073709551616 + 12727215470872141839) * 18446744073709551616 + 748671306274817040) * 18446744073709551616 + 10103835190393583112) * 18446744073709551616 + 189308706697166966) * 18446744073709551616 + 3532900186867893762) * 18446744073709551616 + 11560533560028846396) * 18446744073709551616 + 401665161670554688) * 18446744073709551616 + 5492144773915683332) * 18446744073709551616 + 292804619468496960) * 18446744073709551616 + 577855208935654290) * 18446744073709551616 + 13849481462557979430) * 18446744073709551616 + 217122967023502224) * 18446744073709551616 + 3186299568629822210) * 18446744073709551616 + 10579000793688666150) * 18446744073709551616 + 3675608754581602914) * 18446744073709551616 + 1163652746741555243) * 18446744073709551616 + 144660735778210688) * 18446744073709551616 + 1816922706346061057) * 18446744073709551616 + 10574476350568214550) * 18446744073709551616 + 3098866252154732898) * 18446744073709551616 + 4564077115346987) * 18446744073709551616 + 72743758533296560) * 18446744073709551616 + 1155455881057419008) i
def s12Tags := dagTraceTags s12Mask 64 (dagTagBases s12StockWords (((((3947143320347442 * 18446744073709551616 + 7387438542749167) * 18446744073709551616 + 433964644554542182) * 18446744073709551616 + 4174884340739494032) * 18446744073709551616 + 5233255095027412078) * 18446744073709551616 + 11767798167895212929) (((((2308704913023934838 * 18446744073709551616 + 727961184074687967) * 18446744073709551616 + 1614476263426284645) * 18446744073709551616 + 4465648302040931484) * 18446744073709551616 + 14534472574456082414) * 18446744073709551616 + 16415584048474694627) 64) 9 s12Data
def s12States := dagTrace s12Mask s12StockWords 9 s12Data
def s12MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s12Moves := dagMoves s12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Autos : DagMovesOK s12Mask s12Goal 128 s12Moves := dagMovesOfCheck (by decide +kernel)
def s12Check := dagCheckNode s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) 149 s12States s12Moves s12Links s12Sample s12Tags
def s12RootAt (token : Nat) : Bool :=
  let s := rootState s12StockWords 9 token
  !dagAllowedRoot s12Witnesses s.2.1 || dagLocal s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s ||
  dagRef 149 s12States s12Moves s12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootBlock0 : treeBlock 0 64 s12RootAt = true := by decide +kernel
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 149 s12States s12Moves s12Links 0) s12StockWords 9 = true := s12RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block0 : treeBlock 0 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block16 : treeBlock 16 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block32 : treeBlock 32 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block48 : treeBlock 48 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block64 : treeBlock 64 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block80 : treeBlock 80 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block96 : treeBlock 96 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block112 : treeBlock 112 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block128 : treeBlock 128 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block144 : treeBlock 144 5 s12Check = true := by decide +kernel
theorem s12Blocks : treeBlock 0 149 s12Check = true := (@treeBlock_merge 0 80 69 s12Check (@treeBlock_merge 0 32 48 s12Check (@treeBlock_merge 0 16 16 s12Check s12Block0 s12Block16) (@treeBlock_merge 32 16 32 s12Check s12Block32 (@treeBlock_merge 48 16 16 s12Check s12Block48 s12Block64))) (@treeBlock_merge 80 32 37 s12Check (@treeBlock_merge 80 16 16 s12Check s12Block80 s12Block96) (@treeBlock_merge 112 16 21 s12Check s12Block112 (@treeBlock_merge 128 16 5 s12Check s12Block128 s12Block144))))
theorem s12Known : Known s12Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s11Stock) s9Stock) s7Stock) s6Stock) s3Stock) s2Stock) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 10 := by
  apply lowerDag _ _ _ _ s12Autos _ _ _ s12Known _ s12Roots s12Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s12StockWords; decide +kernel
  · decide +kernel
  · simp only [s12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s13Mask : Nat := (3689348814741910323 * 18446744073709551616 + 0)
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 2, 3, 4, 5]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 8, s13Goal)
def s13Witnesses := unpackWitnesses s13StockWords [38989, 299597, 559693, 825436, 1087596]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 8 := by
  apply essentialLift (witnesses := s13Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s14Mask : Nat := (18446462598732840960 * 18446744073709551616 + 0)
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 2, 3]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 5, s14Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 12, 13, 2, 8, 9, 11]) s4Stock (by decide +kernel)
def s15Mask : Nat := (18446462603027742720 * 18446744073709551616 + 0)
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 1, 2, 3, 5]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 6, s15Goal)
def s15Witnesses := unpackWitnesses s15StockWords [42067, 303699, 569436, 829532, 1092213]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 6 := by
  apply essentialLift (witnesses := s15Witnesses) (cut := s14Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s14StockWords) (by decide +kernel)
  · exact s14Stock
  · decide +kernel
def s16Mask : Nat := (280375465148160 * 18446744073709551616 + 0)
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 1, 2, 5]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 5, s16Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 12, 13, 9]) s4Stock (by decide +kernel)
def s17Mask : Nat := (18374966859414961920 * 18446744073709551616 + 0)
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 1, 2, 4, 5]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 6, s17Goal)
def s17Witnesses := unpackWitnesses s17StockWords [37963, 299595, 561741, 825436, 1087596]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 6 := by
  apply essentialLift (witnesses := s17Witnesses) (cut := s16Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s16StockWords) (by decide +kernel)
  · exact s16Stock
  · decide +kernel
def s18Mask : Nat := (264913582878960 * 18446744073709551616 + 0)
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 1, 3, 5]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 5, s18Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 12, 8, 13, 9]) s4Stock (by decide +kernel)
def s19Mask : Nat := (281470681808895 * 18446744073709551616 + 0)
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 1, 2, 3, 5]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 6, s19Goal)
def s19Witnesses := unpackWitnesses s19StockWords [33859, 295491, 561741, 821837, 1087596]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 6 := by
  apply essentialLift (witnesses := s19Witnesses) (cut := s18Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s18StockWords) (by decide +kernel)
  · exact s18Stock
  · decide +kernel
def s20Mask : Nat := (4278255360 * 18446744073709551616 + 0)
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 1, 2, 4]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 5, s20Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 12, 13, 14, 9]) s4Stock (by decide +kernel)
def s21Mask : Nat := (18446744069414584320 * 18446744073709551616 + 0)
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 1, 2, 3, 4]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 6, s21Goal)
def s21Witnesses := unpackWitnesses s21StockWords [50275, 311907, 577644, 837740, 1100405]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 6 := by
  apply essentialLift (witnesses := s21Witnesses) (cut := s14Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s14StockWords) (by decide +kernel)
  · exact s14Stock
  · decide +kernel
def s22Mask : Nat := (4294967295 * 18446744073709551616 + 0)
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 1, 2, 3, 4]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 6, s22Goal)
def s22Witnesses := unpackWitnesses s22StockWords [33859, 295491, 561741, 821837, 1087580]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 6 := by
  apply essentialLift (witnesses := s22Witnesses) (cut := s10Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s10StockWords) (by decide +kernel)
  · exact s10Stock
  · decide +kernel
def s23Mask : Nat := (18446744073709551615 * 18446744073709551616 + 0)
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 1, 2, 3, 4, 5]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 10, s23Goal)
def s23Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s13Fact, s15Fact, s17Fact, s19Fact, s16Fact, s20Fact, s14Fact, s21Fact, s22Fact]
def s23Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s23Sample : (Nat × Nat) := ((((((((((((((((((2418512594809197722 * 18446744073709551616 + 5275424953704098132) * 18446744073709551616 + 10829251221901300649) * 18446744073709551616 + 10704570566671230242) * 18446744073709551616 + 6424591912696451015) * 18446744073709551616 + 7104785316648492619) * 18446744073709551616 + 11912990340436798365) * 18446744073709551616 + 10216032823334819126) * 18446744073709551616 + 11046950845846713978) * 18446744073709551616 + 3392775705404741880) * 18446744073709551616 + 8656925136723833304) * 18446744073709551616 + 15742665746282865497) * 18446744073709551616 + 16778839079319824227) * 18446744073709551616 + 8203507357407662022) * 18446744073709551616 + 7127479391296592207) * 18446744073709551616 + 16673128347416737553) * 18446744073709551616 + 10062329547249440059) * 18446744073709551616 + 10777049465155283553), 64)
def s23Witnesses := unpackWitnesses s23StockWords [33859, 295491, 561741, 821837, 1087580, 1349740]
def s23Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks (((((((((((((((((44478475821726729 * 18446744073709551616 + 16163140302406721028) * 18446744073709551616 + 17304942188058136322) * 18446744073709551616 + 8652471094029068161) * 18446744073709551616 + 4326235547014534080) * 18446744073709551616 + 11386481285992290689) * 18446744073709551616 + 5477045731046393016) * 18446744073709551616 + 2720502006837576276) * 18446744073709551616 + 1342236536189813538) * 18446744073709551616 + 4111865118763106444) * 18446744073709551616 + 1468211699773907013) * 18446744073709551616 + 152120330726154272) * 18446744073709551616 + 5116115499465437295) * 18446744073709551616 + 4789872632801978903) * 18446744073709551616 + 3547008878294296635) * 18446744073709551616 + 3501903562452118289) * 18446744073709551616 + 5506046674161176458) * 18446744073709551616 + 7539736107102404609) (((((((((((((((((((((((((((((((((((((((((((((((((((5277727400936611 * 18446744073709551616 + 1163195484479949056) * 18446744073709551616 + 596445762000327052) * 18446744073709551616 + 4657285537010297216) * 18446744073709551616 + 10754597122470597146) * 18446744073709551616 + 187545985727634944) * 18446744073709551616 + 9570593574280709513) * 18446744073709551616 + 733027154480494803) * 18446744073709551616 + 1424967739642795938) * 18446744073709551616 + 2787975770541747260) * 18446744073709551616 + 5438767612132694128) * 18446744073709551616 + 9381513246548433137) * 18446744073709551616 + 2101378717116162498) * 18446744073709551616 + 56102986959029444) * 18446744073709551616 + 3462741449307973768) * 18446744073709551616 + 3186367420284210959) * 18446744073709551616 + 15173305074125382871) * 18446744073709551616 + 68882230820210749) * 18446744073709551616 + 8818276777505204344) * 18446744073709551616 + 17603311038788330172) * 18446744073709551616 + 7486463842501306560) * 18446744073709551616 + 14199531387155104656) * 18446744073709551616 + 2200993721624430313) * 18446744073709551616 + 5491578207327095366) * 18446744073709551616 + 7073520329914145213) * 18446744073709551616 + 1211899748223070234) * 18446744073709551616 + 1837694910168967217) * 18446744073709551616 + 4836876551003095333) * 18446744073709551616 + 9628750025421061268) * 18446744073709551616 + 837278491972080010) * 18446744073709551616 + 6210781307975591472) * 18446744073709551616 + 2882630316506916000) * 18446744073709551616 + 6121591005986950356) * 18446744073709551616 + 8962889899517018721) * 18446744073709551616 + 4039809682008309898) * 18446744073709551616 + 5271483417317181204) * 18446744073709551616 + 4849990983125880968) * 18446744073709551616 + 5079005069197809935) * 18446744073709551616 + 56422554318937241) * 18446744073709551616 + 8803626674132911668) * 18446744073709551616 + 14119231356138480221) * 18446744073709551616 + 2914613181672962226) * 18446744073709551616 + 5531918264475765040) * 18446744073709551616 + 2434478157177741888) * 18446744073709551616 + 3679723850155279296) * 18446744073709551616 + 2529039852643682097) * 18446744073709551616 + 879758705010740065) * 18446744073709551616 + 14146458312500974739) * 18446744073709551616 + 8112277621631622437) * 18446744073709551616 + 10430410975532822541) * 18446744073709551616 + 13925242232420446227) * 18446744073709551616 + 9295469230507950143) 13 5 13 7 1 6
def s23Data : (Nat → Nat × Nat) := fun i => decodeNode 6 19 (((((((((((((((((((((((((1725056042014850 * 18446744073709551616 + 14166163418299005193) * 18446744073709551616 + 10097380444025421191) * 18446744073709551616 + 1055163752476243014) * 18446744073709551616 + 6814159056543572716) * 18446744073709551616 + 4059406868323315726) * 18446744073709551616 + 2738685932541725456) * 18446744073709551616 + 5353056237282494269) * 18446744073709551616 + 1209115441042210938) * 18446744073709551616 + 6670968262617999656) * 18446744073709551616 + 163450153839890433) * 18446744073709551616 + 3608080642262667904) * 18446744073709551616 + 14937903849580589139) * 18446744073709551616 + 1732465567097430221) * 18446744073709551616 + 4900488691456147714) * 18446744073709551616 + 4400076329932038342) * 18446744073709551616 + 8942123023097421874) * 18446744073709551616 + 865713126395748740) * 18446744073709551616 + 14118952447519883849) * 18446744073709551616 + 13279201090657658032) * 18446744073709551616 + 2313587982818366992) * 18446744073709551616 + 703125077218231687) * 18446744073709551616 + 16190691444007277424) * 18446744073709551616 + 5937444477068730400) * 18446744073709551616 + 3964300583538266131) * 18446744073709551616 + 9367645829751902144) i
def s23Tags := dagTraceTags s23Mask 64 (dagTagBases s23StockWords (((((45260225569058305 * 18446744073709551616 + 181530159342921246) * 18446744073709551616 + 2092933865872667234) * 18446744073709551616 + 3348804266822622620) * 18446744073709551616 + 4620626017196135564) * 18446744073709551616 + 12961409317350189939) (((((768087415968417199 * 18446744073709551616 + 479049140987885151) * 18446744073709551616 + 4398853947100233716) * 18446744073709551616 + 4537904377270042111) * 18446744073709551616 + 13934106339071973004) * 18446744073709551616 + 17579306086798573419) 64) 9 s23Data
def s23States := dagTrace s23Mask s23StockWords 9 s23Data
def s23Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 5, 4, 6] 0 i.val)
def s23Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 5, 4, 6] 0 i.val)
def s23MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0]), s23Move0Map, s23Move0Inverse)]
def s23Moves := dagMoves s23MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Autos : DagMovesOK s23Mask s23Goal 128 s23Moves := dagMovesOfCheck (by decide +kernel)
def s23Check := dagCheckNode s23Mask s23Goal s23Chart (dagKnownCloses s23Goal s23Cuts) 87 s23States s23Moves s23Links s23Sample s23Tags
def s23RootAt (token : Nat) : Bool :=
  let s := rootState s23StockWords 9 token
  !dagAllowedRoot s23Witnesses s.2.1 || dagLocal s23Mask s23Goal s23Chart (dagKnownCloses s23Goal s23Cuts) s ||
  dagRef 87 s23States s23Moves s23Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23RootBlock0 : treeBlock 0 64 s23RootAt = true := by decide +kernel
theorem s23Roots : dagCheckRoots s23Mask s23Goal s23Chart (dagKnownCloses s23Goal s23Cuts) s23Witnesses (dagRef 87 s23States s23Moves s23Links 0) s23StockWords 9 = true := s23RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Block0 : treeBlock 0 16 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Block16 : treeBlock 16 16 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Block32 : treeBlock 32 16 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Block48 : treeBlock 48 16 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Block64 : treeBlock 64 16 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Block80 : treeBlock 80 7 s23Check = true := by decide +kernel
theorem s23Blocks : treeBlock 0 87 s23Check = true := (@treeBlock_merge 0 48 39 s23Check (@treeBlock_merge 0 16 32 s23Check s23Block0 (@treeBlock_merge 16 16 16 s23Check s23Block16 s23Block32)) (@treeBlock_merge 48 16 23 s23Check s23Block48 (@treeBlock_merge 64 16 7 s23Check s23Block64 s23Block80)))
theorem s23Known : Known s23Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s22Stock) s21Stock) s14Stock) s20Stock) s16Stock) s19Stock) s17Stock) s15Stock) s13Stock) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 10 := by
  apply lowerDag _ _ _ _ s23Autos _ _ _ s23Known _ s23Roots s23Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s23StockWords; decide +kernel
  · decide +kernel
  · simp only [s23Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s24Mask : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 2, 3, 4, 5, 6]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 9, s24Goal)
def s24Witnesses := unpackWitnesses s24StockWords [26677, 274460, 534556, 792604, 1059381, 1317453]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 9 := by
  apply essentialLift (witnesses := s24Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s25Mask : Nat := (280375465082880 * 18446744073709551616 + 280375465082880)
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [0, 1, 2, 6]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 5, s25Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 6, 15, 8]) s4Stock (by decide +kernel)
def s26Mask : Nat := (280375465148160 * 18446744073709551616 + 280375465148160)
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 1, 2, 5, 6]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 6, s26Goal)
def s26Witnesses := unpackWitnesses s26StockWords [5131, 266763, 545838, 793646, 1055309]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 6 := by
  apply essentialLift (witnesses := s26Witnesses) (cut := s25Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s25StockWords) (by decide +kernel)
  · exact s25Stock
  · decide +kernel
def s27Mask : Nat := (18374966855136706560 * 18446744073709551616 + 18374966855136706560)
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 1, 2, 4, 6]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 6, s27Goal)
def s27Witnesses := unpackWitnesses s27StockWords [21547, 283179, 545838, 809020, 1071212]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 6 := by
  apply essentialLift (witnesses := s27Witnesses) (cut := s25Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s25StockWords) (by decide +kernel)
  · exact s25Stock
  · decide +kernel
def s28Mask : Nat := (4278255360 * 18446744073709551616 + 4278255360)
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [0, 1, 2, 4, 6]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 6, s28Goal)
def s28Witnesses := unpackWitnesses s28StockWords [5131, 266763, 536604, 792604, 1055309]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 6 := by
  apply essentialLift (witnesses := s28Witnesses) (cut := s20Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s20StockWords) (by decide +kernel)
  · exact s20Stock
  · decide +kernel
def s29Mask : Nat := 0xff00ff0000000000
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [0, 1, 2, 4]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 5, s29Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 6, 15, 8, 12, 9, 11, 16]) s4Stock (by decide +kernel)
def s30Mask : Nat := 0xff00ff00ff00ff00
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [0, 1, 2, 4, 5]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 6, s30Goal)
def s30Witnesses := unpackWitnesses s30StockWords [5131, 266763, 536604, 792604, 1055790]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 6 := by
  apply essentialLift (witnesses := s30Witnesses) (cut := s29Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s29StockWords) (by decide +kernel)
  · exact s29Stock
  · decide +kernel
def s31Mask : Nat := (18374966859414961920 * 18446744073709551616 + 18374966859414961920)
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 1, 2, 4, 5, 6]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 8, s31Goal)
def s31Cuts : List (Nat × List Nat × Nat × Nat) := [s26Fact, s27Fact, s17Fact, s28Fact, s30Fact]
def s31Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s31Sample : (Nat × Nat) := (((((((((((378562546190 * 18446744073709551616 + 218882878295521304) * 18446744073709551616 + 541348814316910650) * 18446744073709551616 + 942812004106694968) * 18446744073709551616 + 8536870560056136553) * 18446744073709551616 + 11887947377014956432) * 18446744073709551616 + 16745568800019481954) * 18446744073709551616 + 10439538378744433485) * 18446744073709551616 + 11732977522769147411) * 18446744073709551616 + 415706075895713335) * 18446744073709551616 + 1409527261075928697), 38)
def s31Witnesses := unpackWitnesses s31StockWords [5131, 266763, 536604, 792604, 1055790, 1317453]
def s31Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x840e1 0x5882b14202003f 5 2 11 2 1 3
def s31Data : (Nat → Nat × Nat) := fun i => decodeNode 1 12 0xc4101107e i
def s31Tags := dagTraceTags s31Mask 38 (dagTagBases s31StockWords (((13369471 * 18446744073709551616 + 13838981653986542686) * 18446744073709551616 + 582353501185606810) * 18446744073709551616 + 9394542514867162629) (((4296934895 * 18446744073709551616 + 13982885601815613022) * 18446744073709551616 + 12129600551507717307) * 18446744073709551616 + 14082790071765782309) 38) 7 s31Data
def s31States := dagTrace s31Mask s31StockWords 7 s31Data
def s31Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 3, 4, 6, 5] 0 i.val)
def s31Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 3, 4, 6, 5] 0 i.val)
def s31MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [3, 17]), s31Move0Map, s31Move0Inverse)]
def s31Moves := dagMoves s31MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Autos : DagMovesOK s31Mask s31Goal 128 s31Moves := dagMovesOfCheck (by decide +kernel)
def s31Check := dagCheckNode s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) 3 s31States s31Moves s31Links s31Sample s31Tags
def s31RootAt (token : Nat) : Bool :=
  let s := rootState s31StockWords 7 token
  !dagAllowedRoot s31Witnesses s.2.1 || dagLocal s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) s ||
  dagRef 3 s31States s31Moves s31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RootBlock0 : treeBlock 0 64 s31RootAt = true := by decide +kernel
theorem s31Roots : dagCheckRoots s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) s31Witnesses (dagRef 3 s31States s31Moves s31Links 0) s31StockWords 7 = true := s31RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block0 : treeBlock 0 3 s31Check = true := by decide +kernel
theorem s31Blocks : treeBlock 0 3 s31Check = true := s31Block0
theorem s31Known : Known s31Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s30Stock) s28Stock) s17Stock) s27Stock) s26Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 8 := by
  apply lowerDag _ _ _ _ s31Autos _ _ _ s31Known _ s31Roots s31Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s31StockWords; decide +kernel
  · decide +kernel
  · simp only [s31Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s32Mask : Nat := (3689348813882916864 * 18446744073709551616 + 3689348813882916864)
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [0, 2, 3, 4, 6]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 6, s32Goal)
def s32Witnesses := unpackWitnesses s32StockWords [26677, 287285, 550972, 805429, 1071212]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 6 := by
  apply essentialLift (witnesses := s32Witnesses) (cut := s8Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s8StockWords) (by decide +kernel)
  · exact s8Stock
  · decide +kernel
def s33Mask : Nat := (281470681743360 * 18446744073709551616 + 281470681743360)
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [0, 1, 2, 3, 6]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 6, s33Goal)
def s33Witnesses := unpackWitnesses s33StockWords [17443, 279075, 545838, 805934, 1071212]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 6 := by
  apply essentialLift (witnesses := s33Witnesses) (cut := s5Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s5StockWords) (by decide +kernel)
  · exact s5Stock
  · decide +kernel
def s34Mask : Nat := (18446744069414584320 * 18446744073709551616 + 18446744069414584320)
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [0, 1, 2, 3, 4, 6]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 8, s34Goal)
def s34Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s32Fact, s27Fact, s33Fact, s21Fact]
def s34Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s34Sample : (Nat × Nat) := (((((((19276960506280 * 18446744073709551616 + 10690461629025731233) * 18446744073709551616 + 16190716058322683106) * 18446744073709551616 + 7032587260419284037) * 18446744073709551616 + 7107085591844295577) * 18446744073709551616 + 5090848486452504883) * 18446744073709551616 + 11046949814247947382), 24)
def s34Witnesses := unpackWitnesses s34StockWords [17443, 279075, 545838, 805934, 1067573, 1333356]
def s34Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x119 0x483f 3 1 6 1 1 2
def s34Data : (Nat → Nat × Nat) := fun i => decodeNode 1 7 0x8fe i
def s34Tags := dagTraceTags s34Mask 24 (dagTagBases s34StockWords ((280 * 18446744073709551616 + 17222090581082574906) * 18446744073709551616 + 15271517513035397596) ((2329 * 18446744073709551616 + 3396602967335833919) * 18446744073709551616 + 15848119701166226942) 24) 7 s34Data
def s34States := dagTrace s34Mask s34StockWords 7 s34Data
def s34MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s34Moves := dagMoves s34MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Autos : DagMovesOK s34Mask s34Goal 128 s34Moves := dagMovesOfCheck (by decide +kernel)
def s34Check := dagCheckNode s34Mask s34Goal s34Chart (dagKnownCloses s34Goal s34Cuts) 2 s34States s34Moves s34Links s34Sample s34Tags
def s34RootAt (token : Nat) : Bool :=
  let s := rootState s34StockWords 7 token
  !dagAllowedRoot s34Witnesses s.2.1 || dagLocal s34Mask s34Goal s34Chart (dagKnownCloses s34Goal s34Cuts) s ||
  dagRef 2 s34States s34Moves s34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34RootBlock0 : treeBlock 0 64 s34RootAt = true := by decide +kernel
theorem s34Roots : dagCheckRoots s34Mask s34Goal s34Chart (dagKnownCloses s34Goal s34Cuts) s34Witnesses (dagRef 2 s34States s34Moves s34Links 0) s34StockWords 7 = true := s34RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block0 : treeBlock 0 2 s34Check = true := by decide +kernel
theorem s34Blocks : treeBlock 0 2 s34Check = true := s34Block0
theorem s34Known : Known s34Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s21Stock) s33Stock) s27Stock) s32Stock) s9Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34StockWords s34Goal 8 := by
  apply lowerDag _ _ _ _ s34Autos _ _ _ s34Known _ s34Roots s34Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s34StockWords; decide +kernel
  · decide +kernel
  · simp only [s34Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s35Mask : Nat := 0xffffffffffffffff
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 1, 2, 3, 4, 5]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 9, s35Goal)
def s35Witnesses := unpackWitnesses s35StockWords [1027, 262659, 536604, 796700, 1054748, 1317934]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35StockWords s35Goal 9 := by
  apply essentialLift (witnesses := s35Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s36Mask : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [1, 2, 3, 4, 5, 6]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 7, s36Goal)
def s36Witnesses := unpackWitnesses s36StockWords [515, 274973, 535069, 793117, 1059381, 1317453]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36StockWords s36Goal 7 := by
  apply essentialLift (witnesses := s36Witnesses) (cut := s4Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s4StockWords) (by decide +kernel)
  · exact s4Stock
  · decide +kernel
def s37Mask : Nat := (281470681808895 * 18446744073709551616 + 281470681808895)
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [0, 1, 2, 3, 5, 6]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 7, s37Goal)
def s37Witnesses := unpackWitnesses s37StockWords [1027, 262659, 545838, 805934, 1055790, 1317453]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37StockWords s37Goal 7 := by
  apply essentialLift (witnesses := s37Witnesses) (cut := s5Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s5StockWords) (by decide +kernel)
  · exact s5Stock
  · decide +kernel
def s38Mask : Nat := (4294967295 * 18446744073709551616 + 4294967295)
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [0, 1, 2, 3, 4, 6]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 7, s38Goal)
def s38Witnesses := unpackWitnesses s38StockWords [1027, 262659, 536604, 796700, 1054748, 1317453]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38StockWords s38Goal 7 := by
  apply essentialLift (witnesses := s38Witnesses) (cut := s10Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s10StockWords) (by decide +kernel)
  · exact s10Stock
  · decide +kernel
def s39Mask : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [2, 3, 4, 5, 6]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 6, s39Goal)
def s39Witnesses := unpackWitnesses s39StockWords [12829, 272925, 530973, 797237, 1055309]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39StockWords s39Goal 6 := by
  apply essentialLift (witnesses := s39Witnesses) (cut := s4Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s4StockWords) (by decide +kernel)
  · exact s4Stock
  · decide +kernel
def s40Mask : Nat := 0xffff000000000000
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [0, 1, 2, 3]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 5, s40Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40StockWords s40Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 12, 13, 2, 8, 9, 11, 16]) s4Stock (by decide +kernel)
def s41Mask : Nat := 0xffff0000ffff0000
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [0, 1, 2, 3, 5]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 6, s41Goal)
def s41Witnesses := unpackWitnesses s41StockWords [9235, 270867, 536604, 796700, 1059381]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41StockWords s41Goal 6 := by
  apply essentialLift (witnesses := s41Witnesses) (cut := s40Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s40StockWords) (by decide +kernel)
  · exact s40Stock
  · decide +kernel
def s42Mask : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [0, 1, 2, 3, 4, 5, 6]
def s42Cuts : List (Nat × List Nat × Nat × Nat) := [s12Fact, s23Fact, s24Fact, s31Fact, s34Fact, s26Fact, s35Fact, s36Fact, s37Fact, s38Fact, s15Fact, s25Fact, s27Fact, s33Fact, s28Fact, s39Fact, s14Fact, s41Fact, s7Fact, s17Fact, s20Fact, s16Fact, s40Fact, s4Fact, s9Fact, s8Fact, s5Fact, s32Fact, s29Fact, s13Fact, s0Fact, s2Fact, s19Fact]
def s42Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s42Sample : (Nat × Nat) := ((((((((((((((((((108157172669493402 * 18446744073709551616 + 943226510301702484) * 18446744073709551616 + 1587869193085178793) * 18446744073709551616 + 14129491940521911952) * 18446744073709551616 + 4040870185372372390) * 18446744073709551616 + 6007995580454210306) * 18446744073709551616 + 6999704228531086994) * 18446744073709551616 + 5450854671631133990) * 18446744073709551616 + 10595779847506913841) * 18446744073709551616 + 1911021334641030266) * 18446744073709551616 + 3246835355996961108) * 18446744073709551616 + 15585874790050058608) * 18446744073709551616 + 12172796750846993105) * 18446744073709551616 + 17359395763637552033) * 18446744073709551616 + 10572720101710566276) * 18446744073709551616 + 16596011677514344339) * 18446744073709551616 + 10342378801779838493) * 18446744073709551616 + 11404136060252613157), 64)
def s42Witnesses := unpackWitnesses s42StockWords [1027, 262659, 536604, 796700, 1054748, 1317934, 1579597]
def s42Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((170322946562 * 18446744073709551616 + 8827229680343452138) * 18446744073709551616 + 178596554014697481) * 18446744073709551616 + 16862174647664256936) * 18446744073709551616 + 714386216058789927) * 18446744073709551616 + 12108466369528372896) * 18446744073709551616 + 2857544864235159710) * 18446744073709551616 + 9270554322340051328) * 18446744073709551616 + 11412164989711417977) * 18446744073709551616 + 9267950806345836034) * 18446744073709551616 + 8755171811426568678) * 18446744073709551616 + 178315077964240905) * 18446744073709551616 + 16573943171996723096) * 18446744073709551616 + 713260311856963623) * 18446744073709551616 + 10955540466854108752) * 18446744073709551616 + 2851915338998153374) * 18446744073709551616 + 4622821914673576192) * 18446744073709551616 + 11403157756096807545) * 18446744073709551616 + 44543584984753154) * 18446744073709551616 + 8719142876968126948) * 18446744073709551616 + 178174339939012617) * 18446744073709551616 + 16429827434162956176) * 18446744073709551616 + 712697359756050471) * 18446744073709551616 + 10379077515523169856) * 18446744073709551616 + 2850789439024201886) * 18446744073709551616 + 4622821914673576192) * 18446744073709551616 + 11403157756096807545) * 18446744073709551616 + 44543584984753154) * 18446744073709551616 + 8719142876968126948) * 18446744073709551616 + 178174339939012617) * 18446744073709551616 + 16429827434162956176) * 18446744073709551616 + 712697359756050471) * 18446744073709551616 + 10379077515523169856) * 18446744073709551616 + 2850789439024201886) * 18446744073709551616 + 4622821914673576192) * 18446744073709551616 + 11403157756096807545) * 18446744073709551616 + 44543584984753154) * 18446744073709551616 + 8719142876968126948) * 18446744073709551616 + 178174339939012617) * 18446744073709551616 + 16429827434162956176) * 18446744073709551616 + 712697359756050471) * 18446744073709551616 + 10379077515523169840) * 18446744073709551616 + 7461349553249747358) * 18446744073709551616 + 2316970109333305472) * 18446744073709551616 + 11394150522482197112) * 18446744073709551616 + 9267880437333221638) * 18446744073709551616 + 8665099475280464353) * 18446744073709551616 + 177963232901170185) * 18446744073709551616 + 16213653827412305796) * 18446744073709551616 + 711852931604680743) * 18446744073709551616 + 9514383088520568336) * 18446744073709551616 + 2847411726418722974) * 18446744073709551616 + 1164044206663170112) * 18446744073709551616 + 11389646888763392632) * 18446744073709551616 + 44455898596892418) * 18446744073709551616 + 8629070540822022623) * 18446744073709551616 + 177822494875941897) * 18446744073709551616 + 16069538089578538876) * 18446744073709551616 + 711289979503767591) * 18446744073709551616 + 8937920137185500656) * 18446744073709551616 + 2845159918015021981) * 18446744073709551616 + 11576335758700738176) * 18446744073709551616 + 11349255091897371253) * 18446744073709551616 + 9267600060794392586) * 18446744073709551616 + 8305654420333410758) * 18446744073709551616 + 752385482862037033) * 18446744073709551616 + 13908927380809869040) * 18446744073709551616 + 3006727168829644966) * 18446744073709551616 + 15283444750145919792) * 18446744073709551616 + 2795620133134712987) * 18446744073709551616 + 3469684904965598274) * 18446744073709551616 + 11164606752063230568) * 18446744073709551616 + 14238642209617974302) * 18446744073709551616 + 7260252506377947539) * 18446744073709551616 + 172474449917266953) * 18446744073709551616 + 10451276113875314228) * 18446744073709551616 + 5298786647663984870) * 18446744073709551616 + 1155597760477567008) * 18446744073709551616 + 2740450827245224088) * 18446744073709551616 + 2316547895257620608) * 18446744073709551616 + 10961803292069268063) * 18446744073709551616 + 4798480837221381646) * 18446744073709551616 + 6737551481753831798) * 18446744073709551616 + 170433748551456777) * 18446744073709551616 + 8503461853305775576) * 18446744073709551616 + 681180836083998757) * 18446744073709551616 + 14414177436843415328) * 18446744073709551616 + 2722436360016003223) * 18446744073709551616 + 2316477526245006464) * 18446744073709551616 + 10889745406241014364) * 18446744073709551616 + 42502883486821638) * 18446744073709551616 + 6575421276690844013) * 18446744073709551616 + 169661888435956745) * 18446744073709551616 + 7710825024636069288) * 18446744073709551616 + 678357281600348197) * 18446744073709551616 + 12108325631503144608) * 18446744073709551616 + 2713429126401392790) * 18446744073709551616 + 11539814378593475200) * 18446744073709551616 + 10853716505605571162) * 18446744073709551616 + 9265752049579550978) * 18446744073709551616 + 6503363407773960553) * 18446744073709551616 + 169518951387472905) * 18446744073709551616 + 7566709557386290580) * 18446744073709551616 + 5287804685763616805) * 18446744073709551616 + 9802473826154616304) * 18446744073709551616 + 7312730181697159829) * 18446744073709551616 + 9251902273356714760) * 18446744073709551616 + 10718607967563287121) * 18446744073709551616 + 9409251233917126146) * 18446744073709551616 + 5872857054751230278) * 18446744073709551616 + 166986766444988473) * 18446744073709551616 + 4614586837519836384) * 18446744073709551616 + 1817204982627389604) * 18446744073709551616 + 14995073618776724224) * 18446744073709551616 + 2647018366451794322) * 18446744073709551616 + 10458664593894296064) * 18446744073709551616 + 10556477762500428361) * 18446744073709551616 + 9264573093542175490) * 18446744073709551616 + 5242350701728241954) * 18446744073709551616 + 164522751227625497) * 18446744073709551616 + 2306484855866713196) * 18446744073709551616 + 1809042178221125668) * 18446744073709551616 + 7784782045141569952) * 18446744073709551616 + 2623356790255288465) * 18446744073709551616 + 11539462533530404480) * 18446744073709551616 + 10493427161021153862) * 18446744073709551616 + 9264361986702514690) * 18446744073709551616 + 5080220496665512218) * 18446744073709551616 + 163959799390955529) * 18446744073709551616 + 1874137912952497256) * 18446744073709551616 + 655839196506853412) * 18446744073709551616 + 7208319093806502209) * 18446744073709551616 + 2616601365044330641) * 18446744073709551616 + 3486995613332423808) * 18446744073709551616 + 10457398209651212868) * 18446744073709551616 + 4652517637996744962) * 18446744073709551616 + 4918090291602524433) * 18446744073709551616 + 163326478277427225) * 18446744073709551616 + 1153559223780566068) * 18446744073709551616 + 652180007850917924) * 18446744073709551616 + 3461310992464515264) * 18446744073709551616 + 2606485819413938320) * 18446744073709551616 + 12692318067187925696) * 18446744073709551616 + 10425872908911575618) * 18446744073709551616 + 13875784121332599302) * 18446744073709551616 + 4756522901200447748) * 18446744073709551616 + 162273141582987272) * 18446744073709551616 + 18163647624692933576) * 18446744073709551616 + 1797501658038468643) * 18446744073709551616 + 13837573747483119312) * 18446744073709551616 + 16403315908392108686) * 18446744073709551616 + 8080465059761502274) * 18446744073709551616 + 10236720952270258743) * 18446744073709551616 + 9263289134138055938) * 18446744073709551616 + 3981337995682781404) * 18446744073709551616 + 159596920608878600) * 18446744073709551616 + 15853294113815274352) * 18446744073709551616 + 638110603374596195) * 18446744073709551616 + 6924520848749595937) * 18446744073709551616 + 2542291687723794573) * 18446744073709551616 + 2315773836118864961) * 18446744073709551616 + 10155796587226991153) * 18446744073709551616 + 9551114613589329410) * 18446744073709551616 + 3567005249410959558) * 18446744073709551616 + 158048802331367432) * 18446744073709551616 + 14268020997643838232) * 18446744073709551616 + 632195209325469731) * 18446744073709551616 + 1731851769446698080) * 18446744073709551616 + 2528780833074004108) * 18446744073709551616 + 4639561012268380099) * 18446744073709551616 + 10083598031556379183) * 18446744073709551616 + 13874447110092930818) * 18446744073709551616 + 3440903978806413503) * 18446744073709551616 + 157556219243068424) * 18446744073709551616 + 13763615915225654012) * 18446744073709551616 + 630224876972273698) * 18446744073709551616 + 18160975513483512816) * 18446744073709551616 + 2520899507889094795) * 18446744073709551616 + 17303669832805396416) * 18446744073709551616 + 10083598031556379183) * 18446744073709551616 + 13874447110026870022) * 18446744073709551616 + 3404875044347713723) * 18446744073709551616 + 445505119344323592) * 18446744073709551616 + 13475384439558120172) * 18446744073709551616 + 629098972770447394) * 18446744073709551616 + 17008049610813377456) * 18446744073709551616 + 2516395891081789579) * 18446744073709551616 + 12691966222124854976) * 18446744073709551616 + 10065583564327158318) * 18446744073709551616 + 13874376741080316674) * 18446744073709551616 + 3368846109889530043) * 18446744073709551616 + 157274743192611848) * 18446744073709551616 + 13475384439558120172) * 18446744073709551616 + 628821894766501922) * 18446744073709551616 + 16719818135141714832) * 18446744073709551616 + 2514144082678136971) * 18446744073709551616 + 10386110087407742147) * 18446744073709551616 + 10029554596045718059) * 18446744073709551616 + 14018246187367836678) * 18446744073709551616 + 3080896041552451752) * 18446744073709551616 + 444168107047686152) * 18446744073709551616 + 11818053454469800592) * 18446744073709551616 + 622625023609946146) * 18446744073709551616 + 10378725670460099136) * 18446744073709551616 + 2490500094439784586) * 18446744073709551616 + 3486503030260639936) * 18446744073709551616 + 9953063512888705576) * 18446744073709551616 + 9262250916324090370) * 18446744073709551616 + 2918484429158750369) * 18446744073709551616 + 155445148864644104) * 18446744073709551616 + 11601879847719150212) * 18446744073709551616 + 621780594401607714) * 18446744073709551616 + 9225799767789963760) * 18446744073709551616 + 7096556591858040969) * 18446744073709551616 + 17303529094780168128) * 18446744073709551616 + 9939482293722354213) * 18446744073709551616 + 14161973796118501122) * 18446744073709551616 + 2720325289637578903) * 18446744073709551616 + 154741457417289768) * 18446744073709551616 + 10305963836533973508) * 18446744073709551616 + 10987404435281903841) * 18446744073709551616 + 15575822568702117632) * 18446744073709551616 + 2431953075944816775) * 18446744073709551616 + 9499816702909377) * 18446744073709551616 + 9723308636237335064) * 18446744073709551616 + 14377214463693054214) * 18446744073709551616 + 1712078007108634713) * 18446744073709551616 + 1591530460450742280) * 18446744073709551616 + 6341655146201637188) * 18446744073709551616 + 6363870033399316513) * 18446744073709551616 + 4614024705760855248) * 18446744073709551616 + 11615918465735671940) * 18446744073709551616 + 11592590931894866560) * 18446744073709551616 + 9552241617038541330) * 18446744073709551616 + 4648999187366037762) * 18446744073709551616 + 1315196845758351433) * 18446744073709551616 + 149252675226114072) * 18446744073709551616 + 4973681807272714516) * 18446744073709551616 + 595884798816571425) * 18446744073709551616 + 592295927633445920) * 18446744073709551616 + 2375728217686147715) * 18446744073709551616 + 9232616903309397249) * 18446744073709551616 + 9448728799214699020) * 18446744073709551616 + 9260280583970894338) * 18446744073709551616 + 900864099486013489) * 18446744073709551616 + 147563818923375624) * 18446744073709551616 + 3316350822184394936) * 18446744073709551616 + 587748381632393312) * 18446744073709551616 + 10675822525017063968) * 18446744073709551616 + 6954710246158189185) * 18446744073709551616 + 10457459662008747267) * 18446744073709551616 + 9295746565254676996) * 18446744073709551616 + 36310410508898306) * 18446744073709551616 + 288372213692762127) * 18446744073709551616 + 433401649174689816) * 18446744073709551616 + 1009372846353293356) * 18446744073709551616 + 2884848040038916256) * 18446744073709551616 + 880454869604073329) * 18446744073709551616 + 16121910218223960702) * 18446744073709551616 + 10421202440543664066) * 18446744073709551616 + 9057054840644372981) * 18446744073709551616 + 4791039039127408389) * 18446744073709551616 + 17475510618007840690) * 18446744073709551616 + 2732492530919580727) * 18446744073709551616 + 12036407950849416812) * 18446744073709551616 + 7465008732359397854) * 18446744073709551616 + 1745007476220720835) * 18446744073709551616 + 11349290267679540597) * 18446744073709551616 + 4709969813526925570) * 18446744073709551616 + 8363427449752193485) * 18446744073709551616 + 14155746688125842177) * 18446744073709551616 + 14682986925440919330) * 18446744073709551616 + 1568675923192717415) * 18446744073709551616 + 364158003882089428) * 18446744073709551616 + 3958687960151245019) * 18446744073709551616 + 8959592624806128992) * 18446744073709551616 + 6575368474161383019) * 18446744073709551616 + 11716923837359172610) * 18446744073709551616 + 7692458948030892455) * 18446744073709551616 + 14513308683578282261) * 18446744073709551616 + 11658245280792335993) * 18446744073709551616 + 2133659930691483686) * 18446744073709551616 + 7784923315742742936) * 18446744073709551616 + 2764684150545154137) * 18446744073709551616 + 6068126683855348833) * 18446744073709551616 + 15643260203415079011) * 18446744073709551616 + 16147890205486844426) * 18446744073709551616 + 7097699936109398406) * 18446744073709551616 + 14006652617595687957) * 18446744073709551616 + 9441901914600015336) * 18446744073709551616 + 3564192682594456853) * 18446744073709551616 + 12617231328526603836) * 18446744073709551616 + 15386303339802615957) * 18446744073709551616 + 14998518436207023776) * 18446744073709551616 + 15392236313370887253) * 18446744073709551616 + 3626884331125952518) * 18446744073709551616 + 6030694731790622028) * 18446744073709551616 + 9318636836128891393) * 18446744073709551616 + 5135600904221791503) * 18446744073709551616 + 1531933404060458005) * 18446744073709551616 + 150095188342100968) * 18446744073709551616 + 355275552234324115) * 18446744073709551616 + 10129968891573652881) * 18446744073709551616 + 15232305152837059404) * 18446744073709551616 + 15083443784120349056) * 18446744073709551616 + 5459087240984199470) * 18446744073709551616 + 9316629670134067713) * 18446744073709551616 + 3064781394854565020) * 18446744073709551616 + 1812279151471772740) * 18446744073709551616 + 10094009918104343000) * 18446744073709551616 + 9544817675906490513) * 18446744073709551616 + 12106918251201316162) * 18446744073709551616 + 10470873875566676292) * 18446744073709551616 + 5805434744358112768) * 18446744073709551616 + 4863906151889569036) * 18446744073709551616 + 9602536768895459357) * 18446744073709551616 + 558800057510925332) * 18446744073709551616 + 1802708966284736532) * 18446744073709551616 + 583499285647249388) * 18446744073709551616 + 285161625277640719) * 18446744073709551616 + 14700852135516913168) * 18446744073709551616 + 14953080915012043069) * 18446744073709551616 + 12722480260097045635) * 18446744073709551616 + 4395670741418181875) * 18446744073709551616 + 13852106597591139584) * 18446744073709551616 + 17383960808551879607) * 18446744073709551616 + 3525546905286131763) * 18446744073709551616 + 11618412713079787064) * 18446744073709551616 + 2561154975832482061) * 18446744073709551616 + 15619456596395046688) * 18446744073709551616 + 5595867002944684085) * 18446744073709551616 + 9443283585080545739) * 18446744073709551616 + 3747501747974910155) * 18446744073709551616 + 518670750384859144) * 18446744073709551616 + 14467024492301652765) * 18446744073709551616 + 1208659257512946994) * 18446744073709551616 + 17590138535484328705) * 18446744073709551616 + 8263068105348584266) * 18446744073709551616 + 5220379214452762228) * 18446744073709551616 + 9909153202376573988) * 18446744073709551616 + 2596585160423803341) * 18446744073709551616 + 2450460039825462404) * 18446744073709551616 + 441391829251907636) * 18446744073709551616 + 8327748921262444937) * 18446744073709551616 + 6368099866501285041) * 18446744073709551616 + 5216380369918821484) * 18446744073709551616 + 11602499965801100611) * 18446744073709551616 + 8403933921520454085) * 18446744073709551616 + 163449479563155715) * 18446744073709551616 + 4089388858199244801) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((20317736 * 18446744073709551616 + 11159929005896902320) * 18446744073709551616 + 149570043664962564) * 18446744073709551616 + 15513320080900437388) * 18446744073709551616 + 8690434680540143653) * 18446744073709551616 + 16937494494965246003) * 18446744073709551616 + 7265593186696581423) * 18446744073709551616 + 1321962909387694864) * 18446744073709551616 + 2560513074769865074) * 18446744073709551616 + 3550129541876744225) * 18446744073709551616 + 3316382755755412756) * 18446744073709551616 + 11575863248803644425) * 18446744073709551616 + 7809809493115689624) * 18446744073709551616 + 9301769589327142475) * 18446744073709551616 + 4722625401674976452) * 18446744073709551616 + 626054519848075819) * 18446744073709551616 + 10110920442922021456) * 18446744073709551616 + 4999428942822970176) * 18446744073709551616 + 795340552524673282) * 18446744073709551616 + 3029885900013210211) * 18446744073709551616 + 1462265871846130961) * 18446744073709551616 + 4900207352852270872) * 18446744073709551616 + 11697986237263915157) * 18446744073709551616 + 14276486485521091147) * 18446744073709551616 + 1347917729682769101) * 18446744073709551616 + 5326179618073021504) * 18446744073709551616 + 9899778725839677018) * 18446744073709551616 + 5409729578096013636) * 18446744073709551616 + 5332334967832785176) * 18446744073709551616 + 8978358280051267109) * 18446744073709551616 + 5820076939780134549) * 18446744073709551616 + 4956855988893061426) * 18446744073709551616 + 1761075031884600080) * 18446744073709551616 + 2468189281664379276) * 18446744073709551616 + 240033288819051601) * 18446744073709551616 + 1279040540424030833) * 18446744073709551616 + 9954652866752282889) * 18446744073709551616 + 9827932746658501388) * 18446744073709551616 + 5841520631633813572) * 18446744073709551616 + 4722629019346047074) * 18446744073709551616 + 9837551005711008289) * 18446744073709551616 + 887543732874004780) * 18446744073709551616 + 4905282170409128192) * 18446744073709551616 + 14125892495951993258) * 18446744073709551616 + 2273281039032424390) * 18446744073709551616 + 3839867407923987730) * 18446744073709551616 + 8756977305806740833) * 18446744073709551616 + 13987376361116563591) * 18446744073709551616 + 2335313676580866) * 18446744073709551616 + 1368402184895644726) * 18446744073709551616 + 18682013346060456) * 18446744073709551616 + 10875992206890639786) * 18446744073709551616 + 5409654834930066692) * 18446744073709551616 + 11347419706793471762) * 18446744073709551616 + 10418905270483691045) * 18446744073709551616 + 13588506359204768964) * 18446744073709551616 + 16443540550674633005) * 18446744073709551616 + 1333231555690837542) * 18446744073709551616 + 2719211082301868132) * 18446744073709551616 + 7062970855992245521) * 18446744073709551616 + 3249519301022468724) * 18446744073709551616 + 10999200186374842024) * 18446744073709551616 + 7075512022510737420) * 18446744073709551616 + 5849070428250720331) * 18446744073709551616 + 440263666161595689) * 18446744073709551616 + 675245569972748823) * 18446744073709551616 + 887538561599244604) * 18446744073709551616 + 5392957360258814617) * 18446744073709551616 + 2758831236732039658) * 18446744073709551616 + 6095763981067654400) * 18446744073709551616 + 3767918760082215698) * 18446744073709551616 + 10460464783194105185) * 18446744073709551616 + 14002295032960407685) * 18446744073709551616 + 9445255889128068053) * 18446744073709551616 + 1334730739876693153) * 18446744073709551616 + 8800684793370692672) * 18446744073709551616 + 10658978298381607250) * 18446744073709551616 + 5409520142051873476) * 18446744073709551616 + 11313686913603413702) * 18446744073709551616 + 10417741093793801252) * 18446744073709551616 + 15784573986851598994) * 18446744073709551616 + 14166207465376272677) * 18446744073709551616 + 13875751806472639640) * 18446744073709551616 + 11860875110529534176) * 18446744073709551616 + 37318946714163489) * 18446744073709551616 + 2655013346117437713) * 18446744073709551616 + 9954221883974746377) * 18446744073709551616 + 2464388806395185024) * 18446744073709551616 + 17375463783744607304) * 18446744073709551616 + 8291165846878951620) * 18446744073709551616 + 637313517635043893) * 18446744073709551616 + 10110898974929797908) * 18446744073709551616 + 5234473748702695924) * 18446744073709551616 + 7361364699982416458) * 18446744073709551616 + 5018405412556804166) * 18446744073709551616 + 2326040593878271250) * 18446744073709551616 + 4036572283635272754) * 18446744073709551616 + 1316666347368646801) * 18446744073709551616 + 3186376277617809999) * 18446744073709551616 + 1298276430948631682) * 18446744073709551616 + 5323888133834670200) * 18446744073709551616 + 10443641138636923947) * 18446744073709551616 + 15065122975177438276) * 18446744073709551616 + 9395003880977276952) * 18446744073709551616 + 8110964530460430371) * 18446744073709551616 + 4090695610624701445) * 18446744073709551616 + 9547069231751311646) * 18446744073709551616 + 482042279902041630) * 18446744073709551616 + 2585927180855314680) * 18446744073709551616 + 14088520783013543969) * 18446744073709551616 + 2220943734183315041) * 18446744073709551616 + 9954029168794559112) * 18446744073709551616 + 14555779643119645196) * 18446744073709551616 + 5845206606832814407) * 18446744073709551616 + 8400940744198705257) * 18446744073709551616 + 641257740471730746) * 18446744073709551616 + 9277728724337190432) * 18446744073709551616 + 4882335356417085892) * 18446744073709551616 + 687045457190387938) * 18446744073709551616 + 4045641059066741967) * 18446744073709551616 + 5208051934695149329) * 18446744073709551616 + 13108017882363883009) * 18446744073709551616 + 16300423782480769165) * 18446744073709551616 + 8017610915876916177) * 18446744073709551616 + 1270445041780900966) * 18446744073709551616 + 3630519832414850200) * 18446744073709551616 + 10116857478178939690) * 18446744073709551616 + 5931681774618161476) * 18446744073709551616 + 7068577947520669766) * 18446744073709551616 + 7533339463970694178) * 18446744073709551616 + 16416272574457604754) * 18446744073709551616 + 14150338935138107662) * 18446744073709551616 + 11423528378536685589) * 18446744073709551616 + 2514297292814059702) * 18446744073709551616 + 14187560596942723201) * 18446744073709551616 + 1700294174978360788) * 18446744073709551616 + 11538999681941129736) * 18446744073709551616 + 9292127068163283224) * 18446744073709551616 + 9301873458563466309) * 18446744073709551616 + 10819654850930874662) * 18446744073709551616 + 2917930980035136024) * 18446744073709551616 + 10110870611536048720) * 18446744073709551616 + 5001144177108488533) * 18446744073709551616 + 9730163964730605706) * 18446744073709551616 + 3040177190234260736) * 18446744073709551616 + 4414975297080267281) * 18446744073709551616 + 5298212980189843505) * 18446744073709551616 + 9955093181341509764) * 18446744073709551616 + 16158146649433207761) * 18446744073709551616 + 1240045742386660429) * 18446744073709551616 + 8809645211439537800) * 18446744073709551616 + 9902351546809131601) * 18446744073709551616 + 10543248642596168196) * 18446744073709551616 + 3249525404516552984) * 18446744073709551616 + 10991259518531578914) * 18446744073709551616 + 2994631044202268308) * 18446744073709551616 + 10681774576902133003) * 18446744073709551616 + 443754372967700394) * 18446744073709551616 + 2451036891316357248) * 18446744073709551616 + 17601262934114113749) * 18446744073709551616 + 778067787083695041) * 18446744073709551616 + 11826975787425801608) * 18446744073709551616 + 8571550934908411137) * 18446744073709551616 + 2670155812699916355) * 18446744073709551616 + 9558364346536483113) * 18446744073709551616 + 9829937710446561813) * 18446744073709551616 + 3522111083249028169) * 18446744073709551616 + 4798053383754895566) * 18446744073709551616 + 5334624758898844098) * 18446744073709551616 + 1775835575623910886) * 18446744073709551616 + 5206978811314933520) * 18446744073709551616 + 12765884525016525434) * 18446744073709551616 + 2455782177397309573) * 18446744073709551616 + 1101203177629365202) * 18446744073709551616 + 1195116948170703907) * 18446744073709551616 + 5353109406949577304) * 18446744073709551616 + 9503461913584214300) * 18446744073709551616 + 10741236332920882500) * 18446744073709551616 + 2412313187922806750) * 18446744073709551616 + 10413170234849495072) * 18446744073709551616 + 15623849521296456388) * 18446744073709551616 + 14130609813310198021) * 18446744073709551616 + 9239278823177015700) * 18446744073709551616 + 2367501492759898162) * 18446744073709551616 + 10575604737809035489) * 18446744073709551616 + 401544406671049031) * 18446744073709551616 + 11826620627983919366) * 18446744073709551616 + 18172378479058879421) * 18446744073709551616 + 1187894841343689783) * 18446744073709551616 + 15208672953006682308) * 18446744073709551616 + 586087878247358978) * 18446744073709551616 + 14501726341390438992) * 18446744073709551616 + 4013998175852761065) * 18446744073709551616 + 9982013293452728481) * 18446744073709551616 + 10844989711729186656) * 18446744073709551616 + 2674768760473899279) * 18446744073709551616 + 16540216615510440241) * 18446744073709551616 + 85018983635379330) * 18446744073709551616 + 8515648906576264) * 18446744073709551616 + 551799286014231017) * 18446744073709551616 + 18501587395282472) * 18446744073709551616 + 8955769877065277050) * 18446744073709551616 + 5498540163960800209) * 18446744073709551616 + 16645376816918621074) * 18446744073709551616 + 6372216529728245787) * 18446744073709551616 + 11639571019867772979) * 18446744073709551616 + 15124240531499548792) * 18446744073709551616 + 14278783879129998096) * 18446744073709551616 + 1984266676700612320) * 18446744073709551616 + 7062172087087235333) * 18446744073709551616 + 180199217837916305) * 18446744073709551616 + 11826016181103724294) * 18446744073709551616 + 16024371983624045568) * 18446744073709551616 + 8708715212806965533) * 18446744073709551616 + 15208691366697637891) * 18446744073709551616 + 14406721173095850422) * 18446744073709551616 + 11867176936559044139) * 18446744073709551616 + 2716533206089732108) * 18446744073709551616 + 7577317379777233146) * 18446744073709551616 + 128705441856777609) * 18446744073709551616 + 3184787268326494153) * 18446744073709551616 + 16772923113113508657) * 18446744073709551616 + 144397388277891200) * 18446744073709551616 + 2542596044271342155) * 18446744073709551616 + 911074179789489001) * 18446744073709551616 + 3531385113452873256) * 18446744073709551616 + 7856859529920651256) * 18446744073709551616 + 14503658305161695939) * 18446744073709551616 + 18316774294057713472) * 18446744073709551616 + 2050632359726061074) * 18446744073709551616 + 13945413788473227268) * 18446744073709551616 + 14121882506950639732) * 18446744073709551616 + 14278802197771437986) * 18446744073709551616 + 2284190944209577672) * 18446744073709551616 + 7062409587365547132) * 18446744073709551616 + 10792359986761842598) * 18446744073709551616 + 3035323138616354086) * 18446744073709551616 + 14281270630139139073) * 18446744073709551616 + 2626794922258808886) * 18446744073709551616 + 2416760092990885257) * 18446744073709551616 + 9710431506473198075) * 18446744073709551616 + 14501853439673099829) * 18446744073709551616 + 3891972203491805916) * 18446744073709551616 + 7486372577906399400) * 18446744073709551616 + 16648770972800810671) * 18446744073709551616 + 4917726451959795215) * 18446744073709551616 + 3829791914757168410) * 18446744073709551616 + 697930746727267936) * 18446744073709551616 + 13850023920693131268) * 18446744073709551616 + 14507221552086418417) * 18446744073709551616 + 10556991943432986248) * 18446744073709551616 + 8335109848271953354) * 18446744073709551616 + 5407930391544333363) * 18446744073709551616 + 17078099875949483264) * 18446744073709551616 + 1313221539107277326) * 18446744073709551616 + 6341648480440072753) * 18446744073709551616 + 4789015911581361266) * 18446744073709551616 + 9228013390179713808) * 18446744073709551616 + 2245275617239140310) * 18446744073709551616 + 325361303687567652) * 18446744073709551616 + 18017884497778849201) * 18446744073709551616 + 9952726507226137188) * 18446744073709551616 + 11817605710403990205) * 18446744073709551616 + 1213311357372535870) * 18446744073709551616 + 4615942331052156100) * 18446744073709551616 + 256196396432624044) * 18446744073709551616 + 887333921437181472) * 18446744073709551616 + 3630363733568276244) * 18446744073709551616 + 7099551190152904769) * 18446744073709551616 + 12289286308489231392) * 18446744073709551616 + 4403447329846298631) * 18446744073709551616 + 604194558776033536) * 18446744073709551616 + 4750916217350144122) * 18446744073709551616 + 9460123216486502597) * 18446744073709551616 + 502152491231888350) * 18446744073709551616 + 7044096612785504294) * 18446744073709551616 + 5332271973865365235) * 18446744073709551616 + 15136441287191847427) * 18446744073709551616 + 15211445256807577438) * 18446744073709551616 + 9834608384459184414) * 18446744073709551616 + 15677680564274967138) * 18446744073709551616 + 1429946766006713555) * 18446744073709551616 + 14278797584154578957) * 18446744073709551616 + 10633003982563386230) * 18446744073709551616 + 37106947658988816) * 18446744073709551616 + 15243629524291960096) * 18446744073709551616 + 1089457702282512807) * 18446744073709551616 + 9971905590928203660) * 18446744073709551616 + 15307319691882542140) * 18446744073709551616 + 17411085899827438593) * 18446744073709551616 + 546840749861349797) * 18446744073709551616 + 10989046451370656532) * 18446744073709551616 + 4386513864285687593) * 18446744073709551616 + 3100493274847254857) * 18446744073709551616 + 11892969704485172960) * 18446744073709551616 + 593563784963474694) * 18446744073709551616 + 15564729656422942233) * 18446744073709551616 + 5306379802712756790) * 18446744073709551616 + 11531533598735618642) * 18446744073709551616 + 5683865467109987143) * 18446744073709551616 + 1774798686834655270) * 18446744073709551616 + 5305250373685222984) * 18446744073709551616 + 14577334380258525315) * 18446744073709551616 + 10534493072320916614) * 18446744073709551616 + 2916362543950726942) * 18446744073709551616 + 3627103138299218164) * 18446744073709551616 + 4882853906333652205) * 18446744073709551616 + 15156996625573548036) * 18446744073709551616 + 2162385393487054716) * 18446744073709551616 + 17601119897059534020) * 18446744073709551616 + 17118842261592226759) * 18446744073709551616 + 12257147041541048227) * 18446744073709551616 + 6801002463631628556) * 18446744073709551616 + 8714147143896083499) * 18446744073709551616 + 1377694054775443557) * 18446744073709551616 + 5143728578601583069) * 18446744073709551616 + 13623651211620263491) * 18446744073709551616 + 4292804118835629044) * 18446744073709551616 + 7522381583715342504) * 18446744073709551616 + 15459820476418766211) * 18446744073709551616 + 1457906402629095502) * 18446744073709551616 + 15908585804063290905) * 18446744073709551616 + 12165784247122405429) * 18446744073709551616 + 4614003072352232401) * 18446744073709551616 + 1066230662014469042) * 18446744073709551616 + 10556957308075610712) * 18446744073709551616 + 3811769571445185650) * 18446744073709551616 + 5822297959793321010) * 18446744073709551616 + 7940225631743404428) * 18446744073709551616 + 4644657259272572828) * 18446744073709551616 + 7029359190359892020) * 18446744073709551616 + 10602346435515797739) * 18446744073709551616 + 14729699219593683354) * 18446744073709551616 + 10169344623280399988) * 18446744073709551616 + 10575288868310980736) * 18446744073709551616 + 16951606676941976468) * 18446744073709551616 + 10815695289369019748) * 18446744073709551616 + 10403897477483844620) * 18446744073709551616 + 12459567078168348986) * 18446744073709551616 + 11533043277255574626) * 18446744073709551616 + 9733514729723373979) * 18446744073709551616 + 10988992025947538196) * 18446744073709551616 + 4222450231793487401) * 18446744073709551616 + 2901681771670608168) * 18446744073709551616 + 14955417424250565842) * 18446744073709551616 + 5781029425410886411) * 18446744073709551616 + 16197271755996395569) * 18446744073709551616 + 82063497357186099) * 18446744073709551616 + 11531530830770659525) * 18446744073709551616 + 1047098609465590447) * 18446744073709551616 + 83541993542140050) * 18446744073709551616 + 3683953540417752256) * 18446744073709551616 + 14199442704987112787) * 18446744073709551616 + 11628938346346097670) * 18446744073709551616 + 7226204909131012380) * 18446744073709551616 + 17870862152154689219) * 18446744073709551616 + 15244229273541485669) * 18446744073709551616 + 14278718418931246622) * 18446744073709551616 + 11271117912773134140) * 18446744073709551616 + 10706054985987162356) * 18446744073709551616 + 7277835085753956534) * 18446744073709551616 + 2025556395298677383) * 18446744073709551616 + 3802326272395299504) * 18446744073709551616 + 17646326479944502328) * 18446744073709551616 + 6927816676940345930) * 18446744073709551616 + 519871378198014412) * 18446744073709551616 + 12776962936467032364) * 18446744073709551616 + 3084986139535347294) * 18446744073709551616 + 5334281711261147817) * 18446744073709551616 + 14389248083912979049) * 18446744073709551616 + 5492461447691112262) * 18446744073709551616 + 4611975339336503394) * 18446744073709551616 + 4739951681488593009) * 18446744073709551616 + 12629281678764563214) * 18446744073709551616 + 693668859465683702) * 18446744073709551616 + 1848947052501958786) * 18446744073709551616 + 8151573842476145723) * 18446744073709551616 + 15064005886899569619) * 18446744073709551616 + 9539118065368207622) * 18446744073709551616 + 2906405272089003036) * 18446744073709551616 + 1211264032771080755) * 18446744073709551616 + 15099752204438872162) * 18446744073709551616 + 13839685153745016738) * 18446744073709551616 + 1304008756044605182) * 18446744073709551616 + 37005688567184656) * 18446744073709551616 + 15661455081462117350) * 18446744073709551616 + 2024651235233678342) * 18446744073709551616 + 18159678584932382397) * 18446744073709551616 + 1214028591682831156) * 18446744073709551616 + 15429220323749066119) * 18446744073709551616 + 425700334677129571) * 18446744073709551616 + 1791494821530584609) * 18446744073709551616 + 1770776790530313712) * 18446744073709551616 + 497355297111106025) * 18446744073709551616 + 13416470511788650313) * 18446744073709551616 + 5274775737571267148) * 18446744073709551616 + 8964312873245571218) * 18446744073709551616 + 9348273486279116910) * 18446744073709551616 + 14715571313542087250) * 18446744073709551616 + 5562270611055776571) * 18446744073709551616 + 5287676269263619682) * 18446744073709551616 + 3522681561485417379) * 18446744073709551616 + 15244066715517240659) * 18446744073709551616 + 5792202677994966680) * 18446744073709551616 + 8096986425830088332) * 18446744073709551616 + 3569117857514447364) * 18446744073709551616 + 11776914750934378715) * 18446744073709551616 + 11424064004309780004) * 18446744073709551616 + 11160782775777748614) * 18446744073709551616 + 14092670750995061004) * 18446744073709551616 + 14379006629498006195) * 18446744073709551616 + 1842545678443922438) * 18446744073709551616 + 15565728299905299712) * 18446744073709551616 + 18219946085500072758) * 18446744073709551616 + 8074843287473460810) * 18446744073709551616 + 2794805740244203953) * 18446744073709551616 + 4408136035849736004) * 18446744073709551616 + 3847804276383403273) * 18446744073709551616 + 9729673588435393145) * 18446744073709551616 + 10271915512250654051) * 18446744073709551616 + 4551628054362899782) * 18446744073709551616 + 1180654197634456930) * 18446744073709551616 + 4732774000647508075) * 18446744073709551616 + 4848433074890525844) * 18446744073709551616 + 964308147587269462) * 18446744073709551616 + 7109390168327803524) * 18446744073709551616 + 7550634648768223456) * 18446744073709551616 + 15153029881589412163) * 18446744073709551616 + 6022018215623316574) * 18446744073709551616 + 10406143324532807962) * 18446744073709551616 + 8759234336166969905) * 18446744073709551616 + 4849693459285354706) * 18446744073709551616 + 16035182249820591649) * 18446744073709551616 + 1874357319469999758) * 18446744073709551616 + 10719488823083050160) * 18446744073709551616 + 13440564630055622657) * 18446744073709551616 + 9951306544921307270) * 18446744073709551616 + 9567126931519938608) * 18446744073709551616 + 17918218052041056307) * 18446744073709551616 + 17303139778313385448) * 18446744073709551616 + 9689710322606274973) * 18446744073709551616 + 3523167687748740675) * 18446744073709551616 + 3581240864129534884) * 18446744073709551616 + 14295690076846174465) * 18446744073709551616 + 11241280222729758400) * 18446744073709551616 + 2248212700250243596) * 18446744073709551616 + 14727479390984417841) * 18446744073709551616 + 111759810265229414) * 18446744073709551616 + 11756984452651730962) * 18446744073709551616 + 5254575992129798936) * 18446744073709551616 + 164694747763166272) * 18446744073709551616 + 7125606258405153187) * 18446744073709551616 + 1318654773408613251) * 18446744073709551616 + 3551837727058349010) * 18446744073709551616 + 6369708664306608153) * 18446744073709551616 + 165235572783588914) * 18446744073709551616 + 11757907011796292811) * 18446744073709551616 + 6382274037899465504) * 18446744073709551616 + 11022991134604559908) * 18446744073709551616 + 135964509479520608) * 18446744073709551616 + 14619986645723984487) * 18446744073709551616 + 11860532882235270534) * 18446744073709551616 + 3775373517835553932) * 18446744073709551616 + 17925529745064399922) * 18446744073709551616 + 11541205529914024523) * 18446744073709551616 + 2760465791906283916) * 18446744073709551616 + 10188423589483642910) * 18446744073709551616 + 3632478663013010544) * 18446744073709551616 + 14124528892128461041) * 18446744073709551616 + 10520638290684175439) * 18446744073709551616 + 4913907225190830920) * 18446744073709551616 + 14754925057505693209) * 18446744073709551616 + 5877405737090850915) * 18446744073709551616 + 17243493419198245653) * 18446744073709551616 + 5508334616471372338) * 18446744073709551616 + 3531255371420698236) * 18446744073709551616 + 5981679914259716307) * 18446744073709551616 + 15063526499815572627) * 18446744073709551616 + 1684840508295267730) * 18446744073709551616 + 8818797027614886423) * 18446744073709551616 + 4615143724815886117) * 18446744073709551616 + 221373925378822340) * 18446744073709551616 + 1777340670419199516) * 18446744073709551616 + 1759091663206351968) * 18446744073709551616 + 36885842333351184) * 18446744073709551616 + 14000636126999420673) * 18446744073709551616 + 9950741938165352197) * 18446744073709551616 + 16744949551817365388) * 18446744073709551616 + 5817742694927042607) * 18446744073709551616 + 11969468414143751559) * 18446744073709551616 + 424572026365714819) * 18446744073709551616 + 9257360795583360056) * 18446744073709551616 + 3487088037115612100) * 18446744073709551616 + 7099302505379266625) * 18446744073709551616 + 9273229121647829103) * 18446744073709551616 + 4913469157842555531) * 18446744073709551616 + 17403885884563193673) * 18446744073709551616 + 7024363095347057246) * 18446744073709551616 + 221853134573623298) * 18446744073709551616 + 861748860987671291) * 18446744073709551616 + 10556856702760540272) * 18446744073709551616 + 5550195262562670457) * 18446744073709551616 + 9803083384226066754) * 18446744073709551616 + 17870856698009533842) * 18446744073709551616 + 6367716349179406359) * 18446744073709551616 + 11228190518658065045) * 18446744073709551616 + 5976357972604137657) * 18446744073709551616 + 14295654098352890662) * 18446744073709551616 + 10469048391779567064) * 18446744073709551616 + 10575059065961942184) * 18446744073709551616 + 13460204152924480113) * 18446744073709551616 + 9950545103027700677) * 18446744073709551616 + 15303796846403612288) * 18446744073709551616 + 8699356169680339234) * 18446744073709551616 + 5985309059502028362) * 18446744073709551616 + 421355133413271925) * 18446744073709551616 + 3527649297142965826) * 18446744073709551616 + 2468834711981689404) * 18446744073709551616 + 7369492289907333729) * 18446744073709551616 + 8326118569362349228) * 18446744073709551616 + 6137920439350660619) * 18446744073709551616 + 6917816843633828632) * 18446744073709551616 + 11632939093471830107) * 18446744073709551616 + 17240955740061362959) * 18446744073709551616 + 5436274683817435866) * 18446744073709551616 + 3531122275081669696) * 18446744073709551616 + 6558157078975354523) * 18446744073709551616 + 15135262610708783618) * 18446744073709551616 + 12112863374808757662) * 18446744073709551616 + 10401601259039821845) * 18446744073709551616 + 4092725860439010819) * 18446744073709551616 + 14034369418813776053) * 18446744073709551616 + 11423480150548586913) * 18446744073709551616 + 10815611145226880400) * 18446744073709551616 + 3752294646234025040) * 18446744073709551616 + 9727793175720111398) * 18446744073709551616 + 2023955500005352068) * 18446744073709551616 + 3891253909961926576) * 18446744073709551616 + 16191439645524245804) * 18446744073709551616 + 14058151548115688550) * 18446744073709551616 + 16537271994027157773) * 18446744073709551616 + 9203567983930440) * 18446744073709551616 + 3208284865351650074) * 18446744073709551616 + 5333822115387040337) * 18446744073709551616 + 7039443635401414700) * 18446744073709551616 + 4335843943233621002) * 18446744073709551616 + 16882312135862039162) * 18446744073709551616 + 2402147792434528835) * 18446744073709551616 + 441397575377234117) * 18446744073709551616 + 790384232026407612) * 18446744073709551616 + 7107064496953140384) * 18446744073709551616 + 6264319250264102234) * 18446744073709551616 + 5407306686026113538) * 18446744073709551616 + 11752821965821355590) * 18446744073709551616 + 10687432423442057749) * 18446744073709551616 + 14417512119497223973) * 18446744073709551616 + 195451872827987114) * 18446744073709551616 + 10106150969443754028) * 18446744073709551616 + 10729850345087026438) * 18446744073709551616 + 36790083216051408) * 18446744073709551616 + 11907684895946976041) * 18446744073709551616 + 2888368465971062148) * 18446744073709551616 + 3054006388266716685) * 18446744073709551616 + 3505215050344507940) * 18446744073709551616 + 7028453811539328010) * 18446744073709551616 + 9609613440754794838) * 18446744073709551616 + 5278406636024974421) * 18446744073709551616 + 3068671053854673536) * 18446744073709551616 + 7612550345370638929) * 18446744073709551616 + 5299901835987669059) * 18446744073709551616 + 1452727702741357578) * 18446744073709551616 + 11378491022481989378) * 18446744073709551616 + 7584202650212667476) * 18446744073709551616 + 12850223605465029585) * 18446744073709551616 + 759290454582985376) * 18446744073709551616 + 3531191049114666536) * 18446744073709551616 + 5881734272372708595) * 18446744073709551616 + 1011749885876671170) * 18446744073709551616 + 11175859698560435776) * 18446744073709551616 + 1315684444947983380) * 18446744073709551616 + 14686531270553641521) * 18446744073709551616 + 4798304964290080933) * 18446744073709551616 + 10554839563323917462) * 18446744073709551616 + 1484152725167285280) * 18446744073709551616 + 36751289459671392) * 18446744073709551616 + 11802879375158028512) * 18446744073709551616 + 1086607853972769285) * 18446744073709551616 + 1654020125279995056) * 18446744073709551616 + 16186513480843528232) * 18446744073709551616 + 8190944019024057930) * 18446744073709551616 + 362808336512624931) * 18446744073709551616 + 3521991432838587189) * 18446744073709551616 + 1909959535486978556) * 18446744073709551616 + 649921336373477617) * 18446744073709551616 + 4452160755569675727) * 18446744073709551616 + 4910740670262692616) * 18446744073709551616 + 3774725640075504434) * 18446744073709551616 + 4701134865412565581) * 18446744073709551616 + 12629261743639704143) * 18446744073709551616 + 9909367804370436730) * 18446744073709551616 + 191751346555069600) * 18446744073709551616 + 5615782196630983465) * 18446744073709551616 + 10342939598603550850) * 18446744073709551616 + 8537313316887895308) * 18446744073709551616 + 12127756552314856467) * 18446744073709551616 + 9912996456661573366) * 18446744073709551616 + 172343917390938267) * 18446744073709551616 + 6811779138557703318) * 18446744073709551616 + 1175656148142204118) * 18446744073709551616 + 17641279763136151584) * 18446744073709551616 + 11120084901216133248) * 18446744073709551616 + 293645007223122052) * 18446744073709551616 + 14611175157163700632) * 18446744073709551616 + 9259893485082923046) * 18446744073709551616 + 1702944513062436231) * 18446744073709551616 + 341153728620044589) * 18446744073709551616 + 14501755583705198404) * 18446744073709551616 + 2604371486325311652) * 18446744073709551616 + 14502787498852758001) * 18446744073709551616 + 475315023136964323) * 18446744073709551616 + 3037062284743595272) * 18446744073709551616 + 15882230483829007129) * 18446744073709551616 + 16219319541774979117) * 18446744073709551616 + 6924325904253629397) * 18446744073709551616 + 5269748694824174140) * 18446744073709551616 + 3634716169132821636) * 18446744073709551616 + 4820608761579507752) * 18446744073709551616 + 15170349402187117218) * 18446744073709551616 + 6485932421965714944) * 18446744073709551616 + 3623978626286430226) * 18446744073709551616 + 6616079590572206179) * 18446744073709551616 + 5926790990480107661) * 18446744073709551616 + 5092521708903100837) * 18446744073709551616 + 1202689284275160050) * 18446744073709551616 + 279774036268531024) * 18446744073709551616 + 10705804300586853185) * 18446744073709551616 + 12254444995985164932) * 18446744073709551616 + 11426901426505328305) * 18446744073709551616 + 6956239053589262368) * 18446744073709551616 + 10716252859870700) * 18446744073709551616 + 300162009915842853) * 18446744073709551616 + 18175359393009476) * 18446744073709551616 + 2590860688785377484) * 18446744073709551616 + 14502809489086165489) * 18446744073709551616 + 367228636375563907) * 18446744073709551616 + 3036675256639030345) * 18446744073709551616 + 1471133948821238528) * 18446744073709551616 + 16222402297611984968) * 18446744073709551616 + 3405886827101551374) * 18446744073709551616 + 632977042755019284) * 18446744073709551616 + 3571634935948089490) * 18446744073709551616 + 5164570096543994330) * 18446744073709551616 + 6145418054461461186) * 18446744073709551616 + 4076462568862158238) * 18446744073709551616 + 9819725519191942289) * 18446744073709551616 + 11172877383927882292) * 18446744073709551616 + 2459838344495679628) * 18446744073709551616 + 449302245773867304) * 18446744073709551616 + 1257580205569410136) * 18446744073709551616 + 10759710056184620208) * 18446744073709551616 + 9972271693374431862) * 18446744073709551616 + 3067288961951303428) * 18446744073709551616 + 5215733668237084556) * 18446744073709551616 + 14449946997677036578) * 18446744073709551616 + 1155332753270013416) * 18446744073709551616 + 9528707112165851406) * 18446744073709551616 + 3528718572333516336) * 18446744073709551616 + 2418903662892157021) * 18446744073709551616 + 16754565739722400193) * 18446744073709551616 + 727472647576371779) * 18446744073709551616 + 5485685221758128264) * 18446744073709551616 + 4352663190251874328) * 18446744073709551616 + 11603182768881567809) * 18446744073709551616 + 7806181426924112274) * 18446744073709551616 + 9809059633281835526) * 18446744073709551616 + 1918817927285515432) * 18446744073709551616 + 4639631344062959626) * 18446744073709551616 + 5712817390643745473) * 18446744073709551616 + 18309561300011745030) * 18446744073709551616 + 8664769896538153487) * 18446744073709551616 + 14633681598168690469) * 18446744073709551616 + 141434720372216957) * 18446744073709551616 + 1760976050333853604) * 18446744073709551616 + 10298554802208678798) * 18446744073709551616 + 14164286341344729216) * 18446744073709551616 + 6739234688470228752) * 18446744073709551616 + 1085226792162551971) * 18446744073709551616 + 13327349569144020913) * 18446744073709551616 + 895821043731282202) * 18446744073709551616 + 7357769882353940678) * 18446744073709551616 + 16362248154488903858) * 18446744073709551616 + 935718782593860403) * 18446744073709551616 + 1527159595012769720) * 18446744073709551616 + 496480085829484696) * 18446744073709551616 + 17631861342093720105) * 18446744073709551616 + 6133538361361189638) * 18446744073709551616 + 5793497260599929490) * 18446744073709551616 + 9292259964235974717) * 18446744073709551616 + 880485633029452370) * 18446744073709551616 + 5108532935075762596) * 18446744073709551616 + 5287493748717110824) * 18446744073709551616 + 3359765716828589868) * 18446744073709551616 + 10666654675648312481) * 18446744073709551616 + 14943692185827307032) * 18446744073709551616 + 8805782159612911756) * 18446744073709551616 + 3569108925550872115) * 18446744073709551616 + 15123653423276304504) * 18446744073709551616 + 28213331435053065) * 18446744073709551616 + 1075183040841941916) * 18446744073709551616 + 14164323726218408188) * 18446744073709551616 + 7753072327460919747) * 18446744073709551616 + 2417423157625668610) * 18446744073709551616 + 17884974394916777484) * 18446744073709551616 + 15876814203462557469) * 18446744073709551616 + 12692426674122744839) * 18446744073709551616 + 16406617229984110827) * 18446744073709551616 + 35031815491846159) * 18446744073709551616 + 2105758893615613765) * 18446744073709551616 + 16853491203366156840) * 18446744073709551616 + 16662492274270549740) * 18446744073709551616 + 4547182189773213830) * 18446744073709551616 + 7812024773284842521) * 18446744073709551616 + 5242766455539277358) * 18446744073709551616 + 6938664459188244495) * 18446744073709551616 + 14220122844116890059) * 18446744073709551616 + 7082162413200627824) * 18446744073709551616 + 4109050978769701776) * 18446744073709551616 + 1100881937151358097) * 18446744073709551616 + 14229722128492817176) * 18446744073709551616 + 8086328863588917006) * 18446744073709551616 + 1318154344274821682) * 18446744073709551616 + 10484969961108354160) * 18446744073709551616 + 23142461955893157) * 18446744073709551616 + 1003126269283861356) * 18446744073709551616 + 10601960820705365072) * 18446744073709551616 + 7972673399229651847) * 18446744073709551616 + 11677195108898932803) * 18446744073709551616 + 6251983323357829669) * 18446744073709551616 + 3489395345313049625) * 18446744073709551616 + 117249208960286818) * 18446744073709551616 + 9425475544146856151) * 18446744073709551616 + 14501709128767220820) * 18446744073709551616 + 1929270229667382780) * 18446744073709551616 + 14124038517703705104) * 18446744073709551616 + 15312371129723925743) * 18446744073709551616 + 4979406283714793670) * 18446744073709551616 + 10486600150423806561) * 18446744073709551616 + 13892506491535781423) * 18446744073709551616 + 14276436664292968655) * 18446744073709551616 + 14238243346038600016) * 18446744073709551616 + 1799417303812014190) * 18446744073709551616 + 3738021886710877419) * 18446744073709551616 + 1316864765740881233) * 18446744073709551616 + 11117778673895499282) * 18446744073709551616 + 6355408450010719500) * 18446744073709551616 + 12380683797891589827) * 18446744073709551616 + 9336607066273674340) * 18446744073709551616 + 1324676117937057824) * 18446744073709551616 + 9975477874297799450) * 18446744073709551616 + 17600503172630425848) * 18446744073709551616 + 7106269205888243846) * 18446744073709551616 + 2417372038925223715) * 18446744073709551616 + 775605966019805605) * 18446744073709551616 + 891873796890900248) * 18446744073709551616 + 331449954709403941) * 18446744073709551616 + 9434535656141994156) * 18446744073709551616 + 10136581695318494264) * 18446744073709551616 + 1708177676186043877) * 18446744073709551616 + 2856109626808015008) * 18446744073709551616 + 13495388528155176591) * 18446744073709551616 + 4906449875401642821) * 18446744073709551616 + 14233348308492971922) * 18446744073709551616 + 9274949201133736493) * 18446744073709551616 + 10324527123700339470) * 18446744073709551616 + 406778220119314791) * 18446744073709551616 + 5298681931759863426) * 18446744073709551616 + 3216436643596143396) * 18446744073709551616 + 10666087322262750545) * 18446744073709551616 + 7017101556785371072) * 18446744073709551616 + 10965068944621774858) * 18446744073709551616 + 16415908084754592963) * 18446744073709551616 + 16238037009825349717) * 18446744073709551616 + 16035113530341807644) * 18446744073709551616 + 765630101383152292) * 18446744073709551616 + 17600438302918848736) * 18446744073709551616 + 6038346515301405767) * 18446744073709551616 + 11856205204337822370) * 18446744073709551616 + 4522899339432979352) * 18446744073709551616 + 9237101166398223110) * 18446744073709551616 + 15100431736972036194) * 18446744073709551616 + 9410838912399634597) * 18446744073709551616 + 9243726052397068100) * 18446744073709551616 + 1348305308116632645) * 18446744073709551616 + 9791398175900918208) * 18446744073709551616 + 8473817604445575878) * 18446744073709551616 + 2308993803750526914) * 18446744073709551616 + 6081795832274775064) * 18446744073709551616 + 17882118825550686249) * 18446744073709551616 + 4630567451036893191) * 18446744073709551616 + 14203229947010732350) * 18446744073709551616 + 7043793804768416402) * 18446744073709551616 + 2254381529291196072) * 18446744073709551616 + 14196775429804917712) * 18446744073709551616 + 9944291254647657664) * 18446744073709551616 + 1298725577243043850) * 18446744073709551616 + 2005022082068546755) * 18446744073709551616 + 9307052192754377796) * 18446744073709551616 + 1331413238080836758) * 18446744073709551616 + 723053429188100498) * 18446744073709551616 + 347129022146969796) * 18446744073709551616 + 2468058414615561504) * 18446744073709551616 + 324672598216428034) * 18446744073709551616 + 9004069209181819953) * 18446744073709551616 + 6072286619772927247) * 18446744073709551616 + 9663606844245101764) * 18446744073709551616 + 108707274483697745) * 18446744073709551616 + 10156780470504596255) * 18446744073709551616 + 365225333341095152) * 18446744073709551616 + 766304648863285648) * 18446744073709551616 + 11277145743340873440) * 18446744073709551616 + 1014268288880595204) * 18446744073709551616 + 11351642014508719457) * 18446744073709551616 + 17906788087738429470) * 18446744073709551616 + 2757062459792986504) * 18446744073709551616 + 225294749340528788) * 18446744073709551616 + 1853305518661699134) * 18446744073709551616 + 721443467159013792) * 18446744073709551616 + 1316401327481553905) * 18446744073709551616 + 3531306545823108032) * 18446744073709551616 + 4478196592642361225) * 18446744073709551616 + 7247493215702635764) * 18446744073709551616 + 17377555158048511049) * 18446744073709551616 + 16035105558714443295) * 18446744073709551616 + 9805196226627912160) * 18446744073709551616 + 3814801884138605732) * 18446744073709551616 + 3766742225649601520) * 18446744073709551616 + 2703699164684355553) * 18446744073709551616 + 865588772335003520) * 18446744073709551616 + 2597169679441873170) * 18446744073709551616 + 3901253154653897929) * 18446744073709551616 + 117147746091288627) * 18446744073709551616 + 21413539009093640) * 18446744073709551616 + 1295110386761221237) * 18446744073709551616 + 16754015983890424256) * 18446744073709551616 + 10206573212523569993) * 18446744073709551616 + 3174722892691198148) * 18446744073709551616 + 7234225339755445762) * 18446744073709551616 + 5212636245313742371) * 18446744073709551616 + 11548583253977092) * 18446744073709551616 + 13921753586468946199) * 18446744073709551616 + 10556590621341343376) * 18446744073709551616 + 2489426338966472857) * 18446744073709551616 + 10305142368095175632) * 18446744073709551616 + 7205926692771334720) * 18446744073709551616 + 1162546973279495432) * 18446744073709551616 + 8921916981983189700) * 18446744073709551616 + 2378008082763822146) * 18446744073709551616 + 15174915543083816086) * 18446744073709551616 + 509136296051483152) * 18446744073709551616 + 3652708577944439888) * 18446744073709551616 + 3404886336845580816) * 18446744073709551616 + 2198917757265249634) * 18446744073709551616 + 721297709652783488) * 18446744073709551616 + 5481654880089147408) * 18446744073709551616 + 5271472279401007498) * 18446744073709551616 + 9368266370659250288) * 18446744073709551616 + 1804873678376485699) * 18446744073709551616 + 590420714851909928) * 18446744073709551616 + 7106766185441460752) * 18446744073709551616 + 9151446655871229839) * 18446744073709551616 + 4976398019811545283) * 18446744073709551616 + 16539436580730894177) * 18446744073709551616 + 13868440380288822809) * 18446744073709551616 + 7358895335865180367) * 18446744073709551616 + 14025448257169338465) * 18446744073709551616 + 1799228236258444840) * 18446744073709551616 + 2215844749713835936) * 18446744073709551616 + 559515089328456848) * 18446744073709551616 + 17393394858136452050) * 18446744073709551616 + 10528792767941088775) * 18446744073709551616 + 6922668179430871040) * 18446744073709551616 + 10386708392453947450) * 18446744073709551616 + 11426790243388261927) * 18446744073709551616 + 521025590508822986) * 18446744073709551616 + 10714314519866352884) * 18446744073709551616 + 4076432883859918340) * 18446744073709551616 + 10846631952646932832) * 18446744073709551616 + 13547972124739137152) * 18446744073709551616 + 17593875349876257544) * 18446744073709551616 + 16146957209065036801) * 18446744073709551616 + 2326109760993263725) * 18446744073709551616 + 13623448901743488062) * 18446744073709551616 + 752138000402235672) * 18446744073709551616 + 81141761268218408) * 18446744073709551616 + 7727350356942133900) * 18446744073709551616 + 4543347095231467011) * 18446744073709551616 + 4983551436226875209) * 18446744073709551616 + 17899315772179768857) * 18446744073709551616 + 9884570726898737360) * 18446744073709551616 + 14044589655298633886) * 18446744073709551616 + 1844301617405363790) * 18446744073709551616 + 622364272404072019) * 18446744073709551616 + 1315936780583748480) * 18446744073709551616 + 14360475505602605394) * 18446744073709551616 + 6347967796895293059) * 18446744073709551616 + 17873028870677038885) * 18446744073709551616 + 54740734200058928) * 18446744073709551616 + 2200034721777051172) * 18446744073709551616 + 9649823956521648502) * 18446744073709551616 + 7219474922297134388) * 18446744073709551616 + 2974212022826108897) * 18446744073709551616 + 11061615598945198752) * 18446744073709551616 + 9525465845918620545) * 18446744073709551616 + 587227702986027531) * 18446744073709551616 + 6921898109018755073) * 18446744073709551616 + 101090201563713624) * 18446744073709551616 + 13623437356267071829) * 18446744073709551616 + 784934227502154417) * 18446744073709551616 + 2855658828906252648) * 18446744073709551616 + 6099193410453902595) * 18446744073709551616 + 3821992120775918850) * 18446744073709551616 + 10667164085603310337) * 18446744073709551616 + 10397967957006241288) * 18446744073709551616 + 2308106118347693009) * 18446744073709551616 + 182829685099712672) * 18446744073709551616 + 7043717335959964736) * 18446744073709551616 + 1415057213199844568) * 18446744073709551616 + 15024686103300420400) * 18446744073709551616 + 6276038897270263750) * 18446744073709551616 + 2887687288393832708) * 18446744073709551616 + 13837242080574909440) * 18446744073709551616 + 9265472888083648548) * 18446744073709551616 + 15606118727580980767) * 18446744073709551616 + 325120100384768284) * 18446744073709551616 + 3760660825761480852) * 18446744073709551616 + 1116910375243155641) * 18446744073709551616 + 2883521830384429409) * 18446744073709551616 + 1221689941723988785) * 18446744073709551616 + 6062223974963363592) * 18446744073709551616 + 3898995850935928008) * 18446744073709551616 + 6989694375950972991) * 18446744073709551616 + 949168009225667391) * 18446744073709551616 + 554394115245588724) * 18446744073709551616 + 7106812364921111160) * 18446744073709551616 + 4359823217734979296) * 18446744073709551616 + 5406395589772972225) * 18446744073709551616 + 14990302716355441153) * 18446744073709551616 + 17309726438332578829) * 18446744073709551616 + 16143441898496027796) * 18446744073709551616 + 4733927525786644586) * 18446744073709551616 + 8815854257268465288) * 18446744073709551616 + 931212708930880299) * 18446744073709551616 + 1351521378113078256) * 18446744073709551616 + 7089167399909333004) * 18446744073709551616 + 10811988536033747202) * 18446744073709551616 + 16829883022638626403) * 18446744073709551616 + 3484151757017743382) * 18446744073709551616 + 42233204752867353) * 18446744073709551616 + 9356230430628126889) * 18446744073709551616 + 2666222764870417708) * 18446744073709551616 + 1467762304379782390) * 18446744073709551616 + 3063137225248442720) * 18446744073709551616 + 11007976489524667696) * 18446744073709551616 + 16434295228439351044) * 18446744073709551616 + 8296055137936413892) * 18446744073709551616 + 38338734635767841) * 18446744073709551616 + 948025616610362175) * 18446744073709551616 + 284183082184835316) * 18446744073709551616 + 7377028350612281584) * 18446744073709551616 + 2090017733987272448) * 18446744073709551616 + 4828826512535850880) * 18446744073709551616 + 15278145523234648832) * 18446744073709551616 + 17300926599836633094) * 18446744073709551616 + 883553208008536846) * 18446744073709551616 + 4662781424767897643) * 18446744073709551616 + 5339040606839263854) * 18446744073709551616 + 362877330619007282) * 18446744073709551616 + 5404482728857449328) * 18446744073709551616 + 2529149495989504064) * 18446744073709551616 + 9656843771604638592) * 18446744073709551616 + 17297411873362163714) * 18446744073709551616 + 8078051009676252166) * 18446744073709551616 + 6811697787596535327) * 18446744073709551616 + 9273771727161589800) * 18446744073709551616 + 10705077523211429116) * 18446744073709551616 + 311432279265313012) * 18446744073709551616 + 10844793569159702624) * 18446744073709551616 + 1743860673694663948) * 18446744073709551616 + 5765241417274244864) * 18446744073709551616 + 8078191300479816709) * 18446744073709551616 + 6919783507564730369) * 18446744073709551616 + 10133374307926143) 18 6 13 11 1 7
def s42Data : (Nat → Nat × Nat) := fun i => decodeNode 11 24 (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((53896492483749 * 18446744073709551616 + 5333462839786555908) * 18446744073709551616 + 1986795534059566666) * 18446744073709551616 + 11813384392934605806) * 18446744073709551616 + 172243001573931555) * 18446744073709551616 + 15801525647804979786) * 18446744073709551616 + 4889354639853601753) * 18446744073709551616 + 147450014020993315) * 18446744073709551616 + 15578491852574412106) * 18446744073709551616 + 273393994639205278) * 18446744073709551616 + 7107693284777038467) * 18446744073709551616 + 7875181012788144130) * 18446744073709551616 + 7162802186257826659) * 18446744073709551616 + 10557389233383832099) * 18446744073709551616 + 6945240433152974945) * 18446744073709551616 + 14077691973559501660) * 18446744073709551616 + 8800968781880982051) * 18446744073709551616 + 5792125344983765041) * 18446744073709551616 + 16956106487346864974) * 18446744073709551616 + 7089592916050076099) * 18446744073709551616 + 5209058691655091858) * 18446744073709551616 + 9458537934281118531) * 18446744073709551616 + 7089582231244112459) * 18446744073709551616 + 4207104455881207626) * 18446744073709551616 + 5417629567097152297) * 18446744073709551616 + 162987215369626211) * 18446744073709551616 + 230320204167708234) * 18446744073709551616 + 212260319974761190) * 18446744073709551616 + 135909537945254434) * 18446744073709551616 + 14930016397003247226) * 18446744073709551616 + 2507486581812748998) * 18446744073709551616 + 8800812545993898530) * 18446744073709551616 + 14006690456627495265) * 18446744073709551616 + 14033632203538285248) * 18446744073709551616 + 63818957214022178) * 18446744073709551616 + 12061135300823523353) * 18446744073709551616 + 5376842493600615068) * 18446744073709551616 + 5287960752022487426) * 18446744073709551616 + 9401865106062737458) * 18446744073709551616 + 4781136575835275821) * 18446744073709551616 + 1847082785729182242) * 18446744073709551616 + 2189244330032634977) * 18446744073709551616 + 13987188829612786203) * 18446744073709551616 + 63641252395174474) * 18446744073709551616 + 1389749794177684346) * 18446744073709551616 + 4755547914943758812) * 18446744073709551616 + 95099383331310081) * 18446744073709551616 + 15101275229042888314) * 18446744073709551616 + 2435992689387356622) * 18446744073709551616 + 10556944925969965505) * 18446744073709551616 + 14799322928176548449) * 18446744073709551616 + 13963747412128401865) * 18446744073709551616 + 3531325109224503873) * 18446744073709551616 + 13653262313304734770) * 18446744073709551616 + 5313176540344811964) * 18446744073709551616 + 117581096508994017) * 18446744073709551616 + 13214055766061331714) * 18446744073709551616 + 4734288718972199342) * 18446744073709551616 + 7066620818644427361) * 18446744073709551616 + 12401296720072385282) * 18446744073709551616 + 5306140043399291283) * 18446744073709551616 + 7107122535129512481) * 18446744073709551616 + 9656361393368171898) * 18446744073709551616 + 2415418214266847620) * 18446744073709551616 + 3621321236002517473) * 18446744073709551616 + 9388423581540647034) * 18446744073709551616 + 2413755408989176179) * 18446744073709551616 + 5350684801214020129) * 18446744073709551616 + 7888689627570203234) * 18446744073709551616 + 11630961934005322087) * 18446744073709551616 + 8809434498470339169) * 18446744073709551616 + 7134160732945473610) * 18446744073709551616 + 5287306645112234335) * 18446744073709551616 + 7044016064847366497) * 18446744073709551616 + 6879883214519882362) * 18446744073709551616 + 4706290100361818438) * 18446744073709551616 + 18373156746166761) * 18446744073709551616 + 4776605345626275584) * 18446744073709551616 + 14499930817704292664) * 18446744073709551616 + 94917544337932633) * 18446744073709551616 + 3891384090829600001) * 18446744073709551616 + 5851612192546875698) * 18446744073709551616 + 1813033317393438961) * 18446744073709551616 + 3315319125916593762) * 18446744073709551616 + 11613378989703954730) * 18446744073709551616 + 10556763611230337569) * 18446744073709551616 + 2837955129154545409) * 18446744073709551616 + 17953479522929768742) * 18446744073709551616 + 8800357348152836505) * 18446744073709551616 + 2765704006583001953) * 18446744073709551616 + 13916741088215927074) * 18446744073709551616 + 3531140969873439265) * 18446744073709551616 + 2378165727292104986) * 18446744073709551616 + 657246171328252186) * 18446744073709551616 + 8800339861192407585) * 18446744073709551616 + 1468667245986649137) * 18446744073709551616 + 16795102825434644756) * 18446744073709551616 + 1799491520522617049) * 18446744073709551616 + 1482389148011664128) * 18446744073709551616 + 17371228467189883154) * 18446744073709551616 + 1876049413371093601) * 18446744073709551616 + 1094903636313574474) * 18446744073709551616 + 5263609865997271306) * 18446744073709551616 + 31817988550791809) * 18446744073709551616 + 610837019345619018) * 18446744073709551616 + 12179986880284770567) * 18446744073709551616 + 10556726123142990505) * 18446744073709551616 + 473582762761192290) * 18446744073709551616 + 1225878125550919937) * 18446744073709551616 + 3578392588643832448) * 18446744073709551616 + 18409062706432245650) * 18446744073709551616 + 9295000963059960059) * 18446744073709551616 + 3578384892061941968) * 18446744073709551616 + 17976717112165070848) * 18446744073709551616 + 15634407188988567797) * 18446744073709551616 + 1812968859594160672) * 18446744073709551616 + 17582423431182347618) * 18446744073709551616 + 12172493433212092653) * 18446744073709551616 + 18275301816093280) * 18446744073709551616 + 16686541288150983778) * 18446744073709551616 + 12169960536226226404) * 18446744073709551616 + 10556686540722037416) * 18446744073709551616 + 16305960721968063049) * 18446744073709551616 + 6981251227810152673) * 18446744073709551616 + 7052885035805866528) * 18446744073709551616 + 16168609721228517378) * 18446744073709551616 + 639512971920441566) * 18446744073709551616 + 8800278187203256808) * 18446744073709551616 + 16024301008880459410) * 18446744073709551616 + 9284586388299344089) * 18446744073709551616 + 18253001405235736) * 18446744073709551616 + 15492867426705004362) * 18446744073709551616 + 5248411315886784725) * 18446744073709551616 + 8820534486028882560) * 18446744073709551616 + 15310673941086917634) * 18446744073709551616 + 12165351039612063956) * 18446744073709551616 + 58780416291863072) * 18446744073709551616 + 15204795363066696449) * 18446744073709551616 + 17929676434817784019) * 18446744073709551616 + 70037794815447688) * 18446744073709551616 + 15173331736050848378) * 18446744073709551616 + 6400312336195395794) * 18446744073709551616 + 5336996878004347456) * 18446744073709551616 + 15087552231391678746) * 18446744073709551616 + 5247136122814482640) * 18446744073709551616 + 8800262794039544336) * 18446744073709551616 + 15008633682116267898) * 18446744073709551616 + 5823007261989126351) * 18446744073709551616 + 3594100212828705408) * 18446744073709551616 + 14878293166714310242) * 18446744073709551616 + 12163767467894270158) * 18446744073709551616 + 5359510375149488480) * 18446744073709551616 + 14885101338418531682) * 18446744073709551616 + 11587025515476807885) * 18446744073709551616 + 148844712257419808) * 18446744073709551616 + 14727360997551033441) * 18446744073709551616 + 14469047183518865612) * 18446744073709551616 + 124073294298880328) * 18446744073709551616 + 14439183367891633505) * 18446744073709551616 + 13890590714419103941) * 18446744073709551616 + 5287442576000246344) * 18446744073709551616 + 14092538125909803266) * 18446744073709551616 + 12160002980385573056) * 18446744073709551616 + 10556649262014227056) * 18446744073709551616 + 13763458676178861434) * 18446744073709551616 + 2359176748028035259) * 18446744073709551616 + 8820506003414672040) * 18446744073709551616 + 13502434602446273402) * 18446744073709551616 + 2358305831702907066) * 18446744073709551616 + 7043834643807226208) * 18446744073709551616 + 13265529417012131450) * 18446744073709551616 + 7545352506623305910) * 18446744073709551616 + 7082110945001353616) * 18446744073709551616 + 13128275172499436922) * 18446744073709551616 + 2356843859106490549) * 18446744073709551616 + 67748925807794504) * 18446744073709551616 + 12723373379841731938) * 18446744073709551616 + 12154479067987077293) * 18446744073709551616 + 5287416286638072576) * 18446744073709551616 + 12349504233844812410) * 18446744073709551616 + 2353801235368380586) * 18446744073709551616 + 5298671094220808768) * 18446744073709551616 + 12146912601771648865) * 18446744073709551616 + 13882146464614443175) * 18446744073709551616 + 5287409587964842624) * 18446744073709551616 + 11491533268116348769) * 18446744073709551616 + 16762223818027196574) * 18446744073709551616 + 1774590406220800680) * 18446744073709551616 + 11196485902677351217) * 18446744073709551616 + 43348179798884504) * 18446744073709551616 + 8800201221384724968) * 18446744073709551616 + 10980269126405101617) * 18446744073709551616 + 42838075064846487) * 18446744073709551616 + 135272340586193344) * 18446744073709551616 + 10599688545060819297) * 18446744073709551616 + 13875900207410585744) * 18446744073709551616 + 7043788362847629800) * 18446744073709551616 + 10390235968199233634) * 18446744073709551616 + 11569573997161078927) * 18446744073709551616 + 3567008764262251040) * 18446744073709551616 + 10259851473567387233) * 18446744073709551616 + 17333899632881795214) * 18446744073709551616 + 108242524133130368) * 18446744073709551616 + 10115824231932529554) * 18446744073709551616 + 9261655556558086279) * 18446744073709551616 + 10556586383420895656) * 18446744073709551616 + 9755571420731049362) * 18446744073709551616 + 9260661013854462083) * 18446744073709551616 + 189295333124211264) * 18446744073709551616 + 9408723865118474594) * 18446744073709551616 + 12142093549803044988) * 18446744073709551616 + 8800170327012053672) * 18446744073709551616 + 8832263082750278242) * 18446744073709551616 + 12140123224842240122) * 18446744073709551616 + 1848862207295179336) * 18446744073709551616 + 8739622625109637402) * 18446744073709551616 + 13868969332344684663) * 18446744073709551616 + 67685153726876040) * 18446744073709551616 + 8451392231778055425) * 18446744073709551616 + 9832794362998866036) * 18446744073709551616 + 3530948555729732288) * 18446744073709551616 + 8255802291792146786) * 18446744073709551616 + 12137589949900849265) * 18446744073709551616 + 1927663797098549888) * 18446744073709551616 + 8032768548137365297) * 18446744073709551616 + 31271933622503535) * 18446744073709551616 + 162251638959964400) * 18446744073709551616 + 8012643075220334850) * 18446744073709551616 + 12135418551730339944) * 18446744073709551616 + 7093284288994953888) * 18446744073709551616 + 7436182301444171082) * 18446744073709551616 + 4640170243235430500) * 18446744073709551616 + 8863193547535448608) * 18446744073709551616 + 7062005278491304058) * 18446744073709551616 + 2332945869357801567) * 18446744073709551616 + 10556538106643440296) * 18446744073709551616 + 6584755628089039762) * 18446744073709551616 + 9248839064132692058) * 18446744073709551616 + 7043728785070817512) * 18446744073709551616 + 6132390127713931522) * 18446744073709551616 + 12128476269276874833) * 18446744073709551616 + 12312929971379135088) * 18446744073709551616 + 5778584860501233482) * 18446744073709551616 + 11551480845060710477) * 18446744073709551616 + 5350361132459451072) * 18446744073709551616 + 5476834872200809216) * 18446744073709551616 + 9244643739811061834) * 18446744073709551616 + 65383560743885472) * 18446744073709551616 + 5267593392579168146) * 18446744073709551616 + 9243209564262934598) * 18446744073709551616 + 7043707205140701672) * 18446744073709551616 + 4999488465195779402) * 18446744073709551616 + 5207649221956763715) * 18446744073709551616 + 8820374062011474600) * 18446744073709551616 + 4855522802498814769) * 18446744073709551616 + 18887480587120707) * 18446744073709551616 + 10556510619656413632) * 18446744073709551616 + 4776815357441098313) * 18446744073709551616 + 6936267455639199808) * 18446744073709551616 + 7109002801056866752) * 18446744073709551616 + 4625478567605583896) * 18446744073709551616 + 17311837552811081791) * 18446744073709551616 + 8800103363367625280) * 18446744073709551616 + 4567195652146085681) * 18446744073709551616 + 9241134373373378621) * 18446744073709551616 + 8800101165820633536) * 18446744073709551616 + 4409305772608470298) * 18446744073709551616 + 6934727933145255997) * 18446744073709551616 + 1869061022677832320) * 18446744073709551616 + 4357831033159695457) * 18446744073709551616 + 13852001874073481276) * 18446744073709551616 + 3571420589559872032) * 18446744073709551616 + 4220611967913572730) * 18446744073709551616 + 4627529878848768056) * 18446744073709551616 + 5287287640951357664) * 18446744073709551616 + 3970451071494534522) * 18446744073709551616 + 2320869657568985141) * 18446744073709551616 + 10556495225687401128) * 18446744073709551616 + 3774509292721288194) * 18446744073709551616 + 1167277760066916403) * 18446744073709551616 + 150925570483552504) * 18446744073709551616 + 3603047043658428818) * 18446744073709551616 + 9237017423643787312) * 18446744073709551616 + 1848780430710444672) * 18446744073709551616 + 3421170216159162114) * 18446744073709551616 + 12118907665686564911) * 18446744073709551616 + 67605673876093480) * 18446744073709551616 + 3349024654882254338) * 18446744073709551616 + 1742332271274342446) * 18446744073709551616 + 114892372196589720) * 18446744073709551616 + 3314781467166911890) * 18446744073709551616 + 9236173067384412205) * 18446744073709551616 + 8802335474244733456) * 18446744073709551616 + 3249707965884148834) * 18446744073709551616 + 4624178395405762604) * 18446744073709551616 + 10556485330753255968) * 18446744073709551616 + 3126245995228179273) * 18446744073709551616 + 6929660249389484075) * 18446744073709551616 + 10556484231375780416) * 18446744073709551616 + 3053933309791840914) * 18446744073709551616 + 9235046995611754537) * 18446744073709551616 + 7108977512959003240) * 18446744073709551616 + 2975296234288326985) * 18446744073709551616 + 6929097299402508329) * 18446744073709551616 + 10556482031547081376) * 18446744073709551616 + 2909976443606804482) * 18446744073709551616 + 1164181535138549800) * 18446744073709551616 + 8802328877174579736) * 18446744073709551616 + 2837822088248043361) * 18446744073709551616 + 13846037882130774055) * 18446744073709551616 + 69848677730443848) * 18446744073709551616 + 2765702916876019274) * 18446744073709551616 + 5198924081269399590) * 18446744073709551616 + 10556478733817313824) * 18446744073709551616 + 2693838832977061194) * 18446744073709551616 + 12116171633917003813) * 18446744073709551616 + 5287267273678289440) * 18446744073709551616 + 2621746050275222650) * 18446744073709551616 + 2892289664153163811) * 18446744073709551616 + 7059431318779814336) * 18446744073709551616 + 2542924256008217417) * 18446744073709551616 + 17880216000805836835) * 18446744073709551616 + 5289516560399163976) * 18446744073709551616 + 2477472523544437322) * 18446744073709551616 + 5197798181295448098) * 18446744073709551616 + 1774456265794222664) * 18446744073709551616 + 2412275878171517282) * 18446744073709551616 + 7503385931991355425) * 18446744073709551616 + 10556473236258847304) * 18446744073709551616 + 2340253464604450913) * 18446744073709551616 + 13844147340493580320) * 18446744073709551616 + 5298520461118806176) * 18446744073709551616 + 2347079228494716770) * 18446744073709551616 + 12114509000433340447) * 18446744073709551616 + 171170874460705408) * 18446744073709551616 + 2196103083167063649) * 18446744073709551616 + 17302293894390775837) * 18446744073709551616 + 8800065981446447552) * 18446744073709551616 + 2090250896251296890) * 18446744073709551616 + 2313832782731788316) * 18446744073709551616 + 3607414199788765712) * 18446744073709551616 + 1945819037788281602) * 18446744073709551616 + 1736702496526628890) * 18446744073709551616 + 42813102799520328) * 18446744073709551616 + 1842676040169166945) * 18446744073709551616 + 13841841664471181336) * 18446744073709551616 + 10556463341190478416) * 18446744073709551616 + 1658072429602281217) * 18446744073709551616 + 10382768497104031767) * 18446744073709551616 + 31551010817604128) * 18446744073709551616 + 1585909278149449217) * 18446744073709551616 + 17876477661048576022) * 18446744073709551616 + 69829986031632504) * 18446744073709551616 + 1626512041667728762) * 18446744073709551616 + 8652956777798314005) * 18446744073709551616 + 8800057079723530568) * 18446744073709551616 + 1540873274899043425) * 18446744073709551616 + 13840742805611366420) * 18446744073709551616 + 10556458942472616480) * 18446744073709551616 + 1396863635238687561) * 18446744073709551616 + 6922904849545775123) * 18446744073709551616 + 10556457843095140928) * 18446744073709551616 + 1324550949802349057) * 18446744073709551616 + 16722589445126770705) * 18446744073709551616 + 8800052787306127888) * 18446744073709551616 + 1245922670392906058) * 18446744073709551616 + 5769473274590877713) * 18446744073709551616 + 1821724746741514568) * 18446744073709551616 + 1266215253501284450) * 18446744073709551616 + 11533826741707599888) * 18446744073709551616 + 148636383916851344) * 18446744073709551616 + 1187305498704088930) * 18446744073709551616 + 1733712099598780431) * 18446744073709551616 + 7043646318875443640) * 18446744073709551616 + 1081136653887082338) * 18446744073709551616 + 5192194897906149390) * 18446744073709551616 + 5352543867718486368) * 18446744073709551616 + 1009448493909020026) * 18446744073709551616 + 5768400975813570573) * 18446744073709551616 + 7043644431505640024) * 18446744073709551616 + 957569131751148873) * 18446744073709551616 + 10956494317149579277) * 18446744073709551616 + 5287240264640692712) * 18446744073709551616 + 977984860169702498) * 18446744073709551616 + 5768092906376235020) * 18446744073709551616 + 8802298090847167000) * 18446744073709551616 + 820209334926969697) * 18446744073709551616 + 13838235953313486859) * 18446744073709551616 + 5330022570241247640) * 18446744073709551616 + 813295605402045282) * 18446744073709551616 + 5191069169732403210) * 18446744073709551616 + 5379561069046548832) * 18446744073709551616 + 727507307088316794) * 18446744073709551616 + 7496657367111180297) * 18446744073709551616 + 7108942329524347384) * 18446744073709551616 + 676032564809959729) * 18446744073709551616 + 2562308920449033) * 18446744073709551616 + 148628687469215984) * 18446744073709551616 + 648588756198099066) * 18446744073709551616 + 5766993600846086152) * 18446744073709551616 + 5379558870291597816) * 18446744073709551616 + 597263547895384137) * 18446744073709551616 + 7496322256559777800) * 18446744073709551616 + 1826218550755852888) * 18446744073709551616 + 617696868505225058) * 18446744073709551616 + 12107753772393021447) * 18446744073709551616 + 3609643008372709976) * 18446744073709551616 + 511747926441068314) * 18446744073709551616 + 578433619878541319) * 18446744073709551616 + 67561692066189952) * 18446744073709551616 + 466720723177571938) * 18446744073709551616 + 4613482551814774790) * 18446744073709551616 + 3566857614019401888) * 18446744073709551616 + 473590468341400954) * 18446744073709551616 + 8648453177902508037) * 18446744073709551616 + 8800039593165808216) * 18446744073709551616 + 387863744929072434) * 18446744073709551616 + 8648373738182606853) * 18446744073709551616 + 1907280052895423000) * 18446744073709551616 + 367597545396372738) * 18446744073709551616 + 8648321305218801669) * 18446744073709551616 + 168890493516972568) * 18446744073709551616 + 360868533836973313) * 18446744073709551616 + 17295231009222094853) * 18446744073709551616 + 20271696955413128) * 18446744073709551616 + 329466479474377850) * 18446744073709551616 + 6342328487536893956) * 18446744073709551616 + 7108936832771187288) * 18446744073709551616 + 315841330971935841) * 18446744073709551616 + 14412752184824453124) * 18446744073709551616 + 3625402313096835576) * 18446744073709551616 + 302286550813115441) * 18446744073709551616 + 10377473317505488900) * 18446744073709551616 + 141867793154085512) * 18446744073709551616 + 257408881141482362) * 18446744073709551616 + 6342047012543406083) * 18446744073709551616 + 7108935733259493976) * 18446744073709551616 + 243783732639040353) * 18446744073709551616 + 14412470709830973443) * 18446744073709551616 + 3609638613412950272) * 18446744073709551616 + 223614290137449242) * 18446744073709551616 + 5765480604038199299) * 18446744073709551616 + 1868997254220814744) * 18446744073709551616 + 223367999509234434) * 18446744073709551616 + 8647758252152592387) * 18446744073709551616 + 148622094559805880) * 18446744073709551616 + 216612599665525626) * 18446744073709551616 + 2883000989368064002) * 18446744073709551616 + 7059395034893935040) * 18446744073709551616 + 165023511022666313) * 18446744073709551616 + 17870927326020737026) * 18446744073709551616 + 5289480276513266200) * 18446744073709551616 + 151354381648265752) * 18446744073709551616 + 11529780298158045186) * 18446744073709551616 + 123851195621179736) * 18446744073709551616 + 144458244303618682) * 18446744073709551616 + 2882719514374576129) * 18446744073709551616 + 7059393935382241728) * 18446744073709551616 + 92965912689770825) * 18446744073709551616 + 17870645851027249153) * 18446744073709551616 + 5289479177001572888) * 18446744073709551616 + 79296783315370264) * 18446744073709551616 + 11529498823164557313) * 18446744073709551616 + 123850096109486424) * 18446744073709551616 + 72400645970723072) * 18446744073709551616 + 5188428520602466304) i
def s42Tags := dagTraceTags s42Mask 64 (dagTagBases s42StockWords ((((((190492503967350250 * 18446744073709551616 + 46279764930443083) * 18446744073709551616 + 477546795444171116) * 18446744073709551616 + 4169395089026010072) * 18446744073709551616 + 4488797284575526583) * 18446744073709551616 + 5195190398115555728) * 18446744073709551616 + 10657436275386958895) ((((((1343449261502181874 * 18446744073709551616 + 766855707465325899) * 18446744073709551616 + 2803657102899770221) * 18446744073709551616 + 4457696109941214172) * 18446744073709551616 + 4535102834529468151) * 18446744073709551616 + 14491209367811239354) * 18446744073709551616 + 15273911800825738687) 64) 11 s42Data
def s42States := dagTrace s42Mask s42StockWords 11 s42Data
def s42MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s42Moves := dagMoves s42MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Autos : DagMovesOK s42Mask s42Goal 128 s42Moves := dagMovesOfCheck (by decide +kernel)
def s42Check := dagCheckNode s42Mask s42Goal s42Chart (dagKnownCloses s42Goal s42Cuts) 1242 s42States s42Moves s42Links s42Sample s42Tags
def s42RootAt (token : Nat) : Bool :=
  let s := rootState s42StockWords 11 token
  !dagAllowedRoot s42Witnesses s.2.1 || dagLocal s42Mask s42Goal s42Chart (dagKnownCloses s42Goal s42Cuts) s ||
  dagRef 1242 s42States s42Moves s42Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42RootBlock0 : treeBlock 0 64 s42RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42RootBlock64 : treeBlock 64 64 s42RootAt = true := by decide +kernel
theorem s42Roots : dagCheckRoots s42Mask s42Goal s42Chart (dagKnownCloses s42Goal s42Cuts) s42Witnesses (dagRef 1242 s42States s42Moves s42Links 0) s42StockWords 11 = true := (@treeBlock_merge 0 64 64 s42RootAt s42RootBlock0 s42RootBlock64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block0 : treeBlock 0 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block16 : treeBlock 16 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block32 : treeBlock 32 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block48 : treeBlock 48 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block64 : treeBlock 64 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block80 : treeBlock 80 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block96 : treeBlock 96 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block112 : treeBlock 112 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block128 : treeBlock 128 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block144 : treeBlock 144 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block160 : treeBlock 160 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block176 : treeBlock 176 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block192 : treeBlock 192 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block208 : treeBlock 208 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block224 : treeBlock 224 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block240 : treeBlock 240 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block256 : treeBlock 256 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block272 : treeBlock 272 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block288 : treeBlock 288 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block304 : treeBlock 304 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block320 : treeBlock 320 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block336 : treeBlock 336 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block352 : treeBlock 352 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block368 : treeBlock 368 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block384 : treeBlock 384 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block400 : treeBlock 400 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block416 : treeBlock 416 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block432 : treeBlock 432 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block448 : treeBlock 448 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block464 : treeBlock 464 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block480 : treeBlock 480 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block496 : treeBlock 496 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block512 : treeBlock 512 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block528 : treeBlock 528 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block544 : treeBlock 544 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block560 : treeBlock 560 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block576 : treeBlock 576 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block592 : treeBlock 592 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block608 : treeBlock 608 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block624 : treeBlock 624 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block640 : treeBlock 640 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block656 : treeBlock 656 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block672 : treeBlock 672 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block688 : treeBlock 688 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block704 : treeBlock 704 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block720 : treeBlock 720 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block736 : treeBlock 736 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block752 : treeBlock 752 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block768 : treeBlock 768 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block784 : treeBlock 784 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block800 : treeBlock 800 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block816 : treeBlock 816 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block832 : treeBlock 832 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block848 : treeBlock 848 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block864 : treeBlock 864 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block880 : treeBlock 880 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block896 : treeBlock 896 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block912 : treeBlock 912 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block928 : treeBlock 928 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block944 : treeBlock 944 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block960 : treeBlock 960 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block976 : treeBlock 976 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block992 : treeBlock 992 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block1008 : treeBlock 1008 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block1024 : treeBlock 1024 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block1040 : treeBlock 1040 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block1056 : treeBlock 1056 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block1072 : treeBlock 1072 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block1088 : treeBlock 1088 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block1104 : treeBlock 1104 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block1120 : treeBlock 1120 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block1136 : treeBlock 1136 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block1152 : treeBlock 1152 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block1168 : treeBlock 1168 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block1184 : treeBlock 1184 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block1200 : treeBlock 1200 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block1216 : treeBlock 1216 16 s42Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block1232 : treeBlock 1232 10 s42Check = true := by decide +kernel
theorem s42Blocks : treeBlock 0 1242 s42Check = true := (@treeBlock_merge 0 624 618 s42Check (@treeBlock_merge 0 304 320 s42Check (@treeBlock_merge 0 144 160 s42Check (@treeBlock_merge 0 64 80 s42Check (@treeBlock_merge 0 32 32 s42Check (@treeBlock_merge 0 16 16 s42Check s42Block0 s42Block16) (@treeBlock_merge 32 16 16 s42Check s42Block32 s42Block48)) (@treeBlock_merge 64 32 48 s42Check (@treeBlock_merge 64 16 16 s42Check s42Block64 s42Block80) (@treeBlock_merge 96 16 32 s42Check s42Block96 (@treeBlock_merge 112 16 16 s42Check s42Block112 s42Block128)))) (@treeBlock_merge 144 80 80 s42Check (@treeBlock_merge 144 32 48 s42Check (@treeBlock_merge 144 16 16 s42Check s42Block144 s42Block160) (@treeBlock_merge 176 16 32 s42Check s42Block176 (@treeBlock_merge 192 16 16 s42Check s42Block192 s42Block208))) (@treeBlock_merge 224 32 48 s42Check (@treeBlock_merge 224 16 16 s42Check s42Block224 s42Block240) (@treeBlock_merge 256 16 32 s42Check s42Block256 (@treeBlock_merge 272 16 16 s42Check s42Block272 s42Block288))))) (@treeBlock_merge 304 160 160 s42Check (@treeBlock_merge 304 80 80 s42Check (@treeBlock_merge 304 32 48 s42Check (@treeBlock_merge 304 16 16 s42Check s42Block304 s42Block320) (@treeBlock_merge 336 16 32 s42Check s42Block336 (@treeBlock_merge 352 16 16 s42Check s42Block352 s42Block368))) (@treeBlock_merge 384 32 48 s42Check (@treeBlock_merge 384 16 16 s42Check s42Block384 s42Block400) (@treeBlock_merge 416 16 32 s42Check s42Block416 (@treeBlock_merge 432 16 16 s42Check s42Block432 s42Block448)))) (@treeBlock_merge 464 80 80 s42Check (@treeBlock_merge 464 32 48 s42Check (@treeBlock_merge 464 16 16 s42Check s42Block464 s42Block480) (@treeBlock_merge 496 16 32 s42Check s42Block496 (@treeBlock_merge 512 16 16 s42Check s42Block512 s42Block528))) (@treeBlock_merge 544 32 48 s42Check (@treeBlock_merge 544 16 16 s42Check s42Block544 s42Block560) (@treeBlock_merge 576 16 32 s42Check s42Block576 (@treeBlock_merge 592 16 16 s42Check s42Block592 s42Block608)))))) (@treeBlock_merge 624 304 314 s42Check (@treeBlock_merge 624 144 160 s42Check (@treeBlock_merge 624 64 80 s42Check (@treeBlock_merge 624 32 32 s42Check (@treeBlock_merge 624 16 16 s42Check s42Block624 s42Block640) (@treeBlock_merge 656 16 16 s42Check s42Block656 s42Block672)) (@treeBlock_merge 688 32 48 s42Check (@treeBlock_merge 688 16 16 s42Check s42Block688 s42Block704) (@treeBlock_merge 720 16 32 s42Check s42Block720 (@treeBlock_merge 736 16 16 s42Check s42Block736 s42Block752)))) (@treeBlock_merge 768 80 80 s42Check (@treeBlock_merge 768 32 48 s42Check (@treeBlock_merge 768 16 16 s42Check s42Block768 s42Block784) (@treeBlock_merge 800 16 32 s42Check s42Block800 (@treeBlock_merge 816 16 16 s42Check s42Block816 s42Block832))) (@treeBlock_merge 848 32 48 s42Check (@treeBlock_merge 848 16 16 s42Check s42Block848 s42Block864) (@treeBlock_merge 880 16 32 s42Check s42Block880 (@treeBlock_merge 896 16 16 s42Check s42Block896 s42Block912))))) (@treeBlock_merge 928 160 154 s42Check (@treeBlock_merge 928 80 80 s42Check (@treeBlock_merge 928 32 48 s42Check (@treeBlock_merge 928 16 16 s42Check s42Block928 s42Block944) (@treeBlock_merge 960 16 32 s42Check s42Block960 (@treeBlock_merge 976 16 16 s42Check s42Block976 s42Block992))) (@treeBlock_merge 1008 32 48 s42Check (@treeBlock_merge 1008 16 16 s42Check s42Block1008 s42Block1024) (@treeBlock_merge 1040 16 32 s42Check s42Block1040 (@treeBlock_merge 1056 16 16 s42Check s42Block1056 s42Block1072)))) (@treeBlock_merge 1088 80 74 s42Check (@treeBlock_merge 1088 32 48 s42Check (@treeBlock_merge 1088 16 16 s42Check s42Block1088 s42Block1104) (@treeBlock_merge 1120 16 32 s42Check s42Block1120 (@treeBlock_merge 1136 16 16 s42Check s42Block1136 s42Block1152))) (@treeBlock_merge 1168 32 42 s42Check (@treeBlock_merge 1168 16 16 s42Check s42Block1168 s42Block1184) (@treeBlock_merge 1200 16 26 s42Check s42Block1200 (@treeBlock_merge 1216 16 10 s42Check s42Block1216 s42Block1232)))))))
theorem s42Known : Known s42Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s19Stock) s2Stock) s0Stock) s13Stock) s29Stock) s32Stock) s5Stock) s8Stock) s9Stock) s4Stock) s40Stock) s16Stock) s20Stock) s17Stock) s7Stock) s41Stock) s14Stock) s39Stock) s28Stock) s33Stock) s27Stock) s25Stock) s15Stock) s38Stock) s37Stock) s36Stock) s35Stock) s26Stock) s34Stock) s31Stock) s24Stock) s23Stock) s12Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42StockWords s42Goal 12 := by
  apply lowerDag _ _ _ _ s42Autos _ _ _ s42Known _ s42Roots s42Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s42StockWords; decide +kernel
  · decide +kernel
  · simp only [s42Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((528899689047086967 * 18446744073709551616 + 528952465605228407) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 128) := [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0)]
  let goal : BitVec 128 := (528899689047086967 * 18446744073709551616 + 528952465605228407)
  have root : Lower (fullMask 128) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s42Stock
  exact hcsLower (n := 7) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.not, [17]⟩], 18⟩
end PEqualNP.Outside.V_meta_95969__k12_aux

open PEqualNP.Outside.V_meta_95969__k12_aux in
theorem PEqualNP.Outside.V_meta_95969__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((528899689047086967 * 18446744073709551616 + 528952465605228407) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((528899689047086967 * 18446744073709551616 + 528952465605228407) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
