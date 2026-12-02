import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128759__k11

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def target (x : Fin 6 → Bool) : Bool := (13889312364639311189 : ℕ).testBit (tableIndex x)

def wit : Circuit := ⟨[⟨.and,[5,3]⟩, ⟨.or,[1,2]⟩, ⟨.and,[7,5]⟩, ⟨.or,[4,6]⟩, ⟨.not,[9]⟩, ⟨.and,[2,9]⟩, ⟨.or,[1,10]⟩, ⟨.or,[8,0]⟩, ⟨.not,[13]⟩, ⟨.or,[14,11]⟩, ⟨.and,[12,15]⟩],16⟩

theorem upper : HasCircuitSize 6 target 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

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

def sBase : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def sGoal : Nat := 0xc0c0c001c4c45555
def s0Mask : Nat := 0x555500005555
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [1, 2, 3, 5]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 7, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : (Nat × Nat) := (0x160b8542e140b84c2e120b8442e160805420140804c2012080442016038540e140384c0e12038440e16030540c140304c0c12030440c16028540a140284c0a12028440a160205408140204c08120204408160185406140184c06120184406160105404140104c04120104404160085402140084c02120084402160005400140004c00120004400, 60)
def s0Witnesses := unpackWitnesses s0StockWords []
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xb60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b41b40b40b40b40b40b40b40b40b40b40b21b20b01b00b00b00b00b00b00b00b00b00b00b00a469679229208668607877427406866616416405675225204664414214013e13e0307037001 0x4002440324406243793031630263303f0283e01c3d0103592c2c6201e3143c0293b01d3a0111800839330380303792c36620303262b314250261d0083592c2f6262a620243261c314340261800833630320303192c306262f6202e314230261b0082d3182d6282c92c2b6262a620223261a314290261800828630273302692c256262462023326223142100820018203281f00c1f31c1e92c1d6261c6201b3261a31419026180081792d1692c1562b146271362612621116201032b0f3270e3260d31f0c31b0b3150a3140902b08027070260601f0501b040130300f02009010080000f 12 5 12 7 1 6
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x18924028600718010600a5701d5c0457330580c1692c51881492c480992630440c1192c3d898f6203cc50f628364b0b6262d880b0262d8c0a3302a4b0862621880832620c50800820ca0631c124b0262609880232608c50202608020292d064b0162b0589c162605884162004cac132704c98131f04c6c131504c50102b0409c10260407c101b0404c100f0402410080403c0 i
def s0Tags := dagTraceTags s0Mask 60 (dagTagBases s0StockWords 0xfff000000000000fc0ffffff000000fc0fff000fff000fc0fc0fc0fc0fc0 0xfffffffffffffffe38e38e38e38e389a69a69a69a69a6555555555555555 60) 6 s0Data
def s0States := dagTrace s0Mask s0StockWords 6 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 64 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 65 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 6 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 65 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 16 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 65 s0States s0Moves s0Links 0) s0StockWords 6 = true := s0RootBlock0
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
theorem s0Block64 : treeBlock 64 1 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 65 s0Check = true := (@treeBlock_merge 0 32 33 _ (@treeBlock_merge 0 16 16 _ s0Block0 s0Block16) (@treeBlock_merge 32 16 17 _ s0Block32 (@treeBlock_merge 48 16 1 _ s0Block48 s0Block64)))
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
  · simp [s0Cuts]
def s1Mask : Nat := 0x55005500550055
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [1, 2, 4, 5]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 8, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s1Sample : (Nat × Nat) := (0x1a0d86436180d84c36120d844360a0d820361a0806420180804c201208044200a08020201a0586416180584c161205844160a05820161a0486412180484c121204844120a04820121a0186406180184c061201844060a01820061a0106404180104c041201044040a01020041a0086402180084c021200844020a00820021a0006400180004c001200044000a0002000, 64)
def s1Witnesses := unpackWitnesses s1StockWords []
def s1Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x4cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc0998133026604cc099813286640cc61970f2e025c04b2396032b865704a459481290250149c29305248e480c8e1900f1f863f047458e811d023a047408e811d023a047028e011b8637046e08d831a0a330c6228b0b15862b045608a83140a270c4e089831302250c48189011202230c46088c11182211442087870e86163c2a185410a82102c1e183830686063c06380830102010c0018001000200040007fc2ff05fc13f807f00fd85fb03ec57d80fa85f503ea07d40fa05f30be607c82f885f00bde17bc0f781ee0bd8279caf20de403c8077caef81df03b457642ec81d903b017600eb85d60bac07542ea81d5039e673c0e705ce039a17302e601cb0b8877100e201c30b8227002df85bf037c16f42de81bd037a06f02de01bc037806f00de01bb0b7606e06dc01b8036c26d80db01b6036a16d02da01b2136406a90d485a90350169c2d305a50b4816900d201a2134406880d101a10b4016800d0019f0b3e067c0cf819d133a06702cd859b033606682cd01971b2e06582ca09930b2606444c6158a131406280c29585030a0600ac0017f0afe05e8abb8d7702ec15d04b9857302e605b8aadcd46aa69249da8bc102a9ecc39a069ccc6696d029de49548470e90199c2c38488076d0ae00b5401a8001 0x5cc071543305b18c15392c5a58a55c6203d4c995432550cc510a0085498c1720285c40716f01c5c00a15b92c4e5881093145bc0a9360085b80d16d0285b18c13601c5ac0716a0105a18c1653305a407166030554cd16892c58d881453293d4c99673144b809508008598cc16592c589881513264f0c516400858d8c162330584cc16001057ccc15e318574071509305700a13a92c419880f731456c0a4f60085698c15901c5618c1576245580a13601c5558d1559305500a148324524c6129630458c611800c4d80715092c4f5881053145500795301d548038f50085440c15092c5398812d325410c50f500853cc614f6285040c13d92c5398812c32540cc5143026534094f50084718c12b0305300314c31c52c0c0f5324528071466345258a14831c520cc14792c51988145326508c51020085100c1430305040c1426343d4cc1416305000913f0284e4cc13e0104ea4b1016203dcc513d0113d00213c3304ec0c1380244ea4b1006204dcc98f63143d00213992c4e18a5376203fcc51360084d4c91340284cc071326304c58c13292c4c5880f53264c0c512a0254500212f0304b98c12d9304a40712d92c4b1881253264acc7913314470079280084a98c122024490061296304a18c127330498cc126930494cc125630490ca12201048ccc12203048409120930470cc0f53184824b11f62046cc991c31a468c511902645c0351200847a4c11d0344718c11b6304698c119630460c711601c45d8c1163304540d11333043c0d11433044d8c1126304458c11033043cc910e3244340d10c01c42d891056304280710692c405880f7314424074f3008420cc10703041a4b104626401880f63143cc0210592c411881033143f00a4f5008408cd10192c401880f43143fc098f30083f98c0fd3303f0c90fb3243e80d0f901c3e1890f792c3d9880f53263d0c50f30083864d4da93132e4b0c16352d58c8bc6312d18c08b6201f0cd4743310a8c50f202a3c4098f001e3bc074ee01c3b4068ec0123ac038d492d32a4b0a962b28989c976212298806832b178c9c5331f118c6c3a3150a4c50ea02b3a409ce801f39c074e601b39404ce400f38c0241600838b0e0e192c365898d862534d880a8335380cc8df331378cc0bf3292ccc988931419c0d4dd0323700c4db0301cc0942800836b0e0d99363624d4d292c35d880b2332358c749a319220c50640293540745601909c020d4c3834e4d8d29322c58c8a56292858948762018cca45d325098c50d10363400c8cf01e338068cd012330038cb92d32a4b0be62b2ed89cb0626259884866201e8cac72327148c7c4531b0e4c54253143240acc802731c07cc601b31404cc400f30c0241600830b0e0c192c2a18d4c06312fd8a4be6202e8c98b9325254c50510352f40c4240082f30e0bb92c2e98d8b96352918a8a0626251880b832a268c98b73141c00c44a01d110064b60110f8034230082d64b4b492c2cd8acb26272c5884b06202bcc7cae31b2b4c54ac3141d80ac710271bc0946201f17006cab0132a803c38009088020a9c382a24d8a793229a4b0a5620290cc89f31a278c64933141340a4a302510c0342100828b0e0a192c2818c89f62a2798a492620274cd89c33526ccd09a332264c5060029124074980110f00342000825f0e09692c2558d89463224d8a892626120c744231907cc50910362400c88f02a2380988d0122300388b92d22a4b08962b22189c876212198807532b1b8c9c5f31f16cc6c37315078c508502b21009c8302620807c8101b20004c7f00f1f8024160081f70e07c92c19d8d47b6311e9880513351e4cc8783311dccc0763261d4c506d0261b0094360081d30e0739351ca4b0716321c18c46f6301b98806d3361b0cd45a3260d4c506b02a1580986a01e0f8068690081a30e06793619a4c86592c1918c863620188cc84d329184c946031917cc505901a1600643400817b0e05d92c1718c85b620168cc85932a160ca44731e0ccc50570361580c85501e0f00685400814f0e05292c1458d85063213d8c44e6301358a84c62612d8804a332124c984831411c0984100e1000343200811b0e04592c1118c84362a1098804131e100c74313140fc0d83e0320f40a83c0260ec0203ac380e64b0386320dd880363360d4cc83432a0ccc983231e0c4c68300360bc0c82e02a0b40982c01e0ac0682a92d0a64b02862b09d89c266210958802432b08cc9c22326084c7c2031b07cc541e3140740ac1c02706c07c1a01b06404c1800f05c024160080564b41492c04d8ac126270458841062003ccac0e327034c980c31f02cc6c0a315024c500802b01c09c0601f01406c0401300c03c020090040200000f 15 5 12 9 1 6
def s1Data : (Nat → Nat × Nat) := fun i => decodeNode 8 20 0x1cf2028ec01cec028ea02ae8034e5028e5630e401ce3010e301ce292cdf314df330de92cdc008dc630d4330d4330d2010cf330ce318ce01ccd028cc029cb630ca01cc7630c6624c6028c5930c001eb501db500eb5030b492cb1628af620ad025ad31cab030a901ca3628a13309e92c9c6209c3269c0309a030966349363091024900288d0108c0118b3308a0308a92c8792c84629846208400884324830288001c7e92c786207831478030766307492c706207031e706306d6306b6306a33068930636305b3285b33058030580245492c4f6204f9304e0344c6304b6304a630496304831c4563041330400343d3303763036630336303133031324313242f0342e01c2e6242d01c2b01d2a330290302992c2692c2362023314233342192c1f6201f0261f6301e3301e3241e3241c0341b01c1b6241a92c176201732617314170081702a160261601e1601d1601c1601a160121600e1602b150271501f1501d1501b150131500f1500915c381492c14332143311433014032140311403014c381393613935136201331d1301d13c38129361293212036120321201e1201a120121200e1292d1192c1102b110271101f1101b110131100f1100911c381092c1063110629106201003110c380f92c0f6360f6350f32a0f3140f0110f92d0e92c0e62b0e6270e6210e6200e31f0e31b0e3150e3140e0130e00f0ec380d9360d9320d92c0d6200d3320d0250dc380c92c0c6320c62a0c6290c3360c3350c3340c3320c3140c0110cc380b92c0b6360b6320b62a0b6260b0360b0320b02a0b0260b0120b00e0b92d0a92c0a62b0a6270a6210a6200a02b0a0270a0260a01f0a01b0a0130a00f0a0090ac380992c0963109620093320933109330093260931409c38089350892c0863208631086300862008336083350802a0801e0800808c3807936079320792c07632076200733207325073190731407c380692c0663206620063320632a0632906036060320601e0600806c380592c056360563205631056300562a05626056200533205326053140502605c380492c046320462a046200431e0431d04036040320402a040260400804c380392c036320362003336033320332a033260331e0331a03036030320302a030260301e0301a0392d0292c0262b0262702621026200232b02327023260231f0231b02315023140202b020270201f0201b020130200f02009020080292d0192c0162b0162701621016200132b01327013260131f0131b01315013140102b010270101f0101b010130100f01009010080100f00 i
def s1Tags := dagTraceTags s1Mask 64 (dagTagBases s1StockWords 0xffff000000000000ff00ffff00000000ff00ff00ffff0000ff00ffffff00ff00 0xfcfcfcfcfcfcfcfce3e3e3e3e3e3e3e39a9a9a9a9a9a9a9a5454545454545454 64) 7 s1Data
def s1States := dagTrace s1Mask s1StockWords 7 s1Data
def s1MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s1Moves := dagMoves s1MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Autos : DagMovesOK s1Mask s1Goal 64 s1Moves := dagMovesOfCheck (by decide +kernel)
def s1Check := dagCheckNode s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) 372 s1States s1Moves s1Links s1Sample s1Tags
def s1RootAt (token : Nat) : Bool :=
  let s := rootState s1StockWords 7 token
  !dagAllowedRoot s1Witnesses s.2.1 || dagLocal s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s ||
  dagRef 372 s1States s1Moves s1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RootBlock0 : treeBlock 0 16 s1RootAt = true := by decide +kernel
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 372 s1States s1Moves s1Links 0) s1StockWords 7 = true := s1RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block16 : treeBlock 16 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block32 : treeBlock 32 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block48 : treeBlock 48 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block64 : treeBlock 64 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block80 : treeBlock 80 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block96 : treeBlock 96 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block112 : treeBlock 112 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block128 : treeBlock 128 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block144 : treeBlock 144 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block160 : treeBlock 160 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block176 : treeBlock 176 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block192 : treeBlock 192 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block208 : treeBlock 208 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block224 : treeBlock 224 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block240 : treeBlock 240 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block256 : treeBlock 256 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block272 : treeBlock 272 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block288 : treeBlock 288 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block304 : treeBlock 304 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block320 : treeBlock 320 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block336 : treeBlock 336 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block352 : treeBlock 352 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block368 : treeBlock 368 4 s1Check = true := by decide +kernel
theorem s1Blocks : treeBlock 0 372 s1Check = true := (@treeBlock_merge 0 192 180 _ (@treeBlock_merge 0 96 96 _ (@treeBlock_merge 0 48 48 _ (@treeBlock_merge 0 16 32 _ s1Block0 (@treeBlock_merge 16 16 16 _ s1Block16 s1Block32)) (@treeBlock_merge 48 16 32 _ s1Block48 (@treeBlock_merge 64 16 16 _ s1Block64 s1Block80))) (@treeBlock_merge 96 48 48 _ (@treeBlock_merge 96 16 32 _ s1Block96 (@treeBlock_merge 112 16 16 _ s1Block112 s1Block128)) (@treeBlock_merge 144 16 32 _ s1Block144 (@treeBlock_merge 160 16 16 _ s1Block160 s1Block176)))) (@treeBlock_merge 192 96 84 _ (@treeBlock_merge 192 48 48 _ (@treeBlock_merge 192 16 32 _ s1Block192 (@treeBlock_merge 208 16 16 _ s1Block208 s1Block224)) (@treeBlock_merge 240 16 32 _ s1Block240 (@treeBlock_merge 256 16 16 _ s1Block256 s1Block272))) (@treeBlock_merge 288 48 36 _ (@treeBlock_merge 288 16 32 _ s1Block288 (@treeBlock_merge 304 16 16 _ s1Block304 s1Block320)) (@treeBlock_merge 336 16 20 _ s1Block336 (@treeBlock_merge 352 16 4 _ s1Block352 s1Block368)))))
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 8 := by
  apply lowerDag _ _ _ _ s1Autos _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · simp [s1Cuts]
def s2Mask : Nat := 0x5555555555555555
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 2, 3, 4, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 10, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s0Fact]
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s2Sample : (Nat × Nat) := (0x1e038740e1c038680e19038600e16038540e140384c0e12038440e0e038300e0a038200e1e030740c1c030680c19030600c16030540c140304c0c12030440c0e030300c0a030200c1e028740a1c028680a19028600a16028540a140284c0a12028440a0e028300a0a028200a1e02074081c0206808190206008160205408140204c081202044080e02030080a02020081e01874061c0186806190186006160185406140184c061201844060e01830060a01820061e01074041c0106804190106004160105404140104c041201044040e01030040a01020041e00874021c0086802190086002160085402140084c021200844020e00830020a00820021e00074001c0006800190006000160005400140004c001200044000e00030000a0002000, 128)
def s2Witnesses := unpackWitnesses s2StockWords []
def s2Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x14b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296e052dc0a5b814b70296c0d2d41a5a034b402968052d00a59834b3029640d2c41a58034af0695c0d2b41a56814ad029580d2b00a56014ac02958052b00a56014ac02958052ac1a55814ab02956052ac0a55814ab02956052ac0a55814ab02956052ac0a55814ab02956052ac0a55814ab029540d2a80a54834a902952052a40a54034a802950052a00a54014a802950052a00a54014a802950052a00a54014a802950052a00a54014a802950052a00a54014a802950052a00a54014a802950052a00a54014a802950052a00a54014a802950052a00a54014a80294e0d29c0a53814a70294e0529c0a53814a70294e0529c0a53814a70294e0529c0a53814a60694a0d2901a51834a10a9363526c0a4d03499069300d2600a4b054901a91e0d2342a468148c06918052300a460148c029180522c1a450348a02914052280a448348806910052200a44014870690e0521c0a43034850690a052140a4281485029080d2100a4183483029060520c0a4103482029020d2040a408148102902052001a400148002900051f82a3f0147d068fa051f40a3e8147d028fa051f40a3e8147d028fa051f40a3e8147d028fa051f40a3e8147d028fa051f40a3e0347c028f8051f00a3e0147c028f8051f00a3e0147c028f8051f00a3e0147c028f8051f00a3d8347b028f6051ec0a3d8147b028f6051ec0a3d8147b028f6051ec0a3d8147b028f6051ec0a3d8147b028f6051ec0a3d8147a068f20d1e40a3c81479028f2051e40a3c81479028f2051e01a3c01478028f0051e00a3c01478028ec151d41a3a81475028ea051d40a3a81474068e60d1c81a3883471028e2051c40a3881470068e0051bc1a378146e068dc051b80a360546c028d8051b00a360146c028d8051ac1a358146b028d6051ac0a358146b028d6051ac0a358146b028d6051ac0a358146b028d6051ac0a358146b028d6051ac0a358146b028d40d1a41a3481468068ce0d19c0a3381467028ce0519c0a3381467028cc0d1941a3281465028ca051940a3281465028ca051940a3281465028ca051940a3281465028c61518c0a3181462068c4051880a3101462028c4051880a3101462028c4051880a3101461068c2051840a3081461028c2051840a3081461028c2051840a3081461028c2051840a3081461028c2051840a3081461028be1517c0a2f8145f028bc0d1741a2e8145d028ba051740a2e8145d028ba051740a2e8145d028ba051740a2e8145c068b60d16c0a2d8145b028b40d1680a2a8b455028aa051540a2a81454068a80514c1a2981453028a60514c0a2981453028a60514c0a2981453028a60514c0a2903452028a4051480a2901452028a20d1440a2881450068a0051400a2801450028a0051400a2801450028a0051400a2801450028a0051400a2801450028a0051400a2801450028a0051400a2801450028a0051400a2801450028a0051400a2801450028a0051400a2801450028a0051400a280144f0689c0d1380a270144e0289c051380a270144e0289c051380a270144e0289c051380a270144e0289c051380a270144e0289c051380a270144e0289c051380a270144e0289c051380a270144e0289c051380a270144e0289c051380a270144e0289c051380a270144e0289c051380a270144e0289c051380a270144e0289c051380a270144e0289c051341a268144d0289a051340a268144d0289a051340a268144d0289a051340a268144d0289a051340a268144d0289a051340a268144d0289a051340a268144d0289a051340a268144d0289a051340a268144d0289a051340a268144d0289a051340a268144d0289a051340a258544a068920d1240a248144902892051240a248144902892051240a248144902892051240a248144902892051240a248144902892051240a248144902892051240a248144902892051240a248144902892051240a248144902892051240a248144902892051240a248144902892051240a248144902892051240a248144902892051240a248144902892051240a248144902892051240a248144902892051240a248144806890051200a240144802890051200a240144802890051200a2401448028900511c1a23034460288c051141a22814450288a051101a220144402888051100a220144402888051100a220144402888051100a220144402888051100a220144402888051100a220144402888051100a220144402888051100a220144402888051100a220144402888051100a2201443068860510c0a2181443028860510c0a2181443028860510c0a2181443028860510c0a2181443028860510c0a210344202884051041a200343f0687e050fc0a1f8143f0287e050f81a1f0143e0287c050f80a1f0143e0287c050f80a1f0143c0a8760d0ec0a1d03439068700d0e00a190d43202864050c80a190143202864050c80a190143202864050c80a188343102862050c40a188143006860050c00a180143002860050c00a180143002860050c00a180143002860050c00a178342f0285e050bc0a178142f0285a150b40a160342c028560d0ac0a158142b02856050ac0a158142b02856050ac0a158142b02856050ac0a158142b02856050ac0a158142b02856050ac0a158142b02856050ac0a158142a06854050a80a150142a02854050a41a14034260a84c050941a1203424028460d0881a11014210683e150781a0c8b4170a82c0d0388a068340b0a8140d0280a04834090280e150181a03014001a800050000a00014000280004ff829fe053fc027f60cfe039fb053f30e7e214fbc29f50b3e80a7c434f8809f0053da1a7b20cf6019eb053d6027ac04f5809eb013d5067a80cf4829e9013d2027a404f4419e8033cf0679a14f2449e18d3c30278604f0819e0833c10277634eec09dd813ba067720cee019db053b40a76804ed009d9053b00a75434ea029d10d3a20274014e6479cb073930e7201ce3829c5873880e71004e1439c1073800a6fc14de849ba8b3720e6e20cdb449b5073680a6c62cd8429ae0b3561a6a814d4439a80334c126921cd1449a203344026860cd04299e0b33b0666e24cdc099b813340e6660cccc09990332e126561ccac09950332a0264e1cc903992013230664604c80398e0931c0263804c70098c873170a6281cc4c19888530d126180cc300985053070e60e04c103981833030260214c00197e092f4225e414bc02976092e3265c40cb88096f092de025b22cb60196c012d3165a40cb480967872cb1259214b201964012c11e5800caf8295b8f2b60656814ad00959832b00e55a1caa449510f2a10653244a60194b832950a5280ca5009488728f0a5181ca282945012880a50c14a10293f8b27a164f0149dc19379126f024da149ac293485264164ae6c94c4923992460647a4c8d0991905225364480c88c190c952170a42e04834a906032071640a148101902012010e3fe147f818fe051fc023f4147e808fd011f02a3da1c7b018f6011eb063cc2c79028f2011e4023c21c78408f0031de0a3b81476c18ec071d60a3ac0475808e7111ca123940472028e4011c80238e0c71818e00d1bf0637e046f038dd831bb023740c6e808dc831b902372046e408dc811b9023700c6d828da831b5023680c6c828d9011af0e35c0c6b418d6031ab063464468c08d0851a00632c5465808cb011950632a0464c28c903192023240464418c803190023200464008c78318d0a3180c62c18c58118a0630e1c61428c2031820a3040460808c083181022fe145fc08bf0317e022f8145ec18b895170062e0045bc18b78116f022dc0c5b418b68116d022d80c5b008b5051680a2cc1458c38b103162022c20c58018ae0915c022b60c56c08ac071560a2a03453c18a48d1431a28604500389e091390e2700c4e0089a871330a25c2c4a8489111121062400c460888c011111e20e544181882051020a200143f8287e830f4261e8043cc1879030f00a1dc143b80876830ec061d4143984871090da221b4043545869850d2061a01433c1867030cc0a1960c32c0864850c80618a1c3101862010c402188042fc585f030bc0a178042ec185d810ba06174042e4185c810b902172042d8385a830b50216a042c44858810b006160042b82857010ad0615a042b40856810ab0a156042ac0855030aa02154042a80855010aa02150142a00854010a80214c142980852830a30a1440c280284f8309f0213e0427c084f8109f0213e04274284e8109d021380c270084d8309a061301425c184a07094021280423868468308d0211a042301845050880a110042200844010860a10a0c214084203084021060c20818408307f0a0fe041fc083f8107f020fc0c1f8083f0107c0a0f60c1e0383c01078020e4341c4183803070020e0041bc18378106f020da141b018358306b020d2141a4083481069020d00c19c183303066020cc041980833010640a0c60c184282f8505f020bc0c170282d83056160aa0c13878260504a0a08c2411808218704206080140e8681c8303806068240d0081887031020582c0ac18130b0230e0401c080080e8701b0a03604060380a870120e01a2c02058030500505ffe33ffc07fc8cfec35fd60bfa427f402fe801fcc13f9807f300fe505fca03f9017f182fe301fc213f8407f080fe005fbe0bf7c07ee84fd521fa613f3857e586fc225f820bf0407df84fbe05f6e3bedc07db02fb601f6813ed007da00fb401f660bec817d900fb009f5e0beb427d506faa01f5403ea807d482fa709f4c0be8457d002f991df300be5c17cb80f9605f2a0be3c67c780f8e05f1033e1c17c380f8509f080be1007c086f7e0def813df007be00f7c01ef803dec17bc84f7805eec13dcc37b902f7009ee003d9c97b284f620dec013d7827af00f5c09eb803d6c17ad80f5909eb203d6017ac00f5801eae0bd5817ab00f530de9a33d2837a308f3d25e780bcf0079b8af3605e6a0bcd4079a80f3309e6603ccc079884f3005e6003cc0079800f2f05e5e03cb4279602f2b05e501bca0079400f2801e4433c88079100f2201e4403c88079100f2201e4403c88079100f2009e3e0bc7c078f02f1c09e3413c64178794f0b11e1213c20178382f0701e0c0bc18078186f0301e040bc04178080f0101dfe13bfc077f02efe01df813bf0077e00efa09df403be8077c82ef901df203be0177c00ef801df003bdc177b80ef605dec03bd8077b00ef505de80bbb0877582eeb01dd40bba8077482ee901dd00bb9c177302ee601dcc03b98077300ee601dca0bb94077202ee401dc803b8c177102ee201dc403b88077082ee101dc203b74476d84eda05db20bb64076a88ed20dda20bb3c276702eca11d9013b1c176380ec311d840bb08076100ec201d820bafc275f80ebf01d7e03af8175c0ceb021d5a1bab407530eea409d3843a68274892e9005d2003a24774306e8505d0a039fc673f80e7e05cfa0b9ec273d02e7905cf2039e0173792e6e05cdc039b4173680e6d01cda039b4073602e6b05cd6039ac073580e6b01cd6039a4273402e6705cca13994073202e5c21cb60b96c072c84e5805cb003958272a82e5405ca60b94c072980e5109c9c1b938072700e4c09c9413920272400e4801c9003920072382e4701c8c0b90c372180e4205c820b8fc271f80e3f01c7c0b8f8071f00e3c09c760b8e8171b08e330dc66038cc07170ae2e01c5c038b4171680e2d01c5a038b4071602e2c01c58038b0071600e2c01c58038b0071600e2c01c58038b0071600e2c01c58038b0071600e2c01c58038b0071600e2b05c540b8a8071482e2709c4e0389c071380e2509c4a03894071280e2501c480b890071104e2009c3e0b87c070e84e1b09c340b864170c80e1901c300b85c170b02e1409c260b84c070884e1101c1c1b830270408e0705c0e03818170300e0019c000380006ff82dff01bfe037fc06ff02dfe01bfc037f806ff00dfe01bfc037f806ff00dfe01bfc037f806fe82dfd01bfa037f406fe80dfd01bf80b7f006fd82dfa05bf20b7e406fb84df509be80b7cc16f788def01bde037bc06f48cde901bd2037a016f400de801bd0037a006f400de705bcc0b79806f300de601bca0b79406f280de405bc21b78406f002dd821bae0b75816eb00dd601bac0375806ea04dd401ba60b74816e882dd005ba00373c16e780dcf01b9e0373c06e684dcd01b9a0373406e506dca01b901372006e400dc609b8c0371416e202dc305b7e236fc06df80dbe05b78136f006de00dbb05b740b6e806dd00db905b72036e406dc80db901b6e136dc06db02db601b6c036d806db00db505b6a036d406d984db301b66036cc06d980db205b620b6b836d700dae01b522b6a406d402da801b500369c16d380da509b4a0368c26d180da301b440b68806d082da101b400b67436ce80d961db2a0b65406ca02d9305b260364c06c980d9301b240b64806c900d9201b220b64406c880d9101b220364016c782d8f01b1e0363816c700d8d05b1a0363406c680d8d01b141b62416c384d8605b081360436c002d8001af62b5ec06bd02d7a01af4035e806bd00d7a01af20b5e406bc80d7805af0035e006bc00d7705aee035d816bb00d7601aec035d806ba04d7401ae8035cc16b980d7301ae6035cc06b980d7205ae20b5c406b802d7001ae0035b826b700d6e01adc035b806b700d6e01ada0b5b016b504d6a01ad20b5a016b382d6509ac80b58c16b102d6009abe0b57c06ab90d5701aae0355c06ab02d5409aa02353c16a684d4719a8c0b51806a204d4209a7c234f8069c8ad3805a70034d8269908d2e11a58134b0069504d2809a4e0b488568f86d1c0da2e2b44c468884d1005a162b42c06830acf9359f00b3dc167b02cf5059e6133cc067902cf2019e0133c0067782cef019dc0b3b8067700ced059da033b0167504ce4199c413380266d0ccd9059b00b34c566980cd1099a203340166800cd0019a00333c166780ccf0199e03338166682ccd019980b32c166580ccb0199603320366208cc01197c132e4565c80cb9019682b2d0065a00cb4019621b2c0165782cae05958132a4365402ca8019462b28c065102ca20194403284165080ca10194203284065002ca00194003280064f82c9f0193e03278164f00c9e0193a0b270164e00c9b059360326c064c84c990193203264064c02c970592c0b250264982c93019240b244164784c8e0591c03218864300c81158e86b1892626aac481586c9309cf60b22c111580672ff465f81abe7257a6a2f14e5d82aba13d7247ae14d5bc98b664d6be3ad3915a38eb364566422cb8459214b1a2962052c30458486afe2d5e852ba4b56ca0acd31566d2a795546a2a7a4d4caaa94d251eaca1c85414927e124f4209d4513a21a6fd24dd889ad393580a6a434d0129982130e8a61814c2829763d2e22a57d24ae069522927ca24f8049a9292e1d25a0a4909491049114521a223f1147d828ec3d1b68a344a463948b15915242270d4462087f350e85a1b4743194861090b04a15c14279084e0508a4a11014220083c210760a0e814189282825034720488404147f648fe619f94e3f1067d144fa009f1c93e2067b734f6819e8923d08279728f2819e1cd3c10a77048eba99d38f39f207332ce3ab1c4ca3829c6f540dd849b84b368a06cc14d7299ac873512069f0cd3621a40b33daa67a04cf2099bca32fa064e44c9421920231f9263c0cc70218acd3128c6163cc261982c8301125ef4cbde017a852ee9a5d910baa21724c2e3845bf20b6e416d812d7105ad04b3e7167812ce0458c40b06495e0b2ba8656a2cad01158082af0455524a70e94d432980a52724a4a1148c228d9051518a16514203283044ff1c9e6613b46272124d3449a4093288264044b64896c012b882560449d3c9302926002471448d04914191f4d23c0a477048ea111b872309a45b188a449101221f8243b10852910a402110e41f0c8227103c220588409088120100871fc143f50c7c888f8c11ec943d8047a040f3821df203b32c74878e7081c89637d506f220dc481b19c35d186aa40d1ce1a1883343c66218c8ce190843182462a18c20d182862f7385e620b89116f862d2345a208b248163062b73c56620a90f148a62823c4e6789a0b129aa2482c476688b8d1129221834414707ecf0f8161e91c3b86873cd0d5c819a442f8f05bcd0abb013c6c23ee8440f07c300da78194802b5d048b8079600bcd8109c011be01340002900001 0x28258a1412c50a08628503b1428164d1408c50a04628501b14280a4d1402c509fb6284fd31428198d1408c68a016344fe49a27eccc1412020a080104f281828240a14100389ff6264feb1027d8c993da6289e50254f0804281ccc1408038a0601c502b1828100a13f8c40a03326501192a7c4c513f404c9df00850080e28000a13fe0209fe0304fe80e27f00a13f60209e901c4f881227680413f40389e10304fc98c27e58a13f2c609f80184fc31427d4cc13f0c609e901c4fa00e27dd8a13ecc509f43284fb80e27d80413d20389f50244fac9827d18a13e80389f00304f731827cd8a13e60609f10244f931827c40913e2c509f16344f801827c18a13e0c509ef6284f719827b98c13dac509ec3304f680e27acc913d40489ec9344f531427ae4d13d92589eb6204f5193275cc513d20109e96284f4b1a27a18a13cec509e69344f2c9a27940713b40209e43244f181227924c13c72609e23304f149a27880c13c2c509e10304f0314277d8a13bcc509dd9344ed314277d8d13ba6609df01c4ee018276ccc13bc0609de3304eec9627718993b6c409d93264ec18a27680213b2c509d90304ec3142760cc13ae0489d76284ebb1a27598a13ab8789d432839001a274c0a13a58789d193c4e849e273c0d11a667878631c38f00e27340a130d87097b93641bb101becc5139c05299f9404bd31a27398f133d26a98592c4bd3152734cc91a666283b31440781a9be802112387877d63c4e60062730c713960508ea63c4e580e25e58d130925897962a4e53102370cc907e6286f90084e481a27180713900689c70283acb1e23418f13920509c801c467b1e271c070ef0c789c60283ae80e25e18d12eec509c40284e100e1c724b138ac548d533243418a1a980213880689c101c4c1c9625e18a9386c408d433243398a1a940213840689c10284cdc9aa60a4b12ecc5470b33238a18a1a900213780389c06343e39a026fccd137c6809bb01c3c1b141e10ca11180209bd3184deb1425d25013760509bc63641d18a1f180a4dec010981c384ba49b20e5880dea6289bb0364dc00926e40d12e7280980c384b9c9b26ea4b111ac406f43144dc80ea6e00a13700689ad01c4da82026b00a13680809b10344b94a025c64d13660689b00284dbe1c26da4d90c6c407423144da814a6d00753660809af0284bfe1c25ca4d93652588626203a098a26c40753600809af0344bf61c25c24d935cc407403144d681b26b00a4edc03a93b6284cc99e26440f1284c5077933c4c801e25058a133067870f03c4a049a26a00412812689ab01c4d38082338cc90bc6286f100849fc9a26ac0a134c02070b33244118a1bc00213540509a901049f49a1fa40f127b2689a80344d38142698071278c508cc33242e98a1fa40c4e560107200344d28142690071276c509a363c49db14265ccf131607893a6284d119e26280f127326899f01c4d0c9e24e64d132cc7898933c4cf00e24de4d132a6789369344d031e2620cf133e06899e02849ab142674cc93386628873144c78191bb802126926899b01c493b142668cf0e1e07899a03c49349a26640a10ae038998010492c9a2638cf10520389216284c699e22080f110e0609950283a918c265c0a0eba03899462037698a26580a532a03c76e01d43f81e26530e0dd86287550324c9818a4818a0ef267899203c48fb142648cf123d2689910284c800e1ba404123b26898e63c4c780e24658a131d87098d3144c600424618a131867872b03c3a880c232d8f131605098a01c42db10261cc5131205298801d4c3e1c2328cc90b46288c893c4c281423258c90acc406e8314463b1e261a4f130a068777632463b18a219880dce6289840344c181a26080a10a92586e66204c0814a0ce4b0dcac409810354c002025fc1012fc06896293c4bee1e24e6501188c7897a01c404499258a4c52b325893b6364629992148c50f7e03a6e400849c4a025f007126f2808c333c4b061e24da5012f6c7897a0344b1c9925424b1274c6c9356343bb199230ccc510a6287bd01d37180425e40d12692809780344bb81425d80712958708506203de1949b88c512e803a9750284a761c20c9880f746526e13144ba01aa5cc1012e40809710344b801425200d12de05096e01c4b680825b18f12d267896a03c4b661c259a4c92b72587763324b598a1ee0074dc001096a33c3db9941ee40a12d38709659324ad4962304cc909c62896801d4b380425881012cc67896503c497ca0243e4c125cc8091432448249825918d121204893294046031e25200d12c603894dc384263101ed8ca4dbc6289620364b081aa5800752ae07894dc38498c9b22fd8c9096c407b532936e98a25640c92be06295e3244af31a25758d12b804895c3344adb1e2568cf12b207892d9404ab81e20224f1258c6895833c4abe1e25580a12aa0509540104a998c1ed00a12a405095101c49562022fa4f12946789500284a7808212a4b0f66c6a6dc6204a7014a53404525326894c63c4a581a252b0e125126c8bd632424b101ec8ca4db66289490294a4004251c0d128c0389456243d899a25100d128605092663c48f19e24ec0a1284038941010499c9924c24c52572588f363545e3192121880fd06626da3144a0014a4fc07527c02493d01149e00824ca4c1176c6093b02849d00e24aa4b124ac648476203d719aa474cc8db262893902949c01324dc07926c03a93501c49a00722e4cc126787093292c498b102490cc917464c8463143d681aa4700c8db0010930c38496c9624bd88124666492e31d42298a246c0c8fc40326d7008496c9824b00d125787092a92c49131923bd8a5170c4c8446203d619aa468cc8fce64a6d631449401924a40a525004c92703c47731a249b0e124b258924626491b12a48988124262891f03548c8191f98094daa01092033c48f998247b0e123b25891c62648db12a4698812326648ed32945b993210cc51230010913630404498245590122cc6877633048919224458c122e0508e732448b49e24564c12206307a43283d2814244e501228c6890f3344883142438cd1227870912932488c9624418d91ce66490d3143c08149e8c074ed401a6d1008487c9e24398d11d267890d63448419820224c1214c8090b63445a99e241c09120c66090c028485c9e242a4c120a0307816344843201e898d12126689040343d0b1a1f94cc120a6507e20303c019a1da806121187090793248349624158d916866478032942098a240402120927890364048119e1f900f120266879f32847cb1a24000711178708fa92c47cb152398cc90c86286ce00848001423fc0d11fc05071e01c47eb1e23f00d11f72788f393447949a20a40711dcc508ed62847d01a20a00a11e52808f903441380e23df0f11f00788f163447832023df0e10112648f692c47a31b2390cc911262879e01d36680423be4d11ea0788f4630479e1c23ca4b11e2c4c8f0625477b1023b8cc91106288ed0324760129b300211d92688ec94047581423ad8a11a60508ea03446381a23898d11860508e132847031a239cc911d0c688de62847498e23a4cc11d06488e763447301423940711c927882602847180e2374ca11c52688b301c46fc9a238b0e11c32648e092c46fb102374cd51bc64c8843143ce80e9d9c034d960108dd62846e014236c0f11b40788d902846c01a235c0a0eb2c487663183ac3121d94c60f3ac507573183b20061d8cc6118ac688d601c464c9623158a90ca6286ca00846b01423540d11a805081301c4624a023480711918708c49364303101b24c511a603c8d101d46981a231f0e118726c82a62045999b2230c50d900108c6c3846149b2199880d8e6288d2036468814a34010119e06881002845e49a23380a119a0388cc01045dc9a232ccf10520388b7628465e1c22a8c511940108c9034414014214e4b0d8ac408c803546381523180a51818788bb94046281a209c07117d8708b2629427b101e70ca4d886288c403546180f23080751820788b964046061c22fe4b1174c6c8b131d45418a1f840c4f3603a6c300845f61c22e24d9160c528a76203cd1949b08c5117a0648bcc3845dc9622e9899172c4a8b862045318a1e640d516e0647e002536080422d8c9116cc688ae62845ae1e22d009116866879732845949a22cc07115f2688b2c38458c9922c24b115ec408ae32645698a1e5807513c01a6c000844601421f4cf115ac5087c03c456b1421ec0f10ef87887433c45601a22ac0a114cc508aa33c45481e221c0c10a78706bf6204431992294cc509f8708a8932453c9622998d8f2a63a6be31444281922900c514b8708a493635eb102288cd91180108a3c3c45101e22858f114006889f02844e98c2270c60f2cc5089b00c44d18c22758a0ed002089c62844f314226cc7113205089e62844ee1c22724b1136c5489a31444c00422658a113063874603c44b81422470f112c06889502842b80e2250041126678893c38447999220cc5112401089101c3889981d88030e1667870a034448014223c0f0e2267875103c4470141d7407111802088d03441b80e22300a111606876e02843f81e22218d10fc06088a03041531e2198cf1110c5088703044319e22264f1110c6888503c43361c221e4d510d25888562a35c18a1d7402105407887d33c44231421f00f1108c5087b03c44199e22080f10f407882a03c4408141de18f0eeec7888093c3bb19e20a98f10fd26887f63c43ec9e21fa5010f8c7887902843ee1c21f24d90f6c6c83862035b98a20980210f587887962841319e1de4cf10f007887733c43be1e1c280d10ec05087533043a19e21d18f10e468086e33443699a21ac0d10e60508700344348141c2ccf10d6c6887362843781421cb0e0e1b25887162a4381991a500210de06886ec38436c9621b18c90d6c5486a6204349991a4c0210a4c6883a03c41c99e21940410ad25885262a35b18a20ec0c90d006886702838a80820e00f10cc67886502842ac9621458a8d6a62875503241c0189c2c0210c805085094042a61c21424d8d68c4086001143182021880d10c2038853c38427c9b1acd880ef062886002942f81a21224d106a67885e02842e80e217004108f26885b63c42c19e210d8a10b207883403042de1c2168c5106c06484262842c99e21630e0d62628857008419b1e21580d10aa0386b092c42a01aa14c07509987884794041919e21480d10a202084ac383c93149abd8810a006a84f01142719e21340f108ac8084cc38425c9621198d8f2263a6ae314418819212b0e108926c790629356b1020c0cc9092064848c38423c96211989908ac4a8446203c799aa10ccc8fba64a6ac31442101920bc09907a04a82e02442099221058d0f1ac5084033041f8141dd404107d27883801c41ec9a20f650107805083c6283ba00c20ec0a0eea020833c3841949b1aad880edc62883a03641c814a0e004906e02282f62841b19e20d70e105cc5083433235518a20a40210678706a962041418a20cb0e106326483092c417b1b20b98d0f1863a6a831441680ea09c02105ac5082c03441581420a98f0edd870829935414496209d8a8e166648263313538042094cf0ee4668824328411b181d5406104268081c33440d99a20640d104405081e03440b8141dd0040ee807881963441131420740a104387082092c40fb151cdcc5103c06481d03440e61c206e4b1034c6481962a40c3101cd8c5102e06480333c38899e20318d102c03873fc3840749620318a8fe46647ee31437c00420580a0e7d87080d92c405b151c2ccc8ee86286f700840a81420518f0ffe67881333c3e382020480d0f0805081193c3ff31e203c071020c7880f0283fe19e20380d101a0507fb93c40601a202c0710138787ae9403fd31e2028cf100ac8080233c404e1c20224c900f2588046363f81991fb4c50fb206478a01d39a8041eb5900ff26787ac9403fc31e20180f100ac608013304023181fdccc100605074301c400b14200a4f1002c8077403c40019420018a0ef0c787ff0283ae80e1fef0e0ff526c7f562039a18a1ff80a4edc03a7f76283fe99e1ff00f0ff78707776323fa3101cccc50ff58707f99323fc4961fdd8d8eec6647f631d3f998a1e24074e640107f66283fae1c1fd24b0fe6c547313143aa8191d7c030e226787f20283f880e1fc24f0f32c807ef03c38899e1fb80a0eac0207ec33c3f599e1fb64f0f1ec807ea03c3f661c1fae4b0fd4c547303143aa8191d0c020fd18807e901c3f349a1f5ccd0fc2c787d60283f3e201f54cd0fc0c607e8c383f3c961f998c8fbac407883353f29931cb8c50fc404c7d001e3e78041f96500fc66687d33283f20081f900c0fc60487e29403aa0061f824d0fc38787e09403e90141d50030ea20207df0343ef0141f764d0fbb2807d13283ee01a1f6c0a0fb40207d993c3ec0081e22500faf2687d49343ebe1c1f5a4c8fab2587d46203e91991f44c50fa604c72d0083e93141f458a0fa12687d094038598c1d440c0f9f2687cf9403e701e1f340f0f980507be93439001a1f2c0a0f940387209303dfb141efd8a0f7ac507bbc403e38201f240d0f900507c7c3c3de49a1f18070f792687ba9343e301a1ec18a0f5f2687c50283e200e1ba4040f5d2687c363c3d5b141f0f0e0e166647c23143960041ea98a0f538807a66283e099e1f000a0f6d8787ae9403ce31e1efc0d0f7c0487bd01c3d9e1c1ea64b0f24c407a233239518a1ef00d4f7604a7ba01d3dcb1e1ee0cf0f6e0787b6c383dac961eb58d8f50c4079b3323c898a1ca4020f426607b40103d9e1c1eb24d8f4f25879a6323c83101ca0c50f640647b10113d53181ec0cf0f5f8707ae92c3d6b131eb1880f566647993263c798a1e20094e4e0107aa9403d4e1c1ea24c8f4f2587986323c73101e80c98f4c06c7a56303d19921e900c0f46c687a2c383d0c961e81880f2e66478d3143cf8041e7a4f0f3a65079d6283a91981e724d0f32c507989343ce61c1e6e4c8f352587996363cc3101e58c74f2a6287970263928041e598a0f2ac5075231c3a919e1c280d0f2805070a9303c949a1e3d8a0f2607878e9343c961c1e464c8f2125878f6363c73101e34c98e4862878c0323c63141dc80d0f160507729303c549e1e24cf0f12c507889343c44a01e1c0a0e3c03877d63c38f18c1e18030f0a0687840283c23121e0cc60ef263070f0183be31e1ded8c0f058787813243c00121e058d0f00c6877f0283a180e1dfa4f0ef0c4877d01c3bdc9a1ddd890ef987877b9403bd3141dd8c60ef4c507793303878181de30e0eef25877662a3ba98a1a54020e1666070b33c3ba01e1dcc0f0ee6c787720343b88141c44c60ebe01875c0403b431e1d74070ee006876f0283b68081db8ca0eda06876c0403b581a1d48070ea20207503343a78141d38cd0e9a08075a0343b50121da98d0ed20807666283ac9941da0040ecac507583283b3b141d90c70e9605075701c3b3b141d50030ecd87076592c3b23151d8cc50ea80647490083b119a1d28ca0ec202075f31c3b00081d7ccf0ebe63875e0283ae80e1d658f0eb805075a6283ac31e1d6e4f0e9ac8075a6343ab99e1d670e0eb125875762a3859991d58c50e2601075503c3a98141d50c70ea6c507509343a6b141d48cf0ea207874c9343a861c1d3e4c8e9d25874d6363a63101d2ccc8e946287210083a5b141d298a0e9263874603c3a400c1d1c060e0c67874663c3a28141d100a0e860387420403a081a1d000a0e7e06873e02839ec9a1cbccf0e54c6872932839431a1c9cd00e5c66073d03c38d01a1cf0cc0e4c65073b01c38998c1c18c60e4a65073a03439c8141ce00a0e48c5073703439b0141cd18f0e66c7873593c393b201cc8cf0e6987073392c3993151a54cc8e6262873003c38319e1cba4d0e5e07872e9403969941cb58a0d2467872a934393b141cb0cf0e5607872ac38394c991ca24b0e4ec6c72533239218a1c98098e4ac507246283918141a54c60e4405072132838998e1c4ccf0e42c5072003438f8141c78070e30c7871933c38e81e1c698a0e2ec7871c03c38dc9e1c698d0e2c67871993c38c61c1c5e4b0e2cc5470b33238a98a1c500f0e266787120283893141c44cf0e2067870f03c3871941c34090e18c6070b31838501a1c240a0e1005070702838418c1c1c070e0666870233438001a1bf80a0e0c0386fd32837e0141c18cf0e0a06870402838031a1c0f0e0e052587016323803151bfd880dfc6646fd31437e0069b918d0d92c786fa01c3744961b918a8d946646b631436419e1bed8f0df40506ee935373c961b8d8a8d2a6646c833135c18a1be40a0df00506f701c3714a01bd8070dcd8706e293635a3101bd4074dcb8706e1936355b101bd80d8dea0526f403437981a1bc80a0db52686f102837800e1bbc040db32686ed63c37519e1bb8070daac506eb03c376e1c1bb0c50da8c506eb33c369c9a1bab0e0da4c506c633235918a1ba4020d8b2786e80343738141ac24b0dcc06a6e502936f61e1b66500d88c786e403437180e1b730e0d5ec406e203537080e9b80cf0dbe0786d764036f61c1b764b0db0c6c6c333235718a1b730e0dad26c6c2632356b101b6c0c8db58706d992c36c3131b5d894dacc406d53323661949b04c98d586286d40323698189b480c0d420526d1324368b1a1b40cc0d9e0386ce02835380e1b318a0d9b2786cc6343640141b2cca0d96c506923183650141a9c070d8b8706c4936359b101b240a4d9003c6c701d360b141b180f0d8b8706bf62036261c1b0e4c8d852586c163636018e9af8c50d80c506b703c359e1c1afe4b0d7cc546b803235e8189af00d0d760506ba03c35c8141ae00f0d6e07869533c35bb1e1aaccf0d6c0506b501035861c1abe4d8d680526b30113563141ac8cf0d620786aa03035861c1aa4cc8d5f8706ae932356c961ab18d8d500646abc3835549a9aa64b0d50c546a700835301a1a940a0d4803869f63c35019e1a858a0d3cc786a303c35149e1a858d0d3a6786a093c34fe1c1a7a4b0d3ac5469533234e18a1a6c0f0d3405069a62834c99e1a60ca0d2e04869663034a98c1a500d0d2605068f33434719a1a300d0d1405069201c3449941a200a0d246786910343480141a318d0d1f87068e92c346b191a318a8d16c4068a33234498a1a20044c3b8985e694028eb241a100a0cf2038620942343b1b17958d0ade68252433e27019a9a18cc48c46283bc03d1b601a9a140c46d40521be00830e62097d70e0bcd26c56e641291b1f153d8f4a38c784616201fe9a08eeccf437a62868403633e80f19e0074cee03867301a335009199c038c3f26e5f492c341b1597958a8ae466e5503332911991378cacd0463e68131b25f18a9180c5080206e3be0331b48159a0007ccfe03631b01316800789a402437801067e9482b6b26146d920cfa06867201830de2097cf0e0bc726c2fb63e2a6b1e93818d8954c4057134229099f1534cf4a346784dd33621798a0c68074cf803231801116780686ec020c358825f2c382f149b19ed8f8a36c7a67a63c2173100ff0d0477467a1ba31433c81b19e00a4cee050669012333007187a4dcc3326a5f192c2f0b151484ccc5f466451a33133b1959094c549466284000371de8198da00accea02667400f13400486e4020a9d29067333433919419c4130ce00685f0c382f049b15b1904a66c7c43c6200dc18a0a44108ad808266f03633701499b40a0cd80242cd00e2508041462520cd6c903fb34c33501a19a40a0cca0185efc382efc9b147d8f88bec401f933e1dc19e8db0cd863463c66831a11d18a0ffc10877007a15000828bca40ee5920cce66866632833298e1990130cc60806620343308141863104bdd8705de93628f31f11798807f468237933e0b218a07ac1087f408266003632f81a99780d0cba05265c02832d80f1968074cb20382cd01a1178041962508bb92804dc64132bb1e91658806ce68265633d1b299a86d4c50ca005264e01e32400e991c070c7601c5edc3832ac9b97724d89b4c6e65462b329b1392ed8848b0c403643373291959944c9c62e63e2cc31b13298a86d0c50ca006e64d01f32300e991406cc7a02663a00f2f67a2176b1089b928448a92c26cb2112e988062c65264f32518a18e8b2cc6436662864e04232681a9910068c860325ebc382ecc9b19318dcc96c4242d6201b199b9928c7cc926362643150d918a19200dcc8e06c64602931e00998e403cbd5e885d8c4225cc9606c5880c8a66a64432a3219949908108c8206a64003431f80f0b240689260105e9f442ebe21115e4b06cec8431662a31f31307cd8804c662863d03531e01498e0038c6e01a5e8f442eb621115a4b04c4c4063b34231d19a98e4ca4c7063c63731d31b02118d4104c6808063303531901a18c40a8c6005262f028164813080c020b5b2686156483029a418800d0c5c05062d01c31600816b24d0ad0c8251663e2293100ed4cf435c62862b03531501498a40a0c5003c62701d31300e1894068c480246230113110081884038b5726860f64828ab1e17ecd20c4006861f02830f00e16aa4d09acc8261463e30931e98398f08a2c4036034130219f17f8cf4bf46781ad31430e81a98700a4c3603c61a01d30c80e1860038b48c5061633c30b824180c0f0b4726861664c2b33201804120c2be88614c382d1314184cc50c1008260203e30381e98000f07680621ac0083097a215a9908acac824b662030898a0c4807459003261001116300686ac020c1f87260ec3830698a9830c507f006e3b6033305809982803c4be0121aa0082d0b141824d20c1067860603c2d049a181d920c0c698605f4430261c167d8a0c0668260233e30099e9800cf0ac866a51433222818a17fc020bfde8851363e227b100fdcd0862263c2c731a12f18a17f407858c0345fc0082fde1c97eb0e0ad266e54b33328919912d4c5489c6285f90132fc00797dc024bec010562941288c9f152a4f4a2127844a92c1fab208ecd8f434cc405f50352fa01a17cc0a8be40525f10282f801317bc078bdc0344b392d224c960c418ac58ac4e25c6210d2b1017b40d4bd80565eb0292f501397a407cbd00365d4c412e3e1f17370f4b8d8785b6c382d5ca116aa500ac0c8250f63e2a4b1e94398f0890c403f33411d919e8d48ca43486285e70362f301a97940d0bc80645e301e2f100e9784070bc00345df0122ef00716ff0e4b6b87059e6372cbb1992c988488ec4058d3372c29998d44ca461e63e2c431b12d98a868cc50bba06e5dc0352ed819976807cbb203a5d801b2eb809975803cbabe885d4c382e6499172e4c4b7d25855f3412e999f1748cf4ba267850d33222318a0fc8104ba007c5cf03d2e701e0d400743440105cdf442e6621172f104b7b8705ca92c2d4b21169d900a1867c59b3352cb1989724ca4a8464a4453142c501a96100c4b900523ab0251a780e8684020b8f8725c6c382e2c9697124b0b50c6c55b3372a4199942ccc8b866565c232725898a9110c507dc06e3b10332e0815970009c69c03a30e01316180789680243400105bff442df62116f70f8b4d28450a63e2cd31a96558c4886c405893352c19988d34ca433e6285bc0422dd81f16e8078b720345b80122db80716db0e4b6b8705a59362ad31b951d8cca12c644b06212213100fb4cdc76066634c32918698f8b08c6c4b262a19e3142da01b96cc0ccb640645b101f2d800d96bc04cb5c01e5adc392d661c16ae4b4b552585a96272d4313169d894b4cc425a56202d219b968ccccb4466455932b2ac1949518c9ca1064c59931f2ca18d92bcc548826285a10371a501a96800ccb3e0643eb02b1d78138eb8094b1003e58201b1860098b0403c4b001219d0082cf7a2157f108b3b87c59cc382cdc9f166a4b0b32c8454533e2c99931648c94b226484ae31418581a96600c4b0204a34601d1600068670020b2fe88596c3e2cae1c1652508a88c7c5936362c931a96458d095ac405903422a119f163cc50b0c06a34502918480e963804457c01a19b0082c6fa20fcb108b1987c58bc382c549f16264b0b10c8450533e18599a961ccc4b0c64a4403142c001315fc094afc0482570082c2fa216130f8b0787058294228231f16058d487ec403ad33e2c019b15fccd4afc6683443291a19940c20c784ac62857d0421d581f15f007857c03457b00824802015e80a0ae20384b7f442b3e20958f0e0ac326c54163e29e31e91698803306284a10422bc82095e00d8aee05257602823f80f15d40748480385740122b980715018f09280905720282b880e12dfd109ad882562c382b049b12a588060c68255633d0cb98a15b00f8ae007a56f0362b701495b4074ad803456b0482acb1415a8d20ad2090568f442b3e1c15618a0acc67c56533d25418a15900f8aaa0621960082b1fa2158b0e0a7ec6453b631253b100c14d04aa867a1953142b0fa215830e0abf28255e93e2aec9e95724f0ab726455a92c2acb1b15618d0a7c66453a33125318a0c10104aa607a34101d0ca004155c0f0aae698556f442aae2095530e0aa726c53d63e252b100f48d085d663c2533141ea02107e40f8aa406c2ed01e0e980d1544020a8129855003429081414cc0908fe03854af442a4e21131e50894125853864225c3100ba8ca457864a52931d14398c8648c50a9e06a54d02a28d81494680a0a9c04a54d01e2a600e951a4d098cc9854b0482a57a214fe508a7728249f92c2993100ba4ca457664a52831d14318c8644c50a93e88548c3e2a3e1c151a508a7cc8453a6412a2b1b15118c893cc405433362a119914e4ca4a6c6505313141a00148ba00745740325270111428068640020a83e88540c382634a094fe4b0a7cc5453031417382094f40f431e01053cf4429de1c14ea4d8944c4053533629798a0638020a73268538f4429be1c14d98a0a6a68249d31419f81a94d00c457201a18d00824282414cc090971e88532c38298c9b14c1908a5ec824c463622eb100b8cc7457063218c31425501f14b80f4a5a06c49401a29600c94ac048a5401c30262815a3120adc060a4a018529f4429461c149e4d83d6c8437f63e19fb1b149988038263a3d531a14798c8a38c609386283aa03e15e8070ad803456a01825100829298e1457104a2387050f93622e3100f40d0475267a18a31429201b148c0a4a4405052101e29000e9090070a3e02451e00e28861c143a4d8a06c6e4ff62122a3100cf8cdc9de63e4ea31b12798a8624c50a3a06e51c02928d80f9468078a3203a51801328b807945bd10a2b87050862827b98a0cf4104a2807c51303d28901e0ea00c4310010511c3928861c13f98849ecc403cf3371d399993b8c7c9d263624e3150c398a143f0e4a1d87050d937286499942e4c8a1525a50992c28431b141ccaca0c64e50131d27e98a93d4c5079c06e3a6033282815941009c67403a4ed013274007893402430c010503f4428161c14058a09f8628339035280018939c03430a0104fff4427f61c13f64d89f8c6c4eb31d27318c8610c5090c07c4fb03d24201e13e80d89f20244f800e22e61c91530e09ef26e4f692c27ab150f34cdc74a66633732b12618a860cc509e80664a303227981893c80ac9e20264f000f277fa213bb0e09db26c3e464217331f0ce58d89d8c404eb3141d201f13940389c801a4e300c12580413abd109d38704e8936273b1b13998809ca63c4e431d27198e0928c509c406c4e100826b7a61347d2098ec904e004026f81e13780a09ba0384cef4424d3100be4d0498467a2b33190c018a13701049b607a4da02926c80e934b0f09b00904d7f4426b61c1318cc89326282f804126a81f13500f49a607817f0082697a61347d109a18704c834124c18a133c0d47440622b200d0bf00411e40d099de884c563e15898c85f4c5099a0844cc03e26581a932804899201c4c8c3c263fa2131b10898b8704c431417281a93040c450601a17c008261818130cd00985e884c163e24bb100e8ccf85c463c2473142600210e880f897e0104a994c2504a4124cd309146904be03421781410f009097a0204bc00c259fa212cb1089352842e062915831285e98808fa68447631e23698d12ec0d49740524b902525c00892dc03495f26849964c25b32412a190096a69047c04c25a02412240f0967e884a794224fc9f0b7d8a455ec4a1796202491a11220cf88ea63c46c31a2597a212c70f89618704af94225332112798f895cc6c4ad6321971948b78c7455c632178314248821121c0f895806c4ab03223a00911ac038944c784aa048248020116bd1095387049994125449a929e4b094cc542dd34125299e85dcc5090207c4a403d25181e12540d49020644a294c2428241284070941e8849fc3824f49b12758d88bac4049c31d14118c85d8c5091e08448603e24681e92100f08f406c48f01e24d80e91cc0488d401c47903424d7a2126710893187c2db33524b99885d4c5090607c47e029234807125992092ac8048c03c24a7a2124f0e08f928249292c248b15123ccf85f667a2fa33c24819a923ccc879208248e03d0ba004123652091869848b0282457a21227104911870487936240b2112198f890ac7a48463c241b1b0b68c7455a63217331424101b0a4407890203a4800121d000711fc0208fcc6847df4423e62111ef0f88f467c47932919601a91e00c46540522ac00d0b900411dd8905b065047100c23b7a211d70e08e926c47363e1e49a111c8cf865866c1d331a15518c8874c505c203c2aa0190990040aad8908e263847004023781a11b80a08dbe8846cc38235c9b11a98f88d2c6c2d731d13b18d0508c508d00843a003e23381b11980d48ca06846402923181407040785ae03a212008228e20912b0e089126c3c66411cfb1e85bd88087668242e33e21b99e90b4cf08c406c461029230014117c0788bc03445d01222e008916c0408b401c449c38223c9b0ca58dc486c4216e62021199b9078c7c83263645903722c014915c07c8ac03645501322a008914c03c8a5e88451c38220b140ca0d048a067c44f33d22719e0e78cc42da62842204122681f11300f489607842c03221b01890ac0c0895872449c381e2b1b8e758cc484c4216c62021d19b90d4ccc85466441d31f20c18d91230e488f870446937222c9991124c888725a44292c220b1b0f10cdc73866644032b21f9938c94c7448262a16b31421c81b90d00cc85206443e02b21e813907004c82e01e43cf4421de1c108a50487525843962a1e19a090e0cf42d462843303221901890dfd1086d882435c3821a49b05a588086668443234120f99b1068c7882c63443103621800f0e6406885e01042ec39216e1c10b24dc85726a42a92c214b150efccdc73666632432b12018a85a0c508500564270132130079094024848010423f4421162110870f864666a420331190994859cc5083e07c41500e20f7a210770e083926c3c364220db1f0c8d8d8390c4023f31420d01f105003882601a419f4420c61c105e4d847cc4041633e20a99b1050c7882663a4120421cc81f10440d882006a40f03420701490340a03a80103e96480fc02010300a08160383ff0101307a20fdb0e07e926c3d163e1e3b100e58cf871e67a1b6314117821102810481206c408029203814101807880a03a40401c20180d07a40488040223dd6481e831e0e54cf040809040102820000e0ffc0404c1e88360c411fae1c0fce4d860cc823e863e1f131e8f718f078cc402393141fd01f0ff80f47fa0523fc01d1fd8088fe80387d8c503f93481f399e0fad8a07f06903db33c1fb8240fdbd107eb8703056411f331f0f858f47b4c783cf6321e2b100e50cc871c6622383141fa7a20fcf0e07e52823f193e1f849e8fbe4f07dd2643ed92c1f63210d299007d6c6c3043411f299f0f80cf47b26783ce3321e218a0e4c0c871a06231f01d11b8040fa8cf07d4c983e9f441f461c0f9e5047cd2583e562a1f21990f8cc5072406438c03111b0040f8bd107c38703e09361e9b210ad18f8796c6c3ca6201ea1a10beccf87be66c3de31416980e8a600645aa0221d300d11a8040f770e47b98703db9371ed4960f658a852066e2b433317d1990f60cac7ae62a3d63141cc0198c780ac7aa02629800f11d80488d00205ade983d4f481e999e0f481205cec982b46481e8fa20f430e067b2823cf92c1e73150f34c507220643970311198040be31307998903cb34816eb260f299207920983c80481e3fa20f1b0e06512823c592c1e23150e40cc87166622323141e18208f080f878207a3c003c1df8190ea652072ac983be0341de8140de40603d20203b3f441d96210e7e4b045cc403893421c19950a1cc984c26283bc0421dd81a8ee80a477003c3b90191dc0090edc04475f2683b66481d431e0ed7d1075d2683b463e1cf3100c74d0445a62838201e1bc0040ecfd1074f27c39d92c1ca3210e39904458c4038132a1431930ddcc50765e883b1c3e1d861c0ebe50875d2803a663e1ce3100e4cd0871a6823ad33218e19488acc5075806c3ab0321c50148e1c0a070003c28501a1bb0040ea8c706f80502840241bf80e0a9c060753e883a8c411d3e1c0e9a4d874ac403913421cb9a08e90c7845462838603617300f0a100686ea0103a333c1bf0200e880f050603037b3281411920e8404074001839ff441cf6208e770e073926c3906421c5b2088a588070866c3743141cd81f0e6804473201a3986481cbb1e0e5bd1072b87039492c1c9b150e48cf87226643903141b98040e3fd1063b88238ec381c6c9b0e318f8716c402303141b90040e2a4d0713e88388c381c3b140e18cf86fc66a3853311c218a08a00206f4030383f441c16208e070e070126c2916421bfb1f0df98d86fac4037c33e1bd98a07040745140322a800d1138040de8ca03dc090379018130fa20de31046ef8703769361bab1f0dd18806e66843723410db98a08e80f86e207a3700361b780f0db806840801c36d00d1b07a60d6fd206a526833e6481b60200dac0f06d40683690281b400e0d63d106a32682f9641199b1e8ca58804486283670411b301e8d940d46c805236301d1ae61e0d2d8a06c4690361f441b061c0d298a05f068235f33e1af19e8d74cf067a66432831418e818888c0206b9e983496281adfa20d6b0e067867c3593351981988c9cc506400822220081a449a07840d06b1e8834793419db1f0c998806ae08435603e1aa81a8d500786a6034352c391a8e1c0d424dc69f26634e9321a6c968d324b0696c6e34a6361a4b198d2188468ec403413371a01998ce8cc868c65634532719b18f8cd4c6c65c62a32531418f81b8c700cc68804e3430261690098a9803c44a01222100817c6260d0b120682c50340934172b200cc98f067e68033033c19f7a20cf710867987c33bc3819d3140ce4cd46706623373141100040cd98a066866033593419a3200ccfd10664c7c32d6201989a10cc0cf865e6282d101d10f8040cba4d05b6c8032d63c1960200cac0f0654068329f441946210c9f0f864d87032562810f18a0c900f864606a3220311908148c830f063ec5031e34818efa60c724d060d2983019481753240c6c0d063405031902418c00e0c43d1061f8842f994217ac960b8188054a63429f31910e18a0c5c0d462c05231502518a00e8c324d05f0c9831364818031e0c48d20622090310f44182ca10bfe4f85e92582e963e16fb100a90c6853c63221b314187fa20c3b0f861b87030c9421823210bf98f8616c6c30a632179b100ba0cf86126642de3141840190b480a454601c29d00d10d0040c0d8f060fe88306c3817c4a08c164b0608c542e733216e98a0864020607298302318180fa20c031045ff8702fe93617eb1b0bf18805d86822e633e17698e8b98c685f66322fa31816e18a0b501045aa03a1f901914e00688600205f3e882f8c4217be1f0bdb0e05ca67c2db31414d806885c0203a40382e101017afa20bd30e05e726c2e463e11e3100a88c685346321703141790210bc40f85e006c21201e17780e86fc0485dc0222d664c176b240bb18f05d60902a100c1757a20ba70e05d126c2e764217331f0b958d85c8c402e331414080688580205c40782a03180eb8120b840405c1e882dfc3816f49b0b759085b8c7c2db63611e3100854c505b407c2d701a16c80c8b600445ae01c2d664c16ab240b518f05a669029900c14080c0b4a4d05a26782bc94814a9a60a1cd205a00682cf0281670080b3403058be882c4c42159ca10ac24b054ac5429f629108b1009f4d084ea6282cc0351658148b2804459201a2c19341643240b1cd204f80982c604814a0200b17d1057727c2af92c1523150a798a4420c4029334214319f09d0c50589e882c3c3e16161c0b06508574c7c2c06361573100a98ca454663c29d31d10798a0a4810850a07c2bf03615f01909f80a44f205027300815098e0af4c7051809828f01c15380c0af3d105778702ba93615cb1b0ae188056e63c2b631d15a98e0838c5051a08429704114201f09e00d856803c29801d14700e0a100684e40102b3f4415961f0ac70e053666a20d31414181f09c4020540c502760180df8080ac3d1055f8702ae9361063100a2cd0850467c27733611e98a0ab40f855806c2aa01e15580c8aa804855202229864814c98e0aa0ca051209828a0101538060a9a4d0536c802a5f4415261c0a8e4d8544c402a134215018a09c002053fe8829ec3814ec9b0a718f8536c6c29a62014c9a1084cc5050207c26f00814c3240a5d8f0510078296f4414ae1c09f250452926a29392c1493150a44d0452067c28f33d14719e0a34cc851866228b3140f58208a280f451206220b0081441a60a1fd1050d87028593614231f0a0d8d8504c4028131d10518a0a000d84fe01027e93413efa209f31084f787c27ac3813cb1409e0cf84ee6282090080e381209d80604ebe88274c38139c9b09c98f84e2c6c23d62013818f09bcc742e262826e04213681f09b00d843a03426b0190eb80709a803449f29023964c117324080cd303e669026903413401405400702c80302670101330060973d104b788424392c11232108718a8422c4c1e73420ef1950730c984ca06a26402913180e89880644c202226000d12c49a097d92044669825e34811699e07981304ba09020104012e7a2093a4f848525823864211631f086d8a8420c4c2003420f919f0774ca839664c25bf4412d61f09670e04b128424d63e120b1008dcd0845667c25733612b1990894ca444265021a31e10798d07fc1083e207c25503612a019077007839403421934c1299a4076c1304a40902163281071920944c704146301d60280e4812094007038a03024ff4412761c09364d8498c4023334211519f0880cd849663c24a31a0fd82107c00f83c806c24901e12400d085cd0048e67820d3180ec82009180f03aa0382156281063120750ca039064813201c0a100c0914040488018243f4412161c09064d8464c8422963e10f31b07e8d083de67c1e233612001f08fc07447c03223d01111e00688ed92046067823a0480fc02006dbd1047387022394111c49608dd8a843268223633e11a99e88d0cf04666642323140f501f08c40f440a06a1ea03211832607b812045e02022ef44116e2088b30e045726c22a63e114b1008a0cd844e63c20a31a0db98a07dc1083ec07a1f701211300888964d03c2068224f44111e21088b0f8442c5022033e10b99a887ccc443c6281e802910998c08740903a403821cf4410de1c086a4d8432c8421863e10bb1b05c188042c67c2153140e000d08500643be0221c000e109b14071c090424020211f4410861c083e4d841cc7c20d636106310082cd0841467c2093360b898a07440783a00321d1012104008881d92040c6902053400fa81e0813d104078701e694110149f08064d44012581ff62a0ed9a087f8cf83fa67a1fc33c0fd99907e8c503ee07c1f903d0fc01a87dc0c83ecc901f534c0fa00e07cfd103e58701f19360f831f07bd8803d46841ee33d0f681b07b007838a0341eb0120f500887a40203d06681e7f440f362107970f83c867c1d93350f19988788c503c20521e03240ef98e073c0603bde881ddc380ee49b076d9083b4c7c1d96360ec318875d8803ac67c1d53360ea18a07440683a60321d20110e8807074189039e6501ce0340e680e0733d103978701ca9360e4b1f072188038063c1c73190e302107140f838806c1c30290e101407040483800221bf0080d6e20869b0e034926c1976410c531f06498f4312c7816f6200b19a08564cf437c06c1bd0290de01406ec07837403a1b901c0dc00d06dc04836c01c1a5c380d1c9b06018dc2f4c4216e6200a799b8524c7c27c6361b50370da01486cc07c36403a1b101b0d800986bc03c35de881adc380ceb1405fcd0435867c1ab33d0d519e0658cd431066416d3140a702086a40f835007a1a703c0b081a869b0e434b8701956370c8b19861d8c82f2c4216c6200b019b8560ccc29063e13d31b0d261c868f0e034526e1a19330d0499067e4b433d25819d6360ca19b8640ccc30c66419c32b0cd99385e0c542d662815f0370ab81986680ac33204e14701309e0078663d1032f87017f9410cb49a86564b0328c5418f3320c719885dcc5028c08219303d0c97a206470e032126c18f6420c732085f18d82ecc4018d3360c618a050407427603218b01109b006862b0e43138701889370c3c9606198a830a6561843150c198a056c0dc2ac06614c02b0c1009860403c301e8817fc420bf61f05f70e02f867c1753140a201a85ec0c428002217af440bce1c05e24d82eec8417663e0bab1b04fcc742746321740420b981f05c80d82e202417000e0b7e1c85bb0e02db26e16c92c0b5b150568cdc2aa66614a32b0b501b85a40cc2d006416702b0b3009859403c2c9e88163c380a74a0858a4f82c326a16092c0afb150518d042bc67c15d33d0ae19e056ccc82b46281540320a98188567d102b18701579360ab31f05558802a86841533410a901b054407826c0341500080a7fa2053b10829b87c14c33e0a219a852ccc4294628149f440a461c051e4d828cc8414563e0a231b050d8c4284c4014133e0a019b04fcc5027201c13800d09f7a204f70e027926c13b63e09d31004e4c7827063a13704209b01f04d40d8268052133028099004046b10c23388210ec3808649b03f990c1fac820f463f072b1f03cd8f41c8c780db637066b1082e18801566860aa34104d19f8264cf410866e07131f02d98d8104c5404462813103709801b04bc0a425c05012d01f09600f04ac07425403812901b09400d049c04c24c02412500f09200704370e021726c0da63706631082dd88010666e07031f02d18d8100c54042628123037091014848407c24003a11f01b08f009847403c239e8a11bf4408d61c84670e020ac5011834306c1a0845ccfc22c67c11533d08a19e03eccdc1f466a0f2333071999032cc5416c62811304304082084480fc22207c11003d08781e02a00dc130066097031037809816403c07e01202000808761c84370e01f2c6e0f1633071319032988416ac400a733704b19981b8c7c0b063603e31500f98a04330e421787010a937084c9984224c820f25a10692c082b1b03e0cdc1e06660e1332082195840cc9c19262a0b431405301b82540cc20405610102703e00e81b404c0ae01e03d00900f0040403d141ffe880fec3907ee1c03f250c1b12820fb93707d49a83e64b01f0c540ef33307719903b4cc41a66560c831506398a03dc10c0d60820f603f07a81e82800dc12806607b02b032009815803c07801201d00807a7a283cfd101e58860f1c3807849b03bd90c1dcc840ed64106931b83458d818cc420c562007619b83accd81d462a0e931404f821824c0fc0f406e06301f03100e815406c0a80320e8013073808839803c08c01a03b00900e00403970e41c98700e393707149603858a81c06560df31506f18a02780dc12406607902b06e809837003c07401201b00806dfa2836bd101b38860d8c4206be1f835b0f81ab8720d4c380699a18348cfc1a267c0c431506198a027410c12207e0d003703381a833c0cc19c062061013029807814803407201201a008066fa28333d101978860cac38064c9b032190c18ec840c663f062b1f03118dc186c6c09c34304819f81d4cdc0c063e05f31d02898d8140c6407062a019314061021830410818007e0bf03e05f01b82f40d81780260bb01205d00782e40381718720b7c3805b49b82d64b0168c5409b33704799981d0cac06e62a01831405981b82c80cc1620640b002b05780982b803c15be8a0acf44055e1c82ab0e015328608194105449b829e4b014cc540a53430359a08290cfc14667c0a233d05099e0280cdc13e66609e33204e9958270c5413662808e03304681902300c40e605605e01302780780d802406a01009af4504cfa2026310c12f882096c3804ac9b025190c126c7e09263e048b1b824188411ec4008e3430469a10230d040e466e05d31f02718d80d0c5406662808b03704501b022407c11003c08701b02300d021802410a010084f45041fa2020b10c103884080c3f03fe1f01fb0e40fb87007c62803d9a181e8cfc0f267c07833703399a81dcccc0ec66207531503a18a01cc10c0e407e05c01302680780c8024062010071f450387a201bf10c0dd87006d93603632181ad9080d4c7e06963e03431b819d8d80ccc420656200321a1818ccfc0c467c06133703018a817cc500bc08605d03f02e01b813003c09601c04a00d01800480bc0200b7e8a05af4402ce2181630e00af26c05664302ab1f81518f80a6c6e052636028b10814188009e68604e33f02699b8130c7c09663c04a31d01718a80b4c5009208604804202381f81180f808a06e0440360218048108020083e8a040f4401fe2180fb0e007b26c03c64301db1f80e98f8072c6e03862101bb1000d8d0c06a68403433f01999f00c8cdc06266c03031f01798f00b8c6c05a63402c04301582100a80fc05207c02803701381b009807c04a03c02401b01180d008b0e404387002093700fc9600798a803a66e01c33300d9990068cac03262a01831400b81b80580cc02a056014013009807804b0e4023870010937007c9600398a801a66e00c3330059990028cac01262a00831400381b80180cc00a056004013001807800802400201000001f 19 6 12 12 1 7
def s2Data : (Nat → Nat × Nat) := fun i => decodeNode 12 24 0x2893e01c93e33093b01c93963093702893732693632593601c93502893401093403093201c92c02892b01092701c91e63091163090601c8bd0108bd9308b501c8b30308a76308a063488662887c62886d63086a01c84992c82f62082f32682f63482862881b62881593481201c7e993078293078103072f03072862870201c6da3306d592c6d36266d36206d30086d30306c23306ad6346a962868ec3c688328687028686c3c68493c68393c68103468063c67933267831c67501c67162066e02866401c66401c66302866262a65f03465e62065d03465b02865b63465833465734065262864a63664803664792c64101d64103463dc3863593663502963501d63504063492c63301d63304063103463162063003663002963002862802862601062603462402862401c62402862201c62263c62033c61f93c61d63c61b03461b02861b33261a33161a01c61903c61702861601061602861002960f01e60fc3860d03160d33c60702860601c60601c605c3860131460133c6000285fc01c5fc0295fb01d5fbc385f793c5f30345f30345f10345ef0285ef0355ec0405eb0405e90345e9c3c5e701c5e563c5e30345e30345e10345df0285df01c5df0285dc0355da0405d90405d70345d70285d70285d601c5d60105d6c385d23145d233c5d1c385cf01d5cf0085cf33c5cd03c5cd6345c901c5c80365c70355c701d5c70315c56345c36345c23345c163c5bf33c5bf03c5bf33c5bdc3c5bc0285bc0285ba0105ba3185b90285b801c5b80285b70105b70295b60115b663c5b50345b4c385b30295b30085b30345b101c5b16245b00345af0285af01c5ae0105ae0295ad01d5ad0125ad0115ad0105ad0285ac01c5ac0295ab0265ab01e5ab01d5ab01c5ab00e5abc385a992c5a96205a9c385a86205a831d5a89305a70345a7c385a692c5a60295a60265a603c5a5c385a392c5a36265a36255a36205a33145a333c5a23305a2c385a092c5a06265a06255a06205a03325a00085a002859d93c59a93059a634597c3859293259292c59263659293c59163459163459002858c93c589930589334585c3857f93257f92c57f63657f93c57e64057e33c57e33457c02857603457402857463c57303457193c56f03456403456203c560c3855d92c55d03c55b63055ac3855992c55962655962555962055933255903255994055462855303454f33054432454463454302854201c54293c53f01c53dc3853793253792c53762053732653762853602853403c53103c53002852d03452b02852b02852103451f02851f03451c03651a02951a04051803451802851701c517010517c3851300851303451203551102a51102951103451003550f01e50f01d50f03c50ec3850c92c50cc3850a03250ac3850992c509626509625509620509032509634507c3c50633450501c504c3850293250292c5026205023265026284fd0344f90284f933c4f803c4f89324f692c4f66364f6c384f49364f4c3c4f303c4f363c4f20344f10284f16284e8c384e492c4e462a4e43144e46284e331c4e20284e00344dc0284d80104d8c384d40084d401c4d20284ca03c4c70284bd0344ba0284b90344b80304ad93c4a76344a79354a492c4a462a4a462849e33c49a03c49a02849593c49263c48a940488c38485936485636485c3c48462848303c47dc3c47b02847933047563c473628468c3846662a466332466034465c3846492c46463246462a46462046433246403445f02845f33c45d02845d02845b04045703445701c45702945503445402845301c453010453c3844f31444f33c44ec3844c00844c03444b01c44b03544a01d44a03444901044903544801144833c44703c447c3844592c445c38443032443c3844292c44262644262544262044233244203244263444033043f02843d93c43a94043562843202842f03642e02942e01242e01142e33c42dc3842c33242cc3842bc3842a93242a92c42a63642a63442a62842903442702842763c42693542592c42562a42533142533c42332842163041d628412c3841092c41062a41003241003440fc3840e92c40e63240e62a40e62040e03240e02840602840463c40233c4010343ff93c3fe63c3fd0283fd0343f70283f70343f501c3f533c3f3c383f09323f092c3f003c3ee6303ed6303ec0283ea93c3e66403e66283e00283de0293dd33c3dc03c3dcc383dbc383da9323da92c3da6363da6283d9c383d792c3d762a3d70283d201c3d293c3cf03c3ce0283c893c3c5c383c192c3c162a3c101c3b6c383af92c3af6323af9403ae0303ad0243ad9403acc3c3a79403a70343a10283a194039d03439a02839a01039793c394010390c3838893238892c38862038802638862838762838594038194037703c37403c37302836f02836c01c36c034367028367c3c36603436402836201c362c3835e31435e33c35802835403435302435301c35303535202535201d35263c35133c35103c351c3834f92c34f01034ec3834d03234d01134d33c34cc3834b92c34b62634b62034b33234b94034ac3834893234892c348036348630347030347634346c3834492c34462034400834493c342628340c3833b93233b92c33b63633b62033b02633b62833a62833802832c03c329c3832693232692c32663632662032632632662832502832393c32062831f94031d02831a00c319034316624315318315c3c30c63430a63430902830893c30501c302c3c2ff9402ff6282fe3302fec382fb92c2fb62a2fb3142fb03c2de63c2db0342da0282da0342ce0282ce3282cb0342cb0402ca0342ca6342bf0402bf0102bd6282bac382b692c2b662a2b63142b63342b30102a301029b31c29902829701c29702829693c293634293c3828f92c28f62a28f31428f03c28c31c28562828133c27d03c27dc3827a93227a92c27a63627a62027a62827962827831c27301827101827063c26e02826c02826701c26704026303426302826303426102826103c25933025601c25503424902824902824703423f02823f93c238c3823592c23562a23531423503c23303c22e94022c62822933c22403c224c3822293222292c22263622202622262822162821f02821e02821562820a03420502820501c20503c20303c20193c20063420093c1ffc381fd92c1fd62a1fd3141fd03c1fb33c1f56281ee33c1ec33c1e703c1e73281e40241de6301dd3181db0341d80281d83181cf01c1cf33c1c70341c60281c6c381c392c1c36321c362a1c36201c33321c33141c300d1c363c1bb0281bb0281b90281b701c1b70361b30291b30341b20341b00281b00281af01c1af0101af01c1aec381ab3141ab33c1aac381a80081a80341a70281a70351a60291a60341a501c1a50351a401d1a433c1a303c1a3c381a192c1a1c3819f03219fc3819e92c19e62619e62519e62019e33219e03219e03119e03019e63419c33019b01c19a02819993c19563419562818e02818b02918a01e18a01d18a03c189c38188c3818793218792c18763618762818692c18462a18403118403418202818203c18002817c03c17863c17402817001017002916f01116f33c16e03c16ec3816dc3816c93216c92c16c63616cc3816993516992c16962a16900816903416502816501c16503c16193c16063416093c15fc3815d92c15d62a15d31415d03c15b62815333c14f32814c02414963014831814603414302814333c138034137028137c3813492c13463213462a13462013433213431413401113463613133113103113103613062b12f31f12f31b12f01f12f01b12f94812e03412e01912d63e12c63c12c03612c02912c02812c32b12b01312b00f12b33412a32812a04c12a03412a03612902912902812901212964812803412802812831a12733412632812631c12604c12604012603412602812603612503512503412502912502812501e12501d12501c12594212463d12433d12493712362b12362712332b12332712303712332512204212203512263712162112131f12131b12103712103612102912133512032a12032912004212003512003412001e12062611f03511f02911f34211e33511e32911e31e11e31d11e04211e04111e04011e03511e03411e02a11e02911e02811e02811d01c11d01011d03511c02911c02811c01e11c01d11c01c11c01a11c01211c01111c01011c00e11c03411b02811b01c11b03511a02911a01e11a01d11a01c11a00e11a04811964c118f44117c38117314117f44116314116011116c39115c3811531511531411501311500f11534811433c11464811334c113f44112c3811234111233e11233d11233c112008112f4411101e111008111c39110c3811001311000f11000911000811003510f03410f02a10f02910f02810f02610f01e10f01a10f03510e02b10e02910e02710e01f10e01b10e03610d03510d03410d03210d01e10d01d10d01c10d01a10d01210d00e10d03710c03510c03310c01f10c01d10c01b10c01310c00f10cf4410bc3810b33e10b33d10b33c10b03e10b03d10b03c10bf4410ac4210ac4110a92c10a32910a02910ac39109c3810992d10992c10932b10932710902b109027109f44108c42108c3e10804210803e10801e10801a10801210800e108c39107c3810703710703310703210701f10701b10701310700f107c39106c3810692d10692c106627106626106625106621106620106337106333106332106037106033106032106f44105c3e105c3810593e10592c105642105031105f44104c3e104c38104942104636104635104634104342104314104011104f44103c3e103c3810393e10392c103642103331103325103f44102c3e102c3810294210263510233610233510233410204210201e10200810202810104110003610002910002810001d10001210000e1000280ff01c0ff03d0fe0360fe0290fe01d0fe01a0fe0480fd3480fc0480fcf440fbc380fb33e0fb33d0fb03e0fbf440fac380faf440f9c380f99410f993e0f993d0f993c0f99320f992c0f96360f96340f934c0f7f440f6c410f6c380f69360f60360f60080f60340f50350f40250f401e0f401d0f40480f3f440f2f440f1c3e0f1c380f19420f16360f16320f13360f13320f1f440efc380ef92c0ef62a0ef03d0eff440eec380ee9360ee9340edf440ecc380ec6280ec3410ec0310ec0240ebc380ea9360ea6420ea6410ea03d0ea0360ea0190ea0120ea00e0eaf440e8c380e89360e86200e831c0e70360e60290e60280e601e0e601d0e60120e600e0e60370e50290e501f0e501e0e501d0e50130e500f0e5f440e4c380e403e0e403d0e403c0e4c390e3c380e3c390e2c380e29370e29330e29320e292d0e292c0e26360e232b0e23270e202b0e20270e2f440e1c380e16280e10310e1f440e0c380e09360e06360e003d0e00360e00120e000e0e09370df92c0df62a0df0330df0310df02b0df0130df00f0dff440dec380de9360de6200de3140def440ddc380dd9360dd6360dd6200dd31e0dd31d0dd31c0dd0360dd0080dd0400dc03c0dc0280dc01c0dc0410db03d0db0290db01d0db0480daf440d9c380d903e0d903d0d903c0d9f4c0d8f440d7c380d70350d7f440d50420d503e0d50350d50120d500e0d5c3c0d4f440d2c420d2c380d23140d23400d0f440cf63e0cf0420cf0080cf0340ce0100ce00c0ce0350cd0290cd0250cd0110cd00d0cd6480cc3480cc0480ccf440cbf440cac3e0cac380ca9420ca6360ca6320ca0360ca0320ca0480c9c380c89350c892c0c862a0c833d0c803d0c803c0c894c0c701c0c7f440c6c380c69360c66360c631d0c601d0c6f440c4c420c4c3e0c43310c46480c36400c3f440c2c380c292c0c262a0c23350c23320c203d0c29480c134c0c10280c1f440c0c410c0c380c09360c063e0c063d0c063c0c06360c00360c001d0c00120c00080c06340bff440bec420bec3e0be33e0be3290be0310be6240bdf440bcc380bc9360bc63e0bc33e0bc31c0bb0400bb0340bb0280bbf440bac380ba9360ba63e0ba6360ba0420ba0360ba0350ba0340ba0290ba0280ba0360b90290b90280b901e0b901a0b90120b90110b90100b900e0b90370b80290b801f0b801b0b80130b80110b800f0b8f440b7c380b733e0b733d0b733c0b703e0b703d0b703c0b7c390b6c380b6c390b5c380b59370b59330b59320b592d0b592c0b56360b532b0b53270b502b0b50270b5f440b4c380b492c0b462a0b433d0b4f440b3c410b3c380b39360b33420b33410b30360b301e0b30080b3c390b2c380b29370b29350b292c0b262a0b202b0b20130b200f0b20090b20080b2f440b1c420b1c3e0b13310b103e0b1f440b0c380b09360b063e0b003e0b0f440afc380af9360af33e0af3360af31e0af31d0af0420af0360af0350af0340af0290af0280af0280ae01c0ae0410ad0360ad0290ad0280ad01e0ad01d0ad01c0ad01a0ad0110ad0280ac01c0ac0100ac03d0ab0290ab01d0ab0110ab00e0ab3480aa3480a90480a9f440a8c380a8f440a7c380a79410a793e0a793d0a793c0a79320a792c0a76420a76360a764c0a5f440a4c380a49410a492c0a462a0a43320a43140a4f440a3c380a39360a33360a33140a3c390a2c380a29370a292c0a262a0a232b0a23150a23140a20130a2f480a133c0a10480a1f4409fc3809f92c09f62a09f31409fc4809e34809e64809d04c09d04809df4409cc3809c92c09c62a09c04109c03e09c03d09c03c09c03209c03409b02809b04209a03509a02909a01909a01209a01109a648099f4409863e098f44097f44096c3e096c3809694209694009633209603609603209631c094f44093c41093c3809393609362009331e09333c09203c09201009100c091f44090c41090c3809093609003e09001109000d09064808f63c08ff4408ec3808e92c08e62a08e33e08e33208e31408ef4408dc3808d93608d63e08d62008d93408cf4408bc3808b62808b33e08b33108b31408bf44089c41089c3808993608963e08963608962008933e089314089328088018087c41086c3808693608663e08662008634208634108603d08603608601e08601a08600d08604008503c08503408502808501c08504108403d08403508402908401d084348083f44082c3808233e08233d08233c082f4c081f44080c38080335080f4407e04207e03e07e03507e01e07e01a07ec3907dc3807d93707d93307d93207d92d07d92c07d63707d63607d63307d62107d62007d32b07d32707d02707d02607dc4807c62807c93407b34007bf4407ac4207ac3e07ac3807a62807a33507a33107a31407a628079934078640078f4407763e07734207733e07731407793407663c07604007603c076034076f44075c42075c3e075c3807562807503e075035075031075029075c3c074628074348074f4c07393407303407202807202407201c07203507102907102507101d071648070348070048070f4406ff4406ec3e06ec3806e94206e63606e63206e33206e03206ef4406cc3806c92c06c62a06c94c06b31806bf4406ac4106ac3806a93606a63606a62006a31906a31806af44068c42068c3e068c38068f44066c3806693606604206603e06603606601d06601106664806563c065048065f44063c3806393606364206363e06363606362006331406303c062010061f44060c3806093606064206063e06063606003e06001906001106000e06064c05f64805f63c05f34805f93405d33c05d03405c02805c01005c00c05c03505b02905b01105b00d05b64805a34805a04805af44059f44058c3e058c3805894205863605803605803205831c056f44055c3805593605563605562005531e05531d05531c05501e055f44053c3e053c38053f44051c3805193605103e05103605101905101205101105132804f00c04f93404ef4404cc3804c93604c62004c34204c31404cf4404bc3804b93604b63e04b63604b62004b34204b64804a63c04af44049c3804993504992c04962a04934104933e04933d04933c04933204933104931404903d04903104934c048f44047c3804793604763e04763604762004731d047036047008047934046f44045c42045c3e045c3804562804533e045314045018044f44043c3804393604363e04363604331e04331d04304204303e04303604301904300d04303404202804201004200c04203504102904101d04101904101104100d041648040348040048040f4403ff4403ec3e03ec3803e94203e33603e33203e03603e03203e34803d04803d31c03c01c03cf4403bc3803b93603b62003b31e03b31a03b01e03b01a03b33c03a03c03a01003900c039f44038c3803893603803e03801d03801903801103800d038648037048037c3803692c03662a03633e03633d03633c03633203631403603d03664c035010035f44034c41034c3803493603463e03462003433603431e034011034934033f44032c42032c3e03262803233e032331032314032024031f44030c3803093603064203063e03063603033e03031403001903062802f01002ff4402ec3802e93602e63e02e63602e62002e34202e33e02e33602e01102e64802d34802d34002df4402cc3802c93e02c93502c92c02c62a02c33e02c33d02c33c02c33202c31402c03d02c03502c03202c64802b34c02b01c02bf4402ac3802a93602a63e02a62002a33d02a03602a01e02a01202a01102a00802a334029f44028c42028c3e02833e02833102831402802902832402731c027f44026c3802693602664202663e02663602663102662002633e02633602631402601902601102600e02662402532802503402501c025f44024c3802493602463e02462002431902404202403e02403602402902402802401202401102400802403602302902302802301e02301d02301c02301a02301202300e02303702202902201f02201d02201b02201302200f022f44021c3802133e02133d02133c02103e02103d02103c021c39020c38020c3901fc3801f93701f93301f93201f92d01f92c01f63601f32b01f32701f02b01f02701ff4401ec3801e93501e92c01e62a01e03d01ef4401dc3801d93601d64201d64101d33601d31401d01101dc3901cc3801c93701c92c01c62a01c32b01c31501c31401c01301c00f01cf4401bc4201bc3e01bc3801b33e01b03101bf4401ac3801a93601a64201a63e01a63601a04201a03e01a03601a01201a00e01ac39019c3801993701992c01962a01903701903301903201902b01901301900f019f44018c3801893e01893501892c01862a01833e01833d01833c018332018314018f44017c3801793601763e01762001734201734101703601701e017008017f44016c42016c3e01633e016331016314016f44015c3801593601564201563e01563601563101562001533e015336015314015f44014c3801493601463e01462001431e01431d01404201403e01403601402901402801400801403701303601302901302801301f01301e01301d01301c01301b01301a01301301301201300f01300e01303701202901201f01201d01201b01201301200f012f45011f44011c39011c3801134301133f01133e01133d01133c01104301103f01103e01103d01103c011c39010c38010c3900fc3800f93700f93300f93200f92d00f92c00f63600f32b00f32700f02b00f02700ff4500ef4400ec3900ec3800e94300e93700e93500e92c00e62a00e04300e03f00e03d00ef4500df4400dc4300dc3800d93600d64300d64200d64100d33700d33600d31500d31400d01300d01100d00f00dc3900cc3800c93700c92c00c62a00c32b00c31500c31400c01300c00f00cf4500bf4400bc4300bc4200bc3f00bc3e00bc3900bc3800b34300b33f00b33e00b03700b03300b03100bf4500af4400ac4300ac3800a93600a64300a64200a63f00a63e00a63700a63600a04300a04200a03f00a03e00a03700a03600a01300a01200a00f00a00e00ac39009c3800993700992c00962a00903700903300903200902b00901300900f009f45008f44008c39008c3800894300893700892c00862a00834300833f00833e00833d00833c00833700833300833200832b008315008314008f45007f44007c43007c41007c3800793600764300763f00763e00763700762100762000734300734200734100703700703600701f00701e00701b007009007008007f45006f44006c43006c42006c3f006c3e006c39006c3800662800634300633f00633e00633700633300633100631500631400604300603f006f45005f44005c43005c3800593600564300564200563f00563e00563700563600562100562000534300533f00533e00533700531500531400504300503f005037005f45004f44004c43004c3800493600464300463f00463e00463700463600462100462000434300433f00433700431f00431e00431d00404300404200403f00403e004037004036004009004008004f45003f44003c43003c3800393600364300363f00363e00363700362100362000334300334200333f00333e00333700333600331f00331e00331b00331a00304300304200303f00303e00303700303600301f00301e00301b00301a003c39002c3800293700292c00262a00233700233300233200232b00231500231400203700203300202b00201300200f002c39001c3800193700192c00162a00133700133300133200132b00131500131400103700103300102b00101300100f00100900100800101f000 i
def s2Tags := dagTraceTags s2Mask 128 (dagTagBases s2StockWords 0xffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000 0xfff0fff0fff0fff0fff0fff0fff0fff0fc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0fe38ce38ce38ce38ce38ce38ce38ce38c926a926a926a926a926a926a926a926a49504950495049504950495049504950 128) 9 s2Data
def s2States := dagTrace s2Mask s2StockWords 9 s2Data
def s2MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s2Moves := dagMoves s2MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Autos : DagMovesOK s2Mask s2Goal 64 s2Moves := dagMovesOfCheck (by decide +kernel)
def s2Check := dagCheckNode s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) 2570 s2States s2Moves s2Links s2Sample s2Tags
def s2RootAt (token : Nat) : Bool :=
  let s := rootState s2StockWords 9 token
  !dagAllowedRoot s2Witnesses s.2.1 || dagLocal s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s ||
  dagRef 2570 s2States s2Moves s2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootBlock0 : treeBlock 0 32 s2RootAt = true := by decide +kernel
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 2570 s2States s2Moves s2Links 0) s2StockWords 9 = true := s2RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block0 : treeBlock 0 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block16 : treeBlock 16 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block32 : treeBlock 32 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block48 : treeBlock 48 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block64 : treeBlock 64 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block80 : treeBlock 80 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block96 : treeBlock 96 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block112 : treeBlock 112 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block128 : treeBlock 128 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block144 : treeBlock 144 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block160 : treeBlock 160 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block176 : treeBlock 176 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block192 : treeBlock 192 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block208 : treeBlock 208 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block224 : treeBlock 224 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block240 : treeBlock 240 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block256 : treeBlock 256 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block272 : treeBlock 272 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block288 : treeBlock 288 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block304 : treeBlock 304 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block320 : treeBlock 320 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block336 : treeBlock 336 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block352 : treeBlock 352 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block368 : treeBlock 368 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block384 : treeBlock 384 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block400 : treeBlock 400 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block416 : treeBlock 416 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block432 : treeBlock 432 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block448 : treeBlock 448 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block464 : treeBlock 464 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block480 : treeBlock 480 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block496 : treeBlock 496 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block512 : treeBlock 512 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block528 : treeBlock 528 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block544 : treeBlock 544 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block560 : treeBlock 560 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block576 : treeBlock 576 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block592 : treeBlock 592 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block608 : treeBlock 608 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block624 : treeBlock 624 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block640 : treeBlock 640 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block656 : treeBlock 656 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block672 : treeBlock 672 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block688 : treeBlock 688 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block704 : treeBlock 704 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block720 : treeBlock 720 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block736 : treeBlock 736 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block752 : treeBlock 752 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block768 : treeBlock 768 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block784 : treeBlock 784 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block800 : treeBlock 800 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block816 : treeBlock 816 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block832 : treeBlock 832 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block848 : treeBlock 848 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block864 : treeBlock 864 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block880 : treeBlock 880 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block896 : treeBlock 896 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block912 : treeBlock 912 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block928 : treeBlock 928 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block944 : treeBlock 944 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block960 : treeBlock 960 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block976 : treeBlock 976 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block992 : treeBlock 992 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1008 : treeBlock 1008 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1024 : treeBlock 1024 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1040 : treeBlock 1040 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1056 : treeBlock 1056 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1072 : treeBlock 1072 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1088 : treeBlock 1088 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1104 : treeBlock 1104 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1120 : treeBlock 1120 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1136 : treeBlock 1136 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1152 : treeBlock 1152 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1168 : treeBlock 1168 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1184 : treeBlock 1184 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1200 : treeBlock 1200 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1216 : treeBlock 1216 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1232 : treeBlock 1232 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1248 : treeBlock 1248 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1264 : treeBlock 1264 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1280 : treeBlock 1280 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1296 : treeBlock 1296 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1312 : treeBlock 1312 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1328 : treeBlock 1328 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1344 : treeBlock 1344 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1360 : treeBlock 1360 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1376 : treeBlock 1376 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1392 : treeBlock 1392 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1408 : treeBlock 1408 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1424 : treeBlock 1424 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1440 : treeBlock 1440 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1456 : treeBlock 1456 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1472 : treeBlock 1472 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1488 : treeBlock 1488 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1504 : treeBlock 1504 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1520 : treeBlock 1520 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1536 : treeBlock 1536 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1552 : treeBlock 1552 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1568 : treeBlock 1568 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1584 : treeBlock 1584 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1600 : treeBlock 1600 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1616 : treeBlock 1616 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1632 : treeBlock 1632 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1648 : treeBlock 1648 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1664 : treeBlock 1664 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1680 : treeBlock 1680 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1696 : treeBlock 1696 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1712 : treeBlock 1712 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1728 : treeBlock 1728 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1744 : treeBlock 1744 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1760 : treeBlock 1760 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1776 : treeBlock 1776 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1792 : treeBlock 1792 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1808 : treeBlock 1808 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1824 : treeBlock 1824 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1840 : treeBlock 1840 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1856 : treeBlock 1856 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1872 : treeBlock 1872 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1888 : treeBlock 1888 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1904 : treeBlock 1904 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1920 : treeBlock 1920 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1936 : treeBlock 1936 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1952 : treeBlock 1952 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1968 : treeBlock 1968 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block1984 : treeBlock 1984 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2000 : treeBlock 2000 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2016 : treeBlock 2016 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2032 : treeBlock 2032 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2048 : treeBlock 2048 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2064 : treeBlock 2064 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2080 : treeBlock 2080 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2096 : treeBlock 2096 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2112 : treeBlock 2112 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2128 : treeBlock 2128 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2144 : treeBlock 2144 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2160 : treeBlock 2160 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2176 : treeBlock 2176 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2192 : treeBlock 2192 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2208 : treeBlock 2208 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2224 : treeBlock 2224 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2240 : treeBlock 2240 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2256 : treeBlock 2256 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2272 : treeBlock 2272 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2288 : treeBlock 2288 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2304 : treeBlock 2304 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2320 : treeBlock 2320 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2336 : treeBlock 2336 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2352 : treeBlock 2352 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2368 : treeBlock 2368 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2384 : treeBlock 2384 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2400 : treeBlock 2400 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2416 : treeBlock 2416 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2432 : treeBlock 2432 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2448 : treeBlock 2448 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2464 : treeBlock 2464 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2480 : treeBlock 2480 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2496 : treeBlock 2496 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2512 : treeBlock 2512 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2528 : treeBlock 2528 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2544 : treeBlock 2544 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block2560 : treeBlock 2560 10 s2Check = true := by decide +kernel
theorem s2Blocks : treeBlock 0 2570 s2Check = true := (@treeBlock_merge 0 1280 1290 _ (@treeBlock_merge 0 640 640 _ (@treeBlock_merge 0 320 320 _ (@treeBlock_merge 0 160 160 _ (@treeBlock_merge 0 80 80 _ (@treeBlock_merge 0 32 48 _ (@treeBlock_merge 0 16 16 _ s2Block0 s2Block16) (@treeBlock_merge 32 16 32 _ s2Block32 (@treeBlock_merge 48 16 16 _ s2Block48 s2Block64))) (@treeBlock_merge 80 32 48 _ (@treeBlock_merge 80 16 16 _ s2Block80 s2Block96) (@treeBlock_merge 112 16 32 _ s2Block112 (@treeBlock_merge 128 16 16 _ s2Block128 s2Block144)))) (@treeBlock_merge 160 80 80 _ (@treeBlock_merge 160 32 48 _ (@treeBlock_merge 160 16 16 _ s2Block160 s2Block176) (@treeBlock_merge 192 16 32 _ s2Block192 (@treeBlock_merge 208 16 16 _ s2Block208 s2Block224))) (@treeBlock_merge 240 32 48 _ (@treeBlock_merge 240 16 16 _ s2Block240 s2Block256) (@treeBlock_merge 272 16 32 _ s2Block272 (@treeBlock_merge 288 16 16 _ s2Block288 s2Block304))))) (@treeBlock_merge 320 160 160 _ (@treeBlock_merge 320 80 80 _ (@treeBlock_merge 320 32 48 _ (@treeBlock_merge 320 16 16 _ s2Block320 s2Block336) (@treeBlock_merge 352 16 32 _ s2Block352 (@treeBlock_merge 368 16 16 _ s2Block368 s2Block384))) (@treeBlock_merge 400 32 48 _ (@treeBlock_merge 400 16 16 _ s2Block400 s2Block416) (@treeBlock_merge 432 16 32 _ s2Block432 (@treeBlock_merge 448 16 16 _ s2Block448 s2Block464)))) (@treeBlock_merge 480 80 80 _ (@treeBlock_merge 480 32 48 _ (@treeBlock_merge 480 16 16 _ s2Block480 s2Block496) (@treeBlock_merge 512 16 32 _ s2Block512 (@treeBlock_merge 528 16 16 _ s2Block528 s2Block544))) (@treeBlock_merge 560 32 48 _ (@treeBlock_merge 560 16 16 _ s2Block560 s2Block576) (@treeBlock_merge 592 16 32 _ s2Block592 (@treeBlock_merge 608 16 16 _ s2Block608 s2Block624)))))) (@treeBlock_merge 640 320 320 _ (@treeBlock_merge 640 160 160 _ (@treeBlock_merge 640 80 80 _ (@treeBlock_merge 640 32 48 _ (@treeBlock_merge 640 16 16 _ s2Block640 s2Block656) (@treeBlock_merge 672 16 32 _ s2Block672 (@treeBlock_merge 688 16 16 _ s2Block688 s2Block704))) (@treeBlock_merge 720 32 48 _ (@treeBlock_merge 720 16 16 _ s2Block720 s2Block736) (@treeBlock_merge 752 16 32 _ s2Block752 (@treeBlock_merge 768 16 16 _ s2Block768 s2Block784)))) (@treeBlock_merge 800 80 80 _ (@treeBlock_merge 800 32 48 _ (@treeBlock_merge 800 16 16 _ s2Block800 s2Block816) (@treeBlock_merge 832 16 32 _ s2Block832 (@treeBlock_merge 848 16 16 _ s2Block848 s2Block864))) (@treeBlock_merge 880 32 48 _ (@treeBlock_merge 880 16 16 _ s2Block880 s2Block896) (@treeBlock_merge 912 16 32 _ s2Block912 (@treeBlock_merge 928 16 16 _ s2Block928 s2Block944))))) (@treeBlock_merge 960 160 160 _ (@treeBlock_merge 960 80 80 _ (@treeBlock_merge 960 32 48 _ (@treeBlock_merge 960 16 16 _ s2Block960 s2Block976) (@treeBlock_merge 992 16 32 _ s2Block992 (@treeBlock_merge 1008 16 16 _ s2Block1008 s2Block1024))) (@treeBlock_merge 1040 32 48 _ (@treeBlock_merge 1040 16 16 _ s2Block1040 s2Block1056) (@treeBlock_merge 1072 16 32 _ s2Block1072 (@treeBlock_merge 1088 16 16 _ s2Block1088 s2Block1104)))) (@treeBlock_merge 1120 80 80 _ (@treeBlock_merge 1120 32 48 _ (@treeBlock_merge 1120 16 16 _ s2Block1120 s2Block1136) (@treeBlock_merge 1152 16 32 _ s2Block1152 (@treeBlock_merge 1168 16 16 _ s2Block1168 s2Block1184))) (@treeBlock_merge 1200 32 48 _ (@treeBlock_merge 1200 16 16 _ s2Block1200 s2Block1216) (@treeBlock_merge 1232 16 32 _ s2Block1232 (@treeBlock_merge 1248 16 16 _ s2Block1248 s2Block1264))))))) (@treeBlock_merge 1280 640 650 _ (@treeBlock_merge 1280 320 320 _ (@treeBlock_merge 1280 160 160 _ (@treeBlock_merge 1280 80 80 _ (@treeBlock_merge 1280 32 48 _ (@treeBlock_merge 1280 16 16 _ s2Block1280 s2Block1296) (@treeBlock_merge 1312 16 32 _ s2Block1312 (@treeBlock_merge 1328 16 16 _ s2Block1328 s2Block1344))) (@treeBlock_merge 1360 32 48 _ (@treeBlock_merge 1360 16 16 _ s2Block1360 s2Block1376) (@treeBlock_merge 1392 16 32 _ s2Block1392 (@treeBlock_merge 1408 16 16 _ s2Block1408 s2Block1424)))) (@treeBlock_merge 1440 80 80 _ (@treeBlock_merge 1440 32 48 _ (@treeBlock_merge 1440 16 16 _ s2Block1440 s2Block1456) (@treeBlock_merge 1472 16 32 _ s2Block1472 (@treeBlock_merge 1488 16 16 _ s2Block1488 s2Block1504))) (@treeBlock_merge 1520 32 48 _ (@treeBlock_merge 1520 16 16 _ s2Block1520 s2Block1536) (@treeBlock_merge 1552 16 32 _ s2Block1552 (@treeBlock_merge 1568 16 16 _ s2Block1568 s2Block1584))))) (@treeBlock_merge 1600 160 160 _ (@treeBlock_merge 1600 80 80 _ (@treeBlock_merge 1600 32 48 _ (@treeBlock_merge 1600 16 16 _ s2Block1600 s2Block1616) (@treeBlock_merge 1632 16 32 _ s2Block1632 (@treeBlock_merge 1648 16 16 _ s2Block1648 s2Block1664))) (@treeBlock_merge 1680 32 48 _ (@treeBlock_merge 1680 16 16 _ s2Block1680 s2Block1696) (@treeBlock_merge 1712 16 32 _ s2Block1712 (@treeBlock_merge 1728 16 16 _ s2Block1728 s2Block1744)))) (@treeBlock_merge 1760 80 80 _ (@treeBlock_merge 1760 32 48 _ (@treeBlock_merge 1760 16 16 _ s2Block1760 s2Block1776) (@treeBlock_merge 1792 16 32 _ s2Block1792 (@treeBlock_merge 1808 16 16 _ s2Block1808 s2Block1824))) (@treeBlock_merge 1840 32 48 _ (@treeBlock_merge 1840 16 16 _ s2Block1840 s2Block1856) (@treeBlock_merge 1872 16 32 _ s2Block1872 (@treeBlock_merge 1888 16 16 _ s2Block1888 s2Block1904)))))) (@treeBlock_merge 1920 320 330 _ (@treeBlock_merge 1920 160 160 _ (@treeBlock_merge 1920 80 80 _ (@treeBlock_merge 1920 32 48 _ (@treeBlock_merge 1920 16 16 _ s2Block1920 s2Block1936) (@treeBlock_merge 1952 16 32 _ s2Block1952 (@treeBlock_merge 1968 16 16 _ s2Block1968 s2Block1984))) (@treeBlock_merge 2000 32 48 _ (@treeBlock_merge 2000 16 16 _ s2Block2000 s2Block2016) (@treeBlock_merge 2032 16 32 _ s2Block2032 (@treeBlock_merge 2048 16 16 _ s2Block2048 s2Block2064)))) (@treeBlock_merge 2080 80 80 _ (@treeBlock_merge 2080 32 48 _ (@treeBlock_merge 2080 16 16 _ s2Block2080 s2Block2096) (@treeBlock_merge 2112 16 32 _ s2Block2112 (@treeBlock_merge 2128 16 16 _ s2Block2128 s2Block2144))) (@treeBlock_merge 2160 32 48 _ (@treeBlock_merge 2160 16 16 _ s2Block2160 s2Block2176) (@treeBlock_merge 2192 16 32 _ s2Block2192 (@treeBlock_merge 2208 16 16 _ s2Block2208 s2Block2224))))) (@treeBlock_merge 2240 160 170 _ (@treeBlock_merge 2240 80 80 _ (@treeBlock_merge 2240 32 48 _ (@treeBlock_merge 2240 16 16 _ s2Block2240 s2Block2256) (@treeBlock_merge 2272 16 32 _ s2Block2272 (@treeBlock_merge 2288 16 16 _ s2Block2288 s2Block2304))) (@treeBlock_merge 2320 32 48 _ (@treeBlock_merge 2320 16 16 _ s2Block2320 s2Block2336) (@treeBlock_merge 2352 16 32 _ s2Block2352 (@treeBlock_merge 2368 16 16 _ s2Block2368 s2Block2384)))) (@treeBlock_merge 2400 80 90 _ (@treeBlock_merge 2400 32 48 _ (@treeBlock_merge 2400 16 16 _ s2Block2400 s2Block2416) (@treeBlock_merge 2432 16 32 _ s2Block2432 (@treeBlock_merge 2448 16 16 _ s2Block2448 s2Block2464))) (@treeBlock_merge 2480 48 42 _ (@treeBlock_merge 2480 16 32 _ s2Block2480 (@treeBlock_merge 2496 16 16 _ s2Block2496 s2Block2512)) (@treeBlock_merge 2528 16 26 _ s2Block2528 (@treeBlock_merge 2544 16 10 _ s2Block2544 s2Block2560))))))))
theorem s2Known : Known s2Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 10 := by
  apply lowerDag _ _ _ _ s2Autos _ _ _ s2Known _ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2StockWords; decide +kernel
  · decide +kernel
  · simp only [s2Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s3Mask : Nat := 0xffffffffffffffff
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 1, 2, 3, 4, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 11, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s3Sample : (Nat × Nat) := (0x1d828740a1c828700a1a828680a19828640a18828600a16828580a15828540a14828500a138284c0a12828480a11828440a108283a0a0e028360a0c828300a0a828280a09828220a080281e0a06828160a048280e0a02828060a008287a081e02076081d02072081c0206a081a0206608190206208180205a08160205608150205208140204e08130204a081202046081102042080e82038080d82032080c0202a080a0202608088202008078201a08058201208038200a080182002081e81878061d81874061c81870061a8186806198186406188186006168185806158185406148185006138184c06128184806118184406108183a060e01836060c81830060a8182806098182206080181e06068181606048180e06028180606008187a041e01076041d01072041c0106a041a0106604190106204180105a04160105604150105204140104e04130104a041201046041101042040e81038040d81032040c0102a040a0102604088102004078101a04058101204038100a040181002041e80878021d80874021c80870021a8086802198086402188086002168085802158085402148085002138084c02128084802118084402108083a020e00836020c80830020a8082802098082202080081e02068081602048080e02028080602008087a001e00076001d00072001c0006a001a0006600190006200180005a00160005600150005200140004e00130004a001200046001100042000e80038000d80032000c0002a000a0002600088002000078001a00058001200038000a00018000200, 256)
def s3Witnesses := unpackWitnesses s3StockWords []
def s3Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s3Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s3Tags := dagTraceTags s3Mask 256 (dagTagBases s3StockWords 0xfffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffc000000000000000000000ffffffffff80000000000ffffffffffe00000000003ffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000 0xfffffe00007fffffc0000ffffff80001ffffff00003fffffe00007fffffc0000ffc001ff807ff8003ff00fff0007fe01ffe000ffc03ffc001ff807ff8003ff00f03f01f0787e07e03e0f0fc0fc07c1e1f81f80f83c3f03f01f0787e07e03e0f00c30f18c6661861e318ccc30c3c63199861878c63330c30f18c6661861e318ccc30ccc4255186199884aa30c33310954618666212a8c30ccc4255186199884aaaaaaab6b7fd555556d6ffaaaaaadadff555555b5bfeaaaaab6b7fd555556d6ff 256) 10 s3Data
def s3States := dagTrace s3Mask s3StockWords 10 s3Data
def s3MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s3Moves := dagMoves s3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Autos : DagMovesOK s3Mask s3Goal 64 s3Moves := dagMovesOfCheck (by decide +kernel)
def s3Check := dagCheckNode s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) 0 s3States s3Moves s3Links s3Sample s3Tags
def s3RootAt (token : Nat) : Bool :=
  let s := rootState s3StockWords 10 token
  !dagAllowedRoot s3Witnesses s.2.1 || dagLocal s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s ||
  dagRef 0 s3States s3Moves s3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootBlock0 : treeBlock 0 64 s3RootAt = true := by decide +kernel
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 0 s3States s3Moves s3Links 0) s3StockWords 10 = true := s3RootBlock0
theorem s3Blocks : treeBlock 0 0 s3Check = true := rfl
theorem s3Known : Known s3Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 11 := by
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
    rcases h with rfl <;> decide +kernel
end PEqualNP.Outside.V_meta_128759__k11

open PEqualNP.Outside.V_meta_128759__k11 in
theorem PEqualNP.Outside.V_meta_128759__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889312364639311189 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889312364639311189 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  refine ⟨upper, ?_⟩
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0xc0c0c001c4c45555
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s3Stock
  exact hcsLower (n := 6) raw goal 11 _ (by decide +kernel) (by decide +kernel) root t h
