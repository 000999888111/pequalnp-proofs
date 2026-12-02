import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129869__k11

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def target (x : Fin 6 → Bool) : Bool := (3580837451666599936 : ℕ).testBit (tableIndex x)

def wit : Circuit := ⟨[⟨.not,[0]⟩, ⟨.and,[4,3]⟩, ⟨.and,[6,4]⟩, ⟨.and,[5,7]⟩, ⟨.or,[8,2]⟩, ⟨.or,[6,9]⟩, ⟨.and,[1,11]⟩, ⟨.or,[5,3]⟩, ⟨.not,[12]⟩, ⟨.and,[14,13]⟩, ⟨.and,[15,10]⟩],16⟩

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
def sGoal : Nat := 0x31b1b0b0b100b000
def s0Mask : Nat := 0xffff0000ffff0000
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 2, 3, 5]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 9, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : (Nat × Nat) := (0x88d420351f8d07c341d8d074341c8d06c34198d06434188d03c340d8d034340c8d02e340b0d02a340a0d02634090d02234080d07e301f0c076301d0c072301b0c06630190c062300f0c036300d0c032300b8c02c300a8c02830098c02430088c020301f87c7c1f1d87c741f1c87c6c1f1987c641f1887c3c1f0d87c341f0c87c2e1f0b07c2a1f0a07c261f0907c221f0807c7e1d1f074761d1d074721d1b074661d19074621d0f074361d0d074321d0b8742c1d0a874281d09874241d08874201d1f8707c1c1d870741c1c8706c1c19870641c188703c1c0d870341c0c8702e1c0b0702a1c0a070261c09070221c080707e181f06076181d06072181b06066181906062180f06036180d06032180b8602c180a8602818098602418088602018, 128)
def s0Witnesses := unpackWitnesses s0StockWords []
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x8c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c408c218c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c208c018c008c008c008be18be08be08be08be08be08be08be08be08be08be08be08be08bc18bc08bc08bc08bc08ba18ba08ba08ba08ba08ba08ba08ba08ba08ba08ba08ba08ba08ba08ba08ba08ba08ba08ba08ba08ba08b818b618b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b608b418b218b208b208b208b208b208b208b208b208b208b208b208b208b208b208b208b208b208b018b008ae18ae08aa28a818a808a808a618a608a418a408a0289e189e08964890388a388a087e68783878086c686638622856685608560856083ec83c183c083c083a183a08343834083408340832183208301830082c282a182a081e681e081e081c181c081a181a0816281418140814081408140814081408121812080e280e080e080e080c180c080c080a180a08062806080608060806080418040800280007fc27fc07fc07fa17f627f607f607f417f407f407f407f407f407f407f407f217f207f017ee17e837e617de47de07d267ca47c817c807bc67bc07ba17ba07b817b617b037b007aa3798979807980798079807980798079807980798079807942794079407940794079217920792078e278e078a278a078a078a078a078a078a078a078a0786278607860782278207820780177a377a077a0776277607760776077607760776077607760774177407740774077407740774077407740774077407702770077007700770077007700770077007700770076e176e076c17663764175e375c175c0750674847461746073a673a073a073a073a073a072e672e072c172c072a17243722171c371a171a071817161716071417140714070867080706170607041704070027000700070007000700070006fc26fc06fc06fc06fa16f626f606f416f216f206f206e666e606e416e406e216e206de26de06de06de06de06da26da06da06d626d416d406d406d406d406d406d406d406d406d406d216d016d006d006d006d006d006ce16ce06cc16ca16ca06c436c406c406c406c216c206c016c006be16be06be06b266aa46a816a8069c669c069826980694269026846684068406840684068406840684068406821680167e166e866a26662664166216620660166006600660065e1652664e264c164a1648164426421640163086300630062e162e062e062c162c062a162a062a062a062a062a062a062a06262622261e261a26181618061616160616061416121602860015fe15fc15f825f615f225ea45e815d2b5d205d015ca35ca05be65b645b415b405a865a805a805a805a805a8059c659c059c059c059c059c059c059c0590658e158a25881584257e356c956c056c056445602554652b54edf4b5c495046b542df40ef3e933caf3a5337d433ff31d12f922d712b32294f275024b520df1e921c521a1217d215ef13550fbd0cf60af007f8041f003f0001 0x15600c2ac01c556038aa80415480c2a8930551260a9e4c153c982a693054ac60a90cc1519922a201c543878a824f14fb1e29e63053a050a3f0f14e01429b01c534020a664f14b31e29233c51d260a5ccf14a01e299c38513258a618812418a21e0193bc010a364c14bb1e29303c52d870a224b136b102953144400327740214649829463c52667887cc910f012292c3850f2589b18812398a291019520010a3f0e145c9628e6324f0c4a9a98814699925532548a628a300c912812a1d0193b6010a2f1014531828993c510c78a1ccf14349e28563c508678a0cc914100e269c384892588718c4ed3101bd314378010a070f14049e27f63c4fcc609f40a0dc81227a9304f0c609e58c111b1227c33c4f60786e40913d4982786304f58809e58a13cb1e278c404ee0388898913b01a2750404e80309cc1013901a271010372648854c913802026f0344dc0389a70e121c961d96204be6346f4c50dd80426a9304dac789b0cf13581e26ac404d387090a4b0ec31025e31a3786286ec0213401a2670404cc6489941013201a26301c4c40809840d13001425fc384bd258905880ff18d1c63144ba06a9700a52d80e9be0084aec60954cc12b19825a6244360489658f12c01e2576304aa66095f1012b18e25633c4ab880950ca1298082526244340486e409110b122240244a206894010127c9e24e93049a0489300412599e24a330492648864c912261c24392c430c4a759880de98a1ba00848b2609218f12399e24603c48b8809130e1214962176253aac406f0c50dd004243c38485258751880dd98a24101a3740109000d11f82023e93c47b2608f0c911d80e23a63c472c608e18910b31223702846d2788d64f11b61c23592c468c408c8c50dc80c9fb0084660788c98f114198225030462c608980c116c9e23063c45e6788b80a11649822dc384592588ad8811498a1b90193f40108a80c114b1822833044a0608a31011300822763c44c078897100df0141e80244460508880a10a80c20732844863888407111b1e222630442c488730e10c49620662a3f2c40850c50dc80421d930440c7887ccf10f01e21dc4043987085e4b102b151f86204266286e40210199421b31c404650868c7100b1421901843187085e4b0fbb1021231442c0326e40210699420062842a0308530e109c962126203fe63c75cc50f400721100d3720108324c10319820b93040a66084009107b1e20e63041a0308330e105c9620a6204106286e4064fb00420432441205080c09101012207024410c48804c91039921fd31840d8708164b10231020333240464c804c51000069ff0083fc0307f58a0fe9921f96303d86687e18c0f599a1c60183f80207dd890f31941fb63c3f4c607940a0df0081f9c383f12587dd880eb98a1e201e3ca02478c044dc8041f66243c80507d4cf0fa01a1f30283e46607c4100f80141ef93c3dd2607b4c90f280c1bf3243d98707ae4b0f53189e96253d0c4079cc68f318a1e501a372032790038f18041e20243c20807800d0ef8141dac383b3258759880e51949bd31437001076e4c0ef31e1dd33c3b807876f100ed61c1d892c3aac40724ca4de18a1b80083b38707624b0ea3101bb3143ae0246e0020eb61c1d592c3a8c40710c74dd18a1b80083a66787480d0e88141d033039e0807380a0e6c9e1cc93039664872b0e0e4c961c863138ec4a719880e298d1c431438601c6f8020e19941c20403820687000a0df9921be02837b8706f24b0ddb101ba3143720326e0020d2e2099bc3d3118705f2504bbc9e94e92c27ac824d98f4793100dc3411a467a240c941f18a1b703636c0646d40a8da0131b301e3640346c4048d8007193c3930f8705ba4dcb3c9995c92d29b2584b18dc91b1991762b21cc4e40d88478b100c63371746662b0cac5119388f3250f063e194c6c2b18a83d31435e06e6b80ccd68159ac02735603e6a806cd48099a800f34e012080020d37a21a5c383352646664c4cc49819292c2dac826918f8d1b1e9a263c2ecc62599894a631012b34134267c680cf4cf99e13533124464a3c0c506282099e03e33a07a6700f0688188b902511c0320f0020cdfa219ac42333882663100c8e1c19792c32cc52581894a5b1019532923664a3bcc50ca0148b002511a0320ec020c9fa2192c4232387c5aa4d4b2c9894a92c250c6a4858c4773100c2335170662230c941d18a19004231e07c6380a8c681318c01e316034628048c4807188c3930f8705ea4dcbac9995b92d2932584ed8dc9a31991662b21ac4e40988476b100da3371a06662accac5099388b3250ee63e190c6c2a98a83931430c06e6140ccc201598302730403e60406cc000997f00f2fc012080020befa217cc382db2825ee4f4bd4961746322e6c625698808a9a097933d1d86282a8104bc01e8a00190700105dfd10bb620975c382e92845ce504b249915992c2e4c6c5818c8b8b101393412e063a420c647598a0d604113e04a5bc0744a80c8370082dde885b7108b661f16bc382d525858d898b131295862022666a5a4cc47518a0a80352d00622780641b004167f442cd8845970e0b249f1639362c526a55e4b0b0b2116063e2bec40498cd4af18e9063191d26282f80d44e81295d01d1260320d4020ae7a215bc382b52845664f8ac49b157932220c52431894743100a532913864a0d0c50ab02115503e2a806c54c0c8a900f15101a2a002453c038a761c94dc3829926e52e4cca549694992c270c6e4cd8cc92b15920627202c4239d8806a99b8cf33317a6562dcc9c3b18f86331b0a862a0ccc50a401b94703328c05651409ca200f94301b28402650403ca000713f0090400104fbd109ee1c12b94127927a4ee4b08ab2093a63d272c624e1880991991313312006281d41049b81e8ce0311140320c80209b7a2135c412698704ce4b09932113164123ec643fd8809819b11b33225e654420c989718a0890250d803a4b40442e006831008259e884af1089561f129c3825125844d8d493b1892662524ac40478c988e9928fe3140e606a4900c45b01288801906001048fd1091621121c3824125847d8f88f31b11d6351fac40470d088d99f11a32a20c64c464c504381286b01d23002216803417804117f4422d8704565088a49f1139362252644464b08831010b31a2146323f0c503881490f0251360320b8020877a210dc3821925842d8a8853148fb620212684420cf88399b10633220a6282680943500e9040110b001a0b402081fa2102c382032584019087fb1f0fe6361fac643f18a87db130863250d263a188c641618a0fa0421f207c3e00d87b8190f602a1ea04c3d0048798070f2c391e38703c24dc77c998ee92d1db2583b18dc75b198ea62b1d2c4e3a188473b100d333719a6662eccac5a9938a331f132636214c642998a82b3141cc06e3940cc720158e30271c403e38406c700098df00f1bc0120800206efa20dcc3818b28236e4f46d4960aa6411b2c7c3618f46bb1e0d66311aac401d4d046a19e8d331419806432c0c44200c8520081a5e883471046861c0cf92c19cc82335880661a10cb34116866420cc942898a0ca0361600643240a84a8130c801e0b803431c020637a20c5c4218987c30f0e0614960a8635182c643018c45fb180be62517ac401cccd45e1988bb31416604c2c80944100c850008175e882e71085c61c0b792c16cc6a2d58805a19f0b333616466a204c942798a0b104216007c2bc0a8498130ae01e0b40342b4020567a20abc381552842a64f85449b0a793214d258295880389948a43251466282600684b80c86100e09c01028bd1050e1c0a094213f27c27a4d84ec9909c92c136c522698944cb1009832a12e6521a0c782698a09604212a07c2500d84981909201e0b00342440204861c88fc3811d26e2364cc4649688b92c114c6e2258cc4431588762710cc422158804219b883333104656204c9c3398f86631e0c0636130c542598a0800370fe0661f80ac3e81387c01f0f60361e80243c804078f440ef8701da4b03ab2107463e0e6c6c1c98c838b150706260dec4a1b989036b1006c33e0d66641a8c983498a0680260ce04a1980902f80705e00d094010197d103261c06392c0c4c40184ca83019285f31e0bc63a124c502e82105c03e0b606c1680c82c8150580260ae01015bd102ae1c05492c0a6c40148d082899f05033609e664138ca82699304c325096648128c782498d04804208e07c1180d82281904402a0860521080a02081304001e07e0340fb0e41ee1c03c9370772660ea4b41cc9603863706ec660d98ac1ab13834621066c400c8cdc1899983032b05e64e0b8c7c1698d82c3150566280a80dc1481982802b04e04e09807c1280e82401b04602608803c1080482000803f87207b0e00ec9b81c93303725a06a4b00cb1b81863302ec5605989c0ab1081462002666e048ccc0899581032701e63e038c6c0698a80c31401606e0280cc0481580802700e03e01806c0280c80401300601e0080240080400001f 16 5 12 10 1 6
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 10 22 0x721601c848042050188024c1ea9307224c1b66306d0cc1b23246c8071b1c3c6ba4f1ac63c6a98c1aa0286a40a1a701c69c041a7c3868d881a363c68b0e1a03146818f19f33c67f0e19d0196740219dc386658c9993326640c999c406618c19593c64d8f19333c64e4f18f63c634cf18b32462c0718ac3c6164f18363c6058c181028600cf16e03c5bb1016563c58b1016101c5840d156040550061530405480d152010548101500345400715063c534cf14d03c5371014cc385280d148040518c91450405100d14401c510101420345080a142c385064b1410355040a54101d5058912e63c4b00f12cc40480cf11dc40470ca11c010471891190343e8100f893c3de4c0f70243dc040f633c3d4cc0f53243d58f0f133c3c40f0f1c403c30e0eec383a24b0e801a3a00d0e60403924f0e393038cc90e301c3898f0e1630385890e102837b0e0d892c361880d803c3598f0d463032d8f0c633c3180a0c4c383024b0c06203000c0be6302f3100b563c2c80f0b2c402c4c709b63c25d8c09562424d8f08f33c23c0f08fc4023b0e08c31c228c708801821f0e08692c218064860181ef0e07a92c1e98807a00d1e80907763c1d98c0740181c30e06f92c1bd8806f0281b98906a3241a70e06792c19d8806733219cc986731419c0346700819c0606432417c0405563c14d8c051c381324b04c6201318904b33c1240d048028120cc0470401180a04693c1164c0453241170e04392c10d8c44362510d8804331a10cc504301a10c0384300810c090410401000d0400281018f03d33c0f40f03dc400f30e03ac380d24b0340120d30e02c92c0b18802c33c0ac0d02a0280a8cc0290400a00a02893c09e4c02732409f0e02692c0998c4266250998802631a098c502632808c1002303408c0a0233240880a022c380864b021620084c5021019084020210360800c82002a0800982001e080068200120800382003707c0cc1f02b07c09c1f01f07c06c1f01307c03c1f00907fd101ec380798f81e63d0798f01e33e078cf41e33c0780f81e03d0780f01ef440771081dc410771001d92c0758a41d3290740a41df440731081cc3e0701081c03e0700a81c0260700781c01a0700481c00e0730e41bc3806c0dc1b03306c0ac1b02706c07c1b01b06c04c1b00f06c0241bf4406b0e01a93d06a4b01a33d0680f41af4406710419c38066508199410658d819620064c741901d067d1018c420630f818c380624b0183310600c418f4405f10817c3805e4f81793605e4d41764205d8f81762005cc741701d05fd1016c3805a5081693e05a4d8169320581081603e0580d8160320580781601a0580481600e05b0e415c380564dc159330564b41592c0540dc150330540ac1502705407c1501b05404c1500f05403815009057d1014c380524f41492c0518f4146310518801403d053d1013c4104f0e01392c04d9081364104ccd81332a04cc501301104fd1012c4204b0f812c3804a4b012631049894126200480c412f4404710811c380464b01163e0458d811635044d081133e044ca81131404404411f440430e0109420424f8109360424c81092c04188010025043d100fc3803e4b00f62a03d8a40f34203ccf80f33603ccc80f31403c0440ff4403b0e00e92c0399080e63e0398d80e6320398a80e6260381080e03e0380d80e0320380a80e0260380480e00e03b0e40dc380364dc0d9330364b40d92c0358dc0d6330358ac0d6270358840d6200340dc0d0330340ac0d02703407c0d01b03404c0d00f0340240df440330e00c93d0324b00c63e0318f40c63c0318c40c620030cf40c314033d100bc4102f0e00b92c02d9040b62002cd080b34102c0d80b02a02c0780b00802fd100ac4202b0f80ac3802a4b00a6320298c40a6300298940a620028cc40a31402bd1009c420270e00992c0258d409620024cf809336024cd4090420240f80902a02407809008027d1008c380225080893e0224d8089320224b008620020c9408314023d1007c3801e5080793e01e4d80793201e4b00762901d8940762001cca80732901c1080703e01c0d80703201c0780700801f0e406c3801a4dc0693301a4b40692c0198dc066330198ac0662701988406620018cdc06333018cac063270180dc060330180ac0602701807c0601b0180240600801bd1005c380164b0056420158f8056360158c80562a0158980562501589005620014cf805332014c98053140140980502501409005f440130e00492c0118800432a010c940431e010c74040420100f8040360100c80402a01009804008013d1003c3800e4b00362000cd080333e00ccd80333200cca80332600cc940332400cc780331a00c1080303e00c0d80303200c0a80302900c0a00302600c0780301a00f0e402c3800a4dc0293300a4b40292c0098dc026330098ac0262700988402620008cdc02333008cac02327008c7c0231b008c54023140080dc020330080ac0202700807c0201d00806c0201300803c0200900802002c390070e0019370064cc0192d0064b0016370058cc0162b00589c0162100588001337004ccc0132b004c9c0131f004c6c01315004c50010370040cc0102b00409c0101f00406c0101900404c0100f0040240100800407c00 i
def s0Tags := dagTraceTags s0Mask 128 (dagTagBases s0StockWords 0xfffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffe00000fffffffffffffffe0000000000000000fffff8000000000000000c0000000000ffffffffffc0000000000 0x3fe001ff000ff8007fc003fe001ff0003e1e01f0f00f87807c3c03e1e01f0f003111e1888f0c44786223c3111e1888f03ddd99eeeccf77667bbb33ddd99eeeccaaab55555aaaaad55556aaaab55555aa 128) 8 s0Data
def s0States := dagTrace s0Mask s0StockWords 8 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 64 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 685 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 8 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 685 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 32 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 685 s0States s0Moves s0Links 0) s0StockWords 8 = true := s0RootBlock0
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
theorem s0Block672 : treeBlock 672 13 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 685 s0Check = true := (@treeBlock_merge 0 336 349 _ (@treeBlock_merge 0 160 176 _ (@treeBlock_merge 0 80 80 _ (@treeBlock_merge 0 32 48 _ (@treeBlock_merge 0 16 16 _ s0Block0 s0Block16) (@treeBlock_merge 32 16 32 _ s0Block32 (@treeBlock_merge 48 16 16 _ s0Block48 s0Block64))) (@treeBlock_merge 80 32 48 _ (@treeBlock_merge 80 16 16 _ s0Block80 s0Block96) (@treeBlock_merge 112 16 32 _ s0Block112 (@treeBlock_merge 128 16 16 _ s0Block128 s0Block144)))) (@treeBlock_merge 160 80 96 _ (@treeBlock_merge 160 32 48 _ (@treeBlock_merge 160 16 16 _ s0Block160 s0Block176) (@treeBlock_merge 192 16 32 _ s0Block192 (@treeBlock_merge 208 16 16 _ s0Block208 s0Block224))) (@treeBlock_merge 240 48 48 _ (@treeBlock_merge 240 16 32 _ s0Block240 (@treeBlock_merge 256 16 16 _ s0Block256 s0Block272)) (@treeBlock_merge 288 16 32 _ s0Block288 (@treeBlock_merge 304 16 16 _ s0Block304 s0Block320))))) (@treeBlock_merge 336 176 173 _ (@treeBlock_merge 336 80 96 _ (@treeBlock_merge 336 32 48 _ (@treeBlock_merge 336 16 16 _ s0Block336 s0Block352) (@treeBlock_merge 368 16 32 _ s0Block368 (@treeBlock_merge 384 16 16 _ s0Block384 s0Block400))) (@treeBlock_merge 416 48 48 _ (@treeBlock_merge 416 16 32 _ s0Block416 (@treeBlock_merge 432 16 16 _ s0Block432 s0Block448)) (@treeBlock_merge 464 16 32 _ s0Block464 (@treeBlock_merge 480 16 16 _ s0Block480 s0Block496)))) (@treeBlock_merge 512 80 93 _ (@treeBlock_merge 512 32 48 _ (@treeBlock_merge 512 16 16 _ s0Block512 s0Block528) (@treeBlock_merge 544 16 32 _ s0Block544 (@treeBlock_merge 560 16 16 _ s0Block560 s0Block576))) (@treeBlock_merge 592 48 45 _ (@treeBlock_merge 592 16 32 _ s0Block592 (@treeBlock_merge 608 16 16 _ s0Block608 s0Block624)) (@treeBlock_merge 640 16 29 _ s0Block640 (@treeBlock_merge 656 16 13 _ s0Block656 s0Block672))))))
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 9 := by
  apply lowerDag _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp [s0Cuts]
def s1Mask : Nat := 0xff00ff00ff00ff00
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 1, 2, 4, 5]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 8, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s1Sample : (Nat × Nat) := (0x1707c561f1507c521f1407c3c1f0d87c341f0c87c1c1f0587c141f0487c101f1f8747c1d1d874741d1c8745c1d15874541d14874501d0f074361d0d074321d07074161d05074121d040747e1c1f070761c1d070721c17070561c15070521c140703c1c0d870341c0c8701c1c05870141c04870101c1f8607c181d86074181c8605c181586054181486050180f06036180d0603218070601618050601218040607e0f1f03c760f1d03c720f1703c560f1503c520f1403c3c0f0d83c340f0c83c1c0f0583c140f0483c100f1f8347c0d1d834740d1c8345c0d15834540d14834500d0f034360d0d034320d07034160d05034120d040347e0c1f030760c1d030720c17030560c15030520c140303c0c0d830340c0c8301c0c05830140c04830100c, 128)
def s1Witnesses := unpackWitnesses s1StockWords []
def s1Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x97025c097025c097025c097025c097025c097025c097025c097025c097025c097025c097025c097025c09702581960258096025419502540950254095025409502540950254094065009402500940250093064c093024c093024c093024c093024c093024c093024c0910a4409102440910244091024408f0a3c08f0218986021807b2de427025c007001a0864118c1610960958016004f253034b0528149051c23e24f803e00d883408cc13204c412f08b812c088c90188001 0x689306793066930659306493063330629306133059c384e92c3f6202b314600325f0265e01a5d00e230085bc385c92c54635516254d62046335443253e31434035330252a0085bc3c5a04059c38579314c92c4a6313d6203933129314580352300857c385092c5163256620423193c314310192800855c3c5493c53330520305163c5093c4f0404ec384d9314c92c496313b62038331273144b035230084ac384992c416204433242326483142f01d2e00d2600847c3c4693c450304433c4393c4233c4163c400403fc383e9313d92c3c6313b62037331253143a0352300839c383892c376202d31433032310262e01a3600835c3c3493c3303c3293c3103c3063c2f33c2e03c2d33c2c0402bc382a9312992c28631276202633125314240352300822c3921c38209371f9331e9311d92d1c92c1b6371a633196311862b1762716621156201433713333123311132b103270f31f0e31b0d3150c3140b0370a033090310802b070270601f0501b040130300f02009010080001f 14 6 12 7 1 7
def s1Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x4985093099261064c1dc982d3305b26094cc1281922026440348803914961fc3c3c0807b0e0e81a9dc3834c406b0f0cc9e1933032060658f0c49e170402f8705a4c4b496160352d8704e4b0998a13c3c25278480c0919e1193c206783d8f070200ec381b262364b06b188d6201a06a370e054960a620140102b0f04c9e0903c112781c0f0331e0533c0a07810cf0182003c38052620a4b01318826200466208c50101a8200805872070e00c9b8193303262064b40c960163702c66058c40b158162702c4205880099b813330266204cac09938131f0263604c54098a0103702066040c40815810270203e0406c08098100f0201204020080f80 i
def s1Tags := dagTraceTags s1Mask 128 (dagTagBases s1StockWords 0xfffffffffffffffffe00000000000000fffffffffffff00001fffffffffffffffffc00000000000001ffffc000000000ffffffff8000000001fffffffff80000 0xf803ff007fe00ffc01ff803ff007fe000783e0f07c1e0f83c1f0783e0f07c1e08443108862110c422188443108862110e773dcee7b9dcf73b9ee773dcee7b9dc52aaaa55554aaaa955552aaaa55554aa 128) 7 s1Data
def s1States := dagTrace s1Mask s1StockWords 7 s1Data
def s1MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s1Moves := dagMoves s1MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Autos : DagMovesOK s1Mask s1Goal 64 s1Moves := dagMovesOfCheck (by decide +kernel)
def s1Check := dagCheckNode s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) 105 s1States s1Moves s1Links s1Sample s1Tags
def s1RootAt (token : Nat) : Bool :=
  let s := rootState s1StockWords 7 token
  !dagAllowedRoot s1Witnesses s.2.1 || dagLocal s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s ||
  dagRef 105 s1States s1Moves s1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RootBlock0 : treeBlock 0 32 s1RootAt = true := by decide +kernel
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 105 s1States s1Moves s1Links 0) s1StockWords 7 = true := s1RootBlock0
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
theorem s1Block96 : treeBlock 96 9 s1Check = true := by decide +kernel
theorem s1Blocks : treeBlock 0 105 s1Check = true := (@treeBlock_merge 0 48 57 _ (@treeBlock_merge 0 16 32 _ s1Block0 (@treeBlock_merge 16 16 16 _ s1Block16 s1Block32)) (@treeBlock_merge 48 32 25 _ (@treeBlock_merge 48 16 16 _ s1Block48 s1Block64) (@treeBlock_merge 80 16 9 _ s1Block80 s1Block96)))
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
def s2Mask : Nat := 0xffffffff00000000
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 1, 2, 3, 4]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 8, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s2Sample : (Nat × Nat) := (0x1b0c06630190c06230170c05630150c05230140c04c30118c04430108c040301f8bc7c2f1d8bc742f1c8bc6c2f198bc642f188bc5c2f158bc542f148bc502f130bc462f110bc422f100bc7e2d1f0b4762d1d0b4722d1b0b4662d190b4622d170b4562d150b4522d140b44c2d118b4442d108b4402d1f8b07c2c1d8b0742c1c8b06c2c198b0642c188b05c2c158b0542c148b0502c130b0462c110b0422c100b07e271f09c76271d09c72271b09c66271909c62271709c56271509c52271409c4c271189c44271089c40271f8947c251d89474251c8946c25198946425188945c25158945425148945025130944625110944225100947e241f09076241d09072241b0906624190906224170905624150905224140904c24118904424108904024, 128)
def s2Witnesses := unpackWitnesses s2StockWords []
def s2Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x97025c097025c097025c097025c097025c097025c097025c097025c097025c097025c097025c097025c09702581960258096025419502540950254095025409502540950254094065009402500940250093064c093024c093024c093024c093024c093024c093024c0910a4409102440910244091024408f0a3c08d0a1098402100792de407025b046b05ac06b018c86109609550d50154015004b2528149051c23e24f023b04ec03b00cc83204c412f08b812c088c90188001 0x68930679306693065930649306332462930613245ec3c600345cc38539314e92c476313f620373312b3145f035230085ec385d92c56635526254d62049335453253e31438035340252a0085cc384c92c3d620293145b0325a0265901a5800e230085793c569305533c5403c5263053c385092c5263251620423193c3143101928008509304f0344ec384d9324c92c466253b62036325273144b029230084a93c499304803c4533047c384692c416204533242326443142f01d2e00d26008439304233041630400343fc383e9323d92c3c6253b62035325253143a029230083993c389303403037c383692c356202d31434032310262e01a330083293031030306302f3302e0302d3302c0342bc382a9322992c28625276202632525314240292300822c3921c38209371f9331e9321d92d1c92c1b6371a6331962b1862717625166211562014337133331232b11327103250f31f0e31b0d3150c3140b0370a0330902b08027070250601f0501b040130300f02009010080001f 14 6 12 7 1 7
def s2Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x4985093099261064c1dc982d3245b26094c91281a23035458707e4b0fe1c1d0323a04c74068e8071d93c3926070cf0e01e1cc3830c6461880c498170342f8705a4c8b496160292d278564c0a81e15c382325844cc8898a11930206603d8c0701a0ec381b264364b06b128d6201a052364f064980cc381125821880401908008112601c0c03318053300a06010cc0181a03c38052640a4b01312826200464a08c5010148200805872070e00c9b8193303264064b40c960163702c66058ac0b138162502c4205880099b813330265604c9c09928131f0263604c54098a0103702066040ac0813810250203e0406c08098100f0201204020080f80 i
def s2Tags := dagTraceTags s2Mask 128 (dagTagBases s2StockWords 0xfffc00000000000000000000000000000003fffffffffffffe000000000000000003ffffffffffffffffffffffffffff0003ffff8000000001ffffc0000000000003fffffffff00001fffffffff80000 0xf003fe007fc00ff801ff003fe007fc000f83e1f07c3e0f87c1f0f83e1f07c3e08843110862210c442188843110862210ee73ddce7bb9cf7739eee73ddce7bb9c552aaaa55554aaaa955552aaaa55554a 128) 7 s2Data
def s2States := dagTrace s2Mask s2StockWords 7 s2Data
def s2MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s2Moves := dagMoves s2MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Autos : DagMovesOK s2Mask s2Goal 64 s2Moves := dagMovesOfCheck (by decide +kernel)
def s2Check := dagCheckNode s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) 105 s2States s2Moves s2Links s2Sample s2Tags
def s2RootAt (token : Nat) : Bool :=
  let s := rootState s2StockWords 7 token
  !dagAllowedRoot s2Witnesses s.2.1 || dagLocal s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s ||
  dagRef 105 s2States s2Moves s2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootBlock0 : treeBlock 0 32 s2RootAt = true := by decide +kernel
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 105 s2States s2Moves s2Links 0) s2StockWords 7 = true := s2RootBlock0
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
theorem s2Block96 : treeBlock 96 9 s2Check = true := by decide +kernel
theorem s2Blocks : treeBlock 0 105 s2Check = true := (@treeBlock_merge 0 48 57 _ (@treeBlock_merge 0 16 32 _ s2Block0 (@treeBlock_merge 16 16 16 _ s2Block16 s2Block32)) (@treeBlock_merge 48 32 25 _ (@treeBlock_merge 48 16 16 _ s2Block48 s2Block64) (@treeBlock_merge 80 16 9 _ s2Block80 s2Block96)))
theorem s2Known : Known s2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 8 := by
  apply lowerDag _ _ _ _ s2Autos _ _ _ s2Known _ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2StockWords; decide +kernel
  · decide +kernel
  · simp [s2Cuts]
def s3Mask : Nat := 0xffffffffffffffff
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 1, 2, 3, 4, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 11, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s1Fact, s2Fact]
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s3Sample : (Nat × Nat) := (0x188745c1d15874541d14874501d13074461d11074421d100743c1d0d874341d0c8742e1d0b0742a1d0a074261d09074221d080741c1d05874141d04874101d038740c1d02874081d01874041d00874001d1f8707c1c1d870741c1c8706c1c19870641c188705c1c15870541c14870501c13070461c11070421c100703c1c0d870341c0c8702e1c0b0702a1c0a070261c09070221c080701c1c05870141c04870101c038700c1c02870081c01870041c00870001c1f8607c181d86074181c8606c18198606418188605c18158605418148605018130604618110604218100603c180d86034180c8602e180b0602a180a0602618090602218080601c18058601418048601018038600c180286008180186004180086000181f83c7c0f1d83c740f1c83c6c0f1983c640f1883c5c0f1583c540f1483c500f1303c460f1103c420f1003c3c0f0d83c340f0c83c2e0f0b03c2a0f0a03c260f0903c220f0803c1c0f0583c140f0483c100f0383c0c0f0283c080f0183c040f0083c000f1f8347c0d1d834740d1c8346c0d19834640d188345c0d15834540d14834500d13034460d11034420d100343c0d0d834340d0c8342e0d0b0342a0d0a034260d09034220d080341c0d05834140d04834100d038340c0d02834080d01834040d00834000d1f8307c0c1d830740c1c8306c0c19830640c188305c0c15830540c14830500c13030460c11030420c100303c0c0d830340c0c8302e0c0b0302a0c0a030260c09030220c080301c0c05830140c04830100c038300c0c02830080c01830040c00830000c, 256)
def s3Witnesses := unpackWitnesses s3StockWords []
def s3Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808170102e0205c040b808160502c02054140a80814050270604e0409c0813810270204e0409c0813810270204e0409c0813810270204e0409c0813810240e0480408828108302102042040840810810210204204084081081021020420408408108102102042040840810810210204204078380f0101c0a0360c06c080d8101b020360406c080d8101b020360406c080d8101b020340c068080d0101a0203404068080d0101a0203404068080c830190203204064080c810190203204060180c010180203004060080c010180203004060080c010160a0281405008098300d1a01a040301805830061600a0c01408018500109ffe13ff427fd84ffb01ff213fd057fa00ff401fe60bfc817f900ff201fda2bfb407f602feb05fd603fa427f384fe509fc613f8427ef84fdd09fae33f5c07eb80fd701fac0bf5027e982fd301fa603f4c07e902fd201fa403f4807e900fd201fa013f3827e700fcd05f8e33f1c07e302fc505f802bef827de04fbc01f760bee427db84fb701f6a13ec057d782fae05f5c03eb807d48afa901f500be9827d204fa401f4803e8c17d084f9f09f3a13e6c27ca8cf9501f280be4c17c980f9205f220be4407c880f9101f2203e4407c880f9101f2203e4407c880f8d11f1a03e2447c480f8901f1203e2407c480f8901f1203e2407c402f8705f0e03e1817c282f8501f0a03e1407c280f8501f0a03e1407c280f8501f0a03e1407c280f8501f0a03e1407c280f8501f0a03e0447c080f7d11efa03df407be80f7d01efa03df407be80f7d01efa03df407be80f7d01efa03df407be80f7d01efa03df407be80f7d01efa03df017be00f7b05ef40bde807bd00f7a01ef403de807bc82f7901ef203de407bc80f7901ef203de407bc80f7901ef203de407bc80f7901ef203de017bc00f7609eec03dd807bb00f7601eea0bdd407ba80f7501ee80bdd007ba00f7401ee803dd007ba00f7401ee803dd007b982f7301ee603dc817b882f7101ee203dc407b802f6c11ed803db007b600f6c01ed803db007b600f6c01ed803dac17b580f6b01ed213da407b384f6701ece03d9c07b380f6509ec80bd9007b200f6401ec803d9007b200f6401ec803d9007b200f6401ec60bd8c07b180f6301ec603d8c07b180f6205ec403d7847af00f5e01ebc03d7807af00f5e01eb423d6807ac82f5805eb003d6007ac00f5801eae0bd5817ab00f5505ea80bd5007aa00f5401ea803d5007a982f5205ea403d4807a900f5201ea20bd3c27a606f490de9203d1837a108f3e11e7033ce0079a86f3111e600bcb0479582f2a05e4e1bc9c07910af2201e420bc84079080f2005e3e0bc78178f00f1d05e380bc70078d82f1b01e2c2bc50278a00f1401e2803c48278900f0f0de181bc20478382f0605e0a0bc14078106efd15df41bbd0677a00ef10ddd82bba8277386ee119dc00bb80077000ee001dc003b7c176f80edf01dbe03b78176e04edc01db803b70076d04eda01db403b68076d00eda01db013b60076c00ed801db003b60076c00ed705dac0bb58076b00ed409da803b48276900ed201da20bb40176800ed001d9e0bb38176700ece01d9a0bb30176582eca05d9403b28076500eca01d920bb20176286ec20dd8403afc375d88eb80dd6433ac8075786eab11d540ba98475186ea301d3c2ba74174e02e9b05d340ba64174c02e9705d2c0ba5807488ae8f09d181ba24374288e8501d041b9f4573d06e7419ce8039c437360ae6a09cce1b984673002e5f05cbc0b978072f00e5e01cbc03974172e02e5c01cb60b968172d00e5905cb00b960072c00e5801cae0b954272a80e5501caa03950172904e5201ca403948072900e5201ca403948072900e5201ca403948072900e5201ca403948072900e5201ca403948072900e5201ca403948072708e4e01c9813930072600e4b05c940b928072482e4805c9003920072400e4705c8a13914072280e4501c880b908272100e4201c8403908072100e4201c8403908072100e4201c8403908072100e4201c8403908072100e4201c8403908072100e4201c8403908072100e4201c8403908072100e4201c8403908071f08e3e01c78138f0071e00e3c01c78038f0071e00e3c01c78038f0071e00e3c01c78038f0071e00e3c01c760b8e4271c80e3901c72038e4071c80e3901c700b8e0071c00e3801c70038e0071c00e3801c70038e0071c00e3801c70038e0071c00e3801c6a1b8d0171904e3201c64038c8071900e3201c64038bc371702e2c09c58038b0071600e2c01c58038b0071582e2a05c54038a4171480e2901c52038a4071480e2901c52038a4071480e2901c52038a4071384e2605c422b884071080e2101c4203880170f82e1a15c3403868070d00e1a01c3403864170c80e1901c3203864070c80e1805c3003860070c00e1801c3003860070c00e1801c3003860070c00e1801c3003860070c00e1801c3003860070c00e1801c3003860070c00e1801c300385c170b80e1701c2e0385c070b02e1505c2a03854070a80e1309c2603848170900e1201c2403848070882e0f09c181b82c170580e0b01c140b820270304e0505c0a03814070280e0501c0a03814070280e0501c0a03814070280e0501c0a03814070280e0501c0a03814070280e0501c0a03814070280e0501c0a03814070280e0501c0a03814070106e0105c000b7fc16ff80dff01bfe037fc06ff80dff01bfe037fc06ff80dff01bfe037fc06ff80dff01bfe037fc06ff80dff01bfe037fc06ff80dff01bfe037f816ff00dfe01bfc037f806ff00dfe01bfc037f806ff00dfd05bfa037f016fe00dfc01bf8037f006fe00dfc01bf8037f006fe00dfb05bf6037ec06fd02dfa01bf4037e806fd00df905bf2037e016fc00df801bf0037e006fc00df801bec137d026fa00df401be8037c826f804df001be0037c006f800df001be0037c006f800df001bd8237b006f600dec01bd8037ac16f580deb01bd6037ac06f580deb01bd6037ac06f502dea01bd4037a806f500dea01bd20b7a406f480de901bd2037a406f480de901bd2037a406f480de901bd2037a406f480de901bd2037a406f480de901bd2037a406f480de901bd2037a406f480de901bd2037a406f480de901bd2037a406f480de901bd2037a406f480de901bd2037a406f480de901bd00b79c16f302de601bcc0378456f080de101bc20378406ef84ddf01bbe0377036ee00dd90dbb20376406ec80dd901bb00b75c16eb80dd701bae0375816eb00dd505baa0375016ea00dd209ba40374806e900dd201ba40373846e700dce01b9c0373806e700dce01b9c0373806e700dce01b9c0373806e700dce01b9c0373806e700dce01b9c0373806e700dce01b9c0373806e508dca01b940372806e500dca01b940372806e500dc611b8a0b71406e280dc501b8a0371406e280dc501b8a0371406e280dc501b880b71006e182dc301b860370c06e180dc301b860370c06e180dc205b840370416e002dc001b800370006e000dc001b7e0b6fc06df80dbe05b7a0b6f406de80dbd01b7a036f406de80dbc05b78036f006de00dbc01b78036f006de00db90db6c1b6d806d986daf11b562369076d200da10db3a2367016cc08d950db280b63c56c702d8a11b140362806c482d8805b100362006c400d8801b100362006c400d8801b100362006c400d8801b100362006c382d8509b0a0361016c182d8205b020b60406c002d7821af0035d436ba80d7501ae80b5cc16b980d7205ae20b5c406b802d7001ae0035b826b604d6b05ad6035ac06b502d6905ad2035a406b384d6605ac81358c16b102d6009ab62b56c06ad80d5b01aae2355c06ab80d5701aaa1354c26a980d5301aa60354036a800d5001aa00354006a800d4d0da9a0353406a680d4d01a9a0353406a584d4a05a940352806a404d4801a8c1351806a300d4409a860b50c06a180d4301a860350c06a180d4205a840350806a100d4201a840350806a082d4101a820350406a080d4101a820350016a000d4001a800350006a000d4001a8003500069f04d3e01a7c034f8069f00d3e01a7c034f8069f00d3e01a74234e4169c80d3901a6e134dc069a84d3501a6a034d4069984d3301a66034bc469702d2e01a5c034b4169602d2c01a58034b0069582d2b01a540b4a4169480d2901a52034a4069480d2805a5003494369106d2201a3e1b46c468c06d111da2203438368508d0905a0a23408368082cfc159f60b3dc467b80cf7019ee033dc067b02cf6019ec033d8067b00cf5059e80b3cc167902cf2019e4033a8867500ce70d9ce0339c067302ce5059c613384267002ce0019c00337c166f02cdd059b80b36c166c84cd8059ac13354166a02cd20999a2b334066488cc9019804b2fc165b90cb60596a0b2b4865602cab0594643288164b18c8e2191c03234164194c82058f24b1e0163b82c6d298d80b190863200c60118c003160862b82c4d298980b10c962102c410586e530d816149ac25118306b05c160694c0c058045300415fb16bf5057d45af9455e926bce1177a8aee445d4a0ba5117249ae10e5bd92b6d396c652d64a5a422b393d65672c69158892b0f0961622c00b58000aff055ea52bd0157982ae82d5ce0ab70b56d82ad2255a012b30456096ac10157632aec055912ab10554e52a98155282a9a2d5320aa38b54682a822d500129d4b53a80a6d214da02994853184a53414a60294c052806a423948402908052004a3e0946072894b51184a182d42e0a858150986a05394080a80c1501809fc1d3ea3a7d404f6129ec013c64a78424e8a09cf09382726fc24d91a9ae113426a67054cb8a98f213007a5fc14ba16973052d05a59434ab9c9540d28c72514149b9c936052507248474862a908111ee8a3c0746bb28d40d18c722e0e457928a13912c5a22cb43e1e86b450bc6a144d41f2682f3d030ba030c4021080208ffc21fd0a3f8867ef08fd819f9c53ee167dc00fb609f4893e8827d004f8a59f1013e1827b928f6241ebc23d5887a128f3c19e7023cc8679414f1259e2403c28878500efa41df013b99277204ee209d98b3b28276404eb451d3cb3a6847422ce8401ce8839d0073220e6011c8103900072000e3a19c3ce3868470b08e1409c20237d1c6f514de611bb46370986e100dc201b54c369846c730d8c09b141361066b33cd5a31a9c63528469b28d2c29a3883409a68004cfe099fc033b1266e20cdc0199883330065e20cb61992d03248464708c6c898a4d3130661934c2c1984c3305905fc3cbf8017cc92f9805ea24bd011770c2ec865cb38b92116d932db005ac28b5801688a2ce8a59b08b1e6163032bda257a04af2095d052b80856238aae5955422a5165470ca88194f862991853104a60094b822948a5260ca307145c128b0251600a1c41424528480500249ec513d80276924ed009c849388226a1c4d30498e61314225aa04a8349482125cd2490a48d1490a411d8f2380c46a188c831178622b104473c88c090f0a21d824312885c19080e20e8640e3c81618fe911fb863e9387d008f70c1ed823cf3079038ec571d7063a03873820e3101c408373546ca70d7091a71c3432c67058ca4f18c2230d2c60458bd8c175182db3c59488afcb15a1629f5452660a14e1392626240490d08e1010dba1fe743b32871930d43c18a782d3085221091ca1104c1e6e8359d05ac2093880df2013a1014ca0164c002a80001 0x452a52114893045199211446304508d2114033044f807113c63c44e98c113801844d8cf113433044c807113064844b98f112c01844a8d2112833c4498071124c3c4488041120010447a52111632444724f1114324446009111ef4444730e111a6203e90c50f0c011383802111863c39f8071116f4444524b0fa231443d0044df20084448041086624444807110a31c415004110831c4110041110034443804111004c443004110e04c44300d110af4444224b107e31a3f28c50df4008441992110463c441bd11104c383fb98811023143688020f0a0104400070f2e32444000410f83283a400410f63283a000410fe03443f00710fe04c43e8070ee40183ba00310fc04c43e80d10f8f4443da4b0e603143c600690f400e37100210f2c3c3fb30e0e0892c43c00410ee01043b31210e463043ab0f10e26304398cc10ecf4443ab0e10e892c41a9880f0631d3818c510e693c3c10ca10e4f44438a4b106862042d8c750e03144350ca10de0104348ca10dc01043380710da03443600710da04c43580710d804c43580d10d4f44434a4b10666204340c510ce01d43325210ca93c4333d110cac383faa4b10c86203ad0c50f0231c42f0cd10c601042e8cd10c401042d00a10c203443000a10c204c42f80a0ede3243b88c610c004c42f80d10bcf4442ea4b10b862042d8c68eb231442d00450b263c42c00410ae93c42b007105e94842aa4f10a89304298090e223484290cf10a23304280c9109e63c427004109a93c426007109694842524f105a93042480910903484238cf0e1e3304230c9108a3244220cf0e7e01c3c0807108601c42124f0ede324420807108001c41f804107c02441e809107801c41d8d2107433c41c8cc0e1c32441c30f105e94841ba4f106c93c416a4c106a93c41a18910660283be8040f3201c417a52106493c416a4c0ec20243f9252106293c3f824c0f1e324418004105e028417a520e22348417004105a028416a4c0e1e3304160c6105862840b0091050c48411b0f1034330415b12104ec3c40c8cc1052c48412b0f103a030415b0e105492c4109880dfa008414b121048c3c40f0cc10380304143d1104ec3841324b104062040f0c68df8008412b121048c3c40d80c1046f4441124b103e62037d8020f0a010410a52104093c40fa4c103032440b806103c93c40ea52103893c40da4c1034f4440ca4b103062040b8c74e0a00840b0c9102631c4090c7102231c40a80410280103870c91026f4440924b10226203fe0064e0c00840818f0ee40183bc8ca0ff600c405992100863c3ff18c101e64840518f0ffa630407192101263c40198c0e280184010cc101a3484040cf101864840318f1002630407b0e101c92c40698c8e3e31435b002101864840298f1000630405bd11014c38404a4b10106264038c50d6a008403192100a63c3ff98c1008f44401a4b100463e38f0c50d680083ce80a0efa010400992100063c3ff98c0ffcf443fea4b0e3a3143bd0078ff80123598020ff63243b08090ff4c3c3fb30e0df092c3f92520ff293c3fc24f0fe09303fb98f0e6a0103fb30e0dee92c3fb3d10dec92c3faa4f0fe801c3f98040fe40283f92520edc6483f88040fe00283f824c0ed86303f63120fcec3c3ef18c0fdec483f5b0f0fba6303f6b120fd2c3c3f08cc0fdec383f724b0fc862037a8c50fdac483f430f0fc03303f63d10fd6c383f524b0fc662037a0c50fb401a3f4b120fd0c3c3ef8cc0fcef443f324b0fc46203798c50fca01c3f22520fc693c3f124c0fb86243f0a520fc093c3efa4c0fbcf443eea4b0fb86203ed8c50fb20193eb0ca0faa3283ea0ca0fb493c3ec9890fb001c3eb8070ed66243eb3d10faa92c3ea1880f783193e98c50fa463c3e88c60f969483e2a4f0f7e9303e7a520f9493c3df24c0f9c9483e4a4f0f889303e80090f989483e3a4f0f849303e7b0e0f9c92c3e69880eaa3143dd00c8f989483e324f0f829303e5bd10f94c383e4a4b0f906203aa0c50f720263e3a520f8c93c3e024c0f8af443e224b0f866203a98c50f7603e3cc0ca0f3231c3e12520f8293c3e024c0f7ef443df24b0f7a6203de0c78ea43143dc0034f766303dd1920f7263c3dc1890f1e3243db8cf0f6c01c3da98f0f680283888040e223483d98cf0edc01c3b71920f6463c3a62520f6293c3d824c0f5e3243d718f0f5a6303d60cf0f5601c3d518f0f520283878040f5033c3878cc0ed801c3d398f0ed86303d32520f4a93c3a524c0f483243d19920f4463c3d098f0e680283c28040f040283d02520f3e93c3cf24c0efa0103be8090f3a0183ce2520f3693c3cd24c0f3201c3cc8c90f303183bc0c70f2e0283cb18f0eec6283870040ec20103ca8d20f2833c3c98cc0e1c3243b08030ed601c3c78070f246483c898f0f206303b59890f1e3183c70040f1a0103c60070f160243c50090f1263c3b90060f1001c3c398f0e7e01c3c28040f0c33c39f8c60ef00243c28060f0893c3c100a0f0201c3c198f0f046243c08c90f009483bfa4f0efc9303be8040ef863c3bd8c90ef40243bb0c90ef23243bc0070eee0103bb0090eea0183ba0070ee40103b980f0ee400c3b880a0ede01c3b80cf0ede3183b71920eda63c3b618c0ed66243b50040ed20103b40040ece0243b30060eca0183b22520ec693c3b124c0e323243b08090ec0c3c3af8cc0e989483af24f0eba3243ae24f0e949303ad8c90eb463c3ac80a0eb063c3ab98f0e680283ab18f0e323183aa9920ea863c3a998c0ea46243a62520ea293c3a524c0e32324377a520ea093c376a4c0d7c32439a00a0dae0283a798f0e9c63c3a68040e980283a62520e960103a500a0e949303a33120e82c3c39c18c0e92c483a2b0f0e6e6303a3b120e86c3c39d8cc0e92c383a424b0e7c6203998c50e8ec483a130f0e7433039780c0e8cf443a2b0e0e8892c39e9880e643143978068e5c00e3a1b120e84c3c39c8cc0e82f443a024b0e786203988c50e7e01c39f2520e7a93c39e24c0e6c62439da520e7493c39ca4c0e6832839c3d10e6e92c39b1880e2631d39a8c50e68624399a520e6493c398a4c0e60024397a4f0e5c93c3968cf0e5831c3900060e5833c395a520e5493c394a4f0e42024395bd10e54c38394a4b0e506203920c50e460263910044e4200e393a520e4c93c392a4c0e4863c39198f0e4433c39098f0e4063c38b0cd0e3e01038a8cd0e3c01038e8040e3201c3890ca0e3603438c00a0e3802838d8130e2e02838d00a0e3232438c0130e2e03438b3d10e2a92c38a1880e2631a3890c50e223483880cf0e1e3303870c90e1ac3c3860cc0e08c3837c24b0dde948385a4f0e14324384a4f0dda9303840c90e0e63c3830060e0a01038230e0dee92c3823d10dec92c381a4f0e043243808070e0063c37f98f0dae02837f18f0d7c31837ea520df893c37da4c0df402437c8040df0c3837ba4b0df0f4437b24b0deef4437b24b0dea94837a24f0de69303790c90de201c3780040dde028377a520ddc01037680a0dda930374b120dc8c3c36d98c0dd8c4837430f0db46303753120dccc3c36f0cc0dd8c38375a4b0dc262036b0c50dd4c48372b0f0dba330374bd10dd0c38373a4b0dc062036a8c50da401a3620038dccc48372b0f0db83303723d10dc692c36f9880da83143710070dc294837024f0dbe93036c9890dbc94836ea4f0db893036b8ca0db6f4436d24b0db262035c0c74db031436b9890dac94836aa4f0da89303698090da493c3688cf0da0948367a4f0d9c93c3683d10d9ec3836724b0d9a6203648c50d900263618038d8400d3662520d9693c36524c0d9263c36418f0d763343638040d743343630040d8a01035f0070d6e32836224f0d8663c36118f0d8003435e80a0d820283600130d7802835f80a0d7c32435e8130d7803435dbd10d7492c35c9880d7031a35b8c50d6c34835a8cf0d683303598c90c6e92c27f188046631435900a8d620263580078d5e01a3570048d5a00e3549890d58c3833c9880b903353558cc49fa31421f00d4d540311190020d529343528c90d50c382e418d4d4e63131b1880af83141dd00d4d4c0311188020d4a6343508090d48c3821f18d4d4663131a98807743353510cc49f83141798020d4233433bb0e4c66c382e3a4dcb509332bd24b49f492c21e98dc8166331dc98ac6a2627178988445e62033b30e0d4092c34c98a4b2e62527c9880d283291ef8c9445c3143368150d40c38347a4c89f06201168c50d3e04934f00c8d3a01e34e0068d3601234d0038d2a31834cb0e0d3093234ba4b0cea6202d38c68af23141dc00a4d2c0251160020d2a6283480060d28c38349a4c8d2492c33a18807703293488c949ee31420500686a000e1780020d20328339b0e0d1692c34198a4b2662527a9880cfc3291ed0c94454314347a4b0d1462027a0c5045200833924b0d1c6203468c74b223192798c50d1801d1eb806445000833280f0d1725034525289e46201138c50d1204a34400c4d0e01e3430068d0a0123420038cfe318341c940d0494a340a4b0ce26202d30c68aee3141db80a4d000251130020cfe62833d0060cfd25033ea528cf892c338188076e32933d8c949e2314204806869c00e1770020cf432833bbd10ce6c3e2db24d4b4a931277a4b085863520418c44486203338cf8cba32a3288c98c9031e31f0c68cf293433924c0cf003433180c0cef25033b3128b6a9352d224c49dc92c21598d480e6311119880cdc34a32e0ca8ca03263238c78c7a31a3368150cecc3833924c8cea6292cb18949da62033a0ca47bc3251110c50cde04933300c8cca03c339c940ce494a33898a4b246252761880ce03291ec8c944423143360128cd0031337b150cdcc38336a524cd8932275988044031433580d4cc60323350078c0601a334804893600e33430f0ccf2503332528cca931275188043e3143320134cc604a3310078bd201a33080488e000e3302520cbe9302d898d0cbc32432a0060cbb25032e30e0cb664a32d18f4cb263c32c18c87286262d11894ac86202db8ca8b4432525a8c5080c0251db0074cae01a32b0064caa0181da004443c0082d1a4c0ca832832980d0ca401c328c940ca0c382d818a4b1c626262188043a3143278134c0604a32700d4bd203218900a8b600293268048c98011325804069400e2ad8020c9464832498c084e3343208030c91250323b0e09d26203230d28c8a33d3220cf0c863321380c988083251db0c78c8431a1640c5085a02a202009476601e0d8802080a6303208c70c8003431f80a0c7d25031eb0e0b5e629274188084c3291e38c9869831a0e08c50c7804d24d8128c7603523800c84c002a21300a4c7401e31c8074c7001c1a5006857c008319b0e0bd09332b9a4b49ca92c23798cc76462b1a4989c5d462110d1880c5c3333140cacc3e32730b0c7cc1e31b31ba4b0c6c6292f118949c862031a8ca48bc32510c8c50c680293158094c66f4430124fcae492d271a4b093463f1d898ac69062717498844306203190cfcc4e32b30f0c9cc2a31f3070c6cc64c3827124b042e6203168cc8c6203531580c8c6002a3000098c5e01e24c0068c5d250270a4b042c6203168d28c5804d3158128c5402a2f30098c5201e2368068c51250313b0e0c4c94a312a4f4c4893c311a4c8a4692c2b898807603293110c98c423253100c9075c31d10a8c50c3a01a30e0064c1a00e30fc940c3cc382b824b042862030e8ca8c3832930d8134c0004a30d00d4bcc03230c8078c3001d30b807068a01a2978020c2d25030ab0e09c092c30a1928c2663d30918f0c226321d818a8c20626133988075a32a1740c50c1800e3058034c1f25030730e09be92c1a398985ce6203068ca8c1831e3058c74c1404d24c0128c1203523680c8c1002a30380a4c0c0281a280984ec00830130e0ada92c2ff98d8b2e6322fc98807143292f88c7464c3191088c50c0a3282c88c90bf86342cb18c0c0801c3018060c04c382f2a4c8ad892c2f118c8bf06201c48ca4be031d1928c644203143008074c000192fd0c90bfec382ff24c8bfa92c2fe1880b403192b58c5084a0292fd80948040191078020bf46342a78150bf2c382fc24b0bc86321c30c7441c3142fb8124bec0322fa80a8be80262f98048be400e2f60030be2c382f824b0bde63221298a8bdc6262f69880bc63322b50c508020261a200385c80082f60c70bd0c382b4a4b0bbc6362c998c8bb06201c28ca4b9e31d1900c644183142f58ca0b223242ed98d0b246302f50070bd20182f44940bca94a2b424b0bc464a2eb98807083292e70c7463e3191058c50bce01d2f30064bca92c2f21880bac3142f18074b940111050020bc492c2b39880bc232a2c88c98bc03141c08074bbe01118e00344120082ec8c90bbd2502eea528bb892c2ed9880b3e3192b30c508480292ed00947fe0191040020bb26342a280f0bb12502eba4b0bac64a1c00c7440e3142ea8128ba80312e980a8ba40262e88048ba000e2e48030b9f2502e724b0b9a64a21218a8b986262e59880b9434a2b28c507fc0261a180385c40082e48c70b8ef442e1b0f8b7ec382db24b0b3c6262cd1894ac66201d18cd4b5a3311fe0c9440a3142e424d0b849302e3c940b8cc4a2df30e0b6a92c2ce9898b326252b118807443352d60cc47f63251020c50b8cc382e124c8b8a92c2da1880ac23142e200a492c0251018020b872502e12528b8292c2d99880ac03142e000a48d60251010020a5c0282db8070b7f2502df30e0adc92c2ce1898b3062527318807f43251008c50b7a04a2de00c8ab602a2dd80a4a3601e2dd0074b720122dc0038b3662429800c0b6e01c2db4940b6ac382da2528b669322b724b0abe6201cf0ca4b563251000c50b600262d90094b6201d2d80068b5e00e2d700907f20182d70cd07a80242d6c940b58c382d5a4b0abc62020d0ca86fa31e1700c5092c04a23580c883802a13800986fe01e1270068b540082d43d10b4ac382cf24d8b349352ad24b0b2663e2c698806f83292c18c746163190ff0c50b523342c88cc0b512502d230e0b3a9362cca4d4ab292c2cb9928b186201bd8ca4b0431d1850c643fa3142d398a0b4c6282cda4d0b1c02428d8070b4b2502d230e0ab092c2cb1928b246322b798806f43292c08c746123190fe0c50b4402a2d18094b4401e2d08074b406342cf98d0b3d2502ceb0e0b3892c2cd9880b163141bc80a43f60082cd4940b32c382cc24b0ab86202c50c5061000d0fd0020b2ec382cb24b0aae6202c88cc8b2a3141bb8074b2801118180343f20082c9c940b2492c2ab1880b2234a2c80c506ec01d2c7804460400d0fc0020a440302c70090b1b2502c630e0ade92c2c598a8b1462927398806ea31d0fb8c50b1204a2c400c8ac80262c38094a6001a2c30064b0a0122c200387386282be8030b072502c130e0b0292c2c01928afe63213018a879c6262bf188046c31d1888c64aaa3141fc009868400e16f00206e83282be8c70af4f442b9b0e0ad293e2b1a4d8ab49321b918a46826250fa9880a9233e29d0cd8a4a33228a8c78a0431a2be18d0ace6302bd80d0a860302bd4940ae4c382b6a528ac49362aca4c86e26291a018943e86202a90d28a723362920cc8a2831e2808c68af26282ab9890aa20542bc00a0a420242bb98a0aac6242a400f0aec0282900090abe9342ac24c0a5e3342918cc096a0282620090aea0102ba0030ae72502b930e0ad894a2b424c86e062919f98943e66202a80d28a8e3322898c78a0031a2b880a4ae00252b78044adc00d2a78150adac382b624b0ace6322b598a8aae6262b50c746483190f90c50aa60492a300c8a240122a280f0ad32502b424b0ace64a2b318a8aac6262b28c7463c3190f88c50a9c04a2a500c4a220122ae1890ac803029700a0ac72502b130e0ac294a2b024c89cc92c2af98806da3292af0c947ee3190f80c50a3e0262ae8094a7801d28f8068ab893429100c0ab601c2ad4940ab2c382ac24b0aae64a2ab18c89ce6202aa8c7460e3190f78c50a5a02a2948094a5a01e2aa0074a200122a9a550aa4c382a8a524aa092c2a79924a9c63224a0d246d631d0f70c50a9a0352a180c8a9802a2908098a960122490038a9493c2a4c940a909312a3a4b0a8c64a2a298c48d23311b50c743da3142a20134a8604a2a100a8a400262a080488ce00e2a03150a7ec4829f30f0a7a63029e18a0a763302940090a7525029cb0e0a7094a29ba524a6c94829aa4f4a6893c299a4c8a64931298a4c0a6092c2979880a5a3261ca0c94a5c31d2968c688300292960098a5602529500903d8008294a4c0a5033429380a0a4c01c292c940a48c38291a4b0a3e62a29118947ec3251b48c743d63142908128a400321890078a3e01d28f0048a3a01128e00407e600e28d8020a3465428c9920a3063c28b98c0a2c6241b38ca0a0800c28ac940a28c38289a4b0a2464a28898c8a206262878d28a1c3492868d20a1833d2858cf0a143322848cc4a1033020c0ca8a0e3262830c94a0a3241270c6867a31915a0c5082c02a1b9807867a0190c9002067c6242820c70a060282814940a02c3828024b07ea3261b30c7460031a0d38c5092404a23380c89fe02a1f9809846c01e1b3007454c00827d30e09ea933277a4b49ca92c23318cc82a62b1f9189c5b46210f418809ac3332670cac97e32725a0c7c94631b27f24b09fa62927998949c862027e0ca48ba3250f38c509f602926880949f4f4427ca4fc9dc92d271a4b092263f20a18ac7e262716c98843cc62026e0cfc99a32b25f0c9c96631f2510c6c9f2c3827a24c89da92c27998c89f062027b8c747ba3190f28c509b604927b007497401927ac9409e894a27624b09e664a27918809e231d1ec0c643c831426a80c49e001d25c80649df25027730e09da94a27624c88206291f818943c66202618ca497a32527581289d403227480789d001a27380489cc00e272bd109c893f271a4b092063f232989c5b06210f118809b433f26a0c9c96431f2508c6c9c403f270809c9c001f26f806c9bc01326e803c9b8c3826da5249b492c24799243c26202698cc894c31e26c80d49a203226c00a897402626b807891a01a26b49409aa93126a24b08c86310f018809a634a2528c789a404d26881289a002a25c809899e01e231006899d250266b0e099894a265a524994948264a4f499093c263a4c898c931262a4c098892c261988081e3292610c989823252600c903be31425e006897601925fc94097cc3825ea4b07de6250ef188097832a25d8ca494831e25d012897203225c007896e01d25b00707d801a25a8020969250259b0e096492c2589928960649257992095c63d25698f095863225598c495463020798a8952626254189494e624120988081a32a16b8c5094c04a25280c8948026250003893e00d251c940944c38250a4b07dc62616b188094031e24f8c7491a04a23100c893c02a1f600984a000824d30e092292c16998809183361ef8cc890a32a1930c988f631424e80a07ae0242448cd07bc33024e004093600c24d30e092092c23098c85a462022f0cc890832a1928c988f431424c804493000d23f80a092e01c18e006090403424b00c08fc02824a807060601823e8ca064832424a01509260102490030922c3824824b08c063216898808ba3322438ca87ba32623c8c5091e049247004491a00d2430090918c38245a4c891492c24498809043292440c9490e3141f580645a00082430cd08f8018242b0e090892c24198c890462a240989890062023f8cc88fc32623e8c5067600d16780208f832814b81508f6c3823d24b08f262022f8cc88f004923b80c88ec02a23a80988e801e23980688dec3823324b059c62022c8cd87b43322290ca86403262240c508e40281eb80908ac3341ec8cc08e201023800308df250232a4b08c264a16698808bc34a2288ca863e3262238c508dc0112368034898028236007063801822780d08d603022580a08d401c181006089432818f0c908d203c23400408ce00c23349408ca92c230192859862022e8d288a832a1ec0c9888c31423200c48c601123100348c292c23018808be31422280208bc92c22e988059631422e00a87ae02622d807863801a22d00208a602422cc9408b094a22ba4b08ac6202278ca48aa32522a0c507d401916500208a633422480608a5250228a4b08a064a22798a889c626226988089834a2258c9889431419d00345920082248ca051803c224494088e92c223188088a34a222012888603122100a8882026220007887e01a21ebd10872c3e21ab0e085892c1d198d484463120a98807d23261f18c9467231a1638c5087c93421c24c087b25021e3128868c38215a4b074463521098c48286201f40c987c432519c0c6858c31421e30e087093221da4b085462021d0ca483e3252098c5058a00821cc94087094a21ba4b085262021b0ca483c3252090c5058800813780a085a01021ac940868c38172a4b08226201f38c987c232519b8c68436314219812886403215f00a8862029218007885e01a12f004885c0111f30c904ee0302168040859250215b0e085494a214a4c85ca92c1cf18a4840625208188066c31a1618c5084c026214009484e011213003884a33420f8cc084833420f0cc084632421198d063200c2114940842c3821024b083662a20c988083e34a20f0cc883832a1ca0c9883a3141b100746c801112700345840081b2a4d083893020d8c908340301f280606f263418300306da63420c98c066a31820c00d082e03020b004082b25020a30e082694a20924c882292c20818807c831a1f00c6458231420780a481c0252068044816f4420430e07f89351f924b07d26361f198d46be62a15e98807b433e1e98ca86163261e30c508180341eb80c0817250203b0e07f69351f8a4b07d06361f118d46bc62a15e18807be34a1e90ca86143261e28c508143282048ca07cc6341e380604bc010204494080ec381f824b06ba62a15d98807bc34a1ec8cc87a232a1848c985cc31420300a880801e202806480801220180448046341ac8ca080231c1e600a080001c18180607fe6341ac0ca07fc31c1e580a07fa01c18100606b83341f28ca07f92501fdb0e07f492c1fb98807f232a1b08ca46ae31e15d0c5061001a1e200206ac3281fc0c707940281e700706660181fba4d06aa6281e48ca060e3241fb00c07ea0181fa00407e600c1f949407e2c381f824b07c862a1f018a45726201ee8d287b03321e18c507de0251f700647da0111f600347d63341f50cd07d32501f430e07ce92c1f318806b83291f28c747c831418300387840081f1c9407c4c381f0a4b06c26291f018806c031e15f8c507820081efb0e07bc92c1ee98805703141eb80c87b801e18180687b60081ed49407b292c1ec188056e3141eb81287ac01e18100687aa0081ea24d07363281e400607a72501e930e07a292c1e8192879e63218918a879c6261e6988079834a1e58cc87943261e48c5046c01d187006466800d15b00206a86281e40ca04ca0301e3806078d2501e2b0e05cc92c1e218a47866201e10ca87823291a98c784383141e0012877e032164009877c0251de807877801a13b803877600d1dcbd10764c381d424f87469361cd24c872692c1c298f86f86321b918806be3321990c686563191598c507746341d318c07023301dcc940762c381d625287449361cca4c872492c1c519286f66321b898806bc3321988c686543191590c507706281cb98906ee3241db98a072c6241bb0c9073c9341cc24c06f46301ae8cc076c0281da809076801c1d980407652501d8b0e075694a1d3a4c872292c1c499287086321b8188066031a1948c645623141d800a475e0251d7007475a0111d630e075692c1d318c875462a1cb98987526201c18cc86de31415800207512501d3a4b074c64a1d298a872c6261d2188071034a1b70c5055e0081ce98906b60241d1c940744c381d0a5287409321cfa4b073c6201bc8c686da3141ae00686c2019197803855c0081cea4d07383181cd80607352501ccb0e073092c1cb992872c6321ca98806fc3291bf8c747283191b60c506c60291b200744e0019156802049a01c1b980407272501c930e072292c1c399287046321bc18985a86201ad0c9865c31a1940c643d23141c8012871e0321c700a871a026153007871801d11a00487160111c530e071292c1c418c870e6201c08cc86ee3261c30c506b202619180345580081c2c94070892c1c199287046201c08d286ec3261c00c506b002618e80345560081b298d06fe6301bf18906fa0301ab809065a01818280306f92501bdb0e06f492c1bc98a86f06201bb8d286ec3321ba8c506ac0261ba003860800d155002065831812880906e60101b949406e2c381b824b06de64a1b718c86da62a1b618985a86201aa8c985523141b581286d40321b480986cc01a1b400646ce0111b3003864601818e80606ca6341b218c06c66241b10cc06c00241b0a4d06c03341938c606080181afc9406bcc381aea4b06b862a1ad98a46b46201ac8d286b03321ab8ca46ac3261aa8c5060a00e1aa00346a60081a8bd10692c381a0a4b067263619918a8656629152988064033e18c0cd861633217f8c506a403418e00c06a32501a430e068092c19c18d866262a19518a45486201930d2862e3361850cc85fc3141a80ca069e028181809069c3281a680a060402419b18d06263341848cc06980181a5804069400c1a4c940690c3819fa4b066062a19498a45466201928d2863e33217e8c5068e0191a3004468a00d1a20c7068631c1978cd06100241968ca068431c18800d062201c199806065862818000604680101a0c940680c3819fa4b066a62a151188064834a18f0cc861e32a1838c985aa31419e807867c01919e804867801119d8ca067432819cc940670c3819ba4b066c6201978ca466a31418300685f800819398a066832818680d061c0101998030665250198b0e066092c19798a865c6201968c9865831418280985f6008195c940654c38194a4b06506201938c9854e314191812863a03218200985f400819330e064a92c192188064631d1508c5063803219100a8606026190802064125018fa4b063c62018e8c7454031418e012863602a181009863400818c8cd061802418c494062ec3818b252862a93218a24b06266201890ca46223251880c6461e31413000a461c025186806453e0081860cd061725018530e061292c18418a460e6201830ca860a31e1820c7453c3141818128604032180802047e02418000605ff25017f30e05fa92c16a98805f832a17d8c785f431d0f50c505f204a17c00c85ee02a17b009856801a17a80644a200e17a00345e2f4417530e05b492c16718f858e63615e98c856662a152989852233e1408cd84d233212d0ca848e3261798cd059633017900d0514030178c9405d2c3816ca4b05a664a16318d857863215918a854862614d8d285003361340cc84b232a1230c985e032815c0c9053405417780a04c60241770ca056e32414800f05da028131009058663415d98c04ec3341338cc036201c0e080605d801017580305d5250174b0e05b092c169192859a63215898a854662614c8d2851e33212c0ca848a32617400745ce01917300445ca00d1560ca05c831c1508c60488024171807047a0181558ca05c431c1500c6048602417080704760181570cd05c033015d0c904a603416f80c04e40281550ca05bc31c14f0c6048402416e807046e01815498a05446241280ca04823240c9007034e01816e00405b600c16d49405b2c3816c24b05a264a16618c858262a15c989853034a1470cc84e232a1330c985ae01d16b00645aa01116a003452e054169b0e05a492c16898805963321680ca85703261678c7854231a14e012451a03214600f059d250166a4b05986201658d2859432a15b8c9859231e1500c6852c04a14900c457e32416400c04de028163c94058cc38162a52858893210da4b05866201570ca45843251608c504be026160009450401d12f806848000e15f98d04ca03015f004057b25015e30e057692c15d18a457262015c0d2856e33215b0c7853c31a10e0c504dc02a136009449e01e137004856a0111538c60568024126807056725015930e056292c158192855e63215718a855a6260f4988055834a1558cc85543261548c504c802611a806855001912d804446a00e15398a047e024153004054b25015230e054692c151188054234a1500cc853e32a14f0c983d431413680a849801e125806449801214e804453865414db0e053494914ca4b053062014b8d2452c33214a80d451403214a00a84c6026149807847a01a14918f052325014824c451e92c147188051a34a1460cc451604d145012851202a131009851001e11d806850ec54143312050ac3c14218c05063301410ca04d6024140c940500c3813fa5284fc94913ea5204f893d13da4f04f493213ca4c44f093013ba4b04ec6201298ca44ea32613a0c944e63241390c744e231413700984e002513780744dc01a13680384d86301358cd04d401c134c9404d0c38133a4b04cc62012f8ca84ca3251320c784c604a13100c84c201e11b80684c001212f80444bc00812ea5204b832412d8c7049401812d49404b2c3812c24b04ae64a12b18f44aa63c12a18c84a662a12918984a26201280c5049e026126006849c019126804449800e125989049432812480d049001c123c94048cc38122a4b048864a12198c8484626120988048032a11a8c7847e31911f013447a04a11e00d447603211d00a847202911c00a046e02611b004846a01111a002045ec3811524cc44892d10d24b041863310298ac3fc6270fa98843d06200ea0ccc39632b0dd0c9c36031f0d20c6c46692c11918a445062510c98804623291048c943ce31411800a439c025117bd1045c93f111a4b443092c10898fc40862b0fe989c3e86210f318803b633f0e50cac3723270d78c7c34631b11730e045293211124b0450632116988045831d0fc8c643ca3140ed012445601d0da0064455250114a52844292c114192844e6201130c743f03190f20c503a603111280743660191124940446c38111252844293210018a43f86250f198803803290dc0c9444004a10f80c843c01e10e806843801210d8038434f4410ca4fc43092c10818fc4166270f998843c46200ec8cfc3a43270d70c7c34431b10b80fc42c02710a807c42801b109804c42400f108b0e042092c10518c83e46201048cc841e32a0fc8c9841c3140d0806441a0110cc8034419250105a4b041464a0f8988041234a1040ca83f03261038c50340019103004432e00d102c940408c38101a528404932100a4b04006200fd8c683f43190f80c503520290ff809437801d0ff49403fac380fe24b03f662a0fd18a43de6200fc8d283f03320fb8c5033e0190fb004432600d0fac9403e8c380f9a4b03e464a0f898c83e062a0f7989834c31d0cf0c643dc04a0f680c83d802a0f580983d40120f480383d0f440f3a4fc3cc92c0f298fc3c86270f198843c46200ec0cfc3a23270dd8c7c36e31b0f080fc3c00270ef807c3bc01b0ee804c3b800f0edb0e03b49490eca4b03b06200e80cc83ae0350e700c83ac02a0da00983aa01e0cc80683a92500e9a4c43a492c0e898803a034a0e7813439c04a0e680a83660260e6007832e01a0e5c940394c380e4a5283909490e3a52038c93d0e2a4f03889320e1a4c43849300e0a4b03806200d48ca437e3260df0c9437a3240de0c743763140db006836a0190ce80383752500dcb0e037092c0db988036c32a0da8ca434a31e0da01283660320d9007832601a0d880203612500d7b0e035c92c0d6992835863d0d598f03546320d498a83506260d3988034c3140d2809833800e0cd80343492500d1b0e034492c0d099283406320cf989833c6200ce8ca833831e0cd8c7433404d0cc81283300350cb80c832c02a0ca80a43280280c980983240080c330e02f69330b724b42b692c0a298cc26a62b091989c21c62107998801a833305f8cac14e3270458c7c0d831b0268c540503140c8a4b432092c0c798ac31c6290c6989c2ee6250b698842b46200c60cac3163290c50c9c27c32509a0c7c24431b0868c541e43140c480ac3100290c3809c19002505f007c14c01b045004c0d600f026002404e0080c33d1030a93f0b624b42b292c0a918fc26662b090989c21862107898801cc33f05e8cac14a3270448c7c0d431b0258c5404c3140c2b0e02f49330bca4c82d692d0b524b03086330bb98c83066210c118802883330960cac2403270c08c7c30031d0bf8c6c22c3190858c541e031406980cc16c02b052009c2fc01f0be80742f801b0498064110013034803c09400901280202f72500bd252c2f294a0b4a4b42d092c0bc192c2ee64a0bb18842ea6200a88d2c25632b08f8c9c2e831f0b98c742e431b08a0c642143150778c501ca04b05a80ac1460270b8807c2e001d0b7806c122019043804c0d000f02480240480080b749402dac4b0b630e02d694b0b525282d29330b424c82a064b0a198cc25462b09498a423c62708e989421262107718801c834b0690ccc16832b0598ca41443270508c9410c31f0338c6c0903150118c502ce04b0b301282ca0330b200c82c601f0b100782c201b0b000682be0130af00482ba00f0ae00382b6f440ad24fc2b292c0a798fc28462708418841da6200718cfc1a23270428c7c0cc31b0238c540443140ac00fc2ae0270ab007c2aa01b0aa004c2a600f0a930e02a29330a824b429e92c0a098cc28063209418ac238627083988420c6200a70ccc27c3320a68cac29832a0a58c9c22c3260a50c5429231406800cc16402b050009c0f401f03c80740ca01b0a4004c28e0110a3003c0ac00d02300240420080a2c94028894b0a1a4b428492c0a0992c28064a09398ac236627082988420862009f8d2c27c34a09e8cac27832a09d8c9c22832609d0c54272314071012c16202b04f809c0f001f03b80740c801b09c004c26e01109b003c0a800d022802404000809ac940268c4b099b0e026494b098a528260933097a4c825c92d096a4b025864b09598cc254621094988025034b0938ccc23431b08c8c682303190818c54204314070812c19e03309300ac0fe029092809c248025056807c13c01b04e80640ec013031803c08800900f8020247250091312c242c38090252c23e93308f24b423a92c08e192c23663308d18ac23262a08c18a4202621080188022e34b08b0d2822a33308a0cc82263150890c501c004b06700cc15802b04e009c0ea01f03a00740c401b088804c220011087803c0a000d021802403c008087494021ac4b08630e021694b08524cc21292d08424b020e64b083192820a63308218c820662b08118a820262708018981be34b0668ccc15632b04d8c9c0e631f0390c740c231b0300c6408431500e8c501fe04b07f01281fa03307e00c81f602b07d00a81f202707c00981ee01307b00481ea00f07a00381e6f4407924fc1e292c07818fc1de62707718841da62006f0cfc1983270550c7c13431b0208c5403831407600fc1d6027075007c1d201b074004c1ce00f07330e01ca93307224b41c692c07118cc1c262b070189c1be62106f18801963330650cc815232b04c8c9c0e231f02f8c6c08031501f8c501ba03306400c81b802b06d80a81b402704980981b201f06c00781ae01b02b00681ac00906a80201a9250069a52c1a492d068a4b01a064b06798ac19c62706698841986200658d2c19434a0540cac1303270380c7c0bc31b01f0c5407a314064812c19004a06380ac18c02a062809c122026062007c18601e061006c0a801a060802418000805fc94017cc4b05eb0e017894b05da52817493305ca4c817092d05ba4b016c64b05a98cc168621059988016434b0588ccc16032b03f8ca415e3270570c9415a31f0560c6c1563150550c5015204b05400cc12e01b04b006812a019037804c0ba00f02e003807800901d802014f250053312c14ac38052252c14693305124b414292c050192c13e63304f18ac13a62904e189c13662104d188013234b04c0ccc12e32b04b0ca812a3290370c7c0da31e02d8c6c07431501c8c5012804b049812812403304880c812001f047807811c01b028006811a0090460020117250045312c112c38044252c10e93304324b410a92c042192c10664a04118cc10263204018ac0fe62a03f189c0fa62603e18840f662003d0d2c0f234a03c0ccc0ee33203b0cac0ea32703a0c980e63150390c500e204b03800cc0de02b037009c0da02602d003c0b200e02c003407000901b80200d9250035b12c0d4c38034a52c0d0933033a4b40cc92c032992c0c863303198ac0c462703098840c062002f8d2c0bc33302e8cac0b832a02d8c9c0b431f02c8c780b031d01b0c5406a31402b812c0ac04a02a80cc0a803202980ac0a402a028809c0a0026027802409c008026c940098c4b025b0e009494b024a4cc09092d023a4b008c64b02298cc08862b021989c084621020988008034b01f8d2807c33301e8cc807832b01d8ca807432701c8c9807031f01b8c7806c31b01a8c6806804b019812806403301880c806002b01780a805c027016809805801f015807805401b0148068050f44013a4fc04c92c01298fc04862701198840446200108cfc04032700f8c7c03c31b00e8c5403831400d80fc03402700c807c03001b00b804c02c00f00abd1002893f009a4b002463f008989c020621007988001c33f0068c9c01831f0058c6c0143150048c5001003f003809c00c01f002806c008013001803c004009000802000003f 19 6 13 12 1 7
def s3Data : (Nat → Nat × Nat) := fun i => decodeNode 11 24 0x4a46b34986b33246b13186b11a46af1986af00e6ae31e69e31869e00c69e19e69c19869c00e69b32468831e68800c6881a468619e68600e68561e67900866f0086687a265a61c65a31065a31e6587a265649665600e65302664f02664d01a64d7a264c49664c7a264561c64518a64500864002663c02663a01a63a7a263949663900763961e63500863300862f7a262561c62549662549e6237a262149662118a62100862000861f02661b02661901a6197a261849661818a61800ee187a261361c61331061300861000860f02660a02660801a6087a260749660731060718d607008e0731e60500860449e60200e60149e5f64985f60125f619e5f41985f41925f431e5eb0085ea49e5e800e5e74a45d449e5d40125d41a45d219e5d21925d21925bc19e5ba00e5a449e5a200e59d00e59900858f01258c01258b00e5871a458619e58619858661e57c49e57949e57749e57231257201457149e55c49e5550085534a454d00854a49854331453c61c5374965376245367a253561c53549653562453361e5337a25324965324a453049e53049853049e52e4a452d49e52d49852d7a252b49652b31052b18ed2b1925290085220085217a251d49651d31051d31e51c61c50e49650e31950e32450d7a250c61c50c49650c31350c18a50c32450a31e50a7a250949650931f50932450731e5073185077a250649650600950619250561e4fc49e4f749e4f131e4ea7a24e449e4e100e4e00084dd4a44d90084d74984d161c4cb4964cb6244ca7a24c961c4c94964c96244c761e4c77a24c64964c600e4c54a44c449e4c44984c44a44c349e4c34984c37a24c14964c13104c118a4c149e4bd3124bc00e4bb00e4ba7a24b74964b73104b718a4b731e4b618c4b60124b361c4b04964b03104b04a44af7a24ae61c4ae4964ae3104ae4a44ac49e4ac7a24ab4964ab3104ab4a44a949e4a94984a97a24a84964a83104a818f4a83184a73244a631e4a53124a019e49d00e49c31e49a01449919e49431e48f49e47749847719247731e47531847519e47200e47131e46f01446e19e46931e4644a444349e44319244332444131e44131e4314a441949e41949841900c4174a441049e41049841019240e18c40e01440631e4041a43f519e3f51983f53243ee31e3ee3183ee18c3ee0083e80083e200e3c80123c30123c231e3be00e3bc31e3b719e3b500c3b449e3b131e3af3123af1923ae4a438f49e38f49838f00838e31e38d19238c01237419236800e35e00835b01235600c35400e34d01e34c00634c01434819e34718c34732433d31e33d31833d31233d00833800832f0083290122fd00c2fc00c2fb4a42f849e2f84982f80122f861e2f31982f349e2f01922f049e2ee1922ee31e2e90142e831e2e431e2e231e2de3242d831e2d83182d83122d849e2bf49e2b631e2a731e29e00829c4a429500829249828a61c27e49627e62427d7a227c61c27c49627c62427a61e27a7a227949627900e2784a427749e2774982774a427649e2764982767a227449627431027418a2743122734a427249e27249827201227249e26f49e26e19e25f19e25c7a225661c2564962563102564a425449e25449825431e25131e25019e24e31e24d31e24b00824800824700824601423e02623d01423c19223b02623a01a23a7a223949623931023918d23918a2391a423519e23519823519223561e23119823149e22c19222c49e22619222631e21f00c21f00821e7a221949e21619221600e21531e20e31e20731e1f74a41ed49e1ed4981ed0121ed0081ec7a21e77a21e34961e34a41e049e1e04981e01921e000e1df0081dc4a41d70081d54981ce61c1c84961c86241c77a21c661c1c64961c66241c461e1c47a21c34961c300e1c24a41c149e1c14981c14a41c049e1c04981c07a21be4961be3101be18a1be3121bd4a41bc49e1bc4981bc0121bc49e1b719e1b27a21ac61c1ac4961ac3101ac4a41aa49e1aa4981aa31e1a731e1a60081a50081a40081a349e19e31e19d31e19c01419a02619901419819219702619601a1967a219549619531019518d19518a1951a419319e19319819319219301519101319100f19100d19100919100719161c18f19898f01898f49a18e61c18c31898c01898c31a18b61c18931898919898919a18861c18302498301918300f18300d18300918300718361c18149918149618101298131418061c17e49917e49617e19297e19417d49617a31017818e97800e9789281764a517602517601897600f17600d1760091760071769281744a51744961740129743141739281714a517149617119297119417049a16e01a16e92816d61c16b31496b19496b9281694a516931496919496962a16861c1674a496749916701a96700f16700916761e1669281654a516549896502696502516500f1650091654a416449816419216492816361c16332516331e96331e16331916300d16300c96300c16319416201a16200e16292816161c16102696101a96100916100896100816132416031816092815f61c15f1a515f19e95f19e15f19915f18d15f18e15e01a15e01415e92815d61c15d02695d01a95d00f15d00e95d00e15d49615b31495b19495b01495b7a215a61c15901a95901515900f1599281581a515802695802515801515800f15892815761c1574a515749e95749e15749915719315719295719215792815661c15619515619495602695601a95600f15600e95600e15692815561c15532515531e95531e15531915531315592815461c15419515418f15418e95402695401a95401515401495401415419415200e15100c15161c15000e95000c95061c14d49914d49614d31014d01294d31a14c61c14a49614a02494a01914a01514a01314a00914a00714a61c14849614831914831314831014818e14719414500e14400c14492814300e94300c94349614131014100e94149613f19513f18a13f00893f92813d4a513d49613d31013d01293d31a13c92813a49613a32513a02513a01893a01513a01313a00913a00713a9281384961383251383131383101381a513818e13749a13592813461c1324961320149329281304a513049613001493092812e61c12e02512e01912e01492e00e92e00912e00712e00e12b92812a61c12a4a512a49912a01292a00e92a00d12a00712a19a12692812561c12549612500412519a12392812231412131412092811e61c11e01291e00f11e00e91e31a11d31a11c92811a61c11a49611a31011a92811961c11949611961c11749611718a1170089179281154961151a511518a11500891501211492811361c11331511331491302511301911301291300c91300911300711392811161c11149611132511131911131011118e11031a10e01a10e92810d31410c01410c31410b01410b00810a00610a92810961c10901490901290900890900690961c10749610731510718e90792810549610532510531510518e90501810492810361c1034a510349910331010319290301290349a10200e10292810161c10149610132510131910118e90100e9014aa10061c0ff4a48ff4960ff3248ff3190ff01a8ff0150ff0090ff49e0fe9280fd4988fd4960fd3250fd3188fd0268fd0250fd0150fd0090fd62a0fc6240fc61e0fc3180fc3140fc1980fc9280fb61c0fb4a50fb4a48fb4a40fb49e8fb49e0fb4990fb4988fb4980fb4960fb3100fb18e8fb18d0fb0130fb0128fb0120fb4980fa19a0fa0140fa00e0fa9280f961c0f94960f93128f90250f90190f900e8f90090f90088f90080f90040f932a0f83240f831e0f83180f83120f89280f761c0f74960f73250f73190f73130f71a50f71a48f71a40f719e8f719e0f71990f71988f71980f71930f71928f71920f718e0f60140f69280f561c0f54960f50150f54960f33148f31948f30148f37a20f261c0f13100f118e8f100e8f19280f04a50f03250f03100f018e8f000e8f09280ef61c0ef4a50ef4990ef0250ef0190ef00f0ef00d0ef0090ef0070ef7a20ee49f8ee4960ee01f8ee0138ee00f8ee00d8ee0098ee0078ee61c0ed4a48ed4960ed01a8ed0150ed00f0ed9280ec4988ec4960ec1a50ec0268ec0250ec0150ec00f0ec9280eb61c0eb4a50eb4a48eb4a40eb49e8eb49e0eb4990eb4988eb4980eb4960eb3100eb1930eb1928eb1920eb9280ea61c0ea4960ea1950ea1948ea0250ea0190ea00f0ea00e8ea00e0ea0040ea9280e961c0e94960e93250e93248e93240e931e8e931e0e93190e93188e93180e93130e93128e93120e90250e90190e90130e99280e861c0e84960e818f0e818e8e80150e80140e60080e50060e561c0e40088e40068e400e0e30180e200e0e102a0e00080e00060e061c0df4960df0248df0088df0068df61c0dc4990dc4960dc3100dc1928dc18a0dc19a0db61c0d94960d93190d93150d93130d93100d91990d91930d918a0d91940d861c0d64960d63100d60248d60190d60150d60130d600f0d600d0d60140d40080d30060d39280d20088d20068d200e0d10180d000e0cf01e0ce0080ce0060ce9280cd4960cd0188cd0088cd0068cd4960cb3100cb18a0cb4960c93100c90150c900f0c90040c99280c74a50c74960c73100c71928c718a0c719a0c69280c44960c43250c43150c43130c43100c41a50c41930c418a0c41940c39280c14960c13100c11a50c10250c10188c10150c10130c100f0c100d0c149a0bf9280be61c0bc4960bc1948bc9280ba4a50ba4960ba1948ba9280b861c0b80250b80190b80148b800f0b800d0b80088b80080b59280b461c0b44a50b44990b40128b40088b40070b419a0b319a0b231a0b09280af61c0af4960af1a50af1990af18a0af4980ae1920ae0180ae3180ac01a0ac0180ac0080ac9280ab61c0ab4a50ab4990ab4960ab3100ab0148ab0128ab0088ab01a0a79280a61940a51940a49280a261c0a20150a200c8a20090a20088a231a0a118e0a100e0a131a0a018e0a000e0a092809e61c09e49609e19509e18e09d49a09c01809c00c09c00809c00609c92809b61c09b49609b01289b00c89b00889b00689b19a09a19a09992809761c09749609731009718e89718a09792809661c09649609631009661c09449609431009400f09400409492809249609231009202509200f09200409249a09192809061c0904960903250903190903130903100901a509019909019309018a09019408f00c08e92808d61c08d31488d31008d19508d19488d02508d01908d01288d00f08d00d08d00688d31a08b92808a31408931408801408701208700e08700808792808661c08601488601288600e88600888661c08449608431508431008492808249608232508231508231008292808061c0804a508049908049608031008049a07f18c07f00c07f92807e61c07e49607e32507e31907e31007e18c87e92807c61c07c49607c02507c01907c01507c01307c00e87c00887c61c07a49607a31907a31007a18a07a9280784960783250783100781a507818a07831807731207701807792807561c0754960753150753100751a507519907518a07500707500807492807361c07349607332507331907331507331307302507301907301307300c87300887300707331a07031807031207019807049a06f19a06f92806e61c06e49606e31506e31486e31006e1a506e19906e19486e19306e18a06e00686e00406e01a06c92806b19406a01406a19406901406900c06800806800606892806761c06700c86700886700686718e06618e06518e06392806161c06149606100c86100906100886119406019405f92805d61c05d49605d31005d18a05d19405c00605c92805a61c05a49605a31505a31005a19305a18a05a92805961c05949605931005919305961c05749605731005718e85701505700405792805549605531005518e85502505501505500405519a05492805361c0534a505349905349605331005319485319285318c85318a05301285300c85319a05292805161c05149605131485131005119505118f05118e85102505101905100405100c05092804f61c04f49604f19504f18f04f18e84f02504f01904f01504f01304f00c84f00684f19a04d01a04d92804c19404b01404b19404a01404a00804900604992804861c04800e84800c84800884800684818e04700e04718e04600e04619804501804518e04400e04400804300604392804261c04249604200e84200c84200884200684261c04049604031004019504018f04092803e49603e31003e1a503e19503e18f03e01803d92803c61c03c4a503c49903c31003c19283c18a03c01283c31a03b00803b92803a61c03a49603a31483a31003a1a503a19903a18f03a00883a01203992803861c0384960383250383190383150383130381a503819903819303818a03800c83831403700803792803661c0364960363100361a503619903619503619303600883632a03561c0344a48344960343100341a483419903401a83401503400f03431e0339280324988324960323100321a503219883202683202503201503200f03262a03162403161e03131803119803119403192803061c0304a50304a48304a403049e83049e03049903049883049803049603031003019303019283019203018e83018a03001283000e83000d03000703031802f19a02f00e02f92802e61c02e49602e31002e19282e18f02e02502e01902e00f02e00902e00882e00402e4a402d19202d18e02d92802c61c02c49602c32502c31e82c31e02c31902c31502c31302c31002c18a02c01302c00c82c00882c00702c31202b19402b01a02b00e02b92802a61c02a49602a32502a31902a31302a31002a19502a18c82a02682a02502a01a82a01902a01502a01482a01402a01302a00902a00882a00402a4960283148281948280148287a202761c02631002618e82600e8269280254a502532502531002518e82500e82592802461c0244a502449902402502401902400f02400d0240090240070247a202349f82349602301f82301382300f82300d82300982300782361c02249602219502218a0220088229280214960213250211a502119502118a02100882192802061c0204a502049902049602031002001282092801f61c01f49601f31501f31481f1a501f19901f18a01f00881f92801e61c01e49601e32501e31901e31501e31301e02501e01901e01501e01301e00901e00701e7a201d49f81d49601d31f81d31381d31081d31001d01f81d01381d00f81d00d81d00981d00781d61c01c4a481c49601c31001c01a81c01501c00f01c92801b49881b49601b31001b1a501b02681b02501b01501b00f01b92801a61c01a4a501a4a481a4a401a49e81a49e01a49901a49881a49801a49601a31001a19301a19281a19201a18e81a18a01a92801961c01949601931001919501919481902501901901900f01900401992801861c01849601832501831e81831e01831901831501831301831001818a01801301892801761c01749601732501731901731301731001719501718f01718e81702681702501701a8170190170150170148170140170130170040174968154960153158153148153138151958151948151938150158150148150138157a201461c01331981331081331001318f81318e81318d81300f81300e81300d8139280124a58124a501232581232501231081231001218f81218e81218d81200f81200e81200d81292801162581161c0114a58114a501149981149901102581102501101981101901100f81100f01100d81100d0110098110090110078110070117a201049f81049601001f81001381000f81000d81000981000781061c00f49980f49680f49600f19980f19580f19500f19380f18a80f18a00f00980f00880f00780f92800e4a580e49680e49600e32580e32500e1a580e1a500e19580e19500e19380e18a80e18a00e00980e00880e00780e92800d62580d61c00d4a580d4a500d49980d49900d49680d49600d32580d31980d31080d31000d1a580d19980d01580d01380d01280d92800c62580c61c00c4a580c49980c49680c49600c32580c31980c31580c31500c31480c1a580c1a500c19980c19900c18a80c18a00c00980c00880c00780c92800b62580b61c00b4a580b49980b49680b49600b32580b32500b31980b31900b31580b31500b31380b31300b02580b02500b01980b01900b01580b01500b01380b01300b00980b00900b00780b00700b7a200a49f80a49600a31f80a31380a31080a31000a01f80a01380a00f80a00d80a00980a00780a61c00949980949680949600931980931580931380931080931000901980901580901500901380900f80900f00900d8090048090040099280084a58084968084960083258083158083138083108083100081a58081a500802580802500801580801500801380800f80800f00800d80800480800400892800762580761c0074a58074a50074998074990074968074960073258073198073108073100071a580719980719580719380719280718f80718d80718a80718a00702580701980792800662580661c0064a58064998064968064960063258063198063158063148063138063108063100061a580619980619580619500619480602580602500601980601900600f80600f00600d80600480600400692800562580561c0054a58054998054968054960053258053250053198053190053158053150053138053130053108053100051a58051a500519980519900519580519380519300518a80518a00502580501980501580501380501300592800462580461c0044a58044998044968044960043258043198043158043138043108043100041a580419980419580419500419380418f80418f00418e80402580402500401980401900401580401500401380401300400480400400492800362580361c0034a58034998034968034960033258033198033158033138033108033100031a58031a500319980319900319580319500319380319300318f80318f00318d80318d00302580302500301980301900301580301500301380301300300f80300f00300d80300d0037a200249f80249600231f80231380231080231000219f80219380218f80218d80218a80218a00201f80201380200f80200d8020098020078027a200149f80149600131f80131380131080131000119f80119380118f80118d80118a80118a00101f80101380100f80100d80100980100780100480100400101f800 i
def s3Tags := dagTraceTags s3Mask 256 (dagTagBases s3StockWords 0xfffffffffffffffffffffffffffffff000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000fffffffffffffffffffffffffffffffff0000000000000000000000000000000fffffffffff0000000000000000000000fffffffff0000000000000000000000ffffffffffffffffffffff00000000000 0xffe000000ffffe000000ffffe000000ffffe000000ffffe000000ffffe000000801ffe000ff801ffe000ff801ffe000ff801ffe000ff801ffe000ff801ffe0007c1e01f00f87c1e01f00f87c1e01f00f87c1e01f00f87c1e01f00f87c1e01f004211e10f0c44211e10f0c44211e10f0c44211e10f0c44211e10f0c44211e10f0739d99cccf7739d99cccf7739d99cccf7739d99cccf7739d99cccf7739d99ccca94b54aaaaaa94b54aaaaaa94b54aaaaaa94b54aaaaaa94b54aaaaaa94b54aaa 256) 10 s3Data
def s3States := dagTrace s3Mask s3StockWords 10 s3Data
def s3MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s3Moves := dagMoves s3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Autos : DagMovesOK s3Mask s3Goal 64 s3Moves := dagMovesOfCheck (by decide +kernel)
def s3Check := dagCheckNode s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) 2214 s3States s3Moves s3Links s3Sample s3Tags
def s3RootAt (token : Nat) : Bool :=
  let s := rootState s3StockWords 10 token
  !dagAllowedRoot s3Witnesses s.2.1 || dagLocal s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s ||
  dagRef 2214 s3States s3Moves s3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootBlock0 : treeBlock 0 64 s3RootAt = true := by decide +kernel
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 2214 s3States s3Moves s3Links 0) s3StockWords 10 = true := s3RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block16 : treeBlock 16 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block32 : treeBlock 32 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block48 : treeBlock 48 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block64 : treeBlock 64 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block80 : treeBlock 80 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block96 : treeBlock 96 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block112 : treeBlock 112 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block128 : treeBlock 128 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block144 : treeBlock 144 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block160 : treeBlock 160 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block176 : treeBlock 176 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block192 : treeBlock 192 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block208 : treeBlock 208 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block224 : treeBlock 224 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block240 : treeBlock 240 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block256 : treeBlock 256 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block272 : treeBlock 272 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block288 : treeBlock 288 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block304 : treeBlock 304 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block320 : treeBlock 320 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block336 : treeBlock 336 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block352 : treeBlock 352 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block368 : treeBlock 368 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block384 : treeBlock 384 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block400 : treeBlock 400 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block416 : treeBlock 416 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block432 : treeBlock 432 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block448 : treeBlock 448 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block464 : treeBlock 464 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block480 : treeBlock 480 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block496 : treeBlock 496 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block512 : treeBlock 512 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block528 : treeBlock 528 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block544 : treeBlock 544 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block560 : treeBlock 560 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block576 : treeBlock 576 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block592 : treeBlock 592 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block608 : treeBlock 608 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block624 : treeBlock 624 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block640 : treeBlock 640 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block656 : treeBlock 656 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block672 : treeBlock 672 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block688 : treeBlock 688 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block704 : treeBlock 704 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block720 : treeBlock 720 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block736 : treeBlock 736 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block752 : treeBlock 752 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block768 : treeBlock 768 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block784 : treeBlock 784 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block800 : treeBlock 800 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block816 : treeBlock 816 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block832 : treeBlock 832 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block848 : treeBlock 848 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block864 : treeBlock 864 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block880 : treeBlock 880 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block896 : treeBlock 896 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block912 : treeBlock 912 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block928 : treeBlock 928 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block944 : treeBlock 944 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block960 : treeBlock 960 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block976 : treeBlock 976 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block992 : treeBlock 992 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1008 : treeBlock 1008 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1024 : treeBlock 1024 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1040 : treeBlock 1040 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1056 : treeBlock 1056 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1072 : treeBlock 1072 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1088 : treeBlock 1088 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1104 : treeBlock 1104 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1120 : treeBlock 1120 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1136 : treeBlock 1136 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1152 : treeBlock 1152 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1168 : treeBlock 1168 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1184 : treeBlock 1184 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1200 : treeBlock 1200 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1216 : treeBlock 1216 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1232 : treeBlock 1232 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1248 : treeBlock 1248 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1264 : treeBlock 1264 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1280 : treeBlock 1280 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1296 : treeBlock 1296 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1312 : treeBlock 1312 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1328 : treeBlock 1328 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1344 : treeBlock 1344 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1360 : treeBlock 1360 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1376 : treeBlock 1376 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1392 : treeBlock 1392 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1408 : treeBlock 1408 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1424 : treeBlock 1424 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1440 : treeBlock 1440 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1456 : treeBlock 1456 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1472 : treeBlock 1472 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1488 : treeBlock 1488 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1504 : treeBlock 1504 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1520 : treeBlock 1520 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1536 : treeBlock 1536 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1552 : treeBlock 1552 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1568 : treeBlock 1568 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1584 : treeBlock 1584 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1600 : treeBlock 1600 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1616 : treeBlock 1616 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1632 : treeBlock 1632 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1648 : treeBlock 1648 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1664 : treeBlock 1664 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1680 : treeBlock 1680 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1696 : treeBlock 1696 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1712 : treeBlock 1712 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1728 : treeBlock 1728 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1744 : treeBlock 1744 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1760 : treeBlock 1760 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1776 : treeBlock 1776 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1792 : treeBlock 1792 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1808 : treeBlock 1808 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1824 : treeBlock 1824 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1840 : treeBlock 1840 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1856 : treeBlock 1856 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1872 : treeBlock 1872 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1888 : treeBlock 1888 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1904 : treeBlock 1904 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1920 : treeBlock 1920 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1936 : treeBlock 1936 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1952 : treeBlock 1952 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1968 : treeBlock 1968 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1984 : treeBlock 1984 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2000 : treeBlock 2000 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2016 : treeBlock 2016 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2032 : treeBlock 2032 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2048 : treeBlock 2048 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2064 : treeBlock 2064 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2080 : treeBlock 2080 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2096 : treeBlock 2096 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2112 : treeBlock 2112 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2128 : treeBlock 2128 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2144 : treeBlock 2144 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2160 : treeBlock 2160 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2176 : treeBlock 2176 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2192 : treeBlock 2192 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2208 : treeBlock 2208 6 s3Check = true := by decide +kernel
theorem s3Blocks : treeBlock 0 2214 s3Check = true := (@treeBlock_merge 0 1104 1110 _ (@treeBlock_merge 0 544 560 _ (@treeBlock_merge 0 272 272 _ (@treeBlock_merge 0 128 144 _ (@treeBlock_merge 0 64 64 _ (@treeBlock_merge 0 32 32 _ (@treeBlock_merge 0 16 16 _ s3Block0 s3Block16) (@treeBlock_merge 32 16 16 _ s3Block32 s3Block48)) (@treeBlock_merge 64 32 32 _ (@treeBlock_merge 64 16 16 _ s3Block64 s3Block80) (@treeBlock_merge 96 16 16 _ s3Block96 s3Block112))) (@treeBlock_merge 128 64 80 _ (@treeBlock_merge 128 32 32 _ (@treeBlock_merge 128 16 16 _ s3Block128 s3Block144) (@treeBlock_merge 160 16 16 _ s3Block160 s3Block176)) (@treeBlock_merge 192 32 48 _ (@treeBlock_merge 192 16 16 _ s3Block192 s3Block208) (@treeBlock_merge 224 16 32 _ s3Block224 (@treeBlock_merge 240 16 16 _ s3Block240 s3Block256))))) (@treeBlock_merge 272 128 144 _ (@treeBlock_merge 272 64 64 _ (@treeBlock_merge 272 32 32 _ (@treeBlock_merge 272 16 16 _ s3Block272 s3Block288) (@treeBlock_merge 304 16 16 _ s3Block304 s3Block320)) (@treeBlock_merge 336 32 32 _ (@treeBlock_merge 336 16 16 _ s3Block336 s3Block352) (@treeBlock_merge 368 16 16 _ s3Block368 s3Block384))) (@treeBlock_merge 400 64 80 _ (@treeBlock_merge 400 32 32 _ (@treeBlock_merge 400 16 16 _ s3Block400 s3Block416) (@treeBlock_merge 432 16 16 _ s3Block432 s3Block448)) (@treeBlock_merge 464 32 48 _ (@treeBlock_merge 464 16 16 _ s3Block464 s3Block480) (@treeBlock_merge 496 16 32 _ s3Block496 (@treeBlock_merge 512 16 16 _ s3Block512 s3Block528)))))) (@treeBlock_merge 544 272 288 _ (@treeBlock_merge 544 128 144 _ (@treeBlock_merge 544 64 64 _ (@treeBlock_merge 544 32 32 _ (@treeBlock_merge 544 16 16 _ s3Block544 s3Block560) (@treeBlock_merge 576 16 16 _ s3Block576 s3Block592)) (@treeBlock_merge 608 32 32 _ (@treeBlock_merge 608 16 16 _ s3Block608 s3Block624) (@treeBlock_merge 640 16 16 _ s3Block640 s3Block656))) (@treeBlock_merge 672 64 80 _ (@treeBlock_merge 672 32 32 _ (@treeBlock_merge 672 16 16 _ s3Block672 s3Block688) (@treeBlock_merge 704 16 16 _ s3Block704 s3Block720)) (@treeBlock_merge 736 32 48 _ (@treeBlock_merge 736 16 16 _ s3Block736 s3Block752) (@treeBlock_merge 768 16 32 _ s3Block768 (@treeBlock_merge 784 16 16 _ s3Block784 s3Block800))))) (@treeBlock_merge 816 144 144 _ (@treeBlock_merge 816 64 80 _ (@treeBlock_merge 816 32 32 _ (@treeBlock_merge 816 16 16 _ s3Block816 s3Block832) (@treeBlock_merge 848 16 16 _ s3Block848 s3Block864)) (@treeBlock_merge 880 32 48 _ (@treeBlock_merge 880 16 16 _ s3Block880 s3Block896) (@treeBlock_merge 912 16 32 _ s3Block912 (@treeBlock_merge 928 16 16 _ s3Block928 s3Block944)))) (@treeBlock_merge 960 64 80 _ (@treeBlock_merge 960 32 32 _ (@treeBlock_merge 960 16 16 _ s3Block960 s3Block976) (@treeBlock_merge 992 16 16 _ s3Block992 s3Block1008)) (@treeBlock_merge 1024 32 48 _ (@treeBlock_merge 1024 16 16 _ s3Block1024 s3Block1040) (@treeBlock_merge 1056 16 32 _ s3Block1056 (@treeBlock_merge 1072 16 16 _ s3Block1072 s3Block1088))))))) (@treeBlock_merge 1104 560 550 _ (@treeBlock_merge 1104 272 288 _ (@treeBlock_merge 1104 128 144 _ (@treeBlock_merge 1104 64 64 _ (@treeBlock_merge 1104 32 32 _ (@treeBlock_merge 1104 16 16 _ s3Block1104 s3Block1120) (@treeBlock_merge 1136 16 16 _ s3Block1136 s3Block1152)) (@treeBlock_merge 1168 32 32 _ (@treeBlock_merge 1168 16 16 _ s3Block1168 s3Block1184) (@treeBlock_merge 1200 16 16 _ s3Block1200 s3Block1216))) (@treeBlock_merge 1232 64 80 _ (@treeBlock_merge 1232 32 32 _ (@treeBlock_merge 1232 16 16 _ s3Block1232 s3Block1248) (@treeBlock_merge 1264 16 16 _ s3Block1264 s3Block1280)) (@treeBlock_merge 1296 32 48 _ (@treeBlock_merge 1296 16 16 _ s3Block1296 s3Block1312) (@treeBlock_merge 1328 16 32 _ s3Block1328 (@treeBlock_merge 1344 16 16 _ s3Block1344 s3Block1360))))) (@treeBlock_merge 1376 144 144 _ (@treeBlock_merge 1376 64 80 _ (@treeBlock_merge 1376 32 32 _ (@treeBlock_merge 1376 16 16 _ s3Block1376 s3Block1392) (@treeBlock_merge 1408 16 16 _ s3Block1408 s3Block1424)) (@treeBlock_merge 1440 32 48 _ (@treeBlock_merge 1440 16 16 _ s3Block1440 s3Block1456) (@treeBlock_merge 1472 16 32 _ s3Block1472 (@treeBlock_merge 1488 16 16 _ s3Block1488 s3Block1504)))) (@treeBlock_merge 1520 64 80 _ (@treeBlock_merge 1520 32 32 _ (@treeBlock_merge 1520 16 16 _ s3Block1520 s3Block1536) (@treeBlock_merge 1552 16 16 _ s3Block1552 s3Block1568)) (@treeBlock_merge 1584 32 48 _ (@treeBlock_merge 1584 16 16 _ s3Block1584 s3Block1600) (@treeBlock_merge 1616 16 32 _ s3Block1616 (@treeBlock_merge 1632 16 16 _ s3Block1632 s3Block1648)))))) (@treeBlock_merge 1664 272 278 _ (@treeBlock_merge 1664 128 144 _ (@treeBlock_merge 1664 64 64 _ (@treeBlock_merge 1664 32 32 _ (@treeBlock_merge 1664 16 16 _ s3Block1664 s3Block1680) (@treeBlock_merge 1696 16 16 _ s3Block1696 s3Block1712)) (@treeBlock_merge 1728 32 32 _ (@treeBlock_merge 1728 16 16 _ s3Block1728 s3Block1744) (@treeBlock_merge 1760 16 16 _ s3Block1760 s3Block1776))) (@treeBlock_merge 1792 64 80 _ (@treeBlock_merge 1792 32 32 _ (@treeBlock_merge 1792 16 16 _ s3Block1792 s3Block1808) (@treeBlock_merge 1824 16 16 _ s3Block1824 s3Block1840)) (@treeBlock_merge 1856 32 48 _ (@treeBlock_merge 1856 16 16 _ s3Block1856 s3Block1872) (@treeBlock_merge 1888 16 32 _ s3Block1888 (@treeBlock_merge 1904 16 16 _ s3Block1904 s3Block1920))))) (@treeBlock_merge 1936 144 134 _ (@treeBlock_merge 1936 64 80 _ (@treeBlock_merge 1936 32 32 _ (@treeBlock_merge 1936 16 16 _ s3Block1936 s3Block1952) (@treeBlock_merge 1968 16 16 _ s3Block1968 s3Block1984)) (@treeBlock_merge 2000 32 48 _ (@treeBlock_merge 2000 16 16 _ s3Block2000 s3Block2016) (@treeBlock_merge 2032 16 32 _ s3Block2032 (@treeBlock_merge 2048 16 16 _ s3Block2048 s3Block2064)))) (@treeBlock_merge 2080 64 70 _ (@treeBlock_merge 2080 32 32 _ (@treeBlock_merge 2080 16 16 _ s3Block2080 s3Block2096) (@treeBlock_merge 2112 16 16 _ s3Block2112 s3Block2128)) (@treeBlock_merge 2144 32 38 _ (@treeBlock_merge 2144 16 16 _ s3Block2144 s3Block2160) (@treeBlock_merge 2176 16 22 _ s3Block2176 (@treeBlock_merge 2192 16 6 _ s3Block2192 s3Block2208))))))))
theorem s3Known : Known s3Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s1Stock) s0Stock)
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
    rcases h with rfl | rfl | rfl <;> decide +kernel
end PEqualNP.Outside.V_meta_129869__k11

open PEqualNP.Outside.V_meta_129869__k11 in
theorem PEqualNP.Outside.V_meta_129869__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3580837451666599936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3580837451666599936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  refine ⟨upper, ?_⟩
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0x31b1b0b0b100b000
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s3Stock
  exact hcsLower (n := 6) raw goal 11 _ (by decide +kernel) (by decide +kernel) root t h
