import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_78121__k11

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

def full : ℕ := (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 65535 64) 18446744073709551615) 64) 18446744073709551615)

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

def rowM : ℕ := (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 16 64) 72075190519988480) 64) 1153203048319815681)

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

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff00000000ffff, 0), (0xffff0000, 16)], [(0xffff00000000, 16)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcc33cc33cc33cc33, 0), (0xcc00cc00cc00cc, 6)], [(0x3300330033003300, 6)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf00ff00ff00ff00f, 0), (0xf000f000f000f0, 4)], [(0xf000f000f000f00, 4)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff0000ffff0000ff, 0), (0xff000000ff00, 8)], [(0xff000000ff0000, 8)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffff, 32)], [(0xffffffff00000000, 32)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x9999999999999999, 0), (0x2222222222222222, 1)], [(0x4444444444444444, 1)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xc3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c, 2)], [(0x3030303030303030, 2)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := List.toArray [moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6]
def sBase : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def sGoal : Nat := 0xfeeaeeeaeeeaeac8
def s0Mask : Nat := 0xf0f0f0f
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 3, 4]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 6, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[3, 9, 17, 26, 3, 3, 3, 3, 3, 3, 3, 3, 10, 18, 24, 1, 10, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def s0Sample : (Nat × Nat) := ((Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3078 64) 9385959365622634752) 64) 9529652614632571395), 8)
def s0Witnesses := unpackWitnesses s0StockWords [12824, 275480, 537618, 799754]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x301 0x492c362023141008000f 6 3 12 3 1 3
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x4961620262840208078 i
def s0Tags := dagTraceTags s0Mask 8 (dagTagBases s0StockWords 0xf8f4e31f 0xd0b0620d 8) 5 s0Data
def s0States := dagTrace s0Mask s0StockWords 5 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 64 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 5 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 5 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 5 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 16 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 5 s0States s0Moves s0Links 0) s0StockWords 5 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 5 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 5 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 6 := by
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
def s1Mask : Nat := 0xf0f00000f0f
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 1, 3, 5]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 6, s1Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 6 := dagShiftLower (width := 64) (moveSchedule moveStages [0]) s0Stock (by decide +kernel)
def s2Mask : Nat := 0x3030303030303030
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 3, 4, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 6, s2Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 6 := dagShiftLower (width := 64) (moveSchedule moveStages [1, 2, 3, 0, 4]) s0Stock (by decide +kernel)
def s3Mask : Nat := 0x5500550055005500
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [1, 2, 4, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 6, s3Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 6 := dagShiftLower (width := 64) (moveSchedule moveStages [5, 6, 3, 0, 4]) s0Stock (by decide +kernel)
def s4Mask : Nat := 0xffffffff
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 2, 3, 4]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 7, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [14876, 277532, 535570, 799762, 1061898]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 7 := by
  apply essentialLift (witnesses := s4Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s5Mask : Nat := 0xffff0000ffff
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 2, 3, 5]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 7, s5Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 7 := dagShiftLower (width := 64) (moveSchedule moveStages [0]) s4Stock (by decide +kernel)
def s6Mask : Nat := 0xf0f0f0f0f0f0f0f
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 3, 4, 5]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 7, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [29240, 291896, 554034, 799754, 1070090]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 7 := by
  apply essentialLift (witnesses := s6Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s7Mask : Nat := 0x3333333333333333
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 2, 3, 4, 5]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 7, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [29240, 555060, 817196, 1079324, 292920]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 7 := by
  apply essentialLift (witnesses := s7Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s8Mask : Nat := 0x5555555555555555
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [1, 2, 3, 4, 5]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 8, s8Goal)
def s8Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact]
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 26, 42, 60, 6, 6, 6, 6, 6, 6, 6, 6, 28, 44, 50, 52, 56, 10, 28, 28, 28, 28, 28, 28], rfl⟩
def s8Sample : (Nat × Nat) := ((Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 120511169473 64) 6985144852871546499) 64) 7030356994579368581) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 189450973405124873 64) 9728233212178864645) 64) 252835310685651974)), 20)
def s8Witnesses := unpackWitnesses s8StockWords [29752, 292920, 555060, 817196, 1079324]
def s8Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1443489 64) 2888692997816468) 64) 6917529027641151680) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 66773335063 64) 4755801220512222216) 64) 2831261697)) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1894892850205 64) 7189672181473763086) 128) (Nat.add (Nat.shiftLeft 1324622117969082442 64) 5404936671746651696)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4092659780760437398 64) 4334024184050581760) 64) 6932323016782299276)) 384) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 6020250414884885366 64) 7263612601899889971) 64) 9010802711554214355) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3554549924466501644 64) 14772565993178796820) 64) 271342497100202015))) 11 5 12 5 1 5
def s8Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1797976862139407904 64) 7659711632645524425) 128) (Nat.add (Nat.shiftLeft 6939110406389699852 64) 10829121922962187015)) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1838454549864562752 64) 6346563136518391809) 128) (Nat.add (Nat.shiftLeft 3495252357952836121 64) 3175470979270968288))) i
def s8Tags := dagTraceTags s8Mask 20 (dagTagBases s8StockWords (Nat.add (Nat.shiftLeft 68711153159 64) 1125751429973213183) (Nat.add (Nat.shiftLeft 64403595022 64) 5448608381577208765) 20) 7 s8Data
def s8States := dagTrace s8Mask s8StockWords 7 s8Data
def s8Move0Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 3, 5, 4] 0 i.val)
def s8Move0Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 3, 5, 4] 0 i.val)
def s8MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [((moveSchedule moveStages [0]), s8Move0Map, s8Move0Inverse)]
def s8Moves := dagMoves s8MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Autos : DagMovesOK s8Mask s8Goal 64 s8Moves := dagMovesOfCheck (by decide +kernel)
def s8Check := dagCheckNode s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) 30 s8States s8Moves s8Links s8Sample s8Tags
def s8RootAt (token : Nat) : Bool :=
  let s := rootState s8StockWords 7 token
  !dagAllowedRoot s8Witnesses s.2.1 || dagLocal s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s ||
  dagRef 30 s8States s8Moves s8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8RootBlock0 : treeBlock 0 32 s8RootAt = true := by decide +kernel
theorem s8Roots : dagCheckRoots s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s8Witnesses (dagRef 30 s8States s8Moves s8Links 0) s8StockWords 7 = true := s8RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block0 : treeBlock 0 16 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block16 : treeBlock 16 14 s8Check = true := by decide +kernel
theorem s8Verified : treeBlock 0 30 s8Check = true := (@treeBlock_merge 0 16 14 s8Check s8Block0 s8Block16)
theorem s8Blocks : treeBlock 0 30 s8Check = true := s8Verified
theorem s8Known : Known s8Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 8 := by
  apply lowerDag _ _ _ _ s8Autos _ _ _ s8Known _ s8Roots s8Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s8StockWords; decide +kernel
  · decide +kernel
  · simp only [s8Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s9Mask : Nat := 0xf0f0f0f0f0f0f0f0
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 3, 4, 5]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 7, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [289844, 27188, 555060, 817196, 1079324]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 7 := by
  apply essentialLift (witnesses := s9Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s10Mask : Nat := 0xff00ff00ff00ff00
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 1, 2, 4, 5]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 7, s10Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 7 := dagShiftLower (width := 64) (moveSchedule moveStages [5, 2]) s9Stock (by decide +kernel)
def s11Mask : Nat := 0xffffffffffffffff
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 1, 2, 3, 4, 5]
def s11Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact, s4Fact, s5Fact, s6Fact, s7Fact, s9Fact, s10Fact, s0Fact, s1Fact, s2Fact, s3Fact]
def s11Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[3, 6, 9, 17, 33, 26, 42, 60, 3, 3, 3, 3, 28, 44, 50, 52, 56, 5, 10, 28, 28, 28, 28, 28], rfl⟩
def s11Sample : (Nat × Nat) := ((Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 416 64) 17898499083547804625) 128) (Nat.add (Nat.shiftLeft 13902726656970130691 64) 13916386972890697479)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 261649581353802253 64) 9674683767907955484) 64) 884538488291350574)) 384) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1588441370204350552 64) 3032060012296949928) 64) 8082015239681503648) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 10980943667526926945 64) 1195820209559651458) 64) 5841331487991990336))) 768) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 11677843197741895175 64) 4657234113993120270) 64) 469009467999531033) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1010357183597008906 64) 1592591193371414604) 64) 2599424176957755744)) 384) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4051003283811156192 64) 16155564207482552480) 64) 15010546022587990592) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2346419508329453825 64) 9313549754720060937) 64) 54395245676986883)))), 86)
def s11Witnesses := unpackWitnesses s11StockWords [29240, 291896, 555064, 817204, 1079340, 1341468]
def certIndexPart0 (j : Nat) : Nat :=
  (if Nat.blt j 8 then (if Nat.blt j 4 then (if Nat.blt j 2 then (if Nat.blt j 1 then 168843780816897 else 4048) else (if Nat.blt j 3 then 5059 else 360845972340736)) else (if Nat.blt j 6 then (if Nat.blt j 5 then 374040111874048 else 387096812453888) else (if Nat.blt j 7 then 396237996294144 else 1610874880))) else (if Nat.blt j 12 then (if Nat.blt j 10 then (if Nat.blt j 9 then 426816670007296 else 444408856058113) else (if Nat.blt j 11 then 1745879040 else 475263901106176)) else (if Nat.blt j 14 then (if Nat.blt j 13 then 492856087150592 else 7426) else (if Nat.blt j 15 then 1979973632 else 576281531915724))))
def certIndexPart1 (j : Nat) : Nat :=
  (if Nat.blt j 24 then (if Nat.blt j 20 then (if Nat.blt j 18 then (if Nat.blt j 17 then 585008905453568 else 0) else (if Nat.blt j 19 then 0 else 620332966477824)) else (if Nat.blt j 22 then (if Nat.blt j 21 then 2416705536 else 2466512896) else (if Nat.blt j 23 then 659913135105282 else 673038555152384))) else (if Nat.blt j 28 then (if Nat.blt j 26 then (if Nat.blt j 25 then 683071598755840 else 11203) else (if Nat.blt j 27 then 787319044975745 else 11526)) else (if Nat.blt j 30 then (if Nat.blt j 29 then 819067443216384 else 0) else (if Nat.blt j 31 then 897613805138499 else 923864645238784))))
def certIndexPart2 (j : Nat) : Nat :=
  (if Nat.blt j 40 then (if Nat.blt j 36 then (if Nat.blt j 34 then (if Nat.blt j 33 then 945854877808001 else 3677618176) else (if Nat.blt j 35 then 1157927099972097 else 1279900254225994)) else (if Nat.blt j 38 then (if Nat.blt j 37 then 0 else 0) else (if Nat.blt j 39 then 0 else 18693))) else (if Nat.blt j 44 then (if Nat.blt j 42 then (if Nat.blt j 41 then 1306357252751360 else 5033970369) else (if Nat.blt j 43 then 1332951690248192 else 5167906816)) else (if Nat.blt j 46 then (if Nat.blt j 45 then 1381055323983236 else 5318659778) else (if Nat.blt j 47 then 1420986692947841 else 5519966208))))
def certIndexPart3 (j : Nat) : Nat :=
  (if Nat.blt j 56 then (if Nat.blt j 52 then (if Nat.blt j 50 then (if Nat.blt j 49 then 1452179982385152 else 1517400520938881) else (if Nat.blt j 51 then 5805178880 else 5839017665)) else (if Nat.blt j 54 then (if Nat.blt j 53 then 1548186980472705 else 1561381170337857) else (if Nat.blt j 55 then 5992110337 else 1614151789051904))) else (if Nat.blt j 60 then (if Nat.blt j 58 then (if Nat.blt j 57 then 6191078401 else 1671326393719946) else (if Nat.blt j 59 then 0 else 1680122486742849)) else (if Nat.blt j 62 then (if Nat.blt j 61 then 1715382071877572 else 1724240390782976) else (if Nat.blt j 63 then 1746924462170817 else 1807665835566721))))
def certIndexPart4 (j : Nat) : Nat :=
  (if Nat.blt j 72 then (if Nat.blt j 68 then (if Nat.blt j 66 then (if Nat.blt j 65 then 1812407479435264 else 0) else (if Nat.blt j 67 then 1838520880594944 else 1851653347344384)) else (if Nat.blt j 70 then (if Nat.blt j 69 then 1860442393700737 else 1869307206199809) else (if Nat.blt j 71 then 1900031977455616 else 1922572099284034))) else (if Nat.blt j 76 then (if Nat.blt j 74 then (if Nat.blt j 73 then 1961803621859328 else 0) else (if Nat.blt j 75 then 28803 else 1997400310837569)) else (if Nat.blt j 78 then (if Nat.blt j 77 then 2071556429214721 else 2085437896422913) else (if Nat.blt j 79 then 2133121277362176 else 2155317668379012))))
def certIndexPart5 (j : Nat) : Nat :=
  (if Nat.blt j 88 then (if Nat.blt j 84 then (if Nat.blt j 82 then (if Nat.blt j 81 then 2185974876765058 else 2199160694537409) else (if Nat.blt j 83 then 2230436545985924 else 2349183990530305)) else (if Nat.blt j 86 then (if Nat.blt j 85 then 34754 else 34882) else (if Nat.blt j 87 then 2410198207596737 else 9396848971))) else (if Nat.blt j 92 then (if Nat.blt j 90 then (if Nat.blt j 89 then 0 else 2489363044761600) else (if Nat.blt j 91 then 9546796482 else 2528955077267138)) else (if Nat.blt j 94 then (if Nat.blt j 93 then 2542208322408450 else 9882341641) else (if Nat.blt j 95 then 9915858944 else 9949151232))))
def certIndexPart6 (j : Nat) : Nat :=
  (if Nat.blt j 104 then (if Nat.blt j 100 then (if Nat.blt j 98 then (if Nat.blt j 97 then 9984054401 else 0) else (if Nat.blt j 99 then 38468 else 2661711492415488)) else (if Nat.blt j 102 then (if Nat.blt j 101 then 39556 else 2740051695934337) else (if Nat.blt j 103 then 10603764744 else 0))) else (if Nat.blt j 108 then (if Nat.blt j 106 then (if Nat.blt j 105 then 40589 else 10855907328) else (if Nat.blt j 107 then 41673 else 2929316209360896)) else (if Nat.blt j 110 then (if Nat.blt j 109 then 2946828601435969 else 2983112485152774) else (if Nat.blt j 111 then 3061109091205120 else 3100691509849672))))
def certIndexPart7 (j : Nat) : Nat :=
  (if Nat.blt j 120 then (if Nat.blt j 116 then (if Nat.blt j 114 then (if Nat.blt j 113 then 11846025216 else 3127285947301888) else (if Nat.blt j 115 then 11996495872 else 3163707270017921)) else (if Nat.blt j 118 then (if Nat.blt j 117 then 47431 else 12549619712) else (if Nat.blt j 119 then 3303207807793986 else 0))) else (if Nat.blt j 124 then (if Nat.blt j 122 then (if Nat.blt j 121 then 48323 else 3338323460406657) else (if Nat.blt j 123 then 12784500736 else 3360313692962497)) else (if Nat.blt j 126 then (if Nat.blt j 125 then 0 else 12918767555) else (if Nat.blt j 127 then 0 else 13036208326))))
def certIndexPart8 (j : Nat) : Nat :=
  (if Nat.blt j 136 then (if Nat.blt j 132 then (if Nat.blt j 130 then (if Nat.blt j 129 then 3452672669696647 else 3465798089703424) else (if Nat.blt j 131 then 50563 else 13321422401)) else (if Nat.blt j 134 then (if Nat.blt j 133 then 3511578632963778 else 52874) else (if Nat.blt j 135 then 0 else 0))) else (if Nat.blt j 140 then (if Nat.blt j 138 then (if Nat.blt j 137 then 53505 else 53571) else (if Nat.blt j 139 then 3699031993799169 else 3716418021359616)) else (if Nat.blt j 142 then (if Nat.blt j 141 then 14213239681 else 0) else (if Nat.blt j 143 then 3773592626003968 else 0))))
def certIndexPart9 (j : Nat) : Nat :=
  (if Nat.blt j 152 then (if Nat.blt j 148 then (if Nat.blt j 146 then (if Nat.blt j 145 then 3778128111468544 else 3791322251001856) else (if Nat.blt j 147 then 3804447671058432 else 14546108416)) else (if Nat.blt j 150 then (if Nat.blt j 149 then 14646827269 else 14682479233) else (if Nat.blt j 151 then 0 else 56577))) else (if Nat.blt j 156 then (if Nat.blt j 154 then (if Nat.blt j 153 then 3892889637617664 else 0) else (if Nat.blt j 155 then 3932609495171072 else 3984698858594881)) else (if Nat.blt j 158 then (if Nat.blt j 157 then 15217459200 else 15250751488) else (if Nat.blt j 159 then 15268315136 else 4029038272504961))))
def certIndexPart10 (j : Nat) : Nat :=
  (if Nat.blt j 168 then (if Nat.blt j 164 then (if Nat.blt j 162 then (if Nat.blt j 161 then 59009 else 59084) else (if Nat.blt j 163 then 0 else 59849)) else (if Nat.blt j 166 then (if Nat.blt j 165 then 0 else 15871568898) else (if Nat.blt j 167 then 16091245772 else 0))) else (if Nat.blt j 172 then (if Nat.blt j 170 then (if Nat.blt j 169 then 4262410504696194 else 4305893692801024) else (if Nat.blt j 171 then 4425069746978816 else 0)) else (if Nat.blt j 174 then (if Nat.blt j 173 then 4464498245107712 else 0) else (if Nat.blt j 175 then 4495628168069120 else 4552253016965761))))
def certIndexPart11 (j : Nat) : Nat :=
  (if Nat.blt j 184 then (if Nat.blt j 180 then (if Nat.blt j 178 then (if Nat.blt j 177 then 0 else 66499) else (if Nat.blt j 179 then 66691 else 66883)) else (if Nat.blt j 182 then (if Nat.blt j 181 then 4684194412299793 else 4701580439846912) else (if Nat.blt j 183 then 4710944240566272 else 0))) else (if Nat.blt j 188 then (if Nat.blt j 186 then (if Nat.blt j 185 then 69127 else 4780951435476992) else (if Nat.blt j 187 then 0 else 69840)) else (if Nat.blt j 190 then (if Nat.blt j 189 then 18573426688 else 71113) else (if Nat.blt j 191 then 4947889836261376 else 18892455936))))
def certIndexPart12 (j : Nat) : Nat :=
  (if Nat.blt j 200 then (if Nat.blt j 196 then (if Nat.blt j 194 then (if Nat.blt j 193 then 72401 else 5146283456405249) else (if Nat.blt j 195 then 0 else 19764346880)) else (if Nat.blt j 198 then (if Nat.blt j 197 then 5251493509988352 else 0) else (if Nat.blt j 199 then 76609 else 0))) else (if Nat.blt j 204 then (if Nat.blt j 202 then (if Nat.blt j 201 then 20100939776 else 5308599794925568) else (if Nat.blt j 203 then 20283916288 else 77448)) else (if Nat.blt j 206 then (if Nat.blt j 205 then 5365754182578306 else 5378879602635137) else (if Nat.blt j 207 then 5405817637515781 else 20871198086))))
def certIndexPart13 (j : Nat) : Nat :=
  (if Nat.blt j 216 then (if Nat.blt j 212 then (if Nat.blt j 210 then (if Nat.blt j 209 then 20888158208 else 20921450496) else (if Nat.blt j 211 then 5506491670935556 else 0)) else (if Nat.blt j 214 then (if Nat.blt j 213 then 21106080132 else 21240298183) else (if Nat.blt j 215 then 5590741749415108 else 82122))) else (if Nat.blt j 220 then (if Nat.blt j 218 then (if Nat.blt j 217 then 0 else 21693726720) else (if Nat.blt j 219 then 21760656385 else 5730723323528388)) else (if Nat.blt j 222 then (if Nat.blt j 221 then 5801663704858624 else 5840674486222848) else (if Nat.blt j 223 then 5850180071194624 else 0))))
def certIndexPart14 (j : Nat) : Nat :=
  (if Nat.blt j 232 then (if Nat.blt j 228 then (if Nat.blt j 226 then (if Nat.blt j 225 then 0 else 5898055249297408) else (if Nat.blt j 227 then 22566141952 else 5950625649086725)) else (if Nat.blt j 230 then (if Nat.blt j 229 then 22767030915 else 6004249659265922) else (if Nat.blt j 231 then 88194 else 6078168997910786))) else (if Nat.blt j 236 then (if Nat.blt j 234 then (if Nat.blt j 233 then 23203938304 else 23270260736) else (if Nat.blt j 235 then 6109092762442497 else 6122905377177600)) else (if Nat.blt j 238 then (if Nat.blt j 237 then 6201314300223238 else 0) else (if Nat.blt j 239 then 23823999177 else 90946))))
def certIndexPart15 (j : Nat) : Nat :=
  (if Nat.blt j 248 then (if Nat.blt j 244 then (if Nat.blt j 242 then (if Nat.blt j 241 then 6262886951379905 else 6276630846727234) else (if Nat.blt j 243 then 6315663509422080 else 24109121536)) else (if Nat.blt j 246 then (if Nat.blt j 245 then 24127209472 else 24226824192) else (if Nat.blt j 247 then 6368440067647874 else 6392791123192387))) else (if Nat.blt j 252 then (if Nat.blt j 250 then (if Nat.blt j 249 then 25015186435 else 6566420880127233) else (if Nat.blt j 251 then 6575766728867840 else 0)) else (if Nat.blt j 254 then (if Nat.blt j 253 then 0 else 25385072712) else (if Nat.blt j 255 then 25451823104 else 25719831565))))
def certIndexPart16 (j : Nat) : Nat :=
  (if Nat.blt j 264 then (if Nat.blt j 260 then (if Nat.blt j 258 then (if Nat.blt j 257 then 0 else 0) else (if Nat.blt j 259 then 98192 else 0)) else (if Nat.blt j 262 then (if Nat.blt j 261 then 6817315689594880 else 0) else (if Nat.blt j 263 then 6883037600546816 else 0))) else (if Nat.blt j 268 then (if Nat.blt j 266 then (if Nat.blt j 265 then 26273382400 else 100302) else (if Nat.blt j 267 then 0 else 6953448973008896)) else (if Nat.blt j 270 then (if Nat.blt j 269 then 6971205156864000 else 0) else (if Nat.blt j 271 then 6998047913512258 else 0))))
def certIndexPart17 (j : Nat) : Nat :=
  (if Nat.blt j 280 then (if Nat.blt j 276 then (if Nat.blt j 274 then (if Nat.blt j 273 then 102547 else 0) else (if Nat.blt j 275 then 7134689429291008 else 7199670858153984)) else (if Nat.blt j 278 then (if Nat.blt j 277 then 0 else 27498486145) else (if Nat.blt j 279 then 105040 else 7297417754443776))) else (if Nat.blt j 284 then (if Nat.blt j 282 then (if Nat.blt j 281 then 7362536018018304 else 7450456368611328) else (if Nat.blt j 283 then 28474714113 else 28706603008)) else (if Nat.blt j 286 then (if Nat.blt j 285 then 28757721088 else 7564777438052352) else (if Nat.blt j 287 then 7622049655422976 else 111115))))
def certIndexPart18 (j : Nat) : Nat :=
  (if Nat.blt j 296 then (if Nat.blt j 292 then (if Nat.blt j 290 then (if Nat.blt j 289 then 29377279172 else 29512283655) else (if Nat.blt j 291 then 112837 else 7797834880236034)) else (if Nat.blt j 294 then (if Nat.blt j 293 then 29763043328 else 29949017034) else (if Nat.blt j 295 then 7877313618247680 else 0))) else (if Nat.blt j 300 then (if Nat.blt j 298 then (if Nat.blt j 297 then 7929746579112262 else 7965029938495488) else (if Nat.blt j 299 then 0 else 8114907307951426)) else (if Nat.blt j 302 then (if Nat.blt j 301 then 31071928320 else 118665) else (if Nat.blt j 303 then 0 else 119251))))
def certIndexPart19 (j : Nat) : Nat :=
  (if Nat.blt j 312 then (if Nat.blt j 308 then (if Nat.blt j 306 then (if Nat.blt j 305 then 8295265475876484 else 8360786914967552) else (if Nat.blt j 307 then 31910526976 else 8374361593600961)) else (if Nat.blt j 310 then (if Nat.blt j 309 then 8479534458601472 else 32817930843) else (if Nat.blt j 311 then 125576 else 8664563943735296))) else (if Nat.blt j 316 then (if Nat.blt j 314 then (if Nat.blt j 313 then 0 else 33153875968) else (if Nat.blt j 315 then 8734691096526848 else 8747783230189825)) else (if Nat.blt j 318 then (if Nat.blt j 317 then 8784135833383303 else 128968) else (if Nat.blt j 319 then 33943453696 else 8950918003294208))))
def certIndexPart20 (j : Nat) : Nat :=
  (if Nat.blt j 328 then (if Nat.blt j 324 then (if Nat.blt j 322 then (if Nat.blt j 321 then 0 else 34360786944) else (if Nat.blt j 323 then 131340 else 9118009797510151)) else (if Nat.blt j 326 then (if Nat.blt j 325 then 9178791788284226 else 35031875584) else (if Nat.blt j 327 then 9206829334792961 else 135558))) else (if Nat.blt j 332 then (if Nat.blt j 330 then (if Nat.blt j 329 then 35637428224 else 0) else (if Nat.blt j 331 then 136584 else 9504796985923475)) else (if Nat.blt j 334 then (if Nat.blt j 333 then 9545272757583872 else 140299) else (if Nat.blt j 335 then 9689789817159680 else 9746208507559936))))
def certIndexPart21 (j : Nat) : Nat :=
  (if Nat.blt j 344 then (if Nat.blt j 340 then (if Nat.blt j 338 then (if Nat.blt j 337 then 9812491298406400 else 9843240408854337) else (if Nat.blt j 339 then 9869285090394112 else 37816250697)) else (if Nat.blt j 342 then (if Nat.blt j 341 then 144331 else 9966042113638400) else (if Nat.blt j 343 then 38353123027 else 10067197183540162))) else (if Nat.blt j 348 then (if Nat.blt j 346 then (if Nat.blt j 345 then 10076444013363200 else 38554304512) else (if Nat.blt j 347 then 10295934844550888 else 10317954554153348)) else (if Nat.blt j 350 then (if Nat.blt j 349 then 39396835328 else 10392721344692224) else (if Nat.blt j 351 then 10415782064967489 else 0))))
def certIndexPart22 (j : Nat) : Nat :=
  152641
def certIndexWord (j : Nat) : Nat :=
  if Nat.blt j 353 then (if Nat.blt j 176 then (if Nat.blt j 80 then (if Nat.blt j 32 then (if Nat.blt j 16 then certIndexPart0 j else certIndexPart1 j) else (if Nat.blt j 48 then certIndexPart2 j else (if Nat.blt j 64 then certIndexPart3 j else certIndexPart4 j))) else (if Nat.blt j 128 then (if Nat.blt j 96 then certIndexPart5 j else (if Nat.blt j 112 then certIndexPart6 j else certIndexPart7 j)) else (if Nat.blt j 144 then certIndexPart8 j else (if Nat.blt j 160 then certIndexPart9 j else certIndexPart10 j)))) else (if Nat.blt j 272 then (if Nat.blt j 224 then (if Nat.blt j 192 then certIndexPart11 j else (if Nat.blt j 208 then certIndexPart12 j else certIndexPart13 j)) else (if Nat.blt j 240 then certIndexPart14 j else (if Nat.blt j 256 then certIndexPart15 j else certIndexPart16 j))) else (if Nat.blt j 320 then (if Nat.blt j 288 then certIndexPart17 j else (if Nat.blt j 304 then certIndexPart18 j else certIndexPart19 j)) else (if Nat.blt j 336 then certIndexPart20 j else (if Nat.blt j 352 then certIndexPart21 j else certIndexPart22 j))))) else 0
def certIndexField (i : Nat) : Nat := unpack (certIndexWord (i / 3)) 18 (i % 3)

def certLinkPart0 (j : Nat) : Nat :=
  (if Nat.blt j 8 then (if Nat.blt j 4 then (if Nat.blt j 2 then (if Nat.blt j 1 then 275146342463 else 68445572743187) else (if Nat.blt j 3 then 95109201362975 else 672078733877303)) else (if Nat.blt j 6 then (if Nat.blt j 5 then 159180786746132 else 176773309227803) else (if Nat.blt j 7 then 189143218029351 else 203987028034355))) else (if Nat.blt j 12 then (if Nat.blt j 10 then (if Nat.blt j 9 then 766937400886079 else 237272287503904) else (if Nat.blt j 11 then 240021402306087 else 244969607382579)) else (if Nat.blt j 14 then (if Nat.blt j 13 then 807919980234303 else 254615768541484) else (if Nat.blt j 15 then 266710732417331 else 829661105269055))))
def certLinkPart1 (j : Nat) : Nat :=
  (if Nat.blt j 24 then (if Nat.blt j 20 then (if Nat.blt j 18 then (if Nat.blt j 17 then 274158273063992 else 285153725123647) else (if Nat.blt j 19 then 837134415720260 else 5249154695956)) else (if Nat.blt j 22 then (if Nat.blt j 21 then 8273147405083 else 10197963916071) else (if Nat.blt j 23 then 573148320072503 else 15720671183683))) else (if Nat.blt j 28 then (if Nat.blt j 26 then (if Nat.blt j 25 then 17919912699425 else 19294839137843) else (if Nat.blt j 27 then 582245211989567 else 22069253843244)) else (if Nat.blt j 30 then (if Nat.blt j 29 then 23469597788479 else 25943717145657) else (if Nat.blt j 31 then 586445707045955 else 825959870277))))
def certLinkPart2 (j : Nat) : Nat :=
  (if Nat.blt j 40 then (if Nat.blt j 36 then (if Nat.blt j 34 then (if Nat.blt j 33 then 564051579011123 else 2251871528480) else (if Nat.blt j 35 then 565477508195891 else 3377555654956)) else (if Nat.blt j 38 then (if Nat.blt j 37 then 3678387931455 else 4503239781433) else (if Nat.blt j 39 then 566654497082435 else 1728070152005))) else (if Nat.blt j 44 then (if Nat.blt j 42 then (if Nat.blt j 41 then 565005229550648 else 3128615291180) else (if Nat.blt j 43 then 2002948026180 else 3979421510712)) else (if Nat.blt j 46 then (if Nat.blt j 45 then 4778017042252 else 5826190409778) else (if Nat.blt j 47 then 6427167073870 else 569704326565700))))
def certLinkPart3 (j : Nat) : Nat :=
  (if Nat.blt j 56 then (if Nat.blt j 52 then (if Nat.blt j 50 then (if Nat.blt j 49 then 7174743049788 else 7801556648780) else (if Nat.blt j 51 then 7972399049004 else 570425746875968)) else (if Nat.blt j 54 then (if Nat.blt j 53 then 8901051541810 else 572178227801924) else (if Nat.blt j 55 then 572599067501378 else 573002861547332))) else (if Nat.blt j 60 then (if Nat.blt j 58 then (if Nat.blt j 57 then 11298381546316 else 11977053523000) else (if Nat.blt j 59 then 11126247319852 else 5798877259340)) else (if Nat.blt j 62 then (if Nat.blt j 61 then 12697936963104 else 13547803641406) else (if Nat.blt j 63 then 14098129897777 else 14674225957944))))
def certLinkPart4 (j : Nat) : Nat :=
  (if Nat.blt j 72 then (if Nat.blt j 68 then (if Nat.blt j 66 then (if Nat.blt j 65 then 15249751592772 else 6073755308624) else (if Nat.blt j 67 then 12998584690988 else 12422890956320)) else (if Nat.blt j 70 then (if Nat.blt j 69 then 16021721556547 else 17147758087224) else (if Nat.blt j 71 then 1728070520644 else 579298881137720))) else (if Nat.blt j 76 then (if Nat.blt j 74 then (if Nat.blt j 73 then 16322754832684 else 17697144811332) else (if Nat.blt j 75 then 18168684806932 else 18718440629012)) else (if Nat.blt j 78 then (if Nat.blt j 77 then 19595117767736 else 2801393013328) else (if Nat.blt j 79 then 7749429814817 else 11598123238955))))
def certLinkPart5 (j : Nat) : Nat :=
  (if Nat.blt j 88 then (if Nat.blt j 84 then (if Nat.blt j 82 then (if Nat.blt j 81 then 574548479452727 else 16021721589315) else (if Nat.blt j 83 then 19045596793133 else 581995952924983)) else (if Nat.blt j 86 then (if Nat.blt j 85 then 20445940738371 else 21270792604729) else (if Nat.blt j 87 then 583422049905731 else 3102460186437))) else (if Nat.blt j 92 then (if Nat.blt j 90 then (if Nat.blt j 89 then 20746974227512 else 21545569865548) else (if Nat.blt j 91 then 22292256097044 else 22619915436865)) else (if Nat.blt j 94 then (if Nat.blt j 93 then 23247048044366 else 23916089884699) else (if Nat.blt j 95 then 3626026860607 else 9123953575457))))
def certLinkPart6 (j : Nat) : Nat :=
  (if Nat.blt j 104 then (if Nat.blt j 100 then (if Nat.blt j 98 then (if Nat.blt j 97 then 574823357253171 else 16571477460547) else (if Nat.blt j 99 then 20445940746563 else 24595281906751)) else (if Nat.blt j 102 then (if Nat.blt j 101 then 3927077244741 else 20746974243896) else (if Nat.blt j 103 then 4175782707250 else 20995679618625))) else (if Nat.blt j 108 then (if Nat.blt j 106 then (if Nat.blt j 105 then 587846268989262 else 26140949480212) else (if Nat.blt j 107 then 26794556762412 else 4699366100044)) else (if Nat.blt j 110 then (if Nat.blt j 109 then 21519263335221 else 4974244024132) else (if Nat.blt j 111 then 577546433766197 else 17095044031309))))
def certLinkPart7 (j : Nat) : Nat :=
  (if Nat.blt j 120 then (if Nat.blt j 116 then (if Nat.blt j 114 then (if Nat.blt j 113 then 22893820504364 else 27567567038781) else (if Nat.blt j 115 then 26768250219576 else 27919989321540)) else (if Nat.blt j 118 then (if Nat.blt j 117 then 28313767399240 else 39885282042644) else (if Nat.blt j 119 then 602835638289219 else 44582852363087))) else (if Nat.blt j 124 then (if Nat.blt j 122 then (if Nat.blt j 121 then 46507215881761 else 48981519713842) else (if Nat.blt j 123 then 51455924266559 else 612207156676163)) else (if Nat.blt j 126 then (if Nat.blt j 125 then 620728522597966 else 59727528249644) else (if Nat.blt j 127 then 623777798662463 else 62777357782072))))
def certLinkPart8 (j : Nat) : Nat :=
  (if Nat.blt j 136 then (if Nat.blt j 132 then (if Nat.blt j 130 then (if Nat.blt j 129 then 63902823779403 else 65552309391173) else (if Nat.blt j 131 then 626878933036879 else 28589132976721)) else (if Nat.blt j 134 then (if Nat.blt j 133 then 31912295727170 else 33012428235541) else (if Nat.blt j 135 then 33837598843699 else 596787971695423))) else (if Nat.blt j 140 then (if Nat.blt j 138 then (if Nat.blt j 137 then 35538271725868 else 36113981909311) else (if Nat.blt j 139 then 36938833767481 else 599090091084867)) else (if Nat.blt j 142 then (if Nat.blt j 141 then 28862466535237 else 29714262343717) else (if Nat.blt j 143 then 30289351779872 else 30865850493228))))
def certLinkPart9 (j : Nat) : Nat :=
  (if Nat.blt j 152 then (if Nat.blt j 148 then (if Nat.blt j 146 then (if Nat.blt j 145 then 31441376128056 else 29414084472644) else (if Nat.blt j 147 then 591840118907702 else 32540552243500)) else (if Nat.blt j 150 then (if Nat.blt j 149 then 29139223367492 else 29413681873740) else (if Nat.blt j 151 then 34439062062652 else 29989274636104))) else (if Nat.blt j 156 then (if Nat.blt j 154 then (if Nat.blt j 153 then 32213346132802 else 598265457282104) else (if Nat.blt j 155 then 30238718312488 else 32488224088898)) else (if Nat.blt j 158 then (if Nat.blt j 157 then 36415015488568 else 37110263178048) else (if Nat.blt j 159 then 37462853365580 else 30788071522356))))
def certLinkPart10 (j : Nat) : Nat :=
  (if Nat.blt j 168 then (if Nat.blt j 164 then (if Nat.blt j 162 then (if Nat.blt j 161 then 31338649223232 else 38536125426748) else (if Nat.blt j 163 then 601761896310338 else 39713550494776)) else (if Nat.blt j 166 then (if Nat.blt j 165 then 39112003424848 else 40158616158236) else (if Nat.blt j 167 then 41009422689073 else 41860228892222))) else (if Nat.blt j 172 then (if Nat.blt j 170 then (if Nat.blt j 169 then 42711035095345 else 43286963391566) else (if Nat.blt j 171 then 43862891679566 else 29138401174300)) else (if Nat.blt j 174 then (if Nat.blt j 173 then 29412876780364 else 29988805074972) else (if Nat.blt j 175 then 42332540747804 else 30787266011944))))
def certLinkPart11 (j : Nat) : Nat :=
  (if Nat.blt j 184 then (if Nat.blt j 180 then (if Nat.blt j 178 then (if Nat.blt j 177 then 31337021842216 else 44335069291304) else (if Nat.blt j 179 then 44806777569320 else 608032548749378)) else (if Nat.blt j 182 then (if Nat.blt j 181 then 40185929564968 else 45433658426958) else (if Nat.blt j 183 then 46035742542904 else 32214017700432))) else (if Nat.blt j 188 then (if Nat.blt j 186 then (if Nat.blt j 185 then 32737986528820 else 47056736584468) else (if Nat.blt j 187 then 610283111679554 else 48182588721452)) else (if Nat.blt j 190 then (if Nat.blt j 189 then 611434028731454 else 611760647581508) else (if Nat.blt j 191 then 47607163758908 else 33261972553780))))
def certLinkPart12 (j : Nat) : Nat :=
  (if Nat.blt j 200 then (if Nat.blt j 196 then (if Nat.blt j 194 then (if Nat.blt j 193 then 49532516852556 else 33536448334156) else (if Nat.blt j 195 then 49806589461312 else 50407750945072)) else (if Nat.blt j 198 then (if Nat.blt j 197 then 50957506750028 else 50081467682632) else (if Nat.blt j 199 then 38784227272256 else 52280423843360))) else (if Nat.blt j 204 then (if Nat.blt j 202 then (if Nat.blt j 201 then 53130760292652 else 54780094892349) else (if Nat.blt j 203 then 55631035313208 else 56481271082820)) else (if Nat.blt j 206 then (if Nat.blt j 205 then 57331909513038 else 52581004454204) else (if Nat.blt j 207 then 52004538925844 else 53706151708972))))
def certLinkPart13 (j : Nat) : Nat :=
  (if Nat.blt j 216 then (if Nat.blt j 212 then (if Nat.blt j 210 then (if Nat.blt j 209 then 54282079996994 else 55106847893052) else (if Nat.blt j 211 then 53954991385660 else 55055308390476)) else (if Nat.blt j 214 then (if Nat.blt j 213 then 57451900168520 else 33811326348360) else (if Nat.blt j 215 then 58078965204540 else 58706433313864))) else (if Nat.blt j 220 then (if Nat.blt j 218 then (if Nat.blt j 217 then 34361081561128 else 34635959969340) else (if Nat.blt j 219 then 41010563860028 else 45433658451534)) else (if Nat.blt j 222 then (if Nat.blt j 221 then 51756571937074 else 59203726575950) else (if Nat.blt j 223 then 622480886271812 else 60225375387688))))
def certLinkPart14 (j : Nat) : Nat :=
  (if Nat.blt j 232 then (if Nat.blt j 228 then (if Nat.blt j 226 then (if Nat.blt j 225 then 48157188392488 else 61324887048232) else (if Nat.blt j 227 then 61926450923048 else 39360155083572)) else (if Nat.blt j 230 then (if Nat.blt j 229 then 604785553376834 else 52856083499308) else (if Nat.blt j 231 then 59203726608718 else 625504543338308))) else (if Nat.blt j 236 then (if Nat.blt j 234 then (if Nat.blt j 233 then 35460593223232 else 63249435107380) else (if Nat.blt j 235 then 63550082196300 else 42333346596412)) else (if Nat.blt j 238 then (if Nat.blt j 237 then 47632798990364 else 64322673647641) else (if Nat.blt j 239 then 39635033023284 else 45983414347342))))
def certLinkPart15 (j : Nat) : Nat :=
  (if Nat.blt j 248 then (if Nat.blt j 244 then (if Nat.blt j 242 then (if Nat.blt j 241 then 620204486175038 else 62528417369144) else (if Nat.blt j 243 then 36337572737616 else 36586278199332)) else (if Nat.blt j 246 then (if Nat.blt j 245 then 55330320115276 else 65723738144808) else (if Nat.blt j 247 then 67502660789824 else 66076328124444))) else (if Nat.blt j 252 then (if Nat.blt j 250 then (if Nat.blt j 249 then 66599777271836 else 66900560088140) else (if Nat.blt j 251 then 50407751444784 else 65998616076328)) else (if Nat.blt j 254 then (if Nat.blt j 253 then 67673922635328 else 37934494836288) else (if Nat.blt j 255 then 605859228123968 else 55579025589080))))
def certLinkPart16 (j : Nat) : Nat :=
  (if Nat.blt j 264 then (if Nat.blt j 260 then (if Nat.blt j 258 then (if Nat.blt j 257 then 68224097535564 else 67476353828440) else (if Nat.blt j 259 then 28313030414152 else 71495873151764)) else (if Nat.blt j 262 then (if Nat.blt j 261 then 76468690387779 else 80592479979047) else (if Nat.blt j 263 then 81992421254719 else 646867140880691))) else (if Nat.blt j 268 then (if Nat.blt j 266 then (if Nat.blt j 265 then 87241290869816 else 90265283472447) else (if Nat.blt j 267 then 650217433526084 else 69623133202732)) else (if Nat.blt j 270 then (if Nat.blt j 269 then 69923965479231 else 70748817329209) else (if Nat.blt j 271 then 632900074630211 else 69374209691461))))
def certLinkPart17 (j : Nat) : Nat :=
  (if Nat.blt j 280 then (if Nat.blt j 276 then (if Nat.blt j 274 then (if Nat.blt j 273 then 69374209658692 else 71049901240132) else (if Nat.blt j 275 then 28587841309756 else 73720901183036)) else (if Nat.blt j 278 then (if Nat.blt j 277 then 74295990659372 else 74871751174461) else (if Nat.blt j 279 then 75447679462478 else 76298485657422))) else (if Nat.blt j 284 then (if Nat.blt j 282 then (if Nat.blt j 281 then 72371677480480 else 72947605768497) else (if Nat.blt j 283 then 73523534056514 else 29988402069520)) else (if Nat.blt j 286 then (if Nat.blt j 285 then 30237108791612 else 30538159162940) else (if Nat.blt j 287 then 30786864621884 else 31087914993200))))
def certLinkPart18 (j : Nat) : Nat :=
  (if Nat.blt j 296 then (if Nat.blt j 292 then (if Nat.blt j 290 then (if Nat.blt j 289 then 75920258777104 else 73472127427356) else (if Nat.blt j 291 then 77319714826540 else 77620547103039)) else (if Nat.blt j 294 then (if Nat.blt j 293 then 78445398953017 else 640596656254019) else (if Nat.blt j 295 then 77070791315269 else 77070791282500))) else (if Nat.blt j 300 then (if Nat.blt j 298 then (if Nat.blt j 297 then 78746482863940 else 79492330802236) else (if Nat.blt j 299 then 642718705665602 else 80395851034436)) else (if Nat.blt j 302 then (if Nat.blt j 301 then 80868280660560 else 81495329139768) else (if Nat.blt j 303 then 34936273056336 else 73995544127008))))
def certLinkPart19 (j : Nat) : Nat :=
  (if Nat.blt j 312 then (if Nat.blt j 308 then (if Nat.blt j 306 then (if Nat.blt j 305 then 76769740826179 else 644118361729331) else (if Nat.blt j 307 then 82843244260408 else 83668213550143)) else (if Nat.blt j 310 then (if Nat.blt j 309 then 645819386916676 else 69348019406378) else (if Nat.blt j 311 then 82594505100344 else 83393100771148))) else (if Nat.blt j 316 then (if Nat.blt j 314 then (if Nat.blt j 313 then 69570552406034 else 74244988224297) else (if Nat.blt j 315 then 84742324299296 else 85369456865102)) else (if Nat.blt j 318 then (if Nat.blt j 317 then 84440668717072 else 86038498705447) else (if Nat.blt j 319 then 36035784818751 else 639144923481632))))
def certLinkPart20 (j : Nat) : Nat :=
  (if Nat.blt j 328 then (if Nat.blt j 324 then (if Nat.blt j 322 then (if Nat.blt j 321 then 80068493920556 else 82293471652159) else (if Nat.blt j 323 then 86717690727487 else 36336835202885)) else (if Nat.blt j 326 then (if Nat.blt j 325 then 77895408019756 else 87412451938116) else (if Nat.blt j 327 then 36585540673586 else 74820513433120))) else (if Nat.blt j 332 then (if Nat.blt j 330 then (if Nat.blt j 329 then 82843210582316 else 649968677818190) else (if Nat.blt j 331 then 70670064074770 else 78392819467061)) else (if Nat.blt j 334 then (if Nat.blt j 333 then 89741599295788 else 88839117922320) else (if Nat.blt j 335 then 89165671214156 else 89113593184272))))
def certLinkPart21 (j : Nat) : Nat :=
  (if Nat.blt j 344 then (if Nat.blt j 340 then (if Nat.blt j 338 then (if Nat.blt j 337 then 70944942006290 else 78667697398581) else (if Nat.blt j 339 then 90016208775468 else 71219819921426)) else (if Nat.blt j 342 then (if Nat.blt j 341 then 638019575096117 else 78942574895949) else (if Nat.blt j 343 then 81417046623783 else 90488839669309))) else (if Nat.blt j 348 then (if Nat.blt j 346 then (if Nat.blt j 345 then 85016229316908 else 90789487487293) else (if Nat.blt j 347 then 89715292769336 else 91141909778244)) else (if Nat.blt j 350 then (if Nat.blt j 349 then 91587563024200 else 654813199713854) else (if Nat.blt j 351 then 93563449379122 else 94689502613316))))
def certLinkPart22 (j : Nat) : Nat :=
  (if Nat.blt j 360 then (if Nat.blt j 356 then (if Nat.blt j 354 then (if Nat.blt j 353 then 92189076673104 else 92988259313964) else (if Nat.blt j 355 then 93314760722766 else 92163508171344)) else (if Nat.blt j 358 then (if Nat.blt j 357 then 93864516512074 else 93288789619280) else (if Nat.blt j 359 then 94440428056388 else 95409077430612))) else (if Nat.blt j 364 then (if Nat.blt j 362 then (if Nat.blt j 361 then 98707847275285 else 100083444826911) else (if Nat.blt j 363 then 663033800966979 else 102856970355535)) else (if Nat.blt j 366 then (if Nat.blt j 365 then 103957505451553 else 666907861542467) else (if Nat.blt j 367 then 104558717003343 else 105409388973128))))
def certLinkPart23 (j : Nat) : Nat :=
  (if Nat.blt j 376 then (if Nat.blt j 372 then (if Nat.blt j 370 then (if Nat.blt j 369 then 107883508313925 else 668385498197839) else (if Nat.blt j 371 then 95658773099089 else 96259883638833)) else (if Nat.blt j 374 then (if Nat.blt j 373 then 659537596771388 else 660139160645444) else (if Nat.blt j 375 then 97308795211588 else 97858165149512))) else (if Nat.blt j 380 then (if Nat.blt j 378 then (if Nat.blt j 377 then 98537558548540 else 98956603084628) else (if Nat.blt j 379 then 662209603380044 else 100330975881532)) else (if Nat.blt j 382 then (if Nat.blt j 381 then 101286740345688 else 101457867959368) else (if Nat.blt j 383 then 102360079558216 else 96259883838548))))
def certLinkPart24 (j : Nat) : Nat :=
  (if Nat.blt j 392 then (if Nat.blt j 388 then (if Nat.blt j 386 then (if Nat.blt j 385 then 666186474778436 else 96508589310012) else (if Nat.blt j 387 then 664132909843221 else 104859633099587)) else (if Nat.blt j 390 then (if Nat.blt j 389 then 96809639726917 else 105830010585137) else (if Nat.blt j 391 then 97084517670973 else 667809703979308))) else (if Nat.blt j 396 then (if Nat.blt j 394 then (if Nat.blt j 393 then 97359395590736 else 106234005883180) else (if Nat.blt j 395 then 106131077742664 else 107479278075952)) else (if Nat.blt j 398 then (if Nat.blt j 397 then 108184608952148 else 108957552168008) else (if Nat.blt j 399 then 108433163497288 else 112726419555092))))
def certLinkPart25 (j : Nat) : Nat :=
  (if Nat.blt j 408 then (if Nat.blt j 404 then (if Nat.blt j 402 then (if Nat.blt j 401 then 114101413192479 else 118774874538805) else (if Nat.blt j 403 then 51430122988351 else 120699691107139)) else (if Nat.blt j 406 then (if Nat.blt j 405 then 122923041383247 else 125398519703107) else (if Nat.blt j 407 then 127347830892844 else 130371957762367))) else (if Nat.blt j 412 then (if Nat.blt j 410 then (if Nat.blt j 409 then 132596851526712 else 134271553301583) else (if Nat.blt j 411 then 135921055674181 else 138395091087182)) else (if Nat.blt j 414 then (if Nat.blt j 413 then 139795317600848 else 109953212866609) else (if Nat.blt j 415 then 110579707684384 else 111155635972413))))
def certLinkPart26 (j : Nat) : Nat :=
  (if Nat.blt j 424 then (if Nat.blt j 420 then (if Nat.blt j 418 then (if Nat.blt j 417 then 111731564260430 else 112582370455374) else (if Nat.blt j 419 then 112977239017800 else 38811878000192)) else (if Nat.blt j 422 then (if Nat.blt j 421 then 114349749553480 else 114927288460096) else (if Nat.blt j 423 then 47633204014152 else 113276139971380))) else (if Nat.blt j 428 then (if Nat.blt j 426 then (if Nat.blt j 425 then 116051093529394 else 116627021817406) else (if Nat.blt j 427 then 117202950105393 else 118053756300366)) else (if Nat.blt j 430 then (if Nat.blt j 429 then 118629684596558 else 119325737716040) else (if Nat.blt j 431 then 119625982715456 else 120201374229308))))
def certLinkPart27 (j : Nat) : Nat :=
  (if Nat.blt j 440 then (if Nat.blt j 436 then (if Nat.blt j 434 then (if Nat.blt j 433 then 120974199935572 else 121575361160012) else (if Nat.blt j 435 then 118303535631436 else 122727234367308)) else (if Nat.blt j 438 then (if Nat.blt j 437 then 122425762762584 else 110278657682508) else (if Nat.blt j 439 then 51730770609717 else 123499540121900))) else (if Nat.blt j 444 then (if Nat.blt j 442 then (if Nat.blt j 441 then 124101070441550 else 124951876636494) else (if Nat.blt j 443 then 110553535654216 else 52830282253877)) else (if Nat.blt j 446 then (if Nat.blt j 445 then 125999043316012 else 126574971677774) else (if Nat.blt j 447 then 127150899965774 else 127570497659668))))
def certLinkPart28 (j : Nat) : Nat :=
  (if Nat.blt j 456 then (if Nat.blt j 452 then (if Nat.blt j 450 then (if Nat.blt j 449 then 116851064726321 else 127897016215072) else (if Nat.blt j 451 then 128748426512718 else 129598964289348)) else (if Nat.blt j 454 then (if Nat.blt j 453 then 47632801796688 else 128447040612680) else (if Nat.blt j 455 then 129022834683724 else 130921747147072))) else (if Nat.blt j 460 then (if Nat.blt j 458 then (if Nat.blt j 457 then 131248567258184 else 129022834665788) else (if Nat.blt j 459 then 55304183252512 else 129297746054200)) else (if Nat.blt j 462 then (if Nat.blt j 461 then 132373580345166 else 111351997140040) else (if Nat.blt j 463 then 122073743180597 else 123747674997581))))
def certLinkPart29 (j : Nat) : Nat :=
  (if Nat.blt j 472 then (if Nat.blt j 468 then (if Nat.blt j 466 then (if Nat.blt j 465 then 129546451511596 else 132870991227197) else (if Nat.blt j 467 then 133446919556157 else 134416307114576)) else (if Nat.blt j 470 then (if Nat.blt j 469 then 134967673569330 else 117151712331296) else (if Nat.blt j 471 then 126548799154476 else 135397237354318))) else (if Nat.blt j 476 then (if Nat.blt j 474 then (if Nat.blt j 473 then 136222139518040 else 111901753084232) else (if Nat.blt j 475 then 680350774027061 else 124297428976461)) else (if Nat.blt j 478 then (if Nat.blt j 477 then 136968926767404 else 137793627916617) else (if Nat.blt j 479 then 694747605494840 else 112176631042640))))
def certLinkPart30 (j : Nat) : Nat :=
  (if Nat.blt j 488 then (if Nat.blt j 484 then (if Nat.blt j 482 then (if Nat.blt j 481 then 680625651942197 else 137242865083936) else (if Nat.blt j 483 then 695022483409976 else 136195833006420)) else (if Nat.blt j 486 then (if Nat.blt j 485 then 139090271801160 else 112477681442889) else (if Nat.blt j 487 then 57228731475521 else 127098554992940))) else (if Nat.blt j 492 then (if Nat.blt j 490 then (if Nat.blt j 489 then 132347407830089 else 139915274588752) else (if Nat.blt j 491 then 694774046437208 else 142113593352231)) else (if Nat.blt j 494 then (if Nat.blt j 493 then 576217718847 else 95409848402717) else (if Nat.blt j 495 then 672379381596983 else 146562776917536))))
def certLinkPart31 (j : Nat) : Nat :=
  (if Nat.blt j 504 then (if Nat.blt j 500 then (if Nat.blt j 498 then (if Nat.blt j 497 then 710338169472563 else 150437038876972) else (if Nat.blt j 499 then 152911275682099 else 715861648533823)) else (if Nat.blt j 502 then (if Nat.blt j 501 then 155685891738680 else 158160128527423) else (if Nat.blt j 503 then 718662034394948 else 141013377089544))) else (if Nat.blt j 508 then (if Nat.blt j 506 then (if Nat.blt j 505 then 704239819046978 else 95710829635104) else (if Nat.blt j 507 then 141968134925368 else 142387783438928)) else (if Nat.blt j 510 then (if Nat.blt j 509 then 1152129228878 else 143041473144385) else (if Nat.blt j 511 then 143643574873934 else 1427007176734))))
def certLinkPart32 (j : Nat) : Nat :=
  (if Nat.blt j 520 then (if Nat.blt j 516 then (if Nat.blt j 514 then (if Nat.blt j 513 then 110279428654635 else 144664584922691) else (if Nat.blt j 515 then 145489572006189 else 145790270056771)) else (if Nat.blt j 518 then (if Nat.blt j 517 then 708766379183171 else 144338084538668) else (if Nat.blt j 519 then 144965615274284 else 2002952253252))) else (if Nat.blt j 524 then (if Nat.blt j 522 then (if Nat.blt j 521 then 146091303627832 else 146811545256724) else (if Nat.blt j 523 then 2500346440760 else 147989276599069)) else (if Nat.blt j 526 then (if Nat.blt j 525 then 711386275741751 else 705914353025843) else (if Nat.blt j 527 then 69047270065696 else 673504663062071))))
def certLinkPart33 (j : Nat) : Nat :=
  (if Nat.blt j 536 then (if Nat.blt j 532 then (if Nat.blt j 530 then (if Nat.blt j 529 then 147963338934572 else 148813927106879) else (if Nat.blt j 531 then 149638778973241 else 711790036274243)) else (if Nat.blt j 534 then (if Nat.blt j 533 then 3102464012101 else 144965617289525) else (if Nat.blt j 535 then 149939862884164 else 150635312065596))) else (if Nat.blt j 540 then (if Nat.blt j 538 then (if Nat.blt j 537 then 141589557313614 else 147138638121260) else (if Nat.blt j 539 then 713963491077182 else 714290109927236)) else (if Nat.blt j 542 then (if Nat.blt j 541 then 69570853438228 else 152087413719849) else (if Nat.blt j 543 then 152413831212088 else 153109045539408))))
def certLinkPart34 (j : Nat) : Nat :=
  (if Nat.blt j 552 then (if Nat.blt j 548 then (if Nat.blt j 546 then (if Nat.blt j 545 then 153486834673184 else 154207013696080) else (if Nat.blt j 547 then 154758380142643 else 706464108806963)) else (if Nat.blt j 550 then (if Nat.blt j 549 then 69871903811104 else 675428808009271) else (if Nat.blt j 551 then 148813910264108 else 715612389428281))) else (if Nat.blt j 556 then (if Nat.blt j 554 then (if Nat.blt j 553 then 155162291596355 else 3927081135941) else (if Nat.blt j 555 then 146065128941877 else 155856247443268)) else (if Nat.blt j 558 then (if Nat.blt j 557 then 4175786606642 else 111104397149737) else (if Nat.blt j 559 then 153487136779320 else 718413278687054))))
def certLinkPart35 (j : Nat) : Nat :=
  (if Nat.blt j 568 then (if Nat.blt j 564 then (if Nat.blt j 562 then (if Nat.blt j 561 then 70670365098772 else 149612371862325) else (if Nat.blt j 563 then 157335796821836 else 70945243013908)) else (if Nat.blt j 566 then (if Nat.blt j 565 then 149887249777461 else 143213038391108) else (if Nat.blt j 567 then 158332144918589 else 71220120929044))) else (if Nat.blt j 572 then (if Nat.blt j 570 then (if Nat.blt j 569 then 674303459894069 else 146287663178573) else (if Nat.blt j 571 then 152361318500652 else 158684332509501)) else (if Nat.blt j 574 then (if Nat.blt j 573 then 157610137824312 else 159036754833220) else (if Nat.blt j 575 then 159430868455240 else 38234772103956))))
def certLinkPart36 (j : Nat) : Nat :=
  (if Nat.blt j 584 then (if Nat.blt j 580 then (if Nat.blt j 578 then (if Nat.blt j 577 then 112727962706743 else 160856947245903) else (if Nat.blt j 579 then 724632324376130 else 165856374623288)) else (if Nat.blt j 582 then (if Nat.blt j 581 then 166681343921215 else 729631716772939) else (if Nat.blt j 583 then 168081570402116 else 169731173429067))) else (if Nat.blt j 588 then (if Nat.blt j 586 then (if Nat.blt j 585 then 731057713058384 else 159981161193490) else (if Nat.blt j 587 then 5524020576334 else 160358780928821)) else (if Nat.blt j 590 then (if Nat.blt j 589 then 723635959041860 else 161484466898480) else (if Nat.blt j 591 then 5798898528848 else 38785739096885))))
def certLinkPart37 (j : Nat) : Nat :=
  (if Nat.blt j 600 then (if Nat.blt j 596 then (if Nat.blt j 594 then (if Nat.blt j 593 then 162781345719868 else 163356435163436) else (if Nat.blt j 595 then 163932195678525 else 155986908851278)) else (if Nat.blt j 598 then (if Nat.blt j 597 then 164809174339406 else 162204708160276) else (if Nat.blt j 599 then 162532170524972 else 6374810132521))) else (if Nat.blt j 604 then (if Nat.blt j 602 then (if Nat.blt j 601 then 163082123994665 else 165607652337998) else (if Nat.blt j 603 then 140738852246096 else 166354422915900)) else (if Nat.blt j 606 then (if Nat.blt j 605 then 166853310301772 else 160556552822797) else (if Nat.blt j 607 then 39635334137376 else 727681751148866))))
def certLinkPart38 (j : Nat) : Nat :=
  (if Nat.blt j 616 then (if Nat.blt j 612 then (if Nat.blt j 610 then (if Nat.blt j 609 then 167832831348548 else 163907097100300) else (if Nat.blt j 611 then 169482367321664 else 169103604902988)) else (if Nat.blt j 614 then (if Nat.blt j 613 then 164155802599508 else 164431502419532) else (if Nat.blt j 615 then 6872221159240 else 172898778972176))) else (if Nat.blt j 620 then (if Nat.blt j 618 then (if Nat.blt j 617 then 174300110577719 else 737525749474112) else (if Nat.blt j 619 then 176301735398456 else 171275415560980)) else (if Nat.blt j 622 then (if Nat.blt j 621 then 172100787503911 else 172702150060332) else (if Nat.blt j 623 then 171826614225196 else 171026693366604))))
def certLinkPart39 (j : Nat) : Nat :=
  (if Nat.blt j 632 then (if Nat.blt j 628 then (if Nat.blt j 626 then (if Nat.blt j 625 then 173225697673270 else 174102678529586) else (if Nat.blt j 627 then 736726885533248 else 99232367460360)) else (if Nat.blt j 630 then (if Nat.blt j 629 then 175176051296556 else 175647922283284) else (if Nat.blt j 631 then 7723027529757 else 174024463115036))) else (if Nat.blt j 636 then (if Nat.blt j 634 then (if Nat.blt j 633 then 737826397193792 else 176472556019720) else (if Nat.blt j 635 then 175151321613084 else 8246627640920)) else (if Nat.blt j 638 then (if Nat.blt j 637 then 113526826680375 else 177100379365455) else (if Nat.blt j 639 then 179600270388280 else 742825839938627))))
def certLinkPart40 (j : Nat) : Nat :=
  (if Nat.blt j 648 then (if Nat.blt j 644 then (if Nat.blt j 642 then (if Nat.blt j 641 then 181001167966020 else 8521505706576) else (if Nat.blt j 643 then 177649918976041 else 740875891173698)) else (if Nat.blt j 646 then (if Nat.blt j 645 then 178501060725816 else 178801792330830) else (if Nat.blt j 647 then 8822556021328 else 742327657271108))) else (if Nat.blt j 652 then (if Nat.blt j 650 then (if Nat.blt j 649 then 178474686942268 else 9097417189704) else (if Nat.blt j 651 then 179351531375678 else 181224674046544)) else (if Nat.blt j 654 then (if Nat.blt j 653 then 181694867193864 else 677026939002947) else (if Nat.blt j 655 then 746321909867330 else 186472419593272))))
def certLinkPart41 (j : Nat) : Nat :=
  (if Nat.blt j 664 then (if Nat.blt j 660 then (if Nat.blt j 658 then (if Nat.blt j 657 then 187048129776715 else 187872981634885) else (if Nat.blt j 659 then 750024238952271 else 114351446250065)) else (if Nat.blt j 662 then (if Nat.blt j 661 then 182021807931470 else 677903078803010) else (if Nat.blt j 663 then 182650301247300 else 745351314362191))) else (if Nat.blt j 668 then (if Nat.blt j 666 then (if Nat.blt j 665 then 182925078508120 else 114625865867272) else (if Nat.blt j 667 then 183697231069249 else 184247559366961)) else (if Nat.blt j 670 then (if Nat.blt j 669 then 184823655427128 else 185399181061956) else (if Nat.blt j 671 then 183672201572944 else 186223495972430))))
def certLinkPart42 (j : Nat) : Nat :=
  (if Nat.blt j 680 then (if Nat.blt j 676 then (if Nat.blt j 674 then (if Nat.blt j 673 then 184195734614608 else 186695388734284) else (if Nat.blt j 675 then 182270795481876 else 186223496029774)) else (if Nat.blt j 678 then (if Nat.blt j 677 then 184497170887248 else 188044411076625) else (if Nat.blt j 679 then 188397001232984 else 188319288991761))) else (if Nat.blt j 684 then (if Nat.blt j 682 then (if Nat.blt j 681 then 184745876209681 else 185296454157132) else (if Nat.blt j 683 then 160830022078280 else 752369257554755)) else (if Nat.blt j 686 then (if Nat.blt j 685 then 190818423309856 else 754044160632383) else (if Nat.blt j 687 then 192270826934084 else 193370674147147))))
def certLinkPart43 (j : Nat) : Nat :=
  (if Nat.blt j 696 then (if Nat.blt j 692 then (if Nat.blt j 690 then (if Nat.blt j 689 then 755246969590352 else 190020364682824) else (if Nat.blt j 691 then 753597651791684 else 191591952761620)) else (if Nat.blt j 694 then (if Nat.blt j 693 then 190569180128800 else 192416553849424) else (if Nat.blt j 695 then 193594180227672 else 193095561391188))) else (if Nat.blt j 700 then (if Nat.blt j 698 then (if Nat.blt j 697 then 194339250937864 else 683624008351799) else (if Nat.blt j 699 then 199039997518668 else 202140259421240)) else (if Nat.blt j 702 then (if Nat.blt j 701 then 203240509287499 else 203841871843920) else (if Nat.blt j 703 then 194666174455862 else 684225273046578))))
def certLinkPart44 (j : Nat) : Nat :=
  (if Nat.blt j 712 then (if Nat.blt j 708 then (if Nat.blt j 706 then (if Nat.blt j 705 then 195870378748984 else 10445634717260) else (if Nat.blt j 707 then 196265076703275 else 197441162414380)) else (if Nat.blt j 710 then (if Nat.blt j 709 then 198266534357311 else 198867896913732) else (if Nat.blt j 711 then 10746685122888 else 198017728229188))) else (if Nat.blt j 716 then (if Nat.blt j 714 then (if Nat.blt j 713 then 11021563070780 else 11270268496952) else (if Nat.blt j 715 then 684173714456641 else 199640722614572)) else (if Nat.blt j 718 then (if Nat.blt j 717 then 200465759004993 else 201093059137348) else (if Nat.blt j 719 then 200216751573308 else 11571318988829))))
def certLinkPart45 (j : Nat) : Nat :=
  (if Nat.blt j 728 then (if Nat.blt j 724 then (if Nat.blt j 722 then (if Nat.blt j 721 then 196866676941597 else 201917692814926) else (if Nat.blt j 723 then 197416835612700 else 199590089081652)) else (if Nat.blt j 726 then (if Nat.blt j 725 then 11846196847436 else 201891520250653) else (if Nat.blt j 727 then 12094902322776 else 43981103833105))) else (if Nat.blt j 732 then (if Nat.blt j 730 then (if Nat.blt j 729 then 101706270539805 else 118749104734261) else (if Nat.blt j 731 then 204236534538305 else 161654670581839)) else (if Nat.blt j 734 then (if Nat.blt j 733 then 205637100643115 else 208411012490784) else (if Nat.blt j 735 then 212559414134334 else 216132994836781))))
def certLinkPart46 (j : Nat) : Nat :=
  (if Nat.blt j 744 then (if Nat.blt j 740 then (if Nat.blt j 738 then (if Nat.blt j 737 then 218332420835639 else 221081401313599) else (if Nat.blt j 739 then 222456193526091 else 224131197267000)) else (if Nat.blt j 742 then (if Nat.blt j 741 then 226355654872143 else 228554913075013) else (if Nat.blt j 743 then 230204314758990 else 231329663341136))) else (if Nat.blt j 748 then (if Nat.blt j 746 then (if Nat.blt j 745 then 205138650007100 else 204863369474644) else (if Nat.blt j 747 then 205989187757628 else 12395952852824)) else (if Nat.blt j 750 then (if Nat.blt j 749 then 116026026140445 else 206786973369153) else (if Nat.blt j 751 then 207363644467517 else 207939170103108))))
def certLinkPart47 (j : Nat) : Nat :=
  (if Nat.blt j 760 then (if Nat.blt j 756 then (if Nat.blt j 754 then (if Nat.blt j 753 then 12644658360912 else 208633305767955) else (if Nat.blt j 755 then 161929531121707 else 209535756550955)) else (if Nat.blt j 758 then (if Nat.blt j 757 then 34085470693677 else 208959827460884) else (if Nat.blt j 759 then 12945708755244 else 162505462588201))) else (if Nat.blt j 764 then (if Nat.blt j 762 then (if Nat.blt j 761 then 41232256860168 else 116275139289117) else (if Nat.blt j 763 then 162754167898177 else 210910717135148)) else (if Nat.blt j 766 then (if Nat.blt j 765 then 211486813194561 else 212062338830148) else (if Nat.blt j 767 then 41507107148368 else 213032565260341))))
def certLinkPart48 (j : Nat) : Nat :=
  (if Nat.blt j 776 then (if Nat.blt j 772 then (if Nat.blt j 770 then (if Nat.blt j 769 then 41808185139988 else 116575782937385) else (if Nat.blt j 771 then 163055213740865 else 209536293931308)) else (if Nat.blt j 774 then (if Nat.blt j 773 then 213410220329278 else 213986148691022) else (if Nat.blt j 775 then 214562076979022 else 215231957680192))) else (if Nat.blt j 780 then (if Nat.blt j 778 then (if Nat.blt j 777 then 215609377777992 else 13744170216520) else (if Nat.blt j 779 then 74218009206801 else 163303924064297)) else (if Nat.blt j 782 then (if Nat.blt j 781 then 215609243765070 else 217285019217732) else (if Nat.blt j 783 then 42331741024848 else 14019048188220))))
def certLinkPart49 (j : Nat) : Nat :=
  (if Nat.blt j 792 then (if Nat.blt j 788 then (if Nat.blt j 786 then (if Nat.blt j 785 then 218529313972253 else 189968186762004) else (if Nat.blt j 787 then 218881605903904 else 215884121745742)) else (if Nat.blt j 790 then (if Nat.blt j 789 then 219458272701506 else 220033798369092) else (if Nat.blt j 791 then 210885316719184 else 211159791987788))) else (if Nat.blt j 796 then (if Nat.blt j 794 then (if Nat.blt j 793 then 221631056472380 else 222233157232972) else (if Nat.blt j 795 then 219431915672152 else 223202544799572)) else (if Nat.blt j 798 then (if Nat.blt j 797 then 42632818885396 else 55278412366633) else (if Nat.blt j 799 then 213410218935840 else 167531782597693))))
def certLinkPart50 (j : Nat) : Nat :=
  (if Nat.blt j 808 then (if Nat.blt j 804 then (if Nat.blt j 802 then (if Nat.blt j 801 then 223907926093646 else 42881524342792) else (if Nat.blt j 803 then 55527117824029 else 117375470370881)) else (if Nat.blt j 806 then (if Nat.blt j 805 then 205911508034324 else 207310561870666) else (if Nat.blt j 807 then 213658925803058 else 222180711598385))) else (if Nat.blt j 812 then (if Nat.blt j 810 then (if Nat.blt j 809 then 224955092838729 else 225531021126717) else (if Nat.blt j 811 then 206290238747216 else 226775655710738)) else (if Nat.blt j 814 then (if Nat.blt j 813 then 227601530961970 else 43182574715668) else (if Nat.blt j 815 then 117950575166249 else 207611610195488))))
def certLinkPart51 (j : Nat) : Nat :=
  (if Nat.blt j 824 then (if Nat.blt j 820 then (if Nat.blt j 818 then (if Nat.blt j 817 then 216983800990776 else 224981599137604) else (if Nat.blt j 819 then 227326585975376 else 225231044102472)) else (if Nat.blt j 822 then (if Nat.blt j 821 then 15118560137816 else 75592398782481) else (if Nat.blt j 823 then 681149637967925 else 164403430932557))) else (if Nat.blt j 828 then (if Nat.blt j 826 then (if Nat.blt j 825 then 229302203221536 else 217232506448172) else (if Nat.blt j 827 then 229602834434365 else 786556829150264)) else (if Nat.blt j 830 then (if Nat.blt j 829 then 211984425980496 else 230624617566024) else (if Nat.blt j 831 then 15419610562633 else 76168327062301))))
def certLinkPart52 (j : Nat) : Nat :=
  (if Nat.blt j 840 then (if Nat.blt j 836 then (if Nat.blt j 834 then (if Nat.blt j 833 then 57202961670977 else 208161366271520) else (if Nat.blt j 835 then 214509732006218 else 220282738633789)) else (if Nat.blt j 838 then (if Nat.blt j 837 then 228031094705988 else 225531692400712) else (if Nat.blt j 839 then 231997580882520 else 58850682544916))) else (if Nat.blt j 844 then (if Nat.blt j 842 then (if Nat.blt j 841 then 122898042766123 else 143813779120963) else (if Nat.blt j 843 then 206486698886699 else 232625518011971)) else (if Nat.blt j 846 then (if Nat.blt j 845 then 235374650231085 else 235950226213187) else (if Nat.blt j 847 then 798926335347779 else 232350621468192))))
def certLinkPart53 (j : Nat) : Nat :=
  (if Nat.blt j 856 then (if Nat.blt j 852 then (if Nat.blt j 850 then (if Nat.blt j 849 then 232823034325292 else 796048673603639) else (if Nat.blt j 851 then 15995538875166 else 123198689175083)) else (if Nat.blt j 854 then (if Nat.blt j 853 then 144664585307715 else 769737703164215) else (if Nat.blt j 855 then 234026433129528 else 16296606052164))) else (if Nat.blt j 860 then (if Nat.blt j 858 then (if Nat.blt j 857 then 233777355942968 else 234747954110506) else (if Nat.blt j 859 then 145214344446030 else 798127874043716)) else (if Nat.blt j 862 then (if Nat.blt j 861 then 235727673763360 else 59426610841120) else (if Nat.blt j 863 then 687798314001975 else 190569548761388))))
def certLinkPart54 (j : Nat) : Nat :=
  (if Nat.blt j 872 then (if Nat.blt j 868 then (if Nat.blt j 866 then (if Nat.blt j 865 then 233476324239683 else 798625654041657) else (if Nat.blt j 867 then 16846345170756 else 233777355975736)) else (if Nat.blt j 870 then (if Nat.blt j 869 then 123722606822164 else 124273187898177) else (if Nat.blt j 871 then 207311264187936 else 207861843904065))) else (if Nat.blt j 876 then (if Nat.blt j 874 then (if Nat.blt j 873 then 236749643737388 else 17343756096080) else (if Nat.blt j 875 then 237599472952119 else 17644806483001)) else (if Nat.blt j 878 then (if Nat.blt j 877 then 59649143873544 else 91535725846557) else (if Nat.blt j 879 then 238895648383764 else 59923994840120))))
def certLinkPart55 (j : Nat) : Nat :=
  (if Nat.blt j 888 then (if Nat.blt j 884 then (if Nat.blt j 882 then (if Nat.blt j 881 then 60500289438484 else 18142217406764) else (if Nat.blt j 883 then 60474517053457 else 239523622340908)) else (if Nat.blt j 886 then (if Nat.blt j 885 then 239471576671776 else 240924553465668) else (if Nat.blt j 887 then 240675495694928 else 18417095388244))) else (if Nat.blt j 892 then (if Nat.blt j 890 then (if Nat.blt j 889 then 241618655092755 else 103905697054761) else (if Nat.blt j 891 then 242743939105556 else 243921667416887)) else (if Nat.blt j 894 then (if Nat.blt j 893 then 61023506607161 else 61599801090836) else (if Nat.blt j 895 then 242246430361900 else 18691973336120))))
def certLinkPart56 (j : Nat) : Nat :=
  (if Nat.blt j 904 then (if Nat.blt j 900 then (if Nat.blt j 898 then (if Nat.blt j 897 then 61574028714001 else 243345942022444) else (if Nat.blt j 899 then 244092964359224 else 242469460026132)) else (if Nat.blt j 902 then (if Nat.blt j 901 then 147936930030389 else 244642686617129) else (if Nat.blt j 903 then 104180170145800 else 245269899313231))) else (if Nat.blt j 908 then (if Nat.blt j 906 then (if Nat.blt j 905 then 246095694252333 else 19542779630160) else (if Nat.blt j 907 then 19817657512528 else 246841407941688)) else (if Nat.blt j 910 then (if Nat.blt j 909 then 247941724930091 else 20092552265795) else (if Nat.blt j 911 then 81940763656991 else 125646821557035))))
def certLinkPart57 (j : Nat) : Nat :=
  (if Nat.blt j 920 then (if Nat.blt j 916 then (if Nat.blt j 914 then (if Nat.blt j 913 then 148211825713987 else 175424957777441) else (if Nat.blt j 915 then 201263884101163 else 764214241175095)) else (if Nat.blt j 918 then (if Nat.blt j 917 then 232625518192195 else 243895731226925) else (if Nat.blt j 919 then 806846087530807 else 249694121855299))) else (if Nat.blt j 924 then (if Nat.blt j 922 then (if Nat.blt j 921 then 251618485480505 else 812670231219267) else (if Nat.blt j 923 then 165254259683141 else 213109906663724)) else (if Nat.blt j 926 then (if Nat.blt j 925 then 232926568573262 else 810222502309700) else (if Nat.blt j 927 then 810772258139972 else 212808822392352))))
def certLinkPart58 (j : Nat) : Nat :=
  (if Nat.blt j 936 then (if Nat.blt j 932 then (if Nat.blt j 930 then (if Nat.blt j 929 then 233175257245249 else 248595331738680) else (if Nat.blt j 931 then 249170857373508 else 249865333469776)) else (if Nat.blt j 934 then (if Nat.blt j 933 then 247142458441791 else 812292240352055) else (if Nat.blt j 935 then 62450267932192 else 93786753820213))) else (if Nat.blt j 940 then (if Nat.blt j 938 then (if Nat.blt j 937 then 148787754026563 else 179299555166509) else (if Nat.blt j 939 then 777434301188415 else 808521258642488)) else (if Nat.blt j 942 then (if Nat.blt j 941 then 250819822874436 else 82542863149356) else (if Nat.blt j 943 then 233777356065848 else 20943341675329))))
def certLinkPart59 (j : Nat) : Nat :=
  (if Nat.blt j 952 then (if Nat.blt j 948 then (if Nat.blt j 946 then (if Nat.blt j 945 then 125947804493365 else 213384750688556) else (if Nat.blt j 947 then 813795915222862 else 21192047231029)) else (if Nat.blt j 950 then (if Nat.blt j 949 then 252365469238057 else 252940996838944) else (if Nat.blt j 951 then 252168677576524 else 253268189178956))) else (if Nat.blt j 956 then (if Nat.blt j 954 then (if Nat.blt j 953 then 21466925146165 else 252640347153193) else (if Nat.blt j 955 then 253215874754080 else 248491413827396)) else (if Nat.blt j 958 then (if Nat.blt j 957 then 249041991565377 else 83590029894420) else (if Nat.blt j 959 then 689146867311413 else 150135954318157))))
def certLinkPart60 (j : Nat) : Nat :=
  (if Nat.blt j 968 then (if Nat.blt j 964 then (if Nat.blt j 962 then (if Nat.blt j 961 then 776583814129205 else 233999890998861) else (if Nat.blt j 963 then 253542530174008 else 254419391369028)) else (if Nat.blt j 966 then (if Nat.blt j 965 then 254812833935176 else 818314153828418) else (if Nat.blt j 967 then 165804029273632 else 179548260935207))) else (if Nat.blt j 972 then (if Nat.blt j 970 then (if Nat.blt j 969 then 202088920679985 else 765039277614659) else (if Nat.blt j 971 then 234274785699407 else 239772495522093)) else (if Nat.blt j 974 then (if Nat.blt j 973 then 245820413651263 else 808770786502987) else (if Nat.blt j 975 then 819791488404542 else 259066160312132))))
def certLinkPart61 (j : Nat) : Nat :=
  (if Nat.blt j 984 then (if Nat.blt j 980 then (if Nat.blt j 978 then (if Nat.blt j 977 then 260440885423947 else 822042302968400) else (if Nat.blt j 979 then 215283159532308 else 234549663622734)) else (if Nat.blt j 982 then (if Nat.blt j 981 then 818193961848644 else 214982075908884) else (if Nat.blt j 983 then 234798352294721 else 256017035447352))) else (if Nat.blt j 988 then (if Nat.blt j 986 then (if Nat.blt j 985 then 256618397994830 else 257064165484064) else (if Nat.blt j 987 then 257391423784513 else 257992787570510)) else (if Nat.blt j 990 then (if Nat.blt j 989 then 255113884434493 else 151261659046734) else (if Nat.blt j 991 then 235125574248765 else 258817438076746))))
def certLinkPart62 (j : Nat) : Nat :=
  (if Nat.blt j 1000 then (if Nat.blt j 996 then (if Nat.blt j 994 then (if Nat.blt j 993 then 255664780812348 else 260192079315008) else (if Nat.blt j 995 then 259761777290316 else 818863842549824)) else (if Nat.blt j 998 then (if Nat.blt j 997 then 257665698922584 else 260690178026568) else (if Nat.blt j 999 then 21990508744520 else 83838736564243))) else (if Nat.blt j 1004 then (if Nat.blt j 1002 then (if Nat.blt j 1001 then 693244739895337 else 166052734755604) else (if Nat.blt j 1003 then 186394709803817 else 765563263664961)) else (if Nat.blt j 1006 then (if Nat.blt j 1005 then 263412984881999 else 264813027839032) else (if Nat.blt j 1007 then 266239125008206 else 62947652612689))))
def certLinkPart63 (j : Nat) : Nat :=
  (if Nat.blt j 1016 then (if Nat.blt j 1012 then (if Nat.blt j 1010 then (if Nat.blt j 1009 then 63524349215508 else 261513854214977) else (if Nat.blt j 1011 then 261815254355022 else 22265386709584)) else (if Nat.blt j 1014 then (if Nat.blt j 1013 then 84113614487569 else 166327576485941) else (if Nat.blt j 1015 then 257089634362150 else 262613364885809))) else (if Nat.blt j 1020 then (if Nat.blt j 1018 then (if Nat.blt j 1017 then 262914768694350 else 22540264649296) else (if Nat.blt j 1019 then 693519142780957 else 152033944109133)) else (if Nat.blt j 1022 then (if Nat.blt j 1021 then 784529503716149 else 257364530094925) else (if Nat.blt j 1023 then 263962557409597 else 264589857533764))))
def certLinkPart64 (j : Nat) : Nat :=
  (if Nat.blt j 1032 then (if Nat.blt j 1028 then (if Nat.blt j 1026 then (if Nat.blt j 1025 then 263688182827316 else 265139898543180) else (if Nat.blt j 1027 then 84938247004168 else 694068903870505)) else (if Nat.blt j 1030 then (if Nat.blt j 1029 then 262810429113108 else 217181923377985) else (if Nat.blt j 1031 then 265087436008504 else 265964247109444))) else (if Nat.blt j 1036 then (if Nat.blt j 1034 then (if Nat.blt j 1033 then 85239297377044 else 152609859511093) else (if Nat.blt j 1035 then 217482555532853 else 264263708266308)) else (if Nat.blt j 1038 then (if Nat.blt j 1037 then 152858565071448 else 179796966097685) else (if Nat.blt j 1039 then 766113019527991 else 235348125098831))))
def certLinkPart65 (j : Nat) : Nat :=
  (if Nat.blt j 1048 then (if Nat.blt j 1044 then (if Nat.blt j 1042 then (if Nat.blt j 1041 then 267011430016591 else 268163270421583) else (if Nat.blt j 1043 then 153434493432401 else 267811217314384)) else (if Nat.blt j 1046 then (if Nat.blt j 1045 then 153709371326537 else 267312463292716) else (if Nat.blt j 1047 then 269381262786632 else 271856371957811))) else (if Nat.blt j 1052 then (if Nat.blt j 1050 then (if Nat.blt j 1049 then 63798485099284 else 94035459367721) else (if Nat.blt j 1051 then 701791317517111 else 167178418914848)) else (if Nat.blt j 1054 then (if Nat.blt j 1053 then 186970232981035 else 766413263799863) else (if Nat.blt j 1055 then 235924053608003 else 809320122763575))))
def certLinkPart66 (j : Nat) : Nat :=
  (if Nat.blt j 1064 then (if Nat.blt j 1060 then (if Nat.blt j 1058 then (if Nat.blt j 1057 then 258215353879608 else 831061264763967) else (if Nat.blt j 1059 then 273359811907396 else 269932729901086)) else (if Nat.blt j 1062 then (if Nat.blt j 1061 then 64099468363296 else 270362293153604) else (if Nat.blt j 1063 then 270755752591368 else 271307119476778))) else (if Nat.blt j 1068 then (if Nat.blt j 1066 then (if Nat.blt j 1065 then 86090103580192 else 154560172656193) else (if Nat.blt j 1067 then 271736682942276 else 272405423177758)) else (if Nat.blt j 1070 then (if Nat.blt j 1069 then 86364981495328 else 154835068339789) else (if Nat.blt j 1071 then 250270049691981 else 833156252704783))))
def certLinkPart67 (j : Nat) : Nat :=
  (if Nat.blt j 1080 then (if Nat.blt j 1076 then (if Nat.blt j 1074 then (if Nat.blt j 1073 then 270232085823551 else 24516755161919) else (if Nat.blt j 1075 then 86639860606507 else 106706418460215)) else (if Nat.blt j 1078 then (if Nat.blt j 1077 then 167754347219244 else 187271283353911) else (if Nat.blt j 1079 then 236225086048579 else 250544911117379))) else (if Nat.blt j 1084 then (if Nat.blt j 1082 then (if Nat.blt j 1081 then 273503994883909 else 24791633133630) else (if Nat.blt j 1083 then 695220352550453 else 786780467407148)) else (if Nat.blt j 1086 then (if Nat.blt j 1085 then 830262719156036 else 25040338599986) else (if Nat.blt j 1087 then 87163443970847 else 131419593548599))))
def certLinkPart68 (j : Nat) : Nat :=
  (if Nat.blt j 1096 then (if Nat.blt j 1092 then (if Nat.blt j 1090 then (if Nat.blt j 1089 then 155633529619279 else 187519988426273) else (if Nat.blt j 1091 then 222979708905015 else 794176486417995)) else (if Nat.blt j 1094 then (if Nat.blt j 1093 then 259039987641400 else 829412249005121) else (if Nat.blt j 1095 then 275834031713359 else 276684536042064))) else (if Nat.blt j 1100 then (if Nat.blt j 1098 then (if Nat.blt j 1097 then 274878921760786 else 25315216531534) else (if Nat.blt j 1099 then 107229934510889 else 223254585738784)) else (if Nat.blt j 1102 then (if Nat.blt j 1101 then 275559136439352 else 275429365420624) else (if Nat.blt j 1103 then 87988076520212 else 131694891672385))))
def certLinkPart69 (j : Nat) : Nat :=
  (if Nat.blt j 1112 then (if Nat.blt j 1108 then (if Nat.blt j 1106 then (if Nat.blt j 1105 then 788403562423840 else 251343371871821) else (if Nat.blt j 1107 then 276082971954237 else 273660828823364)) else (if Nat.blt j 1110 then (if Nat.blt j 1109 then 276409876340748 else 65421580156936) else (if Nat.blt j 1111 then 107753584992285 else 156706856116277))) else (if Nat.blt j 1116 then (if Nat.blt j 1114 then (if Nat.blt j 1113 then 187768693891861 else 279303507387179) else (if Nat.blt j 1115 then 259288693106988 else 156981734158156)) else (if Nat.blt j 1118 then (if Nat.blt j 1117 then 252416706356033 else 278282079455549) else (if Nat.blt j 1119 then 278032971394884 else 67097762169620))))
def certLinkPart70 (j : Nat) : Nat :=
  (if Nat.blt j 1128 then (if Nat.blt j 1124 then (if Nat.blt j 1122 then (if Nat.blt j 1121 then 277980525029676 else 278857336663096) else (if Nat.blt j 1123 then 26113677897548 else 88511661072401)) else (if Nat.blt j 1126 then (if Nat.blt j 1125 then 168801477730369 else 279630195132716) else (if Nat.blt j 1127 then 281606115781708 else 26388555845452))) else (if Nat.blt j 1132 then (if Nat.blt j 1130 then (if Nat.blt j 1129 then 89336294801425 else 169076355661877) else (if Nat.blt j 1131 then 253241346458430 else 280755309594929)) else (if Nat.blt j 1134 then (if Nat.blt j 1133 then 281331237899326 else 26663433776972) else (if Nat.blt j 1135 then 89611172749331 else 278178223431723))))
def certLinkPart71 (j : Nat) : Nat :=
  (if Nat.blt j 1144 then (if Nat.blt j 1140 then (if Nat.blt j 1138 then (if Nat.blt j 1137 then 157531489976387 else 188593327637269) else (if Nat.blt j 1139 then 280128141116203 else 282877392618303)) else (if Nat.blt j 1142 then (if Nat.blt j 1141 then 260113326885164 else 283753565964607) else (if Nat.blt j 1143 then 284629806427972 else 280953146599752))) else (if Nat.blt j 1148 then (if Nat.blt j 1146 then (if Nat.blt j 1145 then 283504759768640 else 284225945266492) else (if Nat.blt j 1147 then 89912221909780 else 157832540242753)) else (if Nat.blt j 1150 then (if Nat.blt j 1149 then 253817274754625 else 27213189709888) else (if Nat.blt j 1151 then 90160928579603 else 108578218901535))))
def certLinkPart72 (j : Nat) : Nat :=
  (if Nat.blt j 1160 then (if Nat.blt j 1156 then (if Nat.blt j 1154 then (if Nat.blt j 1153 then 133867390124085 else 696817762975809) else (if Nat.blt j 1155 then 285325922279501 else 169626147742484)) else (if Nat.blt j 1158 then (if Nat.blt j 1157 then 188868205888287 else 224053048107819) else (if Nat.blt j 1159 then 787003405157175 else 285901333119811))) else (if Nat.blt j 1164 then (if Nat.blt j 1162 then (if Nat.blt j 1161 then 286451206464333 else 240846035977760) else (if Nat.blt j 1163 then 254065980368463 else 265336141539629)) else (if Nat.blt j 1166 then (if Nat.blt j 1165 then 828286497827127 else 287052318484803) else (if Nat.blt j 1167 then 288701771090251 else 281854955318328))))
def certLinkPart73 (j : Nat) : Nat :=
  (if Nat.blt j 1176 then (if Nat.blt j 1172 then (if Nat.blt j 1170 then (if Nat.blt j 1169 then 289054008373060 else 285678281945681) else (if Nat.blt j 1171 then 282404711320636 else 787304421918272)) else (if Nat.blt j 1174 then (if Nat.blt j 1173 then 282705761805912 else 282954467255112) else (if Nat.blt j 1175 then 90710683189256 else 158631001759785))) else (if Nat.blt j 1180 then (if Nat.blt j 1178 then (if Nat.blt j 1177 then 193541603246889 else 787553563583297) else (if Nat.blt j 1179 then 287875961431584 else 267836382940216)) else (if Nat.blt j 1182 then (if Nat.blt j 1181 then 276108574051406 else 288452981396048) else (if Nat.blt j 1183 then 283504222981960 else 283779101043016))))
def certLinkPart74 (j : Nat) : Nat :=
  (if Nat.blt j 1188 then (if Nat.blt j 1186 then (if Nat.blt j 1185 then 289447451262994 else 27789118128178) else (if Nat.blt j 1187 then 133618616329001 else 158932064322381)) else (if Nat.blt j 1190 then (if Nat.blt j 1189 then 788678845048385 else 254367029250348) else (if Nat.blt j 1191 then 828862426049597 else (if Nat.blt j 1192 then 284080150966084 else 284629923557968))))
def certLinkWord (j : Nat) : Nat :=
  if Nat.blt j 1193 then (if Nat.blt j 592 then (if Nat.blt j 288 then (if Nat.blt j 144 then (if Nat.blt j 64 then (if Nat.blt j 32 then (if Nat.blt j 16 then certLinkPart0 j else certLinkPart1 j) else (if Nat.blt j 48 then certLinkPart2 j else certLinkPart3 j)) else (if Nat.blt j 96 then (if Nat.blt j 80 then certLinkPart4 j else certLinkPart5 j) else (if Nat.blt j 112 then certLinkPart6 j else (if Nat.blt j 128 then certLinkPart7 j else certLinkPart8 j)))) else (if Nat.blt j 208 then (if Nat.blt j 176 then (if Nat.blt j 160 then certLinkPart9 j else certLinkPart10 j) else (if Nat.blt j 192 then certLinkPart11 j else certLinkPart12 j)) else (if Nat.blt j 240 then (if Nat.blt j 224 then certLinkPart13 j else certLinkPart14 j) else (if Nat.blt j 256 then certLinkPart15 j else (if Nat.blt j 272 then certLinkPart16 j else certLinkPart17 j))))) else (if Nat.blt j 432 then (if Nat.blt j 352 then (if Nat.blt j 320 then (if Nat.blt j 304 then certLinkPart18 j else certLinkPart19 j) else (if Nat.blt j 336 then certLinkPart20 j else certLinkPart21 j)) else (if Nat.blt j 384 then (if Nat.blt j 368 then certLinkPart22 j else certLinkPart23 j) else (if Nat.blt j 400 then certLinkPart24 j else (if Nat.blt j 416 then certLinkPart25 j else certLinkPart26 j)))) else (if Nat.blt j 512 then (if Nat.blt j 464 then (if Nat.blt j 448 then certLinkPart27 j else certLinkPart28 j) else (if Nat.blt j 480 then certLinkPart29 j else (if Nat.blt j 496 then certLinkPart30 j else certLinkPart31 j))) else (if Nat.blt j 544 then (if Nat.blt j 528 then certLinkPart32 j else certLinkPart33 j) else (if Nat.blt j 560 then certLinkPart34 j else (if Nat.blt j 576 then certLinkPart35 j else certLinkPart36 j)))))) else (if Nat.blt j 896 then (if Nat.blt j 736 then (if Nat.blt j 656 then (if Nat.blt j 624 then (if Nat.blt j 608 then certLinkPart37 j else certLinkPart38 j) else (if Nat.blt j 640 then certLinkPart39 j else certLinkPart40 j)) else (if Nat.blt j 688 then (if Nat.blt j 672 then certLinkPart41 j else certLinkPart42 j) else (if Nat.blt j 704 then certLinkPart43 j else (if Nat.blt j 720 then certLinkPart44 j else certLinkPart45 j)))) else (if Nat.blt j 816 then (if Nat.blt j 768 then (if Nat.blt j 752 then certLinkPart46 j else certLinkPart47 j) else (if Nat.blt j 784 then certLinkPart48 j else (if Nat.blt j 800 then certLinkPart49 j else certLinkPart50 j))) else (if Nat.blt j 848 then (if Nat.blt j 832 then certLinkPart51 j else certLinkPart52 j) else (if Nat.blt j 864 then certLinkPart53 j else (if Nat.blt j 880 then certLinkPart54 j else certLinkPart55 j))))) else (if Nat.blt j 1040 then (if Nat.blt j 960 then (if Nat.blt j 928 then (if Nat.blt j 912 then certLinkPart56 j else certLinkPart57 j) else (if Nat.blt j 944 then certLinkPart58 j else certLinkPart59 j)) else (if Nat.blt j 992 then (if Nat.blt j 976 then certLinkPart60 j else certLinkPart61 j) else (if Nat.blt j 1008 then certLinkPart62 j else (if Nat.blt j 1024 then certLinkPart63 j else certLinkPart64 j)))) else (if Nat.blt j 1120 then (if Nat.blt j 1072 then (if Nat.blt j 1056 then certLinkPart65 j else certLinkPart66 j) else (if Nat.blt j 1088 then certLinkPart67 j else (if Nat.blt j 1104 then certLinkPart68 j else certLinkPart69 j))) else (if Nat.blt j 1152 then (if Nat.blt j 1136 then certLinkPart70 j else certLinkPart71 j) else (if Nat.blt j 1168 then certLinkPart72 j else (if Nat.blt j 1184 then certLinkPart73 j else certLinkPart74 j))))))) else 0
def certLinkField (i : Nat) : Nat := unpack (certLinkWord (i / 2)) 25 (i % 2)

def certNodePart0 (j : Nat) : Nat :=
  (if Nat.blt j 8 then (if Nat.blt j 4 then (if Nat.blt j 2 then (if Nat.blt j 1 then 274894813184 else 1340081741826) else (if Nat.blt j 3 then 53876120197123 else 107477367087110)) else (if Nat.blt j 6 then (if Nat.blt j 5 then 54528958347267 else 107477450973187) else (if Nat.blt j 7 then 107477316769795 else 107511679688718))) else (if Nat.blt j 12 then (if Nat.blt j 10 then (if Nat.blt j 9 then 134553027082243 else 27109873555459) else (if Nat.blt j 11 then 55044636512276 else 107477600428054)) else (if Nat.blt j 14 then (if Nat.blt j 13 then 27316033560596 else 80677120376858) else (if Nat.blt j 15 then 962565619738 else 80883345848322))))
def certNodePart1 (j : Nat) : Nat :=
  (if Nat.blt j 24 then (if Nat.blt j 20 then (if Nat.blt j 18 then (if Nat.blt j 17 then 134278384042015 else 28656610654210) else (if Nat.blt j 19 then 28140667281443 else 80677321728038)) else (if Nat.blt j 22 then (if Nat.blt j 21 then 29068984197159 else 161079097409574) else (if Nat.blt j 23 then 53876826421250 else 80677457485869))) else (if Nat.blt j 28 then (if Nat.blt j 26 then (if Nat.blt j 25 then 80677423935533 else 81261541034029) else (if Nat.blt j 27 then 108233937240109 else 134622217904173)) else (if Nat.blt j 30 then (if Nat.blt j 29 then 53876112916525 else 107478256279610) else (if Nat.blt j 31 then 134278887358522 else 53910469482554))))
def certNodePart2 (j : Nat) : Nat :=
  (if Nat.blt j 40 then (if Nat.blt j 36 then (if Nat.blt j 34 then (if Nat.blt j 33 then 54116627890240 else 54528939976770) else (if Nat.blt j 35 then 107478404098116 else 80677860128770)) else (if Nat.blt j 38 then (if Nat.blt j 37 then 80676708843591 else 134279122239562) else (if Nat.blt j 39 then 107719027705930 else 107856468271182))) else (if Nat.blt j 44 then (if Nat.blt j 42 then (if Nat.blt j 41 then 27798392117250 else 134622818758737) else (if Nat.blt j 43 then 107477304770641 else 1753789552726)) else (if Nat.blt j 46 then (if Nat.blt j 45 then 134279300511830 else 107511662913622) else (if Nat.blt j 47 then 134622998532188 else 28210945456130))))
def certNodePart3 (j : Nat) : Nat :=
  (if Nat.blt j 56 then (if Nat.blt j 52 then (if Nat.blt j 50 then (if Nat.blt j 49 then 134554335731808 else 107855260295266) else (if Nat.blt j 51 then 161080136058980 else 1376117626881)) else (if Nat.blt j 54 then (if Nat.blt j 53 then 276639625320 else 2200818493545) else (if Nat.blt j 55 then 53877833044073 else 80678430517353))) else (if Nat.blt j 60 then (if Nat.blt j 58 then (if Nat.blt j 57 then 107479028076649 else 134279625576553) else (if Nat.blt j 59 then 80678630236264 else 27111584809077)) else (if Nat.blt j 62 then (if Nat.blt j 61 then 28142372206696 else 28279811235962) else (if Nat.blt j 63 then 81228505145468 else 80678418530428))))
def certNodePart4 (j : Nat) : Nat :=
  (if Nat.blt j 72 then (if Nat.blt j 68 then (if Nat.blt j 66 then (if Nat.blt j 65 then 80918935093376 else 107479006527618) else (if Nat.blt j 67 then 107513374187652 else 1788977739880)) else (if Nat.blt j 70 then (if Nat.blt j 69 then 134555005223048 else 27077208316008) else (if Nat.blt j 71 then 55046652924044 else 107479615266958))) else (if Nat.blt j 76 then (if Nat.blt j 74 then (if Nat.blt j 73 then 28657757855884 else 28074357334162) else (if Nat.blt j 75 then 53878520963220 else 964609306770)) else (if Nat.blt j 78 then (if Nat.blt j 77 then 80850918662290 else 107479711170714) else (if Nat.blt j 79 then 134280313467026 else 161080910966930))))
def certNodePart5 (j : Nat) : Nat :=
  (if Nat.blt j 88 then (if Nat.blt j 84 then (if Nat.blt j 82 then (if Nat.blt j 81 then 81641441204327 else 1720724815975) else (if Nat.blt j 83 then 80679400509603 else 134280598634659)) else (if Nat.blt j 86 then (if Nat.blt j 85 then 54118319196263 else 53878941913191) else (if Nat.blt j 87 then 81229327241387 else 80851338092715))) else (if Nat.blt j 92 then (if Nat.blt j 90 then (if Nat.blt j 89 then 134280732864683 else 54942952953959) else (if Nat.blt j 91 then 54978621391028 else 107617758838966)) else (if Nat.blt j 94 then (if Nat.blt j 93 then 107617809227956 else 55046036930745) else (if Nat.blt j 95 then 81229595607228 else 81229629223100))))
def certNodePart6 (j : Nat) : Nat :=
  (if Nat.blt j 104 then (if Nat.blt j 100 then (if Nat.blt j 98 then (if Nat.blt j 97 then 81229580427452 else 107480521203906) else (if Nat.blt j 99 then 134281118748866 else 81298299939004)) else (if Nat.blt j 102 then (if Nat.blt j 101 then 107480423743688 else 134281018110140) else (if Nat.blt j 103 then 134452810506444 else 81642219270332))) else (if Nat.blt j 108 then (if Nat.blt j 106 then (if Nat.blt j 105 then 2477417201852 else 81642281637991) else (if Nat.blt j 107 then 161219438854355 else 107480873525351)) else (if Nat.blt j 110 then (if Nat.blt j 109 then 80918919913687 else 27766326116570) else (if Nat.blt j 111 then 81331231998170 else 27766393225438))))
def certNodePart7 (j : Nat) : Nat :=
  (if Nat.blt j 120 then (if Nat.blt j 116 then (if Nat.blt j 114 then (if Nat.blt j 113 then 80817882743006 else 134281672376423) else (if Nat.blt j 115 then 1790554798183 else 54567108190437)) else (if Nat.blt j 118 then (if Nat.blt j 117 then 862910554215 else 161082362636521) else (if Nat.blt j 119 then 1240934787175 else 28591320094823))) else (if Nat.blt j 124 then (if Nat.blt j 122 then (if Nat.blt j 121 then 54979597590768 else 107756221227250) else (if Nat.blt j 123 then 161357347578098 else 134657546010870)) else (if Nat.blt j 126 then (if Nat.blt j 125 then 996452507896 else 80680878383354) else (if Nat.blt j 127 then 80921401344252 else 134282142138619))))
def certNodePart8 (j : Nat) : Nat :=
  (if Nat.blt j 136 then (if Nat.blt j 132 then (if Nat.blt j 130 then (if Nat.blt j 129 then 107721997273339 else 107859437838594) else (if Nat.blt j 131 then 54842522974458 else 80681064530182)) else (if Nat.blt j 134 then (if Nat.blt j 133 then 107481662064902 else 134282259599622) else (if Nat.blt j 135 then 80681047814405 else 81265164912901))) else (if Nat.blt j 140 then (if Nat.blt j 138 then (if Nat.blt j 137 then 108237561118981 else 134625841783045) else (if Nat.blt j 139 then 161082835616020 else 80681349742842)) else (if Nat.blt j 142 then (if Nat.blt j 141 then 80921871106328 else 134282611900695) else (if Nat.blt j 143 then 107722467035415 else 107859907600670))))
def certNodePart9 (j : Nat) : Nat :=
  (if Nat.blt j 152 then (if Nat.blt j 148 then (if Nat.blt j 146 then (if Nat.blt j 145 then 53880921602298 else 134282709438753) else (if Nat.blt j 147 then 54533107120417 else 107482197422374)) else (if Nat.blt j 150 then (if Nat.blt j 149 then 161083393995046 else 107482282811642) else (if Nat.blt j 151 then 107516645744940 else 134557825366315))) else (if Nat.blt j 156 then (if Nat.blt j 154 then (if Nat.blt j 153 then 80921384589611 else 54430977837362) else (if Nat.blt j 155 then 134626593632562 else 107481465520434)) else (if Nat.blt j 158 then (if Nat.blt j 157 then 1757581228344 else 134283092162872) else (if Nat.blt j 159 then 107515823663416 else 1723322151230))))
def certNodePart10 (j : Nat) : Nat :=
  (if Nat.blt j 168 then (if Nat.blt j 164 then (if Nat.blt j 162 then (if Nat.blt j 161 then 107721982112062 else 54843563157826) else (if Nat.blt j 163 then 108169881846084 else 134283351712066)) else (if Nat.blt j 166 then (if Nat.blt j 165 then 55290345167098 else 161083978041673) else (if Nat.blt j 167 then 54500131928065 else 107482885255501))) else (if Nat.blt j 172 then (if Nat.blt j 170 then (if Nat.blt j 169 then 80682324431181 else 134283516318033) else (if Nat.blt j 171 then 134283584979277 else 161084216058189)) else (if Nat.blt j 174 then (if Nat.blt j 173 then 82056851388749 else 27081295616001) else (if Nat.blt j 175 then 1689465727324 else 107620542251356))))
def certNodePart11 (j : Nat) : Nat :=
  (if Nat.blt j 184 then (if Nat.blt j 180 then (if Nat.blt j 178 then (if Nat.blt j 177 then 134283704017248 else 27115655389538) else (if Nat.blt j 179 then 2067557089636 else 27321821708644)) else (if Nat.blt j 182 then (if Nat.blt j 181 then 29005659013480 else 81232513268059) else (if Nat.blt j 183 then 555881199963 else 108033176420717))) else (if Nat.blt j 188 then (if Nat.blt j 186 then (if Nat.blt j 185 then 28593501151597 else 55256685353307) else (if Nat.blt j 187 then 108445565075827 else 134284152209755)) else (if Nat.blt j 190 then (if Nat.blt j 189 then 53916251316600 else 55084485572955) else (if Nat.blt j 191 then 134284256076123 else 134283687242109))))
def certNodePart12 (j : Nat) : Nat :=
  (if Nat.blt j 200 then (if Nat.blt j 196 then (if Nat.blt j 194 then (if Nat.blt j 193 then 2068026853760 else 2102394495362) else (if Nat.blt j 195 then 134318048575872 else 2068127515014)) else (if Nat.blt j 198 then (if Nat.blt j 197 then 161359932840283 else 134661642797450) else (if Nat.blt j 199 then 1889808851340 else 1690322903438))) else (if Nat.blt j 204 then (if Nat.blt j 202 then (if Nat.blt j 201 then 53882763995535 else 81267480158607) else (if Nat.blt j 203 then 108239876374927 else 134628157038991)) else (if Nat.blt j 206 then (if Nat.blt j 205 then 161085152444824 else 2480798214542) else (if Nat.blt j 207 then 27460111565211 else 27734991061406))))
def certNodePart13 (j : Nat) : Nat :=
  (if Nat.blt j 216 then (if Nat.blt j 212 then (if Nat.blt j 210 then (if Nat.blt j 209 then 28594281677216 else 108033998479776) else (if Nat.blt j 211 then 28113330874766 else 54913928331685)) else (if Nat.blt j 214 then (if Nat.blt j 213 then 80855532396965 else 108240245473701) else (if Nat.blt j 215 then 134284925616556 else 161085524701605))) else (if Nat.blt j 220 then (if Nat.blt j 218 then (if Nat.blt j 217 then 28559621601678 else 55395181314482) else (if Nat.blt j 219 then 81646071716238 else 28971946385845)) else (if Nat.blt j 222 then (if Nat.blt j 221 then 29007002862008 else 29109380571578) else (if Nat.blt j 223 then 107622172877244 else 53882755129788))))
def certNodePart14 (j : Nat) : Nat :=
  (if Nat.blt j 232 then (if Nat.blt j 228 then (if Nat.blt j 226 then (if Nat.blt j 225 then 81268302242240 else 134285380186560) else (if Nat.blt j 227 then 81646346465728 else 55085347537344)) else (if Nat.blt j 230 then (if Nat.blt j 229 then 80683346327950 else 108240866230730) else (if Nat.blt j 231 then 134629146894794 else 81267468173770))) else (if Nat.blt j 236 then (if Nat.blt j 234 then (if Nat.blt j 233 then 80684451973584 else 81646578201040) else (if Nat.blt j 235 then 134560610406864 else 134629247558096)) else (if Nat.blt j 238 then (if Nat.blt j 237 then 81336187650512 else 81371834505614) else (if Nat.blt j 239 then 134973026361819 else 134629497618830))))
def certNodePart15 (j : Nat) : Nat :=
  (if Nat.blt j 248 then (if Nat.blt j 244 then (if Nat.blt j 242 then (if Nat.blt j 241 then 161086496195040 else 107485371462030) else (if Nat.blt j 243 then 134285967354339 else 108274222531043)) else (if Nat.blt j 246 then (if Nat.blt j 245 then 1039004213646 else 2688263754217) else (if Nat.blt j 247 then 134318904213993 else 161361644116366))) else (if Nat.blt j 252 then (if Nat.blt j 250 then (if Nat.blt j 249 then 134628137124336 else 80685042385394) else (if Nat.blt j 251 then 81715817761266 else 134662501597682)) else (if Nat.blt j 254 then (if Nat.blt j 253 then 161085135692280 else 2516750297594) else (if Nat.blt j 255 then 2482450368910 else 1348604567553))))
def certNodePart16 (j : Nat) : Nat :=
  (if Nat.blt j 264 then (if Nat.blt j 260 then (if Nat.blt j 258 then (if Nat.blt j 257 then 1039382102528 else 107485851685376) else (if Nat.blt j 259 then 1760927818240 else 2688750252550)) else (if Nat.blt j 262 then (if Nat.blt j 261 then 134630151930374 else 53884652519942) else (if Nat.blt j 263 then 80685473788428 else 107486108017164))) else (if Nat.blt j 268 then (if Nat.blt j 266 then (if Nat.blt j 265 then 81063418882572 else 134286772650508) else (if Nat.blt j 267 then 54125167516172 else 107486222281238)) else (if Nat.blt j 270 then (if Nat.blt j 269 then 27393724094975 else 80685245252121) else (if Nat.blt j 271 then 107486321424924 else 107520689054238))))
def certNodePart17 (j : Nat) : Nat :=
  (if Nat.blt j 280 then (if Nat.blt j 276 then (if Nat.blt j 274 then (if Nat.blt j 273 then 134561885452828 else 80719605013020) else (if Nat.blt j 275 then 107692614095396 else 80925765018148)) else (if Nat.blt j 278 then (if Nat.blt j 277 then 81854159473192 else 161087722517032) else (if Nat.blt j 279 then 2105293781503 else 161087804785197))) else (if Nat.blt j 284 then (if Nat.blt j 282 then (if Nat.blt j 281 then 524814500351 else 2174075640369) else (if Nat.blt j 283 then 134321637302833 else 490555427327)) else (if Nat.blt j 286 then (if Nat.blt j 285 then 134630967710263 else 28218931411455) else (if Nat.blt j 287 then 134562321687100 else 107863799898686))))
def certNodePart18 (j : Nat) : Nat :=
  (if Nat.blt j 296 then (if Nat.blt j 292 then (if Nat.blt j 290 then (if Nat.blt j 289 then 81682761927232 else 27109859951168) else (if Nat.blt j 291 then 628222956100 else 107487009313349)) else (if Nat.blt j 294 then (if Nat.blt j 293 then 54641722794565 else 134287692235338) else (if Nat.blt j 295 then 54848027497028 else 80686565878350))) else (if Nat.blt j 300 then (if Nat.blt j 298 then (if Nat.blt j 297 then 80686550741581 else 81270667840077) else (if Nat.blt j 299 then 108243064046157 else 161088343274061)) else (if Nat.blt j 302 then (if Nat.blt j 301 then 1418838786628 else 107521360142937) else (if Nat.blt j 303 then 54573421165124 else 2484091361860))))
def certNodePart19 (j : Nat) : Nat :=
  (if Nat.blt j 312 then (if Nat.blt j 308 then (if Nat.blt j 306 then (if Nat.blt j 305 then 456901927492 else 134321957667425) else (if Nat.blt j 307 then 134528106521188 else 108174777647718)) else (if Nat.blt j 310 then (if Nat.blt j 309 then 134665555067494 else 27316008952426) else (if Nat.blt j 311 then 27085892518508 else 27120257032814))) else (if Nat.blt j 316 then (if Nat.blt j 314 then (if Nat.blt j 313 then 28597789735533 else 80687086000749) else (if Nat.blt j 315 then 594522237549 else 54505117909622)) else (if Nat.blt j 318 then (if Nat.blt j 317 then 107487834538616 else 28597705876076) else (if Nat.blt j 319 then 80721700545148 else 972799722092))))
def certNodePart20 (j : Nat) : Nat :=
  (if Nat.blt j 328 then (if Nat.blt j 324 then (if Nat.blt j 322 then (if Nat.blt j 321 then 107522023287423 else 27453447791234) else (if Nat.blt j 323 then 1419575399044 else 81443406045829)) else (if Nat.blt j 326 then (if Nat.blt j 325 then 107831686709893 else 107488074146437) else (if Nat.blt j 327 then 107522433884812 else 81649733868164))) else (if Nat.blt j 332 then (if Nat.blt j 330 then (if Nat.blt j 329 then 161089484104324 else 82062119434884) else (if Nat.blt j 331 then 595206944769 else 134288967271062)) else (if Nat.blt j 334 then (if Nat.blt j 333 then 161364496243350 else 28667119565462) else (if Nat.blt j 335 then 80859676369564 else 107488473639580))))
def certNodePart21 (j : Nat) : Nat :=
  (if Nat.blt j 344 then (if Nat.blt j 340 then (if Nat.blt j 338 then (if Nat.blt j 337 then 134289071174300 else 161089668674204) else (if Nat.blt j 339 then 134289222124181 else 54574662679189)) else (if Nat.blt j 342 then (if Nat.blt j 341 then 161089886757525 else 134529473456789) else (if Nat.blt j 343 then 108175950480044 else 134666914022060))) else (if Nat.blt j 348 then (if Nat.blt j 346 then (if Nat.blt j 345 then 28701942700033 else 81650317935282) else (if Nat.blt j 347 then 134289487364785 else 54952784396977)) else (if Nat.blt j 350 then (if Nat.blt j 349 then 2107645764273 else 134323786384057) else (if Nat.blt j 351 then 134529935336124 else 134667383784126))))
def certNodePart22 (j : Nat) : Nat :=
  (if Nat.blt j 360 then (if Nat.blt j 356 then (if Nat.blt j 354 then (if Nat.blt j 353 then 108451150340800 else 595978721281) else (if Nat.blt j 355 then 54506426532548 else 107489143186118)) else (if Nat.blt j 358 then (if Nat.blt j 357 then 29011490276036 else 81650734209738) else (if Nat.blt j 359 then 134289891615434 else 81341484460746))) else (if Nat.blt j 364 then (if Nat.blt j 362 then (if Nat.blt j 361 then 81478925050576 else 134324204217034) else (if Nat.blt j 363 then 80688830902979 else 81410388519637)) else (if Nat.blt j 366 then (if Nat.blt j 365 then 81685266424536 else 161090624955093) else (if Nat.blt j 367 then 1008736518851 else 107523492446941))))
def certNodePart23 (j : Nat) : Nat :=
  (if Nat.blt j 376 then (if Nat.blt j 372 then (if Nat.blt j 370 then (if Nat.blt j 369 then 108141958193888 else 108279398769378) else (if Nat.blt j 371 then 161124684300995 else 2314569627649)) else (if Nat.blt j 374 then (if Nat.blt j 373 then 81238923797224 else 161228379538152) else (if Nat.blt j 375 then 108177024252647 else 53888543277805))) else (if Nat.blt j 380 then (if Nat.blt j 378 then (if Nat.blt j 377 then 81273402516208 else 134290480460528) else (if Nat.blt j 379 then 161091077960432 else 1009169588967)) else (if Nat.blt j 382 then (if Nat.blt j 381 then 80689419584248 else 80723764142839) else (if Nat.blt j 383 then 1009270256359 else 81273620620029))))
def certNodePart24 (j : Nat) : Nat :=
  (if Nat.blt j 392 then (if Nat.blt j 388 then (if Nat.blt j 386 then (if Nat.blt j 385 then 108246015281917 else 134634297500413) else (if Nat.blt j 387 then 80689140761341 else 2246368668422)) else (if Nat.blt j 390 then (if Nat.blt j 389 then 108246167831302 else 134634448495366) else (if Nat.blt j 391 then 80723500499718 else 2624460030734))) else (if Nat.blt j 396 then (if Nat.blt j 394 then (if Nat.blt j 393 then 108040143627022 else 1421957761767) else (if Nat.blt j 395 then 134291066090259 else 161091665163027)) else (if Nat.blt j 398 then (if Nat.blt j 397 then 81239730666215 else 1422092004071) else (if Nat.blt j 399 then 81858239488795 else 134291201880859))))
def certNodePart25 (j : Nat) : Nat :=
  (if Nat.blt j 408 then (if Nat.blt j 404 then (if Nat.blt j 402 then (if Nat.blt j 401 then 161091799380763 else 108177933335271) else (if Nat.blt j 403 then 81754287905511 else 81789704602406)) else (if Nat.blt j 406 then (if Nat.blt j 405 then 81891730047782 else 107489735123754) else (if Nat.blt j 407 then 134635078128428 else 108245650932524))) else (if Nat.blt j 412 then (if Nat.blt j 410 then (if Nat.blt j 409 then 81686790034224 else 107662756922160) else (if Nat.blt j 411 then 161092151681840 else 134290329467623)) else (if Nat.blt j 414 then (if Nat.blt j 413 then 1422573736760 else 2625214976824) else (if Nat.blt j 415 then 161092278055736 else 134530849188583))))
def certNodePart26 (j : Nat) : Nat :=
  (if Nat.blt j 424 then (if Nat.blt j 420 then (if Nat.blt j 418 then (if Nat.blt j 417 then 134633930015552 else 81687093596994) else (if Nat.blt j 419 then 134668289737538 else 2110029726439)) else (if Nat.blt j 422 then (if Nat.blt j 421 then 161125278829383 else 53876086686538) else (if Nat.blt j 423 then 80690842473292 else 1491683861324))) else (if Nat.blt j 428 then (if Nat.blt j 426 then (if Nat.blt j 425 then 107491472030543 else 107869437043538) else (if Nat.blt j 427 then 1457424788300 else 134292168643413)) else (if Nat.blt j 430 then (if Nat.blt j 429 then 161092836375372 else 134292275577676) else (if Nat.blt j 431 then 81687549713228 else 53910455878493))))
def certNodePart27 (j : Nat) : Nat :=
  (if Nat.blt j 440 then (if Nat.blt j 436 then (if Nat.blt j 434 then (if Nat.blt j 433 then 107526123275104 else 1010981484545) else (if Nat.blt j 435 then 27399262135140 else 107491862602598)) else (if Nat.blt j 438 then (if Nat.blt j 437 then 54254050067299 else 161093141537642) else (if Nat.blt j 439 then 108454055934826 else 1011182835713))) else (if Nat.blt j 444 then (if Nat.blt j 442 then (if Nat.blt j 441 then 80897592877936 else 27399465059184) else (if Nat.blt j 443 then 80897659986804 else 107492015194996)) else (if Nat.blt j 446 then (if Nat.blt j 445 then 107526368611192 else 54666360603514) else (if Nat.blt j 447 then 161093440332668 else 81894226619260))))
def certNodePart28 (j : Nat) : Nat :=
  (if Nat.blt j 456 then (if Nat.blt j 452 then (if Nat.blt j 450 then (if Nat.blt j 449 then 80676692067196 else 134292940323714) else (if Nat.blt j 451 then 134292973902722 else 107492411554690)) else (if Nat.blt j 454 then (if Nat.blt j 453 then 134293013820295 else 161093611320199) else (if Nat.blt j 455 then 1355286692738 else 134293108161421))) else (if Nat.blt j 460 then (if Nat.blt j 458 then (if Nat.blt j 457 then 107526695299981 else 107732853748626) else (if Nat.blt j 459 then 108179841198996 else 108179876326292)) else (if Nat.blt j 462 then (if Nat.blt j 461 then 108179911453588 else 134293350933396) else (if Nat.blt j 463 then 161093978823554 else 1046349441025))))
def certNodePart29 (j : Nat) : Nat :=
  (if Nat.blt j 472 then (if Nat.blt j 468 then (if Nat.blt j 466 then (if Nat.blt j 465 then 2283303216032 else 108248785077154) else (if Nat.blt j 467 then 161094064305058 else 54613317383071)) else (if Nat.blt j 470 then (if Nat.blt j 469 then 134637148074919 else 134293419623335) else (if Nat.blt j 471 then 161094224178092 else 134533936196511))) else (if Nat.blt j 476 then (if Nat.blt j 474 then (if Nat.blt j 473 then 108180310983600 else 134671376761776) else (if Nat.blt j 475 then 80917207098292 else 107493216832438)) else (if Nat.blt j 478 then (if Nat.blt j 477 then 161094416626615 else 107493285514166) else (if Nat.blt j 479 then 161094483735483 else 81276875469750))))
def certNodePart30 (j : Nat) : Nat :=
  (if Nat.blt j 488 then (if Nat.blt j 484 then (if Nat.blt j 482 then (if Nat.blt j 481 then 134293951761343 else 108146044601279) else (if Nat.blt j 483 then 134637402899396 else 161094668264390)) else (if Nat.blt j 486 then (if Nat.blt j 485 then 161128761164726 else 107493557123073) else (if Nat.blt j 487 then 108283835876300 else 161094749037518))) else (if Nat.blt j 492 then (if Nat.blt j 490 then (if Nat.blt j 489 then 161129104034768 else 107477278540754) else (if Nat.blt j 491 then 1047250656212 else 161094912078805)) else (if Nat.blt j 494 then (if Nat.blt j 493 then 1047317814228 else 2696585237465) else (if Nat.blt j 495 then 2181114790873 else 1459718517726))))
def certNodePart31 (j : Nat) : Nat :=
  (if Nat.blt j 504 then (if Nat.blt j 500 then (if Nat.blt j 498 then (if Nat.blt j 497 then 532063855572 else 497737673684) else (if Nat.blt j 499 then 107511638258659 else 635235832806)) else (if Nat.blt j 502 then (if Nat.blt j 501 then 2696820093927 else 134638206612455) else (if Nat.blt j 503 then 134294708308972 else 429221120998))) else (if Nat.blt j 508 then (if Nat.blt j 506 then (if Nat.blt j 505 then 1838000764929 else 134569702058994) else (if Nat.blt j 507 then 107494263383026 else 134294810534901)) else (if Nat.blt j 510 then (if Nat.blt j 509 then 81277845351409 else 108181526832122) else (if Nat.blt j 511 then 107494376076284 else 134294976721916))))
def certNodePart32 (j : Nat) : Nat :=
  (if Nat.blt j 520 then (if Nat.blt j 516 then (if Nat.blt j 514 then (if Nat.blt j 513 then 134569671664633 else 81655968701442) else (if Nat.blt j 515 then 28707596663810 else 108181758540802)) else (if Nat.blt j 518 then (if Nat.blt j 517 then 134295075822594 else 134329430838282) else (if Nat.blt j 519 then 107855235646476 else 82068486913038))) else (if Nat.blt j 524 then (if Nat.blt j 522 then (if Nat.blt j 521 then 55817681918990 else 55508393950222) else (if Nat.blt j 523 then 1426286332942 else 80694199536661)) else (if Nat.blt j 526 then (if Nat.blt j 525 then 108594377415694 else 161095873100814) else (if Nat.blt j 527 then 1048441820188 else 161130228061212))))
def certNodeWord (j : Nat) : Nat :=
  if Nat.blt j 528 then (if Nat.blt j 256 then (if Nat.blt j 128 then (if Nat.blt j 64 then (if Nat.blt j 32 then (if Nat.blt j 16 then certNodePart0 j else certNodePart1 j) else (if Nat.blt j 48 then certNodePart2 j else certNodePart3 j)) else (if Nat.blt j 96 then (if Nat.blt j 80 then certNodePart4 j else certNodePart5 j) else (if Nat.blt j 112 then certNodePart6 j else certNodePart7 j))) else (if Nat.blt j 192 then (if Nat.blt j 160 then (if Nat.blt j 144 then certNodePart8 j else certNodePart9 j) else (if Nat.blt j 176 then certNodePart10 j else certNodePart11 j)) else (if Nat.blt j 224 then (if Nat.blt j 208 then certNodePart12 j else certNodePart13 j) else (if Nat.blt j 240 then certNodePart14 j else certNodePart15 j)))) else (if Nat.blt j 384 then (if Nat.blt j 320 then (if Nat.blt j 288 then (if Nat.blt j 272 then certNodePart16 j else certNodePart17 j) else (if Nat.blt j 304 then certNodePart18 j else certNodePart19 j)) else (if Nat.blt j 352 then (if Nat.blt j 336 then certNodePart20 j else certNodePart21 j) else (if Nat.blt j 368 then certNodePart22 j else certNodePart23 j))) else (if Nat.blt j 448 then (if Nat.blt j 416 then (if Nat.blt j 400 then certNodePart24 j else certNodePart25 j) else (if Nat.blt j 432 then certNodePart26 j else certNodePart27 j)) else (if Nat.blt j 480 then (if Nat.blt j 464 then certNodePart28 j else certNodePart29 j) else (if Nat.blt j 496 then certNodePart30 j else (if Nat.blt j 512 then certNodePart31 j else certNodePart32 j)))))) else 0
def certNodeField (i : Nat) : Nat := unpack (certNodeWord (i / 2)) 24 (i % 2)
def s11Links : (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := certIndexField parent
  let size := entry &&& 63
  let offset := entry >>> 6
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo + hi) / 2
        let code := certLinkField mid
        let key := code &&& 8191
        if Nat.beq token key then some ((code >>> 13) &&& 2047, code >>> 24)
        else if Nat.blt token key then next lo mid else next (mid + 1) hi
      else none) 6) offset (offset + size)
def s11Data : (Nat → Nat × Nat) := fun i =>
  let entry := certNodeField i
  (entry &&& 2047, entry >>> 11)
def s11Tags := dagTraceTags s11Mask 86 (dagTagBases s11StockWords (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 15 64) 18446744073701163008) 64) 70368710623233) 128) (Nat.add (Nat.shiftLeft 18446673704982150151 64) 18302637664563621891)) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 18414682348988403651 64) 18176262021574532992) 128) (Nat.add (Nat.shiftLeft 5745694862175633726 64) 9350034406544506383))) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 15 64) 18014397959626293896) 64) 27077775909286145) 128) (Nat.add (Nat.shiftLeft 13685051690485249063 64) 7935912837791006994)) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 15819554561470533067 64) 13020473873220076682) 128) (Nat.add (Nat.shiftLeft 398780962676146176 64) 24464481865249))) 86) 10 s11Data
def s11States := dagTrace s11Mask s11StockWords 10 s11Data
def s11Move0Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 3, 5, 4] 0 i.val)
def s11Move0Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 3, 5, 4] 0 i.val)
def s11MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [((moveSchedule moveStages [0]), s11Move0Map, s11Move0Inverse)]
def s11Moves := dagMoves s11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Autos : DagMovesOK s11Mask s11Goal 64 s11Moves := dagMovesOfCheck (by decide +kernel)
def s11Check := dagCheckNode s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) 1056 s11States s11Moves s11Links s11Sample s11Tags
def s11RootAt (token : Nat) : Bool :=
  let s := rootState s11StockWords 10 token
  !dagAllowedRoot s11Witnesses s.2.1 || dagLocal s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s ||
  dagRef 1056 s11States s11Moves s11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11RootBlock0 : treeBlock 0 64 s11RootAt = true := by decide +kernel
theorem s11Roots : dagCheckRoots s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s11Witnesses (dagRef 1056 s11States s11Moves s11Links 0) s11StockWords 10 = true := s11RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block0 : treeBlock 0 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block16 : treeBlock 16 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block32 : treeBlock 32 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block48 : treeBlock 48 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block64 : treeBlock 64 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block80 : treeBlock 80 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block96 : treeBlock 96 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block112 : treeBlock 112 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block128 : treeBlock 128 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block144 : treeBlock 144 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block160 : treeBlock 160 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block176 : treeBlock 176 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block192 : treeBlock 192 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block208 : treeBlock 208 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block224 : treeBlock 224 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block240 : treeBlock 240 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block256 : treeBlock 256 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block272 : treeBlock 272 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block288 : treeBlock 288 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block304 : treeBlock 304 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block320 : treeBlock 320 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block336 : treeBlock 336 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block352 : treeBlock 352 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block368 : treeBlock 368 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block384 : treeBlock 384 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block400 : treeBlock 400 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block416 : treeBlock 416 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block432 : treeBlock 432 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block448 : treeBlock 448 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block464 : treeBlock 464 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block480 : treeBlock 480 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block496 : treeBlock 496 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block512 : treeBlock 512 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block528 : treeBlock 528 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block544 : treeBlock 544 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block560 : treeBlock 560 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block576 : treeBlock 576 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block592 : treeBlock 592 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block608 : treeBlock 608 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block624 : treeBlock 624 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block640 : treeBlock 640 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block656 : treeBlock 656 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block672 : treeBlock 672 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block688 : treeBlock 688 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block704 : treeBlock 704 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block720 : treeBlock 720 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block736 : treeBlock 736 2 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block738 : treeBlock 738 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block754 : treeBlock 754 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block770 : treeBlock 770 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block786 : treeBlock 786 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block802 : treeBlock 802 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block818 : treeBlock 818 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block834 : treeBlock 834 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block850 : treeBlock 850 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block866 : treeBlock 866 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block882 : treeBlock 882 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block898 : treeBlock 898 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block914 : treeBlock 914 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block930 : treeBlock 930 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block946 : treeBlock 946 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block962 : treeBlock 962 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block978 : treeBlock 978 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block994 : treeBlock 994 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block1010 : treeBlock 1010 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block1026 : treeBlock 1026 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block1042 : treeBlock 1042 14 s11Check = true := by decide +kernel
theorem s11Verified : treeBlock 0 1056 s11Check = true := (@treeBlock_merge 0 528 528 s11Check (@treeBlock_merge 0 256 272 s11Check (@treeBlock_merge 0 128 128 s11Check (@treeBlock_merge 0 64 64 s11Check (@treeBlock_merge 0 32 32 s11Check (@treeBlock_merge 0 16 16 s11Check s11Block0 s11Block16) (@treeBlock_merge 32 16 16 s11Check s11Block32 s11Block48)) (@treeBlock_merge 64 32 32 s11Check (@treeBlock_merge 64 16 16 s11Check s11Block64 s11Block80) (@treeBlock_merge 96 16 16 s11Check s11Block96 s11Block112))) (@treeBlock_merge 128 64 64 s11Check (@treeBlock_merge 128 32 32 s11Check (@treeBlock_merge 128 16 16 s11Check s11Block128 s11Block144) (@treeBlock_merge 160 16 16 s11Check s11Block160 s11Block176)) (@treeBlock_merge 192 32 32 s11Check (@treeBlock_merge 192 16 16 s11Check s11Block192 s11Block208) (@treeBlock_merge 224 16 16 s11Check s11Block224 s11Block240)))) (@treeBlock_merge 256 128 144 s11Check (@treeBlock_merge 256 64 64 s11Check (@treeBlock_merge 256 32 32 s11Check (@treeBlock_merge 256 16 16 s11Check s11Block256 s11Block272) (@treeBlock_merge 288 16 16 s11Check s11Block288 s11Block304)) (@treeBlock_merge 320 32 32 s11Check (@treeBlock_merge 320 16 16 s11Check s11Block320 s11Block336) (@treeBlock_merge 352 16 16 s11Check s11Block352 s11Block368))) (@treeBlock_merge 384 64 80 s11Check (@treeBlock_merge 384 32 32 s11Check (@treeBlock_merge 384 16 16 s11Check s11Block384 s11Block400) (@treeBlock_merge 416 16 16 s11Check s11Block416 s11Block432)) (@treeBlock_merge 448 32 48 s11Check (@treeBlock_merge 448 16 16 s11Check s11Block448 s11Block464) (@treeBlock_merge 480 16 32 s11Check s11Block480 (@treeBlock_merge 496 16 16 s11Check s11Block496 s11Block512)))))) (@treeBlock_merge 528 258 270 s11Check (@treeBlock_merge 528 128 130 s11Check (@treeBlock_merge 528 64 64 s11Check (@treeBlock_merge 528 32 32 s11Check (@treeBlock_merge 528 16 16 s11Check s11Block528 s11Block544) (@treeBlock_merge 560 16 16 s11Check s11Block560 s11Block576)) (@treeBlock_merge 592 32 32 s11Check (@treeBlock_merge 592 16 16 s11Check s11Block592 s11Block608) (@treeBlock_merge 624 16 16 s11Check s11Block624 s11Block640))) (@treeBlock_merge 656 64 66 s11Check (@treeBlock_merge 656 32 32 s11Check (@treeBlock_merge 656 16 16 s11Check s11Block656 s11Block672) (@treeBlock_merge 688 16 16 s11Check s11Block688 s11Block704)) (@treeBlock_merge 720 18 48 s11Check (@treeBlock_merge 720 16 2 s11Check s11Block720 s11Block736) (@treeBlock_merge 738 16 32 s11Check s11Block738 (@treeBlock_merge 754 16 16 s11Check s11Block754 s11Block770))))) (@treeBlock_merge 786 128 142 s11Check (@treeBlock_merge 786 64 64 s11Check (@treeBlock_merge 786 32 32 s11Check (@treeBlock_merge 786 16 16 s11Check s11Block786 s11Block802) (@treeBlock_merge 818 16 16 s11Check s11Block818 s11Block834)) (@treeBlock_merge 850 32 32 s11Check (@treeBlock_merge 850 16 16 s11Check s11Block850 s11Block866) (@treeBlock_merge 882 16 16 s11Check s11Block882 s11Block898))) (@treeBlock_merge 914 64 78 s11Check (@treeBlock_merge 914 32 32 s11Check (@treeBlock_merge 914 16 16 s11Check s11Block914 s11Block930) (@treeBlock_merge 946 16 16 s11Check s11Block946 s11Block962)) (@treeBlock_merge 978 32 46 s11Check (@treeBlock_merge 978 16 16 s11Check s11Block978 s11Block994) (@treeBlock_merge 1010 16 30 s11Check s11Block1010 (@treeBlock_merge 1026 16 14 s11Check s11Block1026 s11Block1042)))))))
theorem s11Blocks : treeBlock 0 1056 s11Check = true := s11Verified
theorem s11Known : Known s11Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s2Stock) s1Stock) s0Stock) s10Stock) s9Stock) s7Stock) s6Stock) s5Stock) s4Stock) s8Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 11 := by
  apply lowerDag _ _ _ _ s11Autos _ _ _ s11Known _ s11Roots s11Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11StockWords; decide +kernel
  · decide +kernel
  · simp only [s11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def objective78121 (x : Fin 6 → Bool) : Bool :=
  (18368756722982120136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [12, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 objective78121 11 := by
  refine ⟨wit, ?_, by decide +kernel, by decide +kernel⟩
  intro gate member
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 objective78121 t) : 11 ≤ t := by
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0xfeeaeeeaeeeaeac8
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s11Stock
  exact hcsLower (n := 6) raw goal 11 objective78121 (by decide +kernel) (by decide +kernel) root t h

end PEqualNP.Outside.V_meta_78121__k11

open PEqualNP.Outside.V_meta_78121__k11

theorem PEqualNP.Outside.V_meta_78121__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368756722982120136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368756722982120136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨upper, lower⟩
