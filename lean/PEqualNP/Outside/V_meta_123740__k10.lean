import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123740__k10.CertificateKernel

abbrev Forest := Nat → Nat × Nat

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

abbrev Word := Nat
abbrev RowState := Nat × List Word × List (Word × Word × Word)
abbrev CutCheck := RowState → Bool

def rootWords (base : List Word) (token : Nat) : List Word :=
  List.rec (motive := fun _ => Nat → List Word) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Word) (fuel token : Nat) : RowState :=
  (fuel, rootWords base token, [])

def insertWord (w : Word) (ws : List Word) : List Word :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : RowState) : Option RowState :=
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

abbrev Bound := Nat × List Word × Nat × Word

def stockWord (mask : Nat) (stock : List Word) (needed : List Word) (word : Word) : List Word :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Word) (history : List (Word × Word × Word)) :
    List Word :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Word) (w : Word) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Word) (w a b : Word) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Word) (state : RowState) (bound : Bound) : Bool :=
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

def knownCloses (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List Bound) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Word} {out : Word} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Word} (ha : AvailableWord mask roots word) :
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

theorem availableWeaken {mask : Nat} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Word} {out : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : Bound} {bounds : List Bound}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Word) : Prop :=
  word.testBit i = word.testBit j

theorem buildsMap {m n : Nat} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Word} {bank : List Word}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Word} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Word} {v : Word}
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

theorem lowerMap {m n : Nat} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word} {goal : Word} {minimum : Nat}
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

theorem buildsWeaken {mask : Nat} {small big values : List Word}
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

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Word}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

def properWord (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Word) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Word}

def LiveWord (mask : Nat) (target : Word) : Nat → Nat → Finset (Word) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Word)) (a : Word), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Word)) (a b : Word) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Word} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Word} {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Word} {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Word} {motive : ∀ (k t : Nat) (S : Finset (Word)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Word)} (h : LiveWord mask target k t S) : motive k t S h := by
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

def wordRep (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Word)} {z : Word} {k t S} (h : LiveWord mask target k t S)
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

theorem maskedAvailable {bank : List Word} {word : Word}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Word} {out : Word}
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

def binaryWitness (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Word}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Word}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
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

theorem classifyWord {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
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

theorem extractWordLive {roots values : List Word}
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

theorem insertWordMem {x w : Word} {ws : List Word} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Word} {ws : List Word} (nd : ws.Nodup) (fresh : w ∉ ws) :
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

theorem insertWordSet (w : Word) (ws : List Word) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Word} (nd : ws.Nodup) (w : Word) :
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

def keepWord (save : Bool) (w : Word) (ws : List Word) : List Word :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Word} (nd : ws.Nodup) (save : Bool) (w : Word) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Word) (ws : List Word) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Word} (nd : ws.Nodup) {w : Word} {U : Finset Word}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Word} (nd : ws.Nodup) {a b : Word} {U : Finset Word}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Word} {x : Word} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x : Word} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x y : Word} {keep : Nat}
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

def WordViable (mask : Nat) (target : Word) (state : RowState) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : RowState) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Word} {U : Finset Word} {ws : List Word}
    {history : List (Word × Word × Word)}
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
  let child : RowState := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Word} {d : Bool} {U : Finset Word}
    {ws : List Word} {history : List (Word × Word × Word)}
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
  let child : RowState := (fuel - 1, insertWord v rest, (v, x, y) :: history)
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

theorem wordProgress {mask : Nat} {target : Word} {state : RowState}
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

theorem rootWordSublist (base : List Word) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Word) (S : Finset Word) :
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

theorem liveAgrees {i j k t : Nat} {S : Finset Word}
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

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Word} {w : Word}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Word) : Nat → Finset (Word) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Word} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

abbrev maskedFlat (m a : Word) : Prop := a &&& m = 0 ∨ a &&& m = m


def flatSet (m : Word) (s : Finset (Word)) := s.filter (maskedFlat m)
def visibleWords (m : Word) (s : Finset (Word)) := s.image fun w => w &&& m

theorem flIns {m a : Word} {s : Finset (Word)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Word) (s : Finset (Word)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Word) (s : Finset (Word)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Word) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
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

theorem flBoth {m a b : Word} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Word} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Word) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Word) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Word) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Word) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Word) (s : Finset (Word)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Word} {k t s} (run : LiveWord mask goal k t s) (m : Word) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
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

theorem availableB_spec {mask : Nat} {bank : List Word} {v : Word} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Word} {v a b : Word}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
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

theorem flatCountCard (mask : Nat) {words : List Word} (nodup : words.Nodup) :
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

theorem buildsAppend {mask : Nat} {roots first second : List Word}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Word) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Word} {bank : List Word}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Word} (g : GateWord mask bank w)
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

theorem boundClosesSound {state : RowState} {bound : Bound}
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

theorem knownClosesSound {bounds : List Bound} {state : RowState}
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

abbrev PointWire (rows : Nat) := Fin rows → Bool

def encodePoint (f : PointWire rows) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : PointWire rows) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeAnd (a b : PointWire rows) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : PointWire rows) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : PointWire rows) : Word := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Word) : Word :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Word) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Word) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Word} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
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

theorem kw_step (goal : Word) (D D' : Finset Word) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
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

def KWPartition (goal : Word) (ws : Finset Word) : Prop :=
  ∃ f : Nat → Nat → Word,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Word} {k : Nat} {S : Finset Word}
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

theorem liveDirected {mask goal : Word} {k : Nat} {S : Finset Word}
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

abbrev Witness := Word × Nat × Nat

def witnessWord (w : Witness) : Word := w.1

def essentialB (mask target : Word) (stock : List Word) (entry : Witness) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Word} {entry : Witness} {S : Finset Word} {k t : Nat}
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

def DagAuto (mask goal : Word) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

abbrev WordMoveStep := List (Word × Nat) × List (Word × Nat)
abbrev WordMove := List WordMoveStep

def mixStep (m : WordMoveStep) (w : Word) : Word :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Word → Word) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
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

theorem mixStepLinear (move : WordMoveStep) : BitLinear (mixStep move) := by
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

def mixMove (move : WordMove) (w : Word) : Word :=
  (List.rec (motive := fun _ => Word → Word) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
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

theorem mixMoveLinear (move : WordMove) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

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

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Word} {move : WordMove}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Word} (masked : Masked mask w) : mixMove move w = relabel select w := by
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

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Word} {move : WordMove}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Word} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Word} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem liveMaskedImage {mask goal : Word} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Word} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Word} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Word} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Word} {v : Word} (hv : v ∉ S) (mv : Masked mask v)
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

def dagMoveWords (m : WordMove) (ws : List Word) : List Word :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : WordMove} {ws : List Word} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

abbrev RowChart := { rows : List Nat // rows.length = 24 }

def chartRow (chart : RowChart) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Word) (rows : List Nat) : Word :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Word) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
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

def chartWord (chart : RowChart) (w : Word) : Word := chartBits w chart.val

def ChartOK (goal : Word) (chart : RowChart) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

theorem chartWordBit (chart : RowChart) (w : Word) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Word} {chart : RowChart} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Word} {chart : RowChart} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Word} {chart : RowChart} {ws : List Word}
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

theorem tightChart {goal mask : Word} {chart : RowChart} {ws : List Word} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Word).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

def dagForceWord {α : Type} (word : Word) (cont : Word → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Word) (cont : Word → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Word) (cont : List Word → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Word → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Word) (cont : List Word → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagBoundCloses (target : Word) (state : RowState) (bound : Bound) : Bool :=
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

theorem dagBoundClosesEq (target : Word) (state : RowState) (bound : Bound) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagKnownCloses (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Word) (bounds : List Bound) (state : RowState) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]

abbrev DagLink := Nat × Nat
abbrev DagLinks := Nat → Nat → Option DagLink

def dagAllowedRoot (witnesses : List Witness) (ws : List Word) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Word) (stock : List Word) (fuel : Nat) (forest : Forest)
    (i : Nat) : Option RowState :=
  (Nat.rec (motive := fun _ => Nat → Option RowState) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option RowState)
    (moves : Array WordMove) (links : DagLinks) (parent token : Nat) (state : RowState) : Bool :=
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

def dagPartition (directed : Bool) (ws : List Word) : Word → Word → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Word} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Word} {positive negative : Word}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Word} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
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

theorem dagPartitionLive {mask goal : Word} {ws : List Word} {k t : Nat} {directed : Bool}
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

abbrev DagSample := Nat × Nat
abbrev DagSignals := Word × Word
abbrev DagCounts := Word × Word × Word

def dagForceCache (tags : List DagSignals) (use : List DagSignals → Bool) : Bool :=
  (List.rec (motive := fun _ => (List DagSignals → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List DagSignals) (use : List DagSignals → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Word) (tag : DagSignals) : Word :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : DagCounts) (column : Word) : DagCounts :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : Bool :=
  (List.rec (motive := fun _ => (DagCounts → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : dagCountSigns directed full tags use =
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

def dagHighest (value : Word) : Nat :=
  (Nat.rec (motive := fun _ => Word → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : DagSample) (full : Word) (normal tight : DagCounts)
    (x y out : DagSignals) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Word) (directed : Bool) (ws : List Word) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Word} {ws : List Word} {pairs : List Nat} {k t : Nat} {directed : Bool}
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

def dagLocal (mask goal : Word) (chart : Option RowChart)
    (cut : CutCheck) (state : RowState) : Bool :=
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

def dagKept (ws : List Word) (op keep x y : Nat) : List Word :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Word) : Word :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Word) (state : RowState) (a b op keep x y out : Nat) : Option RowState :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : RowState}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl

abbrev DagTagged := Word × DagSignals

def dagTagBases (stock : List Word) (positive negative width : Nat) : List DagTagged :=
  (List.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List DagTagged) (token : Nat) : List DagTagged :=
  (List.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Word) (bank : List DagTagged) : List DagTagged :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : DagTagged) (bank : List DagTagged) : List DagTagged :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Word) (bank : List DagTagged) : List DagTagged :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Word) (root : List DagTagged) (fuel : Nat) (forest : Forest)
    (i : Nat) : List DagSignals :=
  let tags := (Nat.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Word) : Word :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Word :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Word :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Word) (directed : Bool) (pairs : List Nat) : Bool :=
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

theorem dagPackBits {ws : List Word} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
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

def dagCheckChildren (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (tags : List DagSignals) : Bool :=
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

def dagStateOK (mask : Word) (ws : List Word) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Word} {ws : List Word} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (count : Nat) (states : Nat → Option RowState) (moves : Array WordMove) (links : DagLinks)
    (sample : DagSample) (tags : Nat → List DagSignals) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (witnesses : List Witness) (reference : Nat → RowState → Bool) (stock : List Word)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {state : RowState}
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

theorem dagInsertLength (w : Word) (ws : List Word) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Word) (ws : List Word) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : RowState}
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

theorem dagKeepMem {ws : List Word} {x w : Word} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Word} (nd : ws.Nodup) (keep : Bool) (x : Word) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Word} {ws : List Word} {directed : Bool}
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

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : RowState}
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
  change (insertWord out bank : List Word).toFinset.card + t ≤ k+1 at size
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

theorem dagChildAt {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {ref : Nat → RowState → Bool} {state child : RowState} {sample : DagSample} {tags : List DagSignals} {a b op keep : Nat}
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

theorem childStateData {mask token : Nat} {state child : RowState}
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

def DagMovesOK (mask goal : Word) (width : Nat) (moves : Array WordMove) : Prop :=
  ∀ (i : Nat) (m : WordMove), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w

abbrev DagMoveRecord (width : Nat) := WordMove × (Fin width → Fin width) × (Fin width → Fin width)

def dagMoves (cert : List (DagMoveRecord width)) : Array WordMove := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Word} {entry : DagMoveRecord width}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Word} {cert : List (DagMoveRecord width)}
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

theorem dagLinked {mask goal : Word} {width count : Nat} {states : Nat → Option RowState}
    {moves : Array WordMove} {links : DagLinks} {parent token : Nat} {state : RowState}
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

theorem dagAllNodes {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {chart : Option RowChart}
    {cut : CutCheck} {forest : Forest} {moves : Array WordMove} {links : DagLinks} {sample : DagSample}
    {tags : Nat → List DagSignals}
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
    let s : RowState := (remaining, words, history)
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

theorem lowerDag {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {chart : Option RowChart}
    {forest : Forest} {moves : Array WordMove} {links : DagLinks} {sample : DagSample}
    {tags : Nat → List DagSignals}
    {bounds : List Bound} {witnesses : List Witness}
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
  have cutOpen (s : RowState) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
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

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Word}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

end PEqualNP.Outside.V_meta_123740__k10.CertificateKernel

namespace PEqualNP.Outside.V_meta_123740__k10.Certificates
open PEqualNP.Outside.V_meta_123740__k10.CertificateKernel


structure Cert where
  mask : Nat
  goal : Nat
  stock : List Nat
  fuel : Nat
  witnesses : List Witness
  count : Nat
  forest : Forest
  links : DagLinks
  sample : DagSample
  pos : Nat
  neg : Nat

def Cert.fact (c : Cert) : Bound := (c.mask, c.stock, c.fuel + 1, c.goal)
def Cert.states (c : Cert) := dagTrace c.mask c.stock c.fuel c.forest
def Cert.tags (c : Cert) := dagTraceTags c.mask c.sample.2
  (dagTagBases c.stock c.pos c.neg c.sample.2) c.fuel c.forest
def noMoves := dagMoves ([] : List (DagMoveRecord 64))
def Cert.root (c : Cert) (cuts : List Bound) :=
  dagCheckRoots c.mask c.goal none (dagKnownCloses c.goal cuts) c.witnesses
    (dagRef c.count c.states noMoves c.links 0) c.stock c.fuel
def Cert.check (c : Cert) (cuts : List Bound) :=
  dagCheckNode c.mask c.goal none (dagKnownCloses c.goal cuts) c.count
    c.states noMoves c.links c.sample c.tags

def Cert.basic (c : Cert) (cuts : List Bound) : Bool :=
  (c.mask &&& fullMask 64 == c.mask) && (c.goal &&& c.mask == c.goal) &&
  (c.goal != 0 && c.goal != c.mask) && c.stock.all (fun w => w &&& c.mask == w) &&
  decide c.stock.Nodup && c.witnesses.all (essentialB c.mask c.goal c.stock) &&
  cuts.all (fun b => c.mask &&& b.1 == b.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified (c : Cert) (cuts : List Bound) (known : Known cuts)
    (h : c.basic cuts = true) (root : c.root cuts = true)
    (checked : treeBlock 0 c.count (c.check cuts) = true) :
    Lower c.mask c.stock c.goal (c.fuel+1) := by
  simp only [Cert.basic, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨m, g⟩, pr⟩, st⟩, nd⟩, essentials⟩, subs⟩ := h
  have autos : DagMovesOK c.mask c.goal 64 noMoves := dagMovesOfCheck (by rfl)
  exact lowerDag (width := 64) m g pr (by simp) autos st nd
    (List.all_eq_true.mpr essentials) known subs root checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noKnown : Known [] := fun _ h => False.elim (List.not_mem_nil h)

def linkRows (rows : Array (List (Nat × Nat))) : DagLinks := fun p t =>
  let entries := rows[p]?.getD []
  (entries.find? (fun x => x.1 == t)).map (fun x => (x.2, 0))

namespace p48009k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x48009, goal := 0x40001, stock := [0x9,0x8001,0x40008,0x48000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x78481e00018480600,4), pos := 0xaa55, neg := 0xc3c3 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p48009k2

namespace p48120k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x48120, goal := 0x40020, stock := [0x120,0x8020,0x40100,0x48000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x78481012040141e05,4), pos := 0xcc33, neg := 0x9696 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p48120k2

namespace p4a400k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x4a400, goal := 0x40400, stock := [0x2400,0x8400,0x42000,0x48000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x68481e12068281e0a,4), pos := 0xcc33, neg := 0x5a5a }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p4a400k2

namespace p50140k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x50140, goal := 0x40040, stock := [0x140,0x10040,0x40100,0x50000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x40482006040182012,4), pos := 0x9966, neg := 0x5a5a }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p50140k2

namespace p52800k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x52800, goal := 0x40800, stock := [0x2800,0x10800,0x42000,0x50000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x6848200b0682c2012,4), pos := 0x9966, neg := 0x5a5a }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p52800k2

namespace p60180k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x60180, goal := 0x40080, stock := [0x180,0x20080,0x40100,0x60000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x401c10120881c2212,4), pos := 0x55aa, neg := 0x3c3c }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p60180k2

namespace p63000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x63000, goal := 0x41000, stock := [0x3000,0x21000,0x42000,0x60000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x6848220c088481a0c,4), pos := 0xaa55, neg := 0x6969 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p63000k2

namespace pc00180k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xc00180, goal := 0x800080, stock := [0x180,0x400080,0x800100,0xc00000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x405c10070b01c2c17,4), pos := 0x9966, neg := 0x3c3c }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pc00180k2

namespace pc03000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xc03000, goal := 0x801000, stock := [0x3000,0x401000,0x802000,0xc00000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x685c2c0c0b05c1a0c,4), pos := 0xaa55, neg := 0x6969 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pc03000k2

namespace p48129k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x48129, goal := 0x40021, stock := [0x9,0x120,0x8021,0x40108,0x48000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x1c3050 i
  links := linkRows #[[(20,0),(24,1),(28,2)],
    [],
    [],
    []]
  sample := (0x1e12078001012040140612078140605018001000,9), pos := 0x150a82bc5883, neg := 0x1883be20c216 }
def cuts : List Bound := [p48009k2.c.fact,p48120k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p48120k2.claim) p48009k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p48129k3

namespace p4a520k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x4a520, goal := 0x40420, stock := [0x120,0x2400,0x8420,0x42100,0x48000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x1c3050 i
  links := linkRows #[[(20,0),(24,1),(28,2)],
    [],
    [],
    []]
  sample := (0x1a12078481012068281005078281e05040281a05,9), pos := 0x1c0e00fc5415, neg := 0x8cb9a324252 }
def cuts : List Bound := [p48120k2.c.fact,p4a400k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p4a400k2.claim) p48120k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p4a520k3

namespace p52940k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x52940, goal := 0x40840, stock := [0x140,0x2800,0x10840,0x42100,0x50000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x1c3050 i
  links := linkRows #[[(20,0),(24,1),(28,2)],
    [],
    [],
    []]
  sample := (0x1a120802c1012080181a06040181a0b0402c2012,9), pos := 0x141a0af90c38, neg := 0xa1af286284a }
def cuts : List Bound := [p50140k2.c.fact,p52800k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p52800k2.claim) p50140k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p52940k3

namespace p58160k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x58160, goal := 0x40060, stock := [0x160,0x8020,0x10040,0x40100,0x58000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x193024 i
  links := linkRows #[[(9,0),(24,1),(25,2)],
    [],
    [],
    []]
  sample := (0x1e12040482006040182005040141e06078142012,9), pos := 0x181c0990347e, neg := 0x157541460ca8 }
def cuts : List Bound := [p48120k2.c.fact,p50140k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p50140k2.claim) p48120k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p58160k3

namespace p63180k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x63180, goal := 0x41080, stock := [0x180,0x3000,0x21080,0x42100,0x60000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x1c3050 i
  links := linkRows #[[(20,0),(24,1),(28,2)],
    [],
    [],
    []]
  sample := (0x1a12088301007040482207088481a0706830100c,9), pos := 0x1289435d0654, neg := 0x98b3a620c61 }
def cuts : List Bound := [p60180k2.c.fact,p63000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p63000k2.claim) p60180k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p63180k3

namespace p681a0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x681a0, goal := 0x400a0, stock := [0x1a0,0x8020,0x20080,0x40100,0x68000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x193024 i
  links := linkRows #[[(9,0),(24,1),(25,2)],
    [],
    [],
    []]
  sample := (0x1e120401c10120881c1005088482205078141e07,9), pos := 0x148a42842cb7, neg := 0x12f680b206d0 }
def cuts : List Bound := [p48120k2.c.fact,p60180k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p60180k2.claim) p48120k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p681a0k3

namespace p6b400k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x6b400, goal := 0x41400, stock := [0x3400,0x8400,0x21000,0x42000,0x68000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x193024 i
  links := linkRows #[[(9,0),(24,1),(25,2)],
    [],
    [],
    []]
  sample := (0x1a1207848220c088281a0a088481e0c078281a0c,9), pos := 0x188c41146477, neg := 0xee889a10d11 }
def cuts : List Bound := [p4a400k2.c.fact,p63000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p63000k2.claim) p4a400k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p6b400k3

namespace p701c0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x701c0, goal := 0x400c0, stock := [0x1c0,0x10040,0x20080,0x40100,0x70000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x193024 i
  links := linkRows #[[(9,0),(24,1),(25,2)],
    [],
    [],
    []]
  sample := (0x20070401c2206040482207080181006088482012,9), pos := 0x2311e4099dc, neg := 0x15b5214a12a4 }
def cuts : List Bound := [p50140k2.c.fact,p60180k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p60180k2.claim) p50140k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p701c0k3

namespace p73800k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x73800, goal := 0x41800, stock := [0x3800,0x10800,0x21000,0x42000,0x70000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x193024 i
  links := linkRows #[[(9,0),(24,1),(25,2)],
    [],
    [],
    []]
  sample := (0x1a1208830200b08030220b088481a0b080481a0c,9), pos := 0x10a85284a8f5, neg := 0xfa82a60c505 }
def cuts : List Bound := [p52800k2.c.fact,p63000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p63000k2.claim) p52800k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p73800k3

namespace p948009k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x948009, goal := 0x940001, stock := [0x9,0x48000,0x108001,0x840008,0x900000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 6 0xb1c i
  links := linkRows #[[(7,0),(11,1)],
    [],
    []]
  sample := (0x78500614078481e000785c0617018480600,8), pos := 0xcc2ed12211, neg := 0x47b8b847 }
def cuts : List Bound := [p48009k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p48009k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p948009k3

namespace p948120k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x948120, goal := 0x940020, stock := [0x120,0x48000,0x108020,0x840100,0x900000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 6 0xb1c i
  links := linkRows #[[(7,0),(11,1)],
    [],
    []]
  sample := (0x405c1e140784810140404810050785c1e05,8), pos := 0xd2aa552805, neg := 0x9c63639c }
def cuts : List Bound := [p48120k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p48120k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p948120k3

namespace p94a400k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x94a400, goal := 0x940400, stock := [0x2400,0x48000,0x108400,0x842000,0x900000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 6 0xb1c i
  links := linkRows #[[(7,0),(11,1)],
    [],
    []]
  sample := (0x68481e14078481a17068501a0a0785c1e0a,8), pos := 0x5ab24da005, neg := 0x9c63639c }
def cuts : List Bound := [p4a400k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p4a400k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p94a400k3

namespace pa50140k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xa50140, goal := 0xa40040, stock := [0x140,0x50000,0x210040,0x840100,0xa00000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 6 0xb1c i
  links := linkRows #[[(7,0),(11,1)],
    [],
    []]
  sample := (0x405c10150805c1012080181006080542012,8), pos := 0xe2b14e110c, neg := 0xd42b2bd4 }
def cuts : List Bound := [p50140k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p50140k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pa50140k3

namespace pa52800k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xa52800, goal := 0xa40800, stock := [0x2800,0x50000,0x210800,0x842000,0xa00000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 6 0xb1c i
  links := linkRows #[[(7,0),(11,1)],
    [],
    []]
  sample := (0x6848200b0805c1a17080541a150682c2012,8), pos := 0x3cb14e8142, neg := 0x96696996 }
def cuts : List Bound := [p52800k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p52800k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pa52800k3

namespace pc03180k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xc03180, goal := 0x801080, stock := [0x180,0x3000,0x401080,0x802100,0xc00000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x1c3050 i
  links := linkRows #[[(20,0),(24,1),(28,2)],
    [],
    [],
    []]
  sample := (0x10170401c1a170b0302c070681c2c1706830100c,9), pos := 0x144a22ec4698, neg := 0x34e58d09581 }
def cuts : List Bound := [pc00180k2.c.fact,pc03000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pc03000k2.claim) pc00180k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pc03180k3

namespace pc60180k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xc60180, goal := 0x840080, stock := [0x180,0x60000,0x420080,0x840100,0xc00000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 6 0x34914 i
  links := linkRows #[[(5,0),(9,1),(13,2)],
    [],
    [],
    []]
  sample := (0x10170401c10120881c2217088482c070b05c2c12,9), pos := 0x112ada9092a4, neg := 0x7e00fc71c0 }
def cuts : List Bound := [p60180k2.c.fact,pc00180k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pc00180k2.claim) p60180k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pc60180k3

namespace pc63000k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xc63000, goal := 0x841000, stock := [0x3000,0x60000,0x421000,0x842000,0xc00000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 6 0x34914 i
  links := linkRows #[[(5,0),(9,1),(13,2)],
    [],
    [],
    []]
  sample := (0x1a12088301a170b0302217088482c170b0481a0c,9), pos := 0x54af28614a1, neg := 0x26a0af93141 }
def cuts : List Bound := [p63000k2.c.fact,pc03000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pc03000k2.claim) p63000k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pc63000k3

namespace pd001a0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd001a0, goal := 0x9000a0, stock := [0x1a0,0x100020,0x400080,0x800100,0xd00000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 7 0x3834 i
  links := linkRows #[[(13,0),(28,1)],
    [],
    []]
  sample := (0x405c1007040502c05040142c070b05c2c14,8), pos := 0xa38244395c, neg := 0x17e81700e8 }
def cuts : List Bound := [pc00180k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pc00180k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pd001a0k3

namespace pd03400k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd03400, goal := 0x901400, stock := [0x3400,0x100400,0x401000,0x802000,0xd00000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 7 0x3834 i
  links := linkRows #[[(13,0),(28,1)],
    [],
    []]
  sample := (0x685c1a140b0302c0a068282c170b0501a0c,8), pos := 0xc684215a39, neg := 0x36c93600c9 }
def cuts : List Bound := [pc03000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pc03000k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pd03400k3

namespace pe001c0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xe001c0, goal := 0xa000c0, stock := [0x1c0,0x200040,0x400080,0x800100,0xe00000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 7 0x3834 i
  links := linkRows #[[(13,0),(28,1)],
    [],
    []]
  sample := (0x405c10150401c10060b0542c070b05c2c06,8), pos := 0xca82245935, neg := 0xff00f00f0 }
def cuts : List Bound := [pc00180k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pc00180k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pe001c0k3

namespace pe03800k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xe03800, goal := 0xa01800, stock := [0x3800,0x200800,0x401000,0x802000,0xe00000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 7 0x3834 i
  links := linkRows #[[(13,0),(28,1)],
    [],
    []]
  sample := (0xb02c1a170b0302c15068541a0b0b05c1a0c,8), pos := 0x5a42219ca5, neg := 0xb24db2004d }
def cuts : List Bound := [pc03000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pc03000k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pe03800k3

namespace p948129k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x948129, goal := 0x940021, stock := [0x9,0x120,0x48000,0x108021,0x840108,0x900000], fuel := 4
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1017078500614078481e00040501012040141e170185c0612078140605018001000,15), pos := 0x393049706d1e24400460403, neg := 0x53b75890b1221c09036 }
def cuts : List Bound := [p48129k3.c.fact,p948009k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p948009k3.claim) p48129k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p948129k4

namespace p94a520k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x94a520, goal := 0x940420, stock := [0x120,0x2400,0x48000,0x108420,0x842100,0x900000], fuel := 4
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1017068481e14078481a17068501014040481a0a040141e17078281e05040281a05,15), pos := 0x2b886c9026dea2000250025, neg := 0x67e330386071320c1a2 }
def cuts : List Bound := [p4a520k3.c.fact,p948120k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p948120k3.claim) p4a520k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p94a520k4

namespace pa52940k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xa52940, goal := 0xa40840, stock := [0x140,0x2800,0x50000,0x210840,0x842100,0xa00000], fuel := 4
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x10170684810150802c20170685c1012080181a06040182015068541a0b0402c2012,15), pos := 0x2b0c670131fc840440300e0, neg := 0x736e192232451265122 }
def cuts : List Bound := [p52940k3.c.fact,pa50140k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pa50140k3.claim) p52940k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pa52940k4

namespace pc63180k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xc63180, goal := 0x841080, stock := [0x180,0x3000,0x60000,0x421080,0x842100,0xc00000], fuel := 4
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x405c1a120883010070685c10120b03022070885c22120b01c1a070b05c2c1206830100c,16), pos := 0x8888cccc3333444422031130, neg := 0x22cdc1323ec21c048129401 }
def cuts : List Bound := [p63180k3.c.fact,pc60180k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pc60180k3.claim) p63180k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pc63180k4

namespace p5816bk5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x5816b, goal := 0x40061, stock := [0xb,0x160,0x8021,0x10042,0x40108,0x58000], fuel := 5
  witnesses := [], count := 82
  forest := fun i => decodeNode 7 19 0x18d1f99a3f3347d260f4ca1db103402866038c0ca16004263144203c84021080e1d01c28c404b0f084a01064020668400d08014106341e0503c04078140e0101cc6834c7069950c3281803c3004461950b02a1603c2d8d0518e0a0281465424c50480f0901212022240404995083141005420078400e08012100501cc7430090631d0a0541404828140431d060240d880118e8201204c52040a008090103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780 i
  links := linkRows #[[(15,0),(23,1),(27,2),(31,3),(45,4),(46,5),(47,6),(53,7),(54,8),(55,9),(57,10),(58,11),(59,12),(61,13),(62,14),(63,15)],
    [(18,16),(40,17),(1577,18)],
    [(18,19),(797,20),(1568,21),(2348,18)],
    [(18,22),(797,23),(1578,21)],
    [(40,24)],
    [(18,25),(42,26),(797,27)],
    [(8,26),(18,28),(797,29),(2348,16)],
    [(40,30)],
    [(18,31),(28,32),(30,33),(42,34),(788,35),(810,36),(1568,27)],
    [(8,34),(16,37),(17,38),(18,39),(30,40),(788,41),(810,42),(1568,29),(2348,19)],
    [(40,43),(796,44),(1588,45)],
    [(30,46),(42,47),(798,35),(810,48)],
    [(8,47),(17,49),(30,50),(798,41),(808,51),(810,52),(2348,22)],
    [(796,53),(1588,54)],
    [(16,55),(40,56)],
    [(16,57),(40,58),(1588,59)],
    [(40,60),(52,61),(820,62),(1600,63),(2368,64),(3132,65)],
    [],
    [(1568,66)],
    [],
    [(28,67)],
    [(16,67)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(28,68)],
    [(16,68)],
    [],
    [],
    [(8,69),(30,70),(788,71)],
    [],
    [],
    [(16,69)],
    [(16,70)],
    [(8,72),(788,68),(1568,67)],
    [],
    [],
    [],
    [],
    [],
    [(808,73)],
    [],
    [(28,73)],
    [(16,69)],
    [(28,74)],
    [(28,74)],
    [],
    [(40,75)],
    [(8,74),(18,75),(1568,76)],
    [],
    [],
    [],
    [],
    [],
    [],
    [(808,77)],
    [(28,77)],
    [(2352,78)],
    [(820,79)],
    [(820,80),(1588,81)],
    [(40,79),(808,80)],
    [(808,81)],
    [(40,78)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x78481e00040480212080181006008182005040140612078180606078140605018002012008142000040000200,20), pos := 0xb0410b04100e300418ef0fbc840027, neg := 0xc929424d621b01dc02802480212569 }
def cuts : List Bound := [p48129k3.c.fact,p58160k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p58160k3.claim) p48129k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 block4) (treeBlock_merge block8 (treeBlock_merge block12 block16))) (treeBlock_merge (treeBlock_merge block20 block24) (treeBlock_merge block28 (treeBlock_merge block32 block36)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 (treeBlock_merge block52 block56))) (treeBlock_merge (treeBlock_merge block60 (treeBlock_merge block64 block68)) (treeBlock_merge block72 (treeBlock_merge block76 block80)))))
end p5816bk5

namespace p681adk5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x681ad, goal := 0x400a1, stock := [0xd,0x1a0,0x8021,0x20084,0x40108,0x68000], fuel := 5
  witnesses := [], count := 82
  forest := fun i => decodeNode 7 19 0x18d1f99a3f3347d260f4ca1db103402866038c0ca16004263144203c84021080e1d01c28c404b0f084a01064020668400d08014106341e0503c04078140e0101cc6834c7069950c3281803c3004461950b02a1603c2d8d0518e0a0281465424c50480f0901212022240404995083141005420078400e08012100501cc7430090631d0a0541404828140431d060240d880118e8201204c52040a008090103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780 i
  links := linkRows #[[(15,0),(23,1),(27,2),(31,3),(45,4),(46,5),(47,6),(53,7),(54,8),(55,9),(57,10),(58,11),(59,12),(61,13),(62,14),(63,15)],
    [(18,16),(40,17),(1577,18)],
    [(18,19),(797,20),(1568,21),(2348,18)],
    [(18,22),(797,23),(1578,21)],
    [(40,24)],
    [(18,25),(42,26),(797,27)],
    [(8,26),(18,28),(797,29),(2348,16)],
    [(40,30)],
    [(18,31),(28,32),(30,33),(42,34),(788,35),(810,36),(1568,27)],
    [(8,34),(16,37),(17,38),(18,39),(30,40),(788,41),(810,42),(1568,29),(2348,19)],
    [(40,43),(796,44),(1588,45)],
    [(30,46),(42,47),(798,35),(810,48)],
    [(8,47),(17,49),(30,50),(798,41),(808,51),(810,52),(2348,22)],
    [(796,53),(1588,54)],
    [(16,55),(40,56)],
    [(16,57),(40,58),(1588,59)],
    [(40,60),(52,61),(820,62),(1600,63),(2368,64),(3132,65)],
    [],
    [(1568,66)],
    [],
    [(28,67)],
    [(16,67)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(28,68)],
    [(16,68)],
    [],
    [],
    [(8,69),(30,70),(788,71)],
    [],
    [],
    [(16,69)],
    [(16,70)],
    [(8,72),(788,68),(1568,67)],
    [],
    [],
    [],
    [],
    [],
    [(808,73)],
    [],
    [(28,73)],
    [(16,69)],
    [(28,74)],
    [(28,74)],
    [],
    [(40,75)],
    [(8,74),(18,75),(1568,76)],
    [],
    [],
    [],
    [],
    [],
    [],
    [(808,77)],
    [(28,77)],
    [(2352,78)],
    [(820,79)],
    [(820,80),(1588,81)],
    [(40,79),(808,80)],
    [(808,81)],
    [(40,78)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x784810070780010120881c1005010142212018480407088141e050181422000180004120781c0607040000400,20), pos := 0x91810918104840c263e34e78c20063, neg := 0xa9348548a60b651a01085400202cb5 }
def cuts : List Bound := [p48129k3.c.fact,p681a0k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p681a0k3.claim) p48129k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 block4) (treeBlock_merge block8 (treeBlock_merge block12 block16))) (treeBlock_merge (treeBlock_merge block20 block24) (treeBlock_merge block28 (treeBlock_merge block32 block36)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 (treeBlock_merge block52 block56))) (treeBlock_merge (treeBlock_merge block60 (treeBlock_merge block64 block68)) (treeBlock_merge block72 (treeBlock_merge block76 block80)))))
end p681adk5

namespace p6b5a0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x6b5a0, goal := 0x414a0, stock := [0x1a0,0x3400,0x8420,0x21080,0x42100,0x68000], fuel := 3
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x68481e1208830220a0401c1012068282207040142212078301e0a0681c2205078141a0c04030100a0781c1a05,20), pos := 0xc4400c44002929a129653231c098e3, neg := 0x717628e89d3144040322820910c80c }
def cuts : List Bound := [p4a520k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p4a520k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p6b5a0k3

namespace p739c0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x739c0, goal := 0x418c0, stock := [0x1c0,0x3800,0x10840,0x21080,0x42100,0x70000], fuel := 3
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x6848220c0802c20070401c220604048200c0882c2207080181a060401822120682c100b0681c201206830100c,20), pos := 0x82044820445940b24bb0618331c788, neg := 0x75e448a1bb44c40312048012a0a091 }
def cuts : List Bound := [p52940k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p52940k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p739c0k3

namespace pce720k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xce720, goal := 0x40420, stock := [0x320,0x6400,0x8420,0x42100,0x84200,0xc8000], fuel := 3
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x68481e12048481c1204048260a06828260507014100507828120a078141205098481c0a040281a05,18), pos := 0xf80200000f80201ff7063180731, neg := 0x452a0d65c8a40d00a092814a152 }
def cuts : List Bound := [p4a520k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p4a520k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pce720k3

namespace pb58160k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xb58160, goal := 0xb40060, stock := [0x160,0x58000,0x108020,0x210040,0x840100,0xb00000], fuel := 4
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 12 0xc7906904c i
  links := linkRows #[[(19,0)],
    [(26,1),(798,2)],
    [],
    []]
  sample := (0x405c1015078501e120805c1e150405010120801810060801410050785c2015078181e05080502012,18), pos := 0xee0ca642144c6088c61100403cc, neg := 0x30d4008a4cd02c3caff0d40 }
def cuts : List Bound := [p58160k3.c.fact,p948120k3.c.fact,pa50140k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown noKnown pa50140k3.claim) p948120k3.claim) p58160k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pb58160k4

namespace pd035a0k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd035a0, goal := 0x9014a0, stock := [0x1a0,0x3400,0x100420,0x401080,0x802100,0xd00000], fuel := 4
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 12 0xc790690e0 i
  links := linkRows #[[(56,0)],
    [(26,1),(798,2)],
    [],
    []]
  sample := (0x405c10070685c1a14040502c0c0b0281a0a0b01410050b01c1a070b05c2c1406830100c040281a05,18), pos := 0xb80c28020443306f130703903c1, neg := 0x6ac3e54f06ac00000311272106 }
def cuts : List Bound := [pc03180k3.c.fact,pd001a0k3.c.fact,pd03400k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown noKnown pd03400k3.claim) pd001a0k3.claim) pc03180k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pd035a0k4

namespace pd681a0k5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd681a0, goal := 0x9400a0, stock := [0x1a0,0x68000,0x108020,0x420080,0x840100,0xd00000], fuel := 5
  witnesses := [], count := 55
  forest := fun i => decodeNode 6 18 0x18d2901ca404296288d882162881881a0285cc51531444079194040ca1031c400d103343e4d0e6343a4d0d31c34070d6292d8a0b0112cc70a01c298a48011218d0732818cd0432810070432a0cc70301d0cca8201d08070203f000f8003d000ec003a000e40037000d80035000bc002e000b4001f0006c00170003c0 i
  links := linkRows #[[(15,0),(23,1),(27,2),(31,3),(45,4),(46,5),(47,6),(53,7),(54,8),(55,9),(57,10),(58,11),(59,12),(61,13),(62,14),(63,15)],
    [],
    [(28,16),(29,17),(810,18)],
    [(29,19),(796,20),(810,21)],
    [(28,22),(808,23),(820,24)],
    [],
    [(808,25)],
    [(1588,26)],
    [(17,27),(1577,28)],
    [],
    [(28,29),(796,30)],
    [(17,31),(1576,32),(1577,33)],
    [],
    [(28,34),(796,35),(2356,36)],
    [(1588,37),(2356,38)],
    [(820,39)],
    [(52,40),(796,41),(808,42),(2368,43)],
    [(30,44),(788,45)],
    [],
    [(16,44)],
    [],
    [(788,46)],
    [],
    [(40,47)],
    [],
    [(16,47)],
    [(1568,48)],
    [],
    [],
    [],
    [],
    [],
    [(1576,49)],
    [(17,49),(1568,50)],
    [],
    [(1576,51)],
    [],
    [(28,51)],
    [],
    [],
    [],
    [(16,52),(28,53),(1588,54)],
    [(40,52)],
    [(40,53)],
    [(40,54)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x405c1e140784810070405010120881c2c050401422170785c2214088482c07088141e050b05c2c140b0481e07,20), pos := 0xc870ca468a12041499342408213871, neg := 0x104e9c800035ee60211627b19c800 }
def cuts : List Bound := [p681a0k3.c.fact,p948120k3.c.fact,pc60180k3.c.fact,pd001a0k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown noKnown pd001a0k3.claim) pc60180k3.claim) p948120k3.claim) p681a0k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge block28 (treeBlock_merge block32 block36)) (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 block52))))
end pd681a0k5

namespace pd6b400k5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd6b400, goal := 0x941400, stock := [0x3400,0x68000,0x108400,0x421000,0x842000,0xd00000], fuel := 5
  witnesses := [], count := 55
  forest := fun i => decodeNode 6 18 0x18d2901ca404296288d882162881881a0285cc51531444079194040ca1031c400d103343e4d0e6343a4d0d31c34070d6292d8a0b0112cc70a01c298a48011218d0732818cd0432810070432a0cc70301d0cca8201d08070203f000f8003d000ec003a000e40037000d80035000bc002e000b4001f0006c00170003c0 i
  links := linkRows #[[(15,0),(23,1),(27,2),(31,3),(45,4),(46,5),(47,6),(53,7),(54,8),(55,9),(57,10),(58,11),(59,12),(61,13),(62,14),(63,15)],
    [],
    [(28,16),(29,17),(810,18)],
    [(29,19),(796,20),(810,21)],
    [(28,22),(808,23),(820,24)],
    [],
    [(808,25)],
    [(1588,26)],
    [(17,27),(1577,28)],
    [],
    [(28,29),(796,30)],
    [(17,31),(1576,32),(1577,33)],
    [],
    [(28,34),(796,35),(2356,36)],
    [(1588,37),(2356,38)],
    [(820,39)],
    [(52,40),(796,41),(808,42),(2368,43)],
    [(30,44),(788,45)],
    [],
    [(16,44)],
    [],
    [(788,46)],
    [],
    [(40,47)],
    [],
    [(16,47)],
    [(1568,48)],
    [],
    [],
    [],
    [],
    [],
    [(1576,49)],
    [(17,49),(1568,50)],
    [],
    [(1576,51)],
    [],
    [(28,51)],
    [],
    [],
    [],
    [(16,52),(28,53),(1588,54)],
    [(40,52)],
    [(40,53)],
    [(40,54)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x68481e1407848220c088281a17068502c0c0b0281a0a0885c1e17088502212078301e0a0b05c2c140b0481a0c,20), pos := 0x4638ca434a110214ac94a004219c31, neg := 0x180e8640119ace60130783f086401 }
def cuts : List Bound := [p6b400k3.c.fact,p94a400k3.c.fact,pc63000k3.c.fact,pd03400k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown noKnown pd03400k3.claim) pc63000k3.claim) p94a400k3.claim) p6b400k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge block28 (treeBlock_merge block32 block36)) (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 block52))))
end pd6b400k5

namespace pe039c0k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xe039c0, goal := 0xa018c0, stock := [0x1c0,0x3800,0x200840,0x401080,0x802100,0xe00000], fuel := 4
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 12 0xc790690e0 i
  links := linkRows #[[(56,0)],
    [(26,1),(798,2)],
    [],
    []]
  sample := (0x405c10150b02c10070685c2c0c0681810060b0541a150682c100b0b01c1a070b05c1a0c040302c06,18), pos := 0xc8c222008140d98fc1243184c31, neg := 0x248a76dd6248a400000a6534442 }
def cuts : List Bound := [pc03180k3.c.fact,pe001c0k3.c.fact,pe03800k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown noKnown pe03800k3.claim) pe001c0k3.claim) pc03180k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pe039c0k4

namespace pe701c0k5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xe701c0, goal := 0xa400c0, stock := [0x1c0,0x70000,0x210040,0x420080,0x840100,0xe00000], fuel := 5
  witnesses := [], count := 55
  forest := fun i => decodeNode 6 18 0x18d2901ca404296288d882162881881a0285cc51531444079194040ca1031c400d103343e4d0e6343a4d0d31c34070d6292d8a0b0112cc70a01c298a48011218d0732818cd0432810070432a0cc70301d0cca8201d08070203f000f8003d000ec003a000e40037000d80035000bc002e000b4001f0006c00170003c0 i
  links := linkRows #[[(15,0),(23,1),(27,2),(31,3),(45,4),(46,5),(47,6),(53,7),(54,8),(55,9),(57,10),(58,11),(59,12),(61,13),(62,14),(63,15)],
    [],
    [(28,16),(29,17),(810,18)],
    [(29,19),(796,20),(810,21)],
    [(28,22),(808,23),(820,24)],
    [],
    [(808,25)],
    [(1588,26)],
    [(17,27),(1577,28)],
    [],
    [(28,29),(796,30)],
    [(17,31),(1576,32),(1577,33)],
    [],
    [(28,34),(796,35),(2356,36)],
    [(1588,37),(2356,38)],
    [(820,39)],
    [(52,40),(796,41),(808,42),(2368,43)],
    [(30,44),(788,45)],
    [],
    [(16,44)],
    [],
    [(788,46)],
    [],
    [(40,47)],
    [],
    [(16,47)],
    [(1568,48)],
    [],
    [],
    [],
    [],
    [],
    [(1576,49)],
    [(17,49),(1568,50)],
    [],
    [(1576,51)],
    [],
    [(28,51)],
    [],
    [],
    [],
    [(16,52),(28,53),(1588,54)],
    [(40,52)],
    [(40,53)],
    [(40,54)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x405c10150801c10070881820170404822070801810060885c2c150805422120b01c2c17088542c12080482c06,20), pos := 0xc4398862563102048d890204639c21, neg := 0x135d24000937d248822dacad2400 }
def cuts : List Bound := [p701c0k3.c.fact,pa50140k3.c.fact,pc60180k3.c.fact,pe001c0k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown noKnown pe001c0k3.claim) pc60180k3.claim) pa50140k3.claim) p701c0k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge block28 (treeBlock_merge block32 block36)) (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 block52))))
end pe701c0k5

namespace pe73800k5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xe73800, goal := 0xa41800, stock := [0x3800,0x70000,0x210800,0x421000,0x842000,0xe00000], fuel := 5
  witnesses := [], count := 55
  forest := fun i => decodeNode 6 18 0x18d2901ca404296288d882162881881a0285cc51531444079194040ca1031c400d103343e4d0e6343a4d0d31c34070d6292d8a0b0112cc70a01c298a48011218d0732818cd0432810070432a0cc70301d0cca8201d08070203f000f8003d000ec003a000e40037000d80035000bc002e000b4001f0006c00170003c0 i
  links := linkRows #[[(15,0),(23,1),(27,2),(31,3),(45,4),(46,5),(47,6),(53,7),(54,8),(55,9),(57,10),(58,11),(59,12),(61,13),(62,14),(63,15)],
    [],
    [(28,16),(29,17),(810,18)],
    [(29,19),(796,20),(810,21)],
    [(28,22),(808,23),(820,24)],
    [],
    [(808,25)],
    [(1588,26)],
    [(17,27),(1577,28)],
    [],
    [(28,29),(796,30)],
    [(17,31),(1576,32),(1577,33)],
    [],
    [(28,34),(796,35),(2356,36)],
    [(1588,37),(2356,38)],
    [(820,39)],
    [(52,40),(796,41),(808,42),(2368,43)],
    [(30,44),(788,45)],
    [],
    [(16,44)],
    [],
    [(788,46)],
    [],
    [(40,47)],
    [],
    [(16,47)],
    [(1568,48)],
    [],
    [],
    [],
    [],
    [],
    [(1576,49)],
    [(17,49),(1568,50)],
    [],
    [(1576,51)],
    [],
    [(28,51)],
    [],
    [],
    [],
    [(16,52),(28,53),(1588,54)],
    [(40,52)],
    [(40,53)],
    [(40,54)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x6848220c0b02c200b0805c1a170b030200c0882c22170b05420150685422120682c2c17088542c12080481a0c,20), pos := 0xc7988c4564300130ba88004673821, neg := 0x22214840a162e5c1910259d4a840a1 }
def cuts : List Bound := [p73800k3.c.fact,pa52800k3.c.fact,pc63000k3.c.fact,pe03800k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown noKnown pe03800k3.claim) pc63000k3.claim) pa52800k3.claim) p73800k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge block28 (treeBlock_merge block32 block36)) (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 block52))))
end pe73800k5

namespace p15a82a0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x15a82a0, goal := 0x1000a0, stock := [0x2a0,0xa8000,0x108020,0x420080,0x1080200,0x1500000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 13 0x31420b4 i
  links := linkRows #[[(45,0)],
    [(1576,1)],
    []]
  sample := (0xc01c1e140485030050985022070481c2c05098143014088502c070981c22050781412050b0501e07,18), pos := 0x68608000086185e79e000025e7d, neg := 0x9150aeb240534900094cae48804 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p15a82a0k3

namespace p15ad400k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x15ad400, goal := 0x101400, stock := [0x5400,0xa8000,0x108400,0x421000,0x1084000,0x1500000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 13 0x31420b4 i
  links := linkRows #[[(45,0)],
    [(1576,1)],
    []]
  sample := (0x98301e1408830220a098501c140b0302c0a09828301408850300c07830300a078282c14070301c0a,18), pos := 0x4c6100000a2189779d00002ce7b, neg := 0x35523353332110028f8aa01003 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p15ad400k3

namespace p19c8019k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x19c8019, goal := 0x940001, stock := [0x19,0xc8000,0x108001,0x840008,0x1080010,0x1900000], fuel := 4
  witnesses := [], count := 7
  forest := fun i => decodeNode 3 13 0x2171c81440bc05c02d0078 i
  links := linkRows #[[(15,0),(45,1),(46,2),(47,3)],
    [],
    [],
    [],
    [(40,4),(796,5)],
    [(16,6)],
    [(28,6)],
    []]
  sample := (0xc05c1e14018501e12078000817098500812098001e170185c30140c04806120c00006000985c0814098480800,20), pos := 0xe670c00000956ca6a935110c208831, neg := 0x801a0879af20250584005ac0a25255 }
def cuts : List Bound := [p948009k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p948009k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge block0 block4)
end p19c8019k4

namespace p19c8320k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x19c8320, goal := 0x940020, stock := [0x320,0xc8000,0x108020,0x840100,0x1080200,0x1900000], fuel := 4
  witnesses := [], count := 7
  forest := fun i => decodeNode 3 13 0x2171c81440bc05c02d0078 i
  links := linkRows #[[(15,0),(45,1),(46,2),(47,3)],
    [],
    [],
    [],
    [(40,4),(796,5)],
    [(16,6)],
    [(28,6)],
    []]
  sample := (0x405c30170485c1e14048501e12048483005098501014040482605040141e170c05030120781412050985c2612,20), pos := 0xf8c6200000e625319dac062110118c, neg := 0x410306b93780680140481494baa684 }
def cuts : List Bound := [p948120k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p948120k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge block0 block4)
end p19c8320k4

namespace p19ce400k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x19ce400, goal := 0x940400, stock := [0x6400,0xc8000,0x108400,0x842000,0x1084000,0x1900000], fuel := 4
  witnesses := [], count := 7
  forest := fun i => decodeNode 3 13 0x2171c81440bc05c02d0078 i
  links := linkRows #[[(15,0),(45,1),(46,2),(47,3)],
    [],
    [],
    [],
    [(40,4),(796,5)],
    [(16,6)],
    [(28,6)],
    []]
  sample := (0x68483017078501e120705c1a17098501c14068501c12098281a0a0785c30140c048300a078282617098481c0a,20), pos := 0x6f8c400000dc4a623b599042200319, neg := 0x400704b67784900300883228e8dd01 }
def cuts : List Bound := [p94a400k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p94a400k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge block0 block4)
end p19ce400k4

namespace p1a0035ak3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1a0035a, goal := 0xa00040, stock := [0x1a,0x340,0x200042,0x800108,0x1000210,0x1a00000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 8 0x71b8 i
  links := linkRows #[[(46,0)],
    [(28,1)],
    []]
  sample := (0x405c30170485c10150c01812060205c02170c0541215018541006008180617020540215018180806,18), pos := 0xf3e700000e304073ef0c18c0000, neg := 0x48801bb09903480424b45000cbf }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p1a0035ak3

namespace p1ce0380k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1ce0380, goal := 0x840080, stock := [0x380,0xe0000,0x420080,0x840100,0x1080200,0x1c00000], fuel := 3
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x405c30070c05c12170484810070404822070481c22170c04822120b01c26070b05c26170b0482612,18), pos := 0xb04300000ba73d16300a30d1630, neg := 0x602a9e29586000056a015567a00 }
def cuts : List Bound := [pc60180k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pc60180k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p1ce0380k3

namespace p1ce7000k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1ce7000, goal := 0x841000, stock := [0x7000,0xe0000,0x421000,0x842000,0x1084000,0x1c00000], fuel := 3
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x6848260c0c05c220c0705c1a17070482c0c0885c301208848300c0b05c26170b0482612070301a0c,18), pos := 0x2c8c00000aeef14443826314443, neg := 0x215a1a9568400446a850a523803 }
def cuts : List Bound := [pc63000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pc63000k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p1ce7000k3

namespace pd837bk5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd837b, goal := 0x40061, stock := [0x1b,0x360,0x8021,0x10042,0x40108,0x80210,0xd8000], fuel := 5
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x80181006008182605080141005098000612078180606078141205018141200018002612080480806020140205080001000020000200,24), pos := 0x10180000000010180e0c0401e3e3ffcf87002060f, neg := 0x9aa188121562454a04a8009900a000441404214a73 }
def cuts : List Bound := [p5816bk5.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p5816bk5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pd837bk5

namespace pef7a0k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xef7a0, goal := 0x414a0, stock := [0x3a0,0x7400,0x8420,0x21080,0x42100,0x84200,0xe8000], fuel := 4
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x881c1207098141c0504014221207830120c07828120a0981c1c070681c2205078141205098481c0c06830100c07028100a0781c1a05,24), pos := 0x40080000000040080c3387238c70d03c07cf83f03, neg := 0xa6a6827171c8080835840400028202101869494114 }
def cuts : List Bound := [p6b5a0k3.c.fact,pce720k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pce720k3.claim) p6b5a0k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pef7a0k4

namespace pb5816bk6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xb5816b, goal := 0xb40061, stock := [0xb,0x160,0x58000,0x108021,0x210042,0x840108,0xb00000], fuel := 6
  witnesses := [], count := 76
  forest := fun i => decodeNode 7 19 0x31c7c020d8041519a29334506689cca11808236204265484c510b14203283a05074040e80e1c3282e0205d880a195143142803c518c09b141301c200503c04078140e01c1cc682c07038080601c0ac8010cf0219a0432808050118d81b1483620066640cca419940331e0663a0cc50180f0301207258098d81314826200466408ca81194823280463c08c74118a0202a0403c08048149a816200265404c78098e81314020540407808090103f0006e000bc000f80 i
  links := linkRows #[[(31,0),(47,1),(55,2),(63,3)],
    [(18,4),(30,5),(42,6),(788,7),(797,8),(798,9),(810,10),(1568,11),(2357,12)],
    [(18,13),(30,14),(42,15),(788,16),(797,17),(798,18),(808,19),(809,20),(810,21),(818,22),(1568,23),(1577,24),(1590,25),(2348,26),(3128,12)],
    [(18,27),(30,28),(788,29),(797,30),(798,31),(808,32),(809,33),(818,34),(1568,35),(1577,36),(1590,37),(2358,26)],
    [(40,38),(808,39),(820,40),(828,41),(1600,42)],
    [(28,43)],
    [(16,44)],
    [(28,45)],
    [],
    [(16,43)],
    [(16,44)],
    [(28,45),(1588,46)],
    [],
    [(808,46)],
    [(28,47),(40,48)],
    [(16,49),(40,50)],
    [(28,51)],
    [],
    [(16,47)],
    [(16,49),(1576,52),(1584,53)],
    [(18,50),(30,54),(788,55),(797,52),(810,56),(1568,57),(2348,46)],
    [(16,48)],
    [(28,51)],
    [(16,58),(808,59)],
    [(796,55)],
    [(808,52)],
    [(796,56)],
    [],
    [(28,60)],
    [(16,61),(40,62),(808,63)],
    [],
    [(16,60)],
    [(16,61),(1576,64)],
    [(18,62),(788,65),(797,64),(810,66),(1568,67)],
    [],
    [(16,68),(808,69)],
    [(796,65)],
    [(28,63),(808,64)],
    [(796,66)],
    [(820,70)],
    [(820,71)],
    [(820,72)],
    [(16,73)],
    [(28,70),(796,71),(808,72)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(16,74)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(796,75)],
    [(28,75)],
    [(28,75)],
    [(16,75)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x85010120084820060401802060801410050785c0617080540215018481e06018181e05018140600080502012008142000040000200,24), pos := 0x80f02060c8101c36008301ef6008101f0788000047, neg := 0x494ac2b6303d00850012a534490002a45ac9 }
def cuts : List Bound := [p5816bk5.c.fact,pb58160k4.c.fact,p948129k4.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown noKnown p948129k4.claim) pb58160k4.claim) p5816bk5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 block4) (treeBlock_merge block8 block12)) (treeBlock_merge (treeBlock_merge block16 block20) (treeBlock_merge block24 (treeBlock_merge block28 block32)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block36 block40) (treeBlock_merge block44 (treeBlock_merge block48 block52))) (treeBlock_merge (treeBlock_merge block56 block60) (treeBlock_merge block64 (treeBlock_merge block68 block72)))))
end pb5816bk6

namespace pd681adk6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd681ad, goal := 0x9400a1, stock := [0xd,0x1a0,0x68000,0x108021,0x420084,0x840108,0xd00000], fuel := 6
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x401404050b00022170785c0617088502212018482c070101c22050781406050880006000b05c2c140b04804120781c0607040000400,24), pos := 0x1e00c01d80b000600ce21f43018030c07c0c200303, neg := 0x2040e08485067372f10808081b1a0880000244a515 }
def cuts : List Bound := [p681adk5.c.fact,pd681a0k5.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pd681a0k5.claim) p681adk5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pd681adk6

namespace pd6b5a0k6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd6b5a0, goal := 0x9414a0, stock := [0x1a0,0x3400,0x68000,0x108420,0x421080,0x842100,0xd00000], fuel := 6
  witnesses := [], count := 33
  forest := fun i => decodeNode 6 18 0xc51a6284a4b1162840ca1092c34c74c31c30c74992c1d88466201b0e04936118d8433610cd04036124b0362b0d8a8302a0e4b0262b080a8292c04ca81328040a8107c001d0006c001700 i
  links := linkRows #[[(92,0),(108,1),(116,2),(124,3)],
    [(42,4),(808,5),(810,6),(2348,7)],
    [(42,8),(1579,9),(2348,10)],
    [(42,11),(1578,12),(1579,13),(2348,14)],
    [(54,15),(820,16),(822,17),(1590,18),(2358,19),(3128,20)],
    [],
    [(1568,21),(1569,22)],
    [(2348,23)],
    [],
    [(797,24)],
    [(40,24)],
    [],
    [(796,25),(797,26)],
    [(28,25),(2348,27)],
    [(40,26)],
    [],
    [(808,28),(1576,29)],
    [(2348,30)],
    [(1576,31)],
    [(40,28)],
    [(40,29),(808,31)],
    [],
    [],
    [],
    [],
    [],
    [(788,32)],
    [],
    [(808,32)],
    [],
    [],
    [],
    [],
    []]
  sample := (0xb0302c0a0682822070b01410050885c1e17088502212078301e0a0b01c1a07088141e050b05c2c140b0481a0c04030100a0781c1a05,24), pos := 0x380c00340a0902c1a6c9345004020e0301c1c0f03, neg := 0xc808e024041ddacae001310213f30220041104000c }
def cuts : List Bound := [pd681a0k5.c.fact,pd6b400k5.c.fact,pd035a0k4.c.fact,p94a520k4.c.fact,pc63180k4.c.fact,p6b5a0k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown p6b5a0k3.claim) pc63180k4.claim) p94a520k4.claim) pd035a0k4.claim) pd6b400k5.claim) pd681a0k5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 1 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 block4) (treeBlock_merge block8 block12)) (treeBlock_merge (treeBlock_merge block16 block20) (treeBlock_merge block24 (treeBlock_merge block28 block32))))
end pd6b5a0k6

namespace pe739c0k6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xe739c0, goal := 0xa418c0, stock := [0x1c0,0x3800,0x70000,0x210840,0x421080,0x842100,0xe00000], fuel := 6
  witnesses := [], count := 33
  forest := fun i => decodeNode 6 18 0xc51a6284a4b1162840ca1092c34c74c31c30c74992c1d88466201b0e04936118d8433610cd04036124b0362b0d8a8302a0e4b0262b080a8292c04ca81328040a8107c001d0006c001700 i
  links := linkRows #[[(92,0),(108,1),(116,2),(124,3)],
    [(42,4),(808,5),(810,6),(2348,7)],
    [(42,8),(1579,9),(2348,10)],
    [(42,11),(1578,12),(1579,13),(2348,14)],
    [(54,15),(820,16),(822,17),(1590,18),(2358,19),(3128,20)],
    [],
    [(1568,21),(1569,22)],
    [(2348,23)],
    [],
    [(797,24)],
    [(40,24)],
    [],
    [(796,25),(797,26)],
    [(28,25),(2348,27)],
    [(40,26)],
    [],
    [(808,28),(1576,29)],
    [(2348,30)],
    [(1576,31)],
    [(40,28)],
    [(40,29),(808,31)],
    [],
    [],
    [],
    [],
    [],
    [(788,32)],
    [],
    [(808,32)],
    [],
    [],
    [],
    [],
    []]
  sample := (0x40482c0c08030220b0881c20060681810060885c2c15080541a15088481a0b0402c2c070681c2c17088542c12080481a0c040302c06,24), pos := 0xf0608088586801861776218008187006060f0181, neg := 0x40415183168658c9712420083ca828021484810202 }
def cuts : List Bound := [pe701c0k5.c.fact,pe73800k5.c.fact,pe039c0k4.c.fact,pa52940k4.c.fact,pc63180k4.c.fact,p739c0k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown p739c0k3.claim) pc63180k4.claim) pa52940k4.claim) pe039c0k4.claim) pe73800k5.claim) pe701c0k5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 1 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 block4) (treeBlock_merge block8 block12)) (treeBlock_merge (treeBlock_merge block16 block20) (treeBlock_merge block24 (treeBlock_merge block28 block32))))
end pe739c0k6

namespace p19ce720k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x19ce720, goal := 0x940420, stock := [0x320,0x6400,0xc8000,0x108420,0x842100,0x1084200,0x1900000], fuel := 4
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x98501c14068501014070481012098281a0a098141c05040141e170c05030120c0281e0a048281e05048142617098481c0a040281a05,24), pos := 0xf018100000000c1418f3ebe70c040803038600e061, neg := 0xe00cacebc3520030011408291586940051420a2 }
def cuts : List Bound := [p19c8320k4.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p19c8320k4.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p19ce720k4

namespace p1b0037bk4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1b0037b, goal := 0xb00061, stock := [0x1b,0x360,0x100021,0x200042,0x800108,0x1000210,0x1b00000], fuel := 4
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x485406150405002140401802060401406170205402150c05006060481406050c0001200018000814020180805008141000020000200,24), pos := 0xf1e040000000010000ccd020322fdf0e1c38000387, neg := 0x220080ab726b1484144009000000aa090455d4fb }
def cuts : List Bound := [p1a0035ak3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p1a0035ak3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p1b0037bk4

namespace p1bd801bk5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1bd801b, goal := 0xb40001, stock := [0x1b,0xd8000,0x108001,0x210002,0x840008,0x1080010,0x1b00000], fuel := 5
  witnesses := [], count := 11
  forest := fun i => decodeNode 4 15 0xa21943334305078d08141334106821d803a80370 i
  links := linkRows #[[(55,0),(117,1),(118,2)],
    [(52,3),(820,4)],
    [(40,5),(1588,6)],
    [(40,7),(820,8)],
    [],
    [],
    [(808,9)],
    [(28,9)],
    [(40,10)],
    [(28,10)],
    [],
    []]
  sample := (0x98500214020480212098001e170185c26150805408150085430140c04806120c00006000985c2014020502612080482000020000200,24), pos := 0xc7f0e0000000360c9801e000c81367300c18080307, neg := 0x1a00a95ab202050050a04d0400008d80dc726523 }
def cuts : List Bound := [p19c8019k4.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p19c8019k4.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge block0 (treeBlock_merge block4 block8))
end p1bd801bk5

namespace p1bd8360k5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1bd8360, goal := 0xb40060, stock := [0x360,0xd8000,0x108020,0x210040,0x840100,0x1080200,0x1b00000], fuel := 5
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xc0541e150485426140405010120981820060401826050801410050785c26150805430140c0481e060781412050985c2014098482012,24), pos := 0xf80f0c00000004088be3864018713404008303f070, neg := 0x800180b2459a0c9000012205400860536e6f2c9010 }
def cuts : List Bound := [pb58160k4.c.fact,p19c8320k4.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p19c8320k4.claim) pb58160k4.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p1bd8360k5

namespace p1ce7380k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1ce7380, goal := 0x841080, stock := [0x380,0x7000,0xe0000,0x421080,0x842100,0x1084200,0x1c00000], fuel := 4
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x401c1c170685c1c12040482c0c0881c12070885c301208848300c048302c070981c1c070681c2c170985c2c12098481c0c06830100c,24), pos := 0x60806000000078e078871f87186018041807830780, neg := 0x45450515b2ca8008306a45002a228700186890801 }
def cuts : List Bound := [pc63180k4.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pc63180k4.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p1ce7380k4

namespace p1d077a0k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1d077a0, goal := 0x9014a0, stock := [0x3a0,0x7400,0x100420,0x401080,0x802100,0x1004200,0x1d00000], fuel := 4
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xb0302c0a0682812070b0141c050401430140c030120c0c028120a0b01c1c070681c12050b05c2c14070301a0c040301c0a040281a05,24), pos := 0x100c000000000008090ce386f3147e0f03e1e0f01, neg := 0xc9a8c015f52422021bc808c000000024063512510a }
def cuts : List Bound := [pd035a0k4.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pd035a0k4.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p1d077a0k4

namespace p1de83a0k6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1de83a0, goal := 0x9400a0, stock := [0x3a0,0xe8000,0x108020,0x420080,0x840100,0x1080200,0x1d00000], fuel := 6
  witnesses := [], count := 124
  forest := fun i => decodeNode 7 19 0x28f0021e006330155e31ab6c6968c72d00e5a01cb265560046c3144e3348e6511c072299b3502469280c58a189943132860c6cbcc757b202e01c5c020ba50169942d31c5ac6cb18d1618eac01d58038b00496008ac010586389ccd131942501c4525879880f49a1d6343866870c70e31a1b32834668658d0bb20166342c05058ca0a8181362824c68424b063150c6201865430ca4618f0c314186502cca0499408028100381650824a0046290865210ca0218f0431d08638100d8201a84034092580d8d81b1503335066540cca4198e833140603a0c0441c9a8292c04c6c098d013150232a0465208c74118a020360405208024100402c380326c058d80b1a8162902c4004cd80994813280263a04c50081a8101e020240404408040105f000bc00174000f80 i
  links := linkRows #[[(31,0),(93,1),(94,2),(95,3)],
    [(8,4),(17,5),(18,6),(30,7),(53,8),(788,9),(797,10),(808,11),(809,12),(822,13),(1568,14),(1577,15),(1589,16),(1590,17),(2358,18),(3128,19)],
    [(8,20),(9,21),(41,22),(53,9),(54,23),(788,24),(797,25),(809,26),(810,27),(1578,28),(1588,29),(1590,30),(2348,31),(2357,32),(3128,5)],
    [(8,23),(17,33),(29,34),(53,4),(54,20),(788,35),(797,36),(809,37),(810,38),(821,39),(1578,40),(1590,41),(2348,42),(3128,6)],
    [(52,43),(53,44),(54,45),(796,46),(797,47),(798,48),(808,49),(809,50),(834,21),(1577,51),(2368,52),(2370,53)],
    [(28,54)],
    [],
    [],
    [(40,55),(808,56)],
    [(808,57)],
    [],
    [(808,58)],
    [(8,54),(18,55),(41,57),(788,59),(798,60),(809,61),(810,62),(1568,63),(1578,64),(2348,65)],
    [(796,58)],
    [(1588,64)],
    [(796,59)],
    [(28,56),(1588,66)],
    [(808,61),(1576,66)],
    [(796,62),(1576,67)],
    [(48,68),(820,64),(1576,67)],
    [(808,65)],
    [(808,69)],
    [(40,70),(1588,71),(1600,72)],
    [(8,70),(1588,73)],
    [],
    [(820,74)],
    [(808,75)],
    [(796,75),(1588,76)],
    [(796,77),(820,78),(1588,79)],
    [(796,77),(2356,80)],
    [(8,69),(9,71),(29,73),(788,74),(797,76),(798,78),(1568,81),(1577,80),(2348,82)],
    [],
    [(1588,81)],
    [(808,79),(1588,80)],
    [(28,83)],
    [(16,83),(52,54)],
    [],
    [(808,84)],
    [(796,84),(820,85)],
    [(796,86)],
    [(808,85)],
    [(796,86)],
    [(40,69)],
    [],
    [(16,87),(17,88),(18,89),(28,90),(29,91),(54,70),(797,92),(1588,93),(1590,94)],
    [(796,95),(808,96),(2368,97)],
    [(16,98),(28,99),(1600,100)],
    [(40,87),(41,95),(42,98),(797,101),(1590,102)],
    [(52,88),(808,103)],
    [(52,89),(808,104),(1576,105),(2368,106)],
    [(40,90),(41,96),(42,99),(797,105),(1590,72)],
    [(52,91),(796,103)],
    [(36,107),(52,92),(796,104),(808,105)],
    [(40,93),(41,97),(42,100),(798,106),(822,108)],
    [(40,94),(796,102),(820,71),(832,72)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(28,109)],
    [],
    [(808,110),(820,111)],
    [(28,110)],
    [(28,111)],
    [(8,110)],
    [],
    [],
    [],
    [(1576,112)],
    [(808,112)],
    [(808,112)],
    [(796,112)],
    [],
    [],
    [],
    [],
    [],
    [],
    [(17,113),(810,114)],
    [(28,115)],
    [(28,116),(796,117),(1588,118)],
    [(17,117),(794,119),(810,111)],
    [(16,115)],
    [(16,116),(28,117)],
    [(18,118),(42,120)],
    [(16,114),(40,110),(52,111)],
    [],
    [],
    [],
    [],
    [],
    [],
    [(24,121),(40,113)],
    [(28,114)],
    [(40,115)],
    [(24,121),(40,116)],
    [(40,117)],
    [(40,118)],
    [(796,121)],
    [(28,120)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(16,122),(40,123)],
    [],
    [],
    [],
    []]
  sample := (0x405010120881c12070b01426050401422170785c3014088503012088482c070981c22050781412050b05c26170b0502c12098481e07,24), pos := 0x81e0380000004198363006018e61c84018063e07c1, neg := 0x8542c145252c20000292d2c00808125ab93d20040 }
def cuts : List Bound := [pd681a0k5.c.fact,p19c8320k4.c.fact,p15a82a0k3.c.fact,p1ce0380k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown noKnown p1ce0380k3.claim) p15a82a0k3.claim) p19c8320k4.claim) pd681a0k5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block84 : treeBlock 84 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block88 : treeBlock 88 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block92 : treeBlock 92 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block96 : treeBlock 96 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block100 : treeBlock 100 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block104 : treeBlock 104 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block108 : treeBlock 108 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block112 : treeBlock 112 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block116 : treeBlock 116 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block120 : treeBlock 120 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block28 block32) (treeBlock_merge block36 block40)) (treeBlock_merge (treeBlock_merge block44 block48) (treeBlock_merge block52 block56)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block60 block64) (treeBlock_merge block68 block72)) (treeBlock_merge (treeBlock_merge block76 block80) (treeBlock_merge block84 block88))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block92 block96) (treeBlock_merge block100 block104)) (treeBlock_merge (treeBlock_merge block108 block112) (treeBlock_merge block116 block120)))))
end p1de83a0k6

namespace p1def400k6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1def400, goal := 0x941400, stock := [0x7400,0xe8000,0x108400,0x421000,0x842000,0x1084000,0x1d00000], fuel := 6
  witnesses := [], count := 124
  forest := fun i => decodeNode 7 19 0x28f0021e006330155e31ab6c6968c72d00e5a01cb265560046c3144e3348e6511c072299b3502469280c58a189943132860c6cbcc757b202e01c5c020ba50169942d31c5ac6cb18d1618eac01d58038b00496008ac010586389ccd131942501c4525879880f49a1d6343866870c70e31a1b32834668658d0bb20166342c05058ca0a8181362824c68424b063150c6201865430ca4618f0c314186502cca0499408028100381650824a0046290865210ca0218f0431d08638100d8201a84034092580d8d81b1503335066540cca4198e833140603a0c0441c9a8292c04c6c098d013150232a0465208c74118a020360405208024100402c380326c058d80b1a8162902c4004cd80994813280263a04c50081a8101e020240404408040105f000bc00174000f80 i
  links := linkRows #[[(31,0),(93,1),(94,2),(95,3)],
    [(8,4),(17,5),(18,6),(30,7),(53,8),(788,9),(797,10),(808,11),(809,12),(822,13),(1568,14),(1577,15),(1589,16),(1590,17),(2358,18),(3128,19)],
    [(8,20),(9,21),(41,22),(53,9),(54,23),(788,24),(797,25),(809,26),(810,27),(1578,28),(1588,29),(1590,30),(2348,31),(2357,32),(3128,5)],
    [(8,23),(17,33),(29,34),(53,4),(54,20),(788,35),(797,36),(809,37),(810,38),(821,39),(1578,40),(1590,41),(2348,42),(3128,6)],
    [(52,43),(53,44),(54,45),(796,46),(797,47),(798,48),(808,49),(809,50),(834,21),(1577,51),(2368,52),(2370,53)],
    [(28,54)],
    [],
    [],
    [(40,55),(808,56)],
    [(808,57)],
    [],
    [(808,58)],
    [(8,54),(18,55),(41,57),(788,59),(798,60),(809,61),(810,62),(1568,63),(1578,64),(2348,65)],
    [(796,58)],
    [(1588,64)],
    [(796,59)],
    [(28,56),(1588,66)],
    [(808,61),(1576,66)],
    [(796,62),(1576,67)],
    [(48,68),(820,64),(1576,67)],
    [(808,65)],
    [(808,69)],
    [(40,70),(1588,71),(1600,72)],
    [(8,70),(1588,73)],
    [],
    [(820,74)],
    [(808,75)],
    [(796,75),(1588,76)],
    [(796,77),(820,78),(1588,79)],
    [(796,77),(2356,80)],
    [(8,69),(9,71),(29,73),(788,74),(797,76),(798,78),(1568,81),(1577,80),(2348,82)],
    [],
    [(1588,81)],
    [(808,79),(1588,80)],
    [(28,83)],
    [(16,83),(52,54)],
    [],
    [(808,84)],
    [(796,84),(820,85)],
    [(796,86)],
    [(808,85)],
    [(796,86)],
    [(40,69)],
    [],
    [(16,87),(17,88),(18,89),(28,90),(29,91),(54,70),(797,92),(1588,93),(1590,94)],
    [(796,95),(808,96),(2368,97)],
    [(16,98),(28,99),(1600,100)],
    [(40,87),(41,95),(42,98),(797,101),(1590,102)],
    [(52,88),(808,103)],
    [(52,89),(808,104),(1576,105),(2368,106)],
    [(40,90),(41,96),(42,99),(797,105),(1590,72)],
    [(52,91),(796,103)],
    [(36,107),(52,92),(796,104),(808,105)],
    [(40,93),(41,97),(42,100),(798,106),(822,108)],
    [(40,94),(796,102),(820,71),(832,72)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(28,109)],
    [],
    [(808,110),(820,111)],
    [(28,110)],
    [(28,111)],
    [(8,110)],
    [],
    [],
    [],
    [(1576,112)],
    [(808,112)],
    [(808,112)],
    [(796,112)],
    [],
    [],
    [],
    [],
    [],
    [],
    [(17,113),(810,114)],
    [(28,115)],
    [(28,116),(796,117),(1588,118)],
    [(17,117),(794,119),(810,111)],
    [(16,115)],
    [(16,116),(28,117)],
    [(18,118),(42,120)],
    [(16,114),(40,110),(52,111)],
    [],
    [],
    [],
    [],
    [],
    [],
    [(24,121),(40,113)],
    [(28,114)],
    [(40,115)],
    [(24,121),(40,116)],
    [(40,117)],
    [(40,118)],
    [(796,121)],
    [(28,120)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(16,122),(40,123)],
    [],
    [],
    [],
    []]
  sample := (0x68501c120b0302c0a098281a0a0885c1e170c05022140c04822120c0301e0c0c0281e0a0b05c26170b0502c12098481c0c068301c0a,24), pos := 0x83c0e00000004330d8200c069cc3214030183c0f07, neg := 0x30aab048aa4d8400023250b00105000b5548c40007 }
def cuts : List Bound := [pd6b400k5.c.fact,p19ce400k4.c.fact,p15ad400k3.c.fact,p1ce7000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown noKnown p1ce7000k3.claim) p15ad400k3.claim) p19ce400k4.claim) pd6b400k5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block84 : treeBlock 84 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block88 : treeBlock 88 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block92 : treeBlock 92 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block96 : treeBlock 96 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block100 : treeBlock 100 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block104 : treeBlock 104 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block108 : treeBlock 108 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block112 : treeBlock 112 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block116 : treeBlock 116 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block120 : treeBlock 120 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block28 block32) (treeBlock_merge block36 block40)) (treeBlock_merge (treeBlock_merge block44 block48) (treeBlock_merge block52 block56)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block60 block64) (treeBlock_merge block68 block72)) (treeBlock_merge (treeBlock_merge block76 block80) (treeBlock_merge block84 block88))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block92 block96) (treeBlock_merge block100 block104)) (treeBlock_merge (treeBlock_merge block108 block112) (treeBlock_merge block116 block120)))))
end p1def400k6

namespace pf781efk7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf781ef, goal := 0xb400e1, stock := [0xf,0x1e0,0x78000,0x108021,0x210042,0x420084,0x840108,0xf00000], fuel := 7
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x81c1e060181822050781406050880006000b05c22150b05020140b0482012010481e070181c2c06010180205080001000010000200,24), pos := 0xf000008e008001806040601f301f000e00fc01f003000f, neg := 0xa84025008412ea628014194801005a5508000004a502b3 }
def cuts : List Bound := [pb5816bk6.c.fact,pd681adk6.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pd681adk6.claim) pb5816bk6.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pf781efk7

namespace p1bd837bk7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1bd837b, goal := 0xb40061, stock := [0x1b,0x360,0xd8000,0x108021,0x210042,0x840108,0x1080210,0x1b00000], fuel := 7
  witnesses := [], count := 245
  forest := fun i => decodeNode 8 20 0x28dd008d601cd0340c0328c031cc0628bc328bc328bb31dba01cb9010b901cb6010b6340b431cb4328b2328b131db001cae340ad31cad034a4334a03149f334970109462092315923149202992012920089201c913288e3288d3288c0348c3347a3347901c75328726346564c576345762857934536345363452629513285031c506294f3324f32a4f3294f3284f31e4f31d4f31c4f0364f3284e31c4e0344e6294d3324d3294d31e4d31d4d31c4d3284c0404c3324b31e4b628456404463443640426344231c3f92c3d6213d6203d3353d32a3d3293d31e3d3143d3283c01c3a92c39620393353931e3931d39314390353901e3901d3901c39011390083963438340383283802838040379403303432628306402f6402e6342e6402d6342dc3c2b328296282792c266352662a26620263352631e2631d26314260352601d26011260082663425340250402402824940219401e6281e6341c6341b634199351892c18629186201832a183291831418340179341394011940106340c6280a6340901c0733406010069350563e0563605635056340562a056290562805342053400504205040050360503405c3804936049350492c0464104636046350462a0462904620043410432a04329043280431d0431404036040340401e0401204c380394103936039350392c0364103636036350362a036290362003341033290331d0331403036030340301e0301203c4102c3802936029350292c02636026350262a02629026200202a0202802f4401c4201c4101c38019420194101936019350192c01642016350162901620013360132a0131e0102a0101e010bf000be000bd000bb0003f00 i
  links := linkRows #[[(63,0),(187,1),(189,2),(190,3),(191,4)],
    [(30,5),(42,6),(798,7),(810,8),(822,9),(1568,10),(1577,11),(1589,12),(1602,13),(2348,14),(2357,15),(2358,16),(2369,17),(2370,18),(3128,19),(3137,20),(3138,21),(3908,22)],
    [(40,23),(42,24),(1568,25),(1577,26),(1578,27),(1589,28),(1590,29),(2348,30),(2357,31),(2358,32),(3128,33),(3137,34)],
    [(18,35),(30,36),(52,37),(54,38),(788,39),(797,40),(809,41),(833,42),(1568,43),(1577,44),(1578,45),(1589,46),(1590,47),(1601,48),(2348,49),(2357,50),(2358,51),(2369,52),(3128,53)],
    [(18,54),(30,55),(52,56),(54,57),(788,58),(797,59),(808,60),(809,61),(810,62),(833,63),(1568,64),(1577,65),(1578,66),(1589,67),(1590,68),(1601,69),(2348,70),(2357,71),(2358,72),(3128,73)],
    [(52,74),(54,75),(64,76),(66,77),(832,78),(834,79),(1576,80),(1577,81),(1578,82),(1588,83),(1589,84),(1590,85),(1598,86),(2357,87)],
    [(16,88),(820,89)],
    [(28,90)],
    [(16,88)],
    [(28,90),(1588,91)],
    [(1576,92)],
    [],
    [(1588,93)],
    [(28,89),(1576,93)],
    [],
    [],
    [(808,91),(2368,94)],
    [(808,92),(2368,95)],
    [(2356,94)],
    [(2356,96)],
    [],
    [(2356,95)],
    [(2356,96)],
    [(832,97)],
    [(788,98),(809,99),(810,100),(1568,101),(1577,102),(2348,103),(2357,104)],
    [(1588,105)],
    [(28,98)],
    [(1588,106)],
    [(1588,107)],
    [(40,99),(1576,106)],
    [(28,100),(1576,108),(2368,109)],
    [],
    [(40,105),(1576,107)],
    [(1576,108),(2368,110)],
    [(40,103)],
    [(40,104),(1588,109),(2356,110)],
    [(40,111),(64,112)],
    [(832,113),(1588,114)],
    [(8,115),(17,116),(29,117),(53,118),(788,119),(797,120),(798,121),(809,114),(821,122),(1568,123),(1578,124),(1589,125),(2348,126)],
    [(1576,127)],
    [(40,115)],
    [(52,116),(808,128)],
    [(16,111),(52,117),(796,128)],
    [(16,112),(52,118),(3132,129)],
    [(40,119)],
    [(52,120),(1588,130),(1600,131)],
    [(52,121),(1588,132),(1600,133)],
    [(52,114),(1576,130),(1600,134)],
    [(1576,135)],
    [(28,113),(52,122),(1576,131),(1588,134)],
    [(40,123),(52,136)],
    [(1576,132),(2368,137)],
    [(40,127),(1576,135)],
    [(52,125),(1576,133),(2356,137)],
    [],
    [(64,138)],
    [(40,139),(808,140),(832,141),(1588,142)],
    [(8,143),(17,144),(28,145),(29,146),(30,147),(53,148),(788,149),(797,150),(798,151),(809,142),(821,152),(1568,153),(2348,154)],
    [(28,155)],
    [(40,143)],
    [(52,144),(808,156)],
    [(18,139),(40,145),(42,155),(788,157),(798,158),(809,159),(810,160),(821,161),(1568,162),(1569,163),(2348,164)],
    [(52,146),(796,156)],
    [(52,147),(796,165)],
    [(16,138),(52,148)],
    [(40,149),(796,157)],
    [(28,140),(52,150),(1588,166),(1600,167)],
    [(52,151),(796,165),(1588,168)],
    [(52,142),(808,159),(1576,166),(1600,169)],
    [(796,160),(1576,170)],
    [(28,141),(52,152),(808,161),(1576,167),(1588,169)],
    [(40,153)],
    [(1576,168)],
    [(1576,170)],
    [(808,164)],
    [(798,171),(818,172)],
    [(64,173),(808,174)],
    [(796,175),(797,176),(798,177),(809,178),(818,179),(1577,180)],
    [(52,181),(796,182),(808,183),(816,179)],
    [(42,173),(54,184),(796,185),(797,186),(798,187),(808,188),(809,189),(810,190),(818,191),(1577,192)],
    [(52,181),(796,193),(808,194),(816,191)],
    [(52,175),(54,182),(820,185),(822,193),(1577,195)],
    [(64,176),(832,186),(1588,196)],
    [(52,171),(64,177),(832,187),(1588,197),(2356,198)],
    [(54,183),(820,188),(822,194),(1577,198)],
    [(64,178),(832,189),(1576,196)],
    [(40,174),(832,190)],
    [(52,172),(64,179),(832,191),(1576,199),(1588,200),(1612,201)],
    [(64,180),(832,192),(1576,197),(1588,198)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(1588,202)],
    [],
    [],
    [],
    [(808,202)],
    [],
    [],
    [],
    [],
    [(28,202)],
    [],
    [],
    [],
    [(808,203)],
    [(820,203)],
    [],
    [(28,204)],
    [(16,204)],
    [],
    [],
    [(820,205)],
    [(820,206)],
    [(796,205),(808,203)],
    [],
    [],
    [(796,206)],
    [],
    [],
    [(40,204)],
    [],
    [],
    [(40,205)],
    [],
    [(40,206)],
    [(40,203)],
    [],
    [],
    [],
    [],
    [(52,207),(808,208)],
    [(808,209)],
    [(28,207),(808,210)],
    [(28,208),(796,209),(820,210)],
    [],
    [(28,211)],
    [(8,212),(18,213),(29,208),(41,214),(788,215),(789,216),(1568,217)],
    [(16,211)],
    [(16,218)],
    [],
    [(16,212)],
    [(808,209),(820,219)],
    [(16,218)],
    [(28,214),(796,219),(808,210)],
    [],
    [(28,217)],
    [],
    [(40,211)],
    [(28,212)],
    [(40,213),(788,220)],
    [(40,208),(820,221)],
    [],
    [(16,207),(40,214),(808,221)],
    [(28,215)],
    [(40,216),(52,222),(796,220)],
    [],
    [(40,218)],
    [(40,209)],
    [(40,219)],
    [],
    [(40,210),(796,221)],
    [],
    [],
    [(796,223),(832,224)],
    [(28,225)],
    [(52,225)],
    [(797,226)],
    [(808,227)],
    [(808,228)],
    [(796,227)],
    [(796,229),(832,230)],
    [(796,228)],
    [(16,231),(28,232)],
    [(40,231)],
    [(40,232)],
    [(16,233),(28,234)],
    [(42,233),(797,235)],
    [(808,236)],
    [(808,237),(1576,238)],
    [(42,234),(797,238)],
    [(796,236)],
    [(28,225)],
    [(796,239),(808,240),(832,241)],
    [(796,237),(808,238)],
    [(40,231)],
    [(40,232)],
    [(52,226),(820,235)],
    [(52,227),(820,236)],
    [(52,228),(820,237)],
    [(820,238)],
    [(40,223),(52,229),(820,239)],
    [(820,240)],
    [(40,224),(52,230),(820,241)],
    [],
    [],
    [],
    [],
    [],
    [(28,242)],
    [(40,242)],
    [],
    [(16,242)],
    [],
    [],
    [(8,243)],
    [(28,242)],
    [],
    [(16,243)],
    [],
    [],
    [],
    [(28,243),(40,244)],
    [(28,242)],
    [(16,244)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x85430140c04806120781806060781412050181430000480006000985c2014020502612080480806020140205080001000020000200,24), pos := 0xc00e000000003009808c004043f63f3001800f807000700f, neg := 0x604000616b621490048004990a00000a0d88012004949273 }
def cuts : List Bound := [pb5816bk6.c.fact,pd837bk5.c.fact,p1bd801bk5.c.fact,p1bd8360k5.c.fact,p1b0037bk4.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown p1b0037bk4.claim) p1bd8360k5.claim) p1bd801bk5.claim) pd837bk5.claim) pb5816bk6.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block84 : treeBlock 84 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block88 : treeBlock 88 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block92 : treeBlock 92 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block96 : treeBlock 96 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block100 : treeBlock 100 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block104 : treeBlock 104 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block108 : treeBlock 108 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block112 : treeBlock 112 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block116 : treeBlock 116 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block120 : treeBlock 120 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block124 : treeBlock 124 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block128 : treeBlock 128 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block132 : treeBlock 132 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block136 : treeBlock 136 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block140 : treeBlock 140 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block144 : treeBlock 144 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block148 : treeBlock 148 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block152 : treeBlock 152 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block156 : treeBlock 156 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block160 : treeBlock 160 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block164 : treeBlock 164 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block168 : treeBlock 168 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block172 : treeBlock 172 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block176 : treeBlock 176 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block180 : treeBlock 180 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block184 : treeBlock 184 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block188 : treeBlock 188 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block192 : treeBlock 192 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block196 : treeBlock 196 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block200 : treeBlock 200 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block204 : treeBlock 204 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block208 : treeBlock 208 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block212 : treeBlock 212 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block216 : treeBlock 216 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block220 : treeBlock 220 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block224 : treeBlock 224 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block228 : treeBlock 228 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block232 : treeBlock 232 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block236 : treeBlock 236 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block240 : treeBlock 240 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block244 : treeBlock 244 1 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block28 block32) (treeBlock_merge block36 block40)) (treeBlock_merge (treeBlock_merge block44 block48) (treeBlock_merge block52 block56)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block60 block64) (treeBlock_merge block68 block72)) (treeBlock_merge (treeBlock_merge block76 block80) (treeBlock_merge block84 block88))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block92 block96) (treeBlock_merge block100 block104)) (treeBlock_merge (treeBlock_merge block108 block112) (treeBlock_merge block116 block120))))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block124 (treeBlock_merge block128 block132)) (treeBlock_merge (treeBlock_merge block136 block140) (treeBlock_merge block144 block148))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block152 block156) (treeBlock_merge block160 block164)) (treeBlock_merge (treeBlock_merge block168 block172) (treeBlock_merge block176 block180)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block184 block188) (treeBlock_merge block192 block196)) (treeBlock_merge (treeBlock_merge block200 block204) (treeBlock_merge block208 block212))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block216 block220) (treeBlock_merge block224 block228)) (treeBlock_merge (treeBlock_merge block232 block236) (treeBlock_merge block240 block244))))))
end p1bd837bk7

namespace p1def7a0k7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1def7a0, goal := 0x9414a0, stock := [0x3a0,0x7400,0xe8000,0x108420,0x421080,0x842100,0x1084200,0x1d00000], fuel := 7
  witnesses := [], count := 213
  forest := fun i => decodeNode 8 20 0x1ccf324c801cc601cc031cb7624b03309232890028903288d0288d31c823287e92c7b62a7b6257b3287892c7732a773287592c716257192c6d32a6d620613266131461628603285d0285d0105d3285c01c5b01c5a028599305431c52328503284f0104b334436263f6203f31e3f3143f01e3f01d3f0123f0083f334390343992c2a6202a32a2a31e2a3142a0292a01e2a0082a010220282101c2001c1fc381ac38186291862018c3816936169311662016c381593115c38146201463413c381292c126361262a1262912620126281134011c381063610620103361031e1031d1031c10c380f6360f3360f3340f6340e3400e3340ec380d32a0d3280dc380c6360c32a0c3280cc380b6200b3360b3140b93c0a6340a63209629096200933609329093280931e0931d093140901e0901d090120901109008099320892c086360862a08629086200832a083290831e0831d08314080400731c0604006c380592c056360562a05620053350532a053290531e0531405036050340502a056400462804340043280402804c380392c036360362a0362903620033350332a0331e0331d03314030360302a0301e0301c0392c026200232a0231e0231d02314020290201e0201d02012020110200802c38019370192d0192c01637016360162b0162a016290162001337013350132b0132a013290131f0131e0131d013140103701036010350102b0101f0101d010130101101008010bc00 i
  links := linkRows #[[(188,0)],
    [(8,1),(17,2),(19,3),(29,4),(31,5),(43,6),(53,7),(54,8),(55,9),(788,10),(797,11),(798,12),(799,13),(809,14),(810,15),(811,16),(821,17),(823,18),(1568,19),(1577,20),(1578,21),(1579,22),(1590,23),(1591,24),(2348,25),(2349,26),(2359,27),(3128,28)],
    [(8,29),(17,30),(18,31),(29,32),(30,33),(41,34),(788,35),(797,36),(798,37),(810,38),(1568,39),(2348,40)],
    [(28,41),(30,42),(42,43),(54,44),(788,45),(797,46),(798,47),(810,48),(821,49),(1568,50),(1577,51),(1578,52),(1590,53),(2348,54),(3128,55)],
    [(40,56),(808,57),(832,58),(1576,59),(1600,60)],
    [(16,41),(18,56),(42,61),(52,62),(54,63),(788,64),(797,59),(798,65),(809,66),(810,67),(821,68),(1568,69),(1578,70),(1590,71),(2348,72),(3128,73)],
    [(16,42),(64,74),(796,75),(808,47)],
    [(16,43),(28,61),(64,76),(820,48),(1588,70)],
    [(28,62),(30,74),(42,76),(788,77),(797,78),(798,79),(809,80),(810,81),(821,60),(1568,82),(1577,83),(1578,84),(1590,85),(2348,86),(2354,87)],
    [(8,88),(17,89),(18,90),(29,91),(30,92),(788,93),(797,94),(798,95),(808,96),(809,97),(822,98),(1568,99),(1577,100),(1586,101)],
    [(16,44),(28,63),(1588,102),(1600,71),(2364,103)],
    [(8,29),(17,64),(53,77),(54,88),(788,104),(822,105),(1568,106),(3128,107)],
    [(8,30),(17,57),(29,59),(53,78),(54,89),(808,108),(810,109),(1590,110),(3128,111)],
    [(8,31),(17,75),(29,47),(53,79),(54,90),(808,112),(810,113),(3128,114)],
    [(820,115),(832,116),(1588,117)],
    [(8,32),(29,66),(53,80),(54,91),(796,108),(798,115),(820,118),(822,119),(1590,120),(3128,121)],
    [(8,33),(17,67),(41,48),(53,81),(54,92),(796,122),(797,123),(798,124),(822,125),(1568,126),(1590,127),(3128,128)],
    [(796,109),(832,129),(1576,130)],
    [(8,34),(17,58),(29,68),(53,60),(798,116),(808,118),(810,129),(1568,131),(1577,132),(1578,133),(1590,134),(2348,135),(3128,136)],
    [(808,119),(1588,137),(1600,110)],
    [(8,35),(17,50),(53,82),(54,93),(788,104),(821,131),(1568,138),(3128,139)],
    [(8,36),(17,51),(53,83),(54,94),(796,112),(797,117),(821,132),(2353,140),(3128,141)],
    [(8,37),(17,52),(41,70),(53,84),(54,95),(796,122),(797,130),(798,124),(821,133),(1568,142),(2353,143),(2358,144),(3128,145)],
    [(796,113),(808,123)],
    [(8,38),(17,53),(40,96),(41,102),(53,71),(788,105),(797,120),(798,125),(809,137),(821,110),(1568,146),(1577,147),(1589,144),(3128,148)],
    [(52,97)],
    [(8,39),(17,54),(29,72),(53,86),(54,99),(788,106),(821,135),(1568,138),(1590,146),(3128,149)],
    [(808,126),(1576,142)],
    [(52,100),(808,127),(1588,147),(1600,144)],
    [(8,40),(29,55),(41,73),(1568,107),(1577,111),(1578,114),(1589,121),(1590,128),(2348,139),(2357,141),(2358,145),(3128,149)],
    [],
    [(28,150)],
    [(28,151)],
    [(16,150),(40,152)],
    [(16,153)],
    [(28,152)],
    [],
    [(16,151)],
    [(16,153)],
    [],
    [],
    [],
    [(8,154),(30,155),(41,156),(788,157),(798,158),(810,159),(1568,160),(2348,161)],
    [],
    [(808,158)],
    [(820,159)],
    [(16,154)],
    [],
    [],
    [(16,155)],
    [(28,156)],
    [],
    [],
    [(40,158)],
    [(52,159)],
    [(28,160)],
    [(40,161)],
    [(52,162),(820,163)],
    [],
    [(28,162)],
    [],
    [(28,163)],
    [(40,155)],
    [(8,164),(18,165),(29,166),(30,167),(41,163),(788,168),(798,169),(1568,170),(1574,171)],
    [],
    [(52,164)],
    [(52,165)],
    [(52,166),(820,172)],
    [(40,155),(52,167)],
    [(16,162),(52,163),(808,172)],
    [(16,157),(52,168)],
    [(16,158),(52,169)],
    [(16,159)],
    [(16,160),(52,170)],
    [(28,161)],
    [(16,173)],
    [(52,173)],
    [(808,169)],
    [(16,164)],
    [(808,174)],
    [(16,173),(808,175)],
    [(28,166),(796,174)],
    [(16,167),(796,176)],
    [],
    [(796,175),(2352,177)],
    [(40,169),(796,176)],
    [],
    [(28,170)],
    [(28,171)],
    [(40,178)],
    [(28,179)],
    [(28,180)],
    [(16,179),(808,181)],
    [(16,182),(40,183),(808,184)],
    [],
    [(16,180)],
    [(16,182),(1576,185)],
    [(8,178),(17,181),(18,183),(788,186),(797,185),(806,187),(1568,188)],
    [],
    [],
    [(808,186)],
    [(28,184),(808,185)],
    [(808,187)],
    [],
    [],
    [],
    [(40,178)],
    [],
    [],
    [(8,150),(41,174),(42,179),(810,189),(2348,190)],
    [],
    [(796,189)],
    [(1588,190)],
    [(8,151),(41,175),(42,180),(1573,191),(2348,192)],
    [],
    [(1588,192)],
    [],
    [(808,193)],
    [(820,193)],
    [(8,152),(17,172),(810,194),(2348,195)],
    [(808,196),(820,189)],
    [(40,181),(808,196),(820,189)],
    [(1576,190)],
    [(8,153),(41,176),(42,182),(1573,197),(1578,198),(2348,199)],
    [],
    [],
    [(40,183),(808,200),(820,198)],
    [],
    [(40,184),(808,200),(820,198)],
    [(1576,199)],
    [(796,201)],
    [(820,201)],
    [],
    [(796,193)],
    [(796,201)],
    [(796,194)],
    [],
    [(1588,195)],
    [(796,196)],
    [],
    [],
    [(40,202),(796,191),(808,203)],
    [(1576,192)],
    [],
    [(40,204),(796,197),(808,205)],
    [(40,185),(796,198)],
    [(816,206),(1576,199)],
    [(40,186)],
    [(796,200)],
    [(820,188)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(1572,207)],
    [],
    [(796,207)],
    [],
    [],
    [],
    [],
    [(796,208)],
    [(28,208)],
    [(28,208)],
    [(16,208)],
    [],
    [],
    [],
    [],
    [],
    [(28,209)],
    [],
    [],
    [],
    [],
    [],
    [(28,210)],
    [(28,208)],
    [(804,211)],
    [],
    [],
    [(16,209)],
    [],
    [(16,210)],
    [],
    [(28,212),(1576,211)],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x7830120c0c0281e0a048282c070981c1c070681c22050781412050b05c26170b0502c12098481c0c06830100c07028100a0781c1a05,24), pos := 0xe00000000000d80c7807238720d000180f8007c07f003, neg := 0x240b006b14c8008035044b00902002926482018069481014 }
def cuts : List Bound := [pd6b5a0k6.c.fact,p1de83a0k6.c.fact,p1def400k6.c.fact,pef7a0k4.c.fact,p19ce720k4.c.fact,p1ce7380k4.c.fact,p1d077a0k4.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown p1d077a0k4.claim) p1ce7380k4.claim) p19ce720k4.claim) pef7a0k4.claim) p1def400k6.claim) p1de83a0k6.claim) pd6b5a0k6.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block84 : treeBlock 84 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block88 : treeBlock 88 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block92 : treeBlock 92 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block96 : treeBlock 96 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block100 : treeBlock 100 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block104 : treeBlock 104 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block108 : treeBlock 108 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block112 : treeBlock 112 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block116 : treeBlock 116 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block120 : treeBlock 120 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block124 : treeBlock 124 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block128 : treeBlock 128 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block132 : treeBlock 132 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block136 : treeBlock 136 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block140 : treeBlock 140 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block144 : treeBlock 144 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block148 : treeBlock 148 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block152 : treeBlock 152 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block156 : treeBlock 156 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block160 : treeBlock 160 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block164 : treeBlock 164 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block168 : treeBlock 168 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block172 : treeBlock 172 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block176 : treeBlock 176 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block180 : treeBlock 180 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block184 : treeBlock 184 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block188 : treeBlock 188 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block192 : treeBlock 192 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block196 : treeBlock 196 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block200 : treeBlock 200 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block204 : treeBlock 204 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block208 : treeBlock 208 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block212 : treeBlock 212 1 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge block12 (treeBlock_merge block16 block20))) (treeBlock_merge (treeBlock_merge block24 (treeBlock_merge block28 block32)) (treeBlock_merge (treeBlock_merge block36 block40) (treeBlock_merge block44 block48)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block52 (treeBlock_merge block56 block60)) (treeBlock_merge (treeBlock_merge block64 block68) (treeBlock_merge block72 block76))) (treeBlock_merge (treeBlock_merge block80 (treeBlock_merge block84 block88)) (treeBlock_merge (treeBlock_merge block92 block96) (treeBlock_merge block100 block104))))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block108 (treeBlock_merge block112 block116)) (treeBlock_merge block120 (treeBlock_merge block124 block128))) (treeBlock_merge (treeBlock_merge block132 (treeBlock_merge block136 block140)) (treeBlock_merge (treeBlock_merge block144 block148) (treeBlock_merge block152 block156)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block160 (treeBlock_merge block164 block168)) (treeBlock_merge (treeBlock_merge block172 block176) (treeBlock_merge block180 block184))) (treeBlock_merge (treeBlock_merge block188 (treeBlock_merge block192 block196)) (treeBlock_merge (treeBlock_merge block200 block204) (treeBlock_merge block208 block212))))))
end p1def7a0k7

namespace pf7bdefk8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf7bdef, goal := 0xb41ce1, stock := [0xf,0x1e0,0x3c00,0x78000,0x108421,0x210842,0x421084,0x842108,0xf00000], fuel := 8
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x18002c17088542c14080502c1208048041206830100c0782c060b04028040a0781c06070b0180406068140205080001000010000200,24), pos := 0x78000047000000c3002030c0980c3f07000000fc000003f080000f, neg := 0x54008080d9247504c20a00190022002a2208008020004804811553 }
def cuts : List Bound := [pf781efk7.c.fact,pd6b5a0k6.c.fact,pe739c0k6.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown noKnown pe739c0k6.claim) pd6b5a0k6.claim) pf781efk7.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pf7bdefk8

namespace p1ff83ffk8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1ff83ff, goal := 0xb400e1, stock := [0x1f,0x3e0,0xf8000,0x108021,0x210042,0x420084,0x840108,0x1080210,0x1f00000], fuel := 8
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x480006000b05c2617088542c140805008140b04826120804804120781c06070b0180806010180805008142000040000800010000200,24), pos := 0x3f000000000030f000000c00080380c7007f00f000000fe0c0001f, neg := 0x2482009141444004082c92820220310008001a68108000084115e7 }
def cuts : List Bound := [pf781efk7.c.fact,p1bd837bk7.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p1bd837bk7.claim) pf781efk7.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p1ff83ffk8

namespace p1ffffffk9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1ffffff, goal := 0xb41ce1, stock := [0x1f,0x3e0,0x7c00,0xf8000,0x108421,0x210842,0x421084,0x842108,0x1084210,0x1f00000], fuel := 9
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x70301a0c04030080c0782c120b0182c1c0a04028040a0781c06070b0181c06020180406068140805008142000040000800010000200,24), pos := 0xf030000e0f0001c0ff000000ffc000003fe000001f, neg := 0x800950644629088004902000031082000082010c10480248008125367 }
def cuts : List Bound := [pf7bdefk8.c.fact,p1ff83ffk8.c.fact,p1def7a0k7.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown noKnown p1def7a0k7.claim) p1ff83ffk8.claim) pf7bdefk8.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p1ffffffk9


def inputWords : List (BitVec 25) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
def targetWord : BitVec 25 := 11803873
def rowIndex (k : Fin 25) : Fin 5 := ⟨k.val / 5, by omega⟩
def columnIndex (k : Fin 25) : Fin 5 := ⟨k.val % 5, Nat.mod_lt _ (by decide)⟩

theorem inputProfile : ∀ k : Fin 25, inputWords.map (fun v => v.getLsbD k.val) =
    PEqualNP.Represents.oneEach (rowIndex k) (columnIndex k) := by decide +kernel

theorem targetProfile : ∀ k : Fin 25, targetWord.getLsbD k.val =
    Nat.testBit 11803873 (5 * (rowIndex k).val + (columnIndex k).val) := by decide +kernel

theorem transfer (cert : Lower (fullMask 25) (inputWords.map BitVec.toNat) targetWord.toNat 10)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C)
    (rep : PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803873 (5 * i.val + j.val)) C) :
    10 ≤ C.size := by
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds inputWords C.gates fan
  let eb := C.gates.foldl hcsStep inputWords
  have same : eb.getD C.output 0 = targetWord := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let k : Fin 25 := ⟨j, hj⟩
    have hbank := inputProfile k
    have hfg := targetProfile k
    have hbits := hcsFoldBits inputWords k C.gates fan
    have hevj := rep (rowIndex k) (columnIndex k)
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun z => w.getD z false)])
      (PEqualNP.Represents.oneEach (rowIndex k) (columnIndex k))).getD C.output false =
      Nat.testBit 11803873 (5 * (rowIndex k).val + (columnIndex k).val) at hevj
    rw [← hbank, ← hbits] at hevj
    change (eb.getD C.output 0).getLsbD k.val = targetWord.getLsbD k.val
    rw [hfg, ← hevj, ← hcsGetDBit]
  have av : AvailableWord (fullMask 25) (vs ++ inputWords.map BitVec.toNat) targetWord.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := cert vs built av
  change 10 ≤ C.gates.length
  omega

theorem wordLower : Lower (fullMask 25) (inputWords.map BitVec.toNat) targetWord.toNat 10 := by
  have h : Lower (fullMask 25) p1ffffffk9.c.stock targetWord.toNat 10 :=
    hcsLowerEq (by decide +kernel) rfl (by decide +kernel) p1ffffffk9.claim
  apply lowerWeaken h
  have inc : (inputWords.map BitVec.toNat).all (fun w => decide (w ∈ p1ffffffk9.c.stock)) = true :=
    by decide +kernel
  intro w hw
  exact Or.inr (Or.inr (of_decide_eq_true ((List.all_eq_true.mp inc) w hw)))


end PEqualNP.Outside.V_meta_123740__k10.Certificates
namespace PEqualNP.Outside.V_meta_123740__k10

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit where
  gates := [⟨.or, [4, 3]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.not, [17]⟩, ⟨.or, [16, 18]⟩]
  output := 19

theorem witnessLegal : FanInTwo witness := by
  intro z hz
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem readsBack : NestedCover.ReadsBack 10 witness := by
  intro k hk a ha
  change k < 10 at hk
  interval_cases k <;> simp [witness, NestedCover.gateAt] at ha ⊢ <;> omega

theorem witnessSize : witness.size = 10 := by rfl

set_option maxRecDepth 8000 in
theorem computes : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803873 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.V_meta_123740__k10

open PEqualNP.Outside.V_meta_123740__k10

theorem PEqualNP.Outside.V_meta_123740__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803873 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803873 (5 * i.val + j.val)) C →
  10 ≤ C.size) := by
  refine ⟨⟨witness, witnessLegal, readsBack, witnessSize.le, computes⟩, ?_⟩
  intro C fan _ rep
  exact PEqualNP.Outside.V_meta_123740__k10.Certificates.transfer PEqualNP.Outside.V_meta_123740__k10.Certificates.wordLower C fan rep
