import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124109__k13.CertificateKernel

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

end PEqualNP.Outside.V_meta_124109__k13.CertificateKernel

namespace PEqualNP.Outside.V_meta_124109__k13.Certificates
open PEqualNP.Outside.V_meta_124109__k13.CertificateKernel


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

namespace pd8006180000k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd8006180000, goal := 0x6080000, stock := [0x8000180000,0x10006000000,0x40002080000,0x80004100000], fuel := 3
  witnesses := [(0x8000180000,19,42),(0x10006000000,25,42),(0x40002080000,19,39),(0x80004100000,26,40)], count := 2
  forest := fun i => decodeNode 2 8 0xa13c i
  links := linkRows #[[(15,0)],
    [(40,1)],
    []]
  sample := (0x4e1a13864501315064541315868501a0a06856191406428191584c4e130a04c541a,15), pos := 0x8702f1fb5f8940e, neg := 0x5b430048906096 }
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
end pd8006180000k3

namespace p14500000a00ak3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x14500000a00a, goal := 0xa002, stock := [0x100000000a,0x400000a000,0x40000002002,0x100000008008], fuel := 3
  witnesses := [(0x100000000a,1,42),(0x400000a000,13,42),(0x40000002002,1,36),(0x100000008008,15,38)], count := 2
  forest := fun i => decodeNode 2 8 0xa13c i
  links := linkRows #[[(15,0)],
    [(40,1)],
    []]
  sample := (0x480f150344c0d16004540113004580f1503c4c0f12034060d12004060f160340601,15), pos := 0x8388f8ef8fb0e09, neg := 0x122e9200920403d }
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
end p14500000a00ak3

namespace p18500000c00ck3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x18500000c00c, goal := 0xc004, stock := [0x100000000c,0x400000c000,0x80000004004,0x100000008008], fuel := 3
  witnesses := [(0x100000000c,2,43),(0x400000c000,14,43),(0x80000004004,2,36),(0x100000008008,15,38)], count := 2
  forest := fun i => decodeNode 2 8 0xa13c i
  links := linkRows #[[(15,0)],
    [(40,1)],
    []]
  sample := (0x480f16008580f1303c560e12038060e1580848021583c060f160384c0e130080602,15), pos := 0xb0609f3ef9e20c3, neg := 0x623212804034351 }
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
end p18500000c00ck3

namespace p451022000022k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x451022000022, goal := 0x2000022, stock := [0x1000000022,0x10022000000,0x40002000002,0x400020000020], fuel := 3
  witnesses := [(0x1000000022,1,42),(0x10022000000,25,42),(0x40002000002,1,36),(0x400020000020,5,36)], count := 2
  forest := fun i => decodeNode 2 12 0xca103c i
  links := linkRows #[[(15,0)],
    [(808,1)],
    []]
  sample := (0x5c191206454051700454191701450051500450191400448010e80448050e8143a19,15), pos := 0x260db3e72209bbe, neg := 0x941652000b5a014 }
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
end p451022000022k3

namespace p458022880000k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x458022880000, goal := 0x2880000, stock := [0x8000880000,0x10022000000,0x40002080000,0x400020800000], fuel := 3
  witnesses := [(0x8000880000,19,42),(0x10022000000,25,42),(0x40002080000,19,39),(0x400020800000,23,39)], count := 2
  forest := fun i => decodeNode 2 12 0xca103c i
  links := linkRows #[[(15,0)],
    [(808,1)],
    []]
  sample := (0x5017170644e191505c5c131404c54191705c5413140644e130e84c4e170e85c3a19,15), pos := 0x910cdde5890cede, neg := 0x491625021159014 }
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
end p458022880000k3

namespace p10cc000186000k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x10cc000186000, goal := 0x1000000086000, stock := [0x80000104000,0x1004000006000,0x1008000180000,0x1040000082000], fuel := 3
  witnesses := [(0x80000104000,14,38),(0x1004000006000,13,42),(0x1008000180000,19,42),(0x1040000082000,13,38)], count := 2
  forest := fun i => decodeNode 2 7 0x38bc i
  links := linkRows #[[(15,0)],
    [(28,1)],
    []]
  sample := (0x158c04e301504c4c13150344c0d150c04c301584c4e130a04c560e13838280e158344e0d0a0342830150384c0e,20), pos := 0xffe3cf3e04cf1ff001c3, neg := 0x2a002406dc1500180b6c }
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
end p10cc000186000k3

namespace p114c00028a000k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x114c00028a000, goal := 0x100000008a000, stock := [0x100000208000,0x100400000a000,0x1008000280000,0x1040000082000], fuel := 3
  witnesses := [(0x100000208000,15,38),(0x100400000a000,13,42),(0x1008000280000,19,42),(0x1040000082000,13,38)], count := 2
  forest := fun i => decodeNode 2 7 0x38bc i
  links := linkRows #[[(15,0)],
    [(28,1)],
    []]
  sample := (0x1604c4e301504c4c13150344c0d160c05430130c02a301384c580f1503c4c0f0a83c4e0d0a84c4e0f160342a0d,20), pos := 0xffe1bf3e084fdf7001e4, neg := 0x290804063d148408252b }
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
end p114c00028a000k3

namespace p144c0008a2000k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x144c0008a2000, goal := 0x1000000882000, stock := [0x400000820000,0x1004000022000,0x1008000880000,0x1040000082000], fuel := 3
  witnesses := [(0x400000820000,23,39),(0x1004000022000,13,42),(0x1008000880000,19,42),(0x1040000082000,13,38)], count := 2
  forest := fun i => decodeNode 2 7 0x20bc i
  links := linkRows #[[(15,0)],
    [(16,1)],
    []]
  sample := (0x1505c5c13170c04e301705c54131304c540d130345430130c04c171384c5c0d13834220d088c04e170885c2213,20), pos := 0x77ef9fe78f31e7888106, neg := 0x85400100a402b1b6805b }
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
end p144c0008a2000k3

namespace p200c9000180006k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x200c9000180006, goal := 0x20000000080006, stock := [0x40000080002,0x20001000000006,0x20008000180000,0x20080000100004], fuel := 3
  witnesses := [(0x40000080002,1,36),(0x20001000000006,1,42),(0x20008000180000,19,42),(0x20080000100004,2,36)], count := 2
  forest := fun i => decodeNode 2 13 0x314203c i
  links := linkRows #[[(15,0)],
    [(1576,1)],
    []]
  sample := (0x150d44813158d454131500456131384c2813158084e02120082802158044e01120042801138d448350a0d45402,20), pos := 0xa0f0ff700ea8fff5f0f0, neg := 0x259920355a4022498001 }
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
end p200c9000180006k3

namespace p20015400a00a000k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x20015400a00a000, goal := 0x20000000200a000, stock := [0x40002002000,0x20000400000a000,0x20001000a000000,0x200100008008000], fuel := 3
  witnesses := [(0x40002002000,13,38),(0x20000400000a000,13,42),(0x20001000a000000,25,42),(0x200100008008000,15,38)], count := 2
  forest := fun i => decodeNode 2 13 0x314203c i
  links := linkRows #[[(15,0)],
    [(1576,1)],
    []]
  sample := (0x130644c391606454191403c540d130345839150e450191603c540f1303c500d0d83450390d8e4360f160343619,20), pos := 0x49b9cf1c194fbfeb6463, neg := 0x2122f0847dc208014900 }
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
end p20015400a00a000k3

namespace p20019400c00c000k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x20019400c00c000, goal := 0x20000000400c000, stock := [0x80004004000,0x20000400000c000,0x20001000c000000,0x200100008008000], fuel := 3
  witnesses := [(0x80004004000,14,38),(0x20000400000c000,14,43),(0x20001000c000000,26,43),(0x200100008008000,15,38)], count := 2
  forest := fun i => decodeNode 2 13 0x314203c i
  links := linkRows #[[(15,0)],
    [(1576,1)],
    []]
  sample := (0x130e4581a13068500f160e4561a14068580f1303c560e14038360e158e450390d8e4560f0d83c580e13038361a,20), pos := 0x998f8ee0e199ffe66707, neg := 0x4912d12369a080204490 }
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
end p20019400c00c000k3

namespace p804491024000024k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x804491024000024, goal := 0x804000004000024, stock := [0x4400020000020,0x800001000000024,0x804010024000000,0x804080004000004], fuel := 3
  witnesses := [(0x4400020000020,5,36),(0x800001000000024,2,43),(0x804010024000000,26,43),(0x804080004000004,2,36)], count := 2
  forest := fun i => decodeNode 2 7 0x38bc i
  links := linkRows #[[(15,0)],
    [(28,1)],
    []]
  sample := (0xe8c8481a0e8085c05158145005170ec503b0e8ec5c32158c85032120c85c1a15868501a0e8685c021580850021200848050e814563b,24), pos := 0xe3fff9c3ff813f807f9c7806, neg := 0x82221a5919240080cb2c4c2 }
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
end p804491024000024k3

namespace p1c500000e00ek4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1c500000e00e, goal := 0xe006, stock := [0x100000000e,0x400000e000,0x40000002002,0x80000004004,0x100000008008], fuel := 4
  witnesses := [(0x100000000e,1,42),(0x400000e000,13,42),(0x40000002002,1,36),(0x80000004004,2,36),(0x100000008008,15,38)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x13004580f1503c4c0f15838480e01838560d12034060d1580848021580448011583c060f16038540e13038580d150084c02018080601,24), pos := 0x7003000e30ee81cc117fc3f0803c0f, neg := 0x424193092a0020004890002406d503 }
def cuts : List Bound := [p14500000a00ak3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p14500000a00ak3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p1c500000e00ek4

namespace p459022880022k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x459022880022, goal := 0x2880022, stock := [0x1000000022,0x8000880000,0x10022000000,0x40002080002,0x400020800020], fuel := 4
  witnesses := [(0x1000000022,1,42),(0x8000880000,19,42),(0x10022000000,25,42),(0x40002080002,1,36),(0x400020800020,5,36)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1404c4813150145c01150645c171205c54131701450051500450191384c3a13140044e01120043a011385c3a171381448050e8143a19,24), pos := 0x26c03ed93fc1081001c70c3030e3ce, neg := 0x148453292000805653000928420084 }
def cuts : List Bound := [p451022000022k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p451022000022k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p459022880022k4

namespace p55802aa80000k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x55802aa80000, goal := 0x2880000, stock := [0x8000a80000,0x1002a000000,0x40002080000,0x100008200000,0x400020800000], fuel := 3
  witnesses := [(0x8000a80000,19,42),(0x1002a000000,25,42),(0x40002080000,19,39),(0x400020800000,23,39)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1405c5813170644e191605c54171704c50131606454191705c5413140644e130e84c2a191385c3a170d85c2a130e86436190a85c3613,24), pos := 0x8c20e200000073df1d30c90ccf36f3, neg := 0x222248488137045000810a6d100592 }
def cuts : List Bound := [p458022880000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p458022880000k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p55802aa80000k3

namespace p114d00028a00ak4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x114d00028a00a, goal := 0x100000008a002, stock := [0x100000000a,0x100000208008,0x100400000a000,0x1008000280000,0x1040000082002], fuel := 4
  witnesses := [(0x100000000a,1,42),(0x100000208008,15,38),(0x100400000a000,13,42),(0x1008000280000,19,42),(0x1040000082002,1,36)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x130045830150c04c300a8c04e131603c540f1303c2a0f13834480d018344e011200448300a84c4e0f0183c580d0a8342a010184c0601,24), pos := 0xfc3f9f7c01827bf97803c060800605, neg := 0x2100000c64cc9080004a48bf001b23 }
def cuts : List Bound := [p114c00028a000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p114c00028a000k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p114d00028a00ak4

namespace p11cc00038e000k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x11cc00038e000, goal := 0x100000008e000, stock := [0x80000104000,0x100000208000,0x100400000e000,0x1008000380000,0x1040000082000], fuel := 4
  witnesses := [(0x80000104000,14,38),(0x100000208000,15,38),(0x100400000e000,13,42),(0x1008000380000,19,42),(0x1040000082000,13,38)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x130c02a301584c4e130a04c580f1503c4c0f0a83c560e13838280e158344e0d0a03428300a84c560f1383c580e150384c0e160342a0d,24), pos := 0xf80f83f80180c7ff7f07806000701c, neg := 0x2000858b7a1810004448093285b40 }
def cuts : List Bound := [p10cc000186000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p10cc000186000k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p11cc00038e000k4

namespace p145c0228a2000k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x145c0228a2000, goal := 0x1000002882000, stock := [0x10022000000,0x400020820000,0x1004000022000,0x1008000880000,0x1040002082000], fuel := 4
  witnesses := [(0x10022000000,25,42),(0x400020820000,23,39),(0x1004000022000,13,42),(0x1008000880000,19,42),(0x1040002082000,13,38)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1705c54131304c540d130345430130c050191305c4e130e84c5c0d140344e0d088345030088c04e170e85c22170e86422190884c3a0d,24), pos := 0x7f7f8fe6e1f21e1f8180807001000c, neg := 0x5400000044402a82968032bf012929 }
def cuts : List Bound := [p144c0008a2000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p144c0008a2000k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p145c0228a2000k4

namespace p44d8026980000k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x44d8026980000, goal := 0x4000006880000, stock := [0x8000980000,0x40002080000,0x4010026000000,0x4080004100000,0x4400020800000], fuel := 4
  witnesses := [(0x8000980000,19,42),(0x40002080000,19,39),(0x4010026000000,25,42),(0x4080004100000,26,40),(0x4400020800000,23,39)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1504c5c32158c85032138c8283217068561a140683a1a0a06856191406428191584c4e130e84c2813150c8541a1385c3a170a05c3a19,24), pos := 0x7c002e7fe0307ffc31801fc18003ce, neg := 0x42408525364210c8858000300c254a }
def cuts : List Bound := [pd8006180000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pd8006180000k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p44d8026980000k4

namespace p204c9000980026k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x204c9000980026, goal := 0x20000000880026, stock := [0x40000080002,0x400000800020,0x20001000000026,0x20008000980000,0x20080000100004], fuel := 4
  witnesses := [(0x40000080002,1,36),(0x400000800020,5,36),(0x20001000000026,1,42),(0x20008000980000,19,42),(0x20080000100004,2,36)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1701456051500456131384c28131700856021380848020a00856011380448010a0044e35120d428351385c28171381448050a0145402,24), pos := 0x3e1c11c01f0e3ffcfc0003e3c1e00, neg := 0x5532520cab7a004484820000200001 }
def cuts : List Bound := [p200c9000180006k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p200c9000180006k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p204c9000980026k4

namespace p10058500002c02ck4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x10058500002c02c, goal := 0x10000000000c024, stock := [0x100000002c,0x80000004004,0x10000400002c000,0x100100000008008,0x100400000020020], fuel := 4
  witnesses := [(0x100000002c,2,43),(0x80000004004,2,36),(0x10000400002c000,14,43),(0x100100000008008,15,38),(0x100400000020020,5,36)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x88e0580f1303c560e12038060e160144c05170085602120082202160e05c0f1583c060f160384c0e120142205018144c02170380602,24), pos := 0x830838e00f00fc0fc21cf0c703f03d, neg := 0x809412460989a110541042000c2129 }
def cuts : List Bound := [p18500000c00ck3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p18500000c00ck3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p10058500002c02ck4

namespace p210cd000186006k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x210cd000186006, goal := 0x21000000086006, stock := [0x1004000006000,0x1040000082002,0x20001000000006,0x20080000104004,0x21008000180000], fuel := 4
  witnesses := [(0x1004000006000,13,42),(0x1040000082002,1,36),(0x20001000000006,1,42),(0x20080000104004,2,36),(0x21008000180000,19,42)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x13838480e0a038560d13834480d0a03456021380848020a00856011380448010a0044e35120d42835120c02830150384c0e150084c02,24), pos := 0x1f0e1e1cf01ffc31e1e30fe003c, neg := 0xaaab503332504444a000000a000005 }
def cuts : List Bound := [p10cc000186000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p10cc000186000k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p210cd000186006k4

namespace p10154c000aaa000k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x10154c000aaa000, goal := 0x10100000088a000, stock := [0x1008000a80000,0x1040000082000,0x100100000208000,0x100400000820000,0x10100400002a000], fuel := 4
  witnesses := [(0x1008000a80000,19,42),(0x1040000082000,13,38),(0x100100000208000,15,38),(0x100400000820000,23,39),(0x10100400002a000,13,42)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x150c04c300a8c04c171384c580f1503c4c0f0a83c5c0d13834220d160e05438088c04e170885c2a131703c4e0f160342a0d0a85c2213,24), pos := 0xe7fe3c100d82078c30e8724df803c3, neg := 0x5112810052a124884e82040028a156 }
def cuts : List Bound := [p114c00028a000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p114c00028a000k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p10154c000aaa000k4

namespace p20115c00a28a000k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x20115c00a28a000, goal := 0x20100000208a000, stock := [0x1008000280000,0x1040002082000,0x20001000a000000,0x200100008208000,0x20100400000a000], fuel := 4
  witnesses := [(0x1008000280000,19,42),(0x1040002082000,13,38),(0x20001000a000000,25,42),(0x200100008208000,15,38),(0x20100400000a000,13,42)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x160c05430130c02a30140644e131603c540f1303c2a0f140344e0d0d83450390d8e450300a8642a131383c360f160342a0d0d8643613,24), pos := 0xf3ff3c03c630080682fc39cff40141, neg := 0x208000924adf082f134100001450e4 }
def cuts : List Bound := [p114c00028a000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p114c00028a000k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p20115c00a28a000k4

namespace p30055402a02a000k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x30055402a02a000, goal := 0x30000000200a000, stock := [0x40002002000,0x100400020020000,0x20001002a000000,0x30000400002a000,0x300100008008000], fuel := 3
  witnesses := [(0x40002002000,13,38),(0x20001002a000000,25,42),(0x30000400002a000,13,42),(0x300100008008000,15,38)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x88e050191603c540f1303c5c0d14034360d0883450390e8e43639088e45838150e05c0f0e83c360f1603450380e8643619088643a0d,24), pos := 0xb87fd0bffff140780e80061047802f, neg := 0x2114648888024370dd84a98b100200 }
def cuts : List Bound := [p20015400a00a000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p20015400a00a000k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p30055402a02a000k3

namespace p804495024024024k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x804495024024024, goal := 0x804000004004024, stock := [0x4000024000,0x4400020020020,0x800001000000024,0x804010024000000,0x804080004004004], fuel := 4
  witnesses := [(0x4000024000,14,43),(0x4400020020020,5,36),(0x800001000000024,2,43),(0x804010024000000,26,43),(0x804080004004004,2,36)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x88c85c1a15868501a0e868221a15838500e120383a0e130145c02158085002120082202130c84c0e120143a05088144c02158ec5c0e,24), pos := 0xffdfc7fc0082003f3e8020b803c041, neg := 0x220802194410008220cc51198421cc }
def cuts : List Bound := [p804491024000024k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p804491024000024k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p804495024024024k4

namespace p8044d1026000026k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x8044d1026000026, goal := 0x804000006000026, stock := [0x40002000002,0x4400020000020,0x800001000000026,0x804010026000000,0x804080004000004], fuel := 4
  witnesses := [(0x40002000002,1,36),(0x4400020000020,5,36),(0x800001000000026,1,42),(0x804010026000000,25,42),(0x804080004000004,2,36)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x140c8483217068561a140683a1a158645019170085602140084802158045001120043a01150ec54321506848050e8145402158ec3a19,24), pos := 0xfcf0e6ff00e300ff9ec00058030f01, neg := 0x1248028d25094012102481090000e4 }
def cuts : List Bound := [p804491024000024k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p804491024000024k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p8044d1026000026k4

namespace p80459102c00002ck3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x80459102c00002c, goal := 0x804000004000024, stock := [0x100008000008,0x4400020000020,0x80000100000002c,0x80401002c000000,0x804080004000004], fuel := 3
  witnesses := [(0x4400020000020,5,36),(0x80000100000002c,2,43),(0x80401002c000000,26,43),(0x804080004000004,2,36)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x170c85632140c848320d8c8063217068561a140683a1a0186858051700856021400848020d80848050e8140605158ec363b0d8680602,24), pos := 0xffef8fffe00e001ffdfc1070000000, neg := 0x41040828c2a61421518248200c3097 }
def cuts : List Bound := [p804491024000024k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p804491024000024k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p80459102c00002ck3

namespace p8200d9006180006k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x8200d9006180006, goal := 0x820000006080006, stock := [0x40002080002,0x20008000180000,0x800010006000000,0x820001000000006,0x820080004100004], fuel := 4
  witnesses := [(0x40002080002,1,36),(0x20008000180000,19,42),(0x800010006000000,25,42),(0x820001000000006,1,42),(0x820080004100004,2,36)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xa06856191406428191584c4e130a04c5602140084e021200828021580450011380448010a004543b138d448350a0d4541a15008563b,24), pos := 0x81f07f01fffbf000450e00387e0f80, neg := 0xdb18890021102084009652a8000046 }
def cuts : List Bound := [p200c9000180006k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p200c9000180006k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p8200d9006180006k4

namespace pa0019500c00c00ck4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xa0019500c00c00c, goal := 0xa0000000400c004, stock := [0x20000400000c000,0x200100008008008,0x80000100000000c,0x800080004004004,0xa0001000c000000], fuel := 4
  witnesses := [(0x20000400000c000,14,43),(0x200100008008008,15,38),(0x80000100000000c,2,43),(0x800080004004004,2,36),(0xa0001000c000000,26,43)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1603c4c0f15838500e12038360e0183856021400848020d8085639140e436391583c360f0183c580e130384c02158ec363b0d8680602,24), pos := 0x1c0e3fe07f01e01dc01f80fe1fe0, neg := 0x14ad062112080a40818625c7400030 }
def cuts : List Bound := [p20019400c00c000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p20019400c00c000k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pa0019500c00c00ck4

namespace p30459402c02c000k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x30459402c02c000, goal := 0x30400000400c000, stock := [0x4080004004000,0x104400020020000,0x20401002c000000,0x30000400002c000,0x300100008008000], fuel := 3
  witnesses := [(0x4080004004000,14,38),(0x20401002c000000,26,43),(0x30000400002c000,14,43),(0x300100008008000,15,38)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xe868221a1603c4c0f15838500e0e838360e158e450390e8e43639088e45838130c85c0f1583c3a0f0d83c580e1303850380d8685c0e,24), pos := 0x30fde43ffdfdc0fa02000604cf021b, neg := 0x211432500a08877066c22941088080 }
def cuts : List Bound := [p20019400c00c000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p20019400c00c000k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p30459402c02c000k3

namespace p824499024900024k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x824499024900024, goal := 0x824000004800024, stock := [0x4400020800020,0x20008000900000,0x804010024000000,0x820001000000024,0x824080004100004], fuel := 4
  witnesses := [(0x4400020800020,5,36),(0x20008000900000,23,46),(0x804010024000000,26,43),(0x820001000000024,2,43),(0x824080004100004,2,36)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xa0c85c1a15868501a0e868281a170085602140084e02120082802138d448350e8d428351385c3a170a05c4e05120143a050a014563b,24), pos := 0xffff0103ff1ffc0001000fe08000fe, neg := 0xa511230024081882448459b24a0244 }
def cuts : List Bound := [p804491024000024k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p804491024000024k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p824499024900024k4

namespace p211cd00038e00ek6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x211cd00038e00e, goal := 0x2100000008e006, stock := [0x100000208008,0x100400000e000,0x1040000082002,0x2000100000000e,0x20080000104004,0x21008000380000], fuel := 6
  witnesses := [(0x100000208008,15,38),(0x100400000e000,13,42),(0x1040000082002,1,36),(0x2000100000000e,1,42),(0x20080000104004,2,36),(0x21008000380000,19,42)], count := 18
  forest := fun i => decodeNode 5 17 0xd912805340299490074926a331d181a8f10046682c400b1a84d0426521040081404078207e0 i
  links := linkRows #[[(63,0)],
    [(30,1),(40,2),(64,3),(809,4),(833,5),(1589,6),(3136,7)],
    [(820,8),(3136,9)],
    [(53,10),(797,11),(2357,12)],
    [(29,13),(809,14)],
    [(64,13),(832,15),(2368,16)],
    [(40,10),(808,15)],
    [(28,8),(40,11),(52,14)],
    [(30,9),(54,17),(809,16)],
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
  sample := (0x1380448010a0044e35120d42835120c028300a84c560f1383c060f16038540e13038580d0a8345402130082a010a8d40613018080601,24), pos := 0x1f800c1c0e6afc007be38195037f80007000, neg := 0xb5a0982540004a100700044000022000999f }
def cuts : List Bound := [p210cd000186006k4.c.fact,p114d00028a00ak4.c.fact,p11cc00038e000k4.c.fact,p1c500000e00ek4.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown noKnown p1c500000e00ek4.claim) p11cc00038e000k4.claim) p114d00028a00ak4.claim) p210cd000186006k4.claim)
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
theorem block16 : treeBlock 16 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge block0 block4) (treeBlock_merge block8 (treeBlock_merge block12 block16)))
end p211cd00038e00ek6

namespace p30155c02aaaa000k6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x30155c02aaaa000, goal := 0x30100000288a000, stock := [0x1008000a80000,0x1040002082000,0x100400020820000,0x20001002a000000,0x300100008208000,0x30100400002a000], fuel := 6
  witnesses := [(0x1008000a80000,19,42),(0x1040002082000,13,38),(0x100400020820000,23,39),(0x20001002a000000,25,42),(0x300100008208000,15,38),(0x30100400002a000,13,42)], count := 33
  forest := fun i => decodeNode 6 18 0xc71132a40c790328318d09628258d889361d8d066281a4d05334158d04628118d8362a0cca833280c04439340990020340a5081934059081640058a0133504c741035040d01029040fc0 i
  links := linkRows #[[(63,0)],
    [(41,1),(52,2),(53,3),(797,4),(821,5),(1576,6),(1600,7),(1602,8),(2356,9),(2370,10)],
    [(52,11),(1600,12),(2356,13)],
    [(17,14),(808,15),(810,16),(1578,17),(1590,18)],
    [(40,11),(1576,19),(1588,20),(2368,13)],
    [(52,14),(820,21),(2356,22)],
    [(796,21),(1576,23),(1588,24)],
    [(29,19),(797,23),(2358,25)],
    [(29,12),(40,15),(41,20),(809,24),(1590,26)],
    [(40,16),(1576,27),(1588,28),(1600,25)],
    [(41,13),(797,22),(1590,27)],
    [(40,17),(1588,28),(1600,25)],
    [(808,29)],
    [(40,29)],
    [],
    [],
    [(798,30),(810,31)],
    [(796,32)],
    [(796,32)],
    [(796,30)],
    [],
    [(28,29)],
    [],
    [],
    [],
    [],
    [],
    [(28,31)],
    [],
    [(28,32)],
    [],
    [],
    [],
    []]
  sample := (0x160e05438140c022300a8644e170e85c36170885c2a131703c4e0f0e83c360f160342a0d140e03a190d86422190a85c36130884c3a0d,24), pos := 0xf03f81c03c80080070c7808838437737c00e, neg := 0x10801289472c230ce512a8534000000c5108 }
def cuts : List Bound := [p10154c000aaa000k4.c.fact,p20115c00a28a000k4.c.fact,p145c0228a2000k4.c.fact,p30055402a02a000k3.c.fact,p55802aa80000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown p55802aa80000k3.claim) p30055402a02a000k3.claim) p145c0228a2000k4.claim) p20115c00a28a000k4.claim) p10154c000aaa000k4.claim)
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
end p30155c02aaaa000k6

namespace p8244d9026980026k6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x8244d9026980026, goal := 0x824000006880026, stock := [0x40002080002,0x4400020800020,0x20008000980000,0x804010026000000,0x820001000000026,0x824080004100004], fuel := 6
  witnesses := [(0x40002080002,1,36),(0x4400020800020,5,36),(0x20008000980000,19,42),(0x804010026000000,25,42),(0x820001000000026,1,42),(0x824080004100004,2,36)], count := 4
  forest := fun i => decodeNode 3 14 0x668b20165041f8 i
  links := linkRows #[[(63,0)],
    [(808,1),(1600,2)],
    [(820,3)],
    [(796,3)],
    []]
  sample := (0xa0085601140044e01120043a010a004543b138d448350e8d42835150c8541a1385c3a170a05c4e05120143a050a0145402158ec3a19,24), pos := 0x81fc06fff07e010c0300f380000bf87e0001, neg := 0xc2108a0840202421119292c8042111010c04 }
def cuts : List Bound := [p824499024900024k4.c.fact,p8044d1026000026k4.c.fact,p8200d9006180006k4.c.fact,p44d8026980000k4.c.fact,p204c9000980026k4.c.fact,p459022880022k4.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown p459022880022k4.claim) p204c9000980026k4.claim) p44d8026980000k4.claim) p8200d9006180006k4.claim) p8044d1026000026k4.claim) p824499024900024k4.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p8244d9026980026k6

namespace pb0459502c02c02ck6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xb0459502c02c02c, goal := 0xb0400000400c024, stock := [0x104400020020020,0x30000400002c000,0x300100008008008,0x80000100000002c,0x804080004004004,0xa0401002c000000], fuel := 6
  witnesses := [(0x104400020020020,5,36),(0x30000400002c000,14,43),(0x300100008008008,15,38),(0x80000100000002c,2,43),(0x804080004004004,2,36),(0xa0401002c000000,26,43)], count := 33
  forest := fun i => decodeNode 6 18 0x711328358a8c01d331008634224d8762818ca8531e14d00432810c7046400cd0033280c100363508cd4202a08078201c0a5041640058d8162a058a01341041001036040481010040fc0 i
  links := linkRows #[[(63,0)],
    [(16,1),(18,2),(54,3),(64,4),(833,5),(1576,6),(1578,7),(1590,8),(1600,9),(2369,10)],
    [(28,11),(30,12),(42,13),(821,14),(1589,15)],
    [(64,16),(808,17),(832,18),(1600,19)],
    [(796,20),(808,21),(832,22)],
    [(53,19),(798,23),(810,24)],
    [(16,16),(64,19),(1576,25)],
    [(16,11),(18,17),(30,20),(809,25),(2358,26)],
    [(16,12),(52,23),(1588,27),(3136,28)],
    [(16,13),(40,21),(52,24)],
    [(18,18),(42,22),(1589,28)],
    [(16,15),(1576,27),(1600,28)],
    [(29,29),(1578,30)],
    [(808,31)],
    [],
    [(28,29)],
    [(28,31)],
    [(28,32)],
    [(40,32)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(16,32)],
    [(16,30)],
    [(16,31)],
    [],
    [],
    [],
    [],
    []]
  sample := (0x140e43a390d8e42239160e04c321703c560f0e83c360f0183c580e1303848050e8142205018144c02158ec363b140e0361a170380602,24), pos := 0xf400340418770007f1fbe008fbf80a0c0788, neg := 0xe0c21c010020002481287095140940528302 }
def cuts : List Bound := [p804495024024024k4.c.fact,pa0019500c00c00ck4.c.fact,p10058500002c02ck4.c.fact,p30459402c02c000k3.c.fact,p80459102c00002ck3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown p80459102c00002ck3.claim) p30459402c02c000k3.claim) p10058500002c02ck4.claim) pa0019500c00c00ck4.claim) p804495024024024k4.claim)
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
end pb0459502c02c02ck6

namespace p1215cd000bae02ek7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1215cd000bae02e, goal := 0x12100000088e026, stock := [0x1040000082002,0x2000100000002e,0x20080000104004,0x21008000b80000,0x100100000208008,0x100400000820020,0x10100400002e000], fuel := 7
  witnesses := [(0x1040000082002,1,36),(0x2000100000002e,1,42),(0x20080000104004,2,36),(0x21008000b80000,19,42),(0x100100000208008,15,38),(0x100400000820020,5,36),(0x10100400002e000,13,42)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1383c060f16038540e13038580d0a8344e05120142805088140605150084c020a8042a350a85c22130184c5c0e0a8140602088040601,24), pos := 0xfe001001f088c000000001e0380d1401ff0f060263, neg := 0x824420020526613ad834388004000409025100800 }
def cuts : List Bound := [p211cd00038e00ek6.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p211cd00038e00ek6.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p1215cd000bae02ek7

namespace p30155d02aaaa02ak7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x30155d02aaaa02a, goal := 0x30100000288a022, stock := [0x100000002a,0x1008000a80000,0x1040002082002,0x100400020820020,0x20001002a000000,0x300100008208008,0x30100400002a000], fuel := 7
  witnesses := [(0x100000002a,1,42),(0x1008000a80000,19,42),(0x1040002082002,1,36),(0x100400020820020,5,36),(0x20001002a000000,25,42),(0x300100008208008,15,38),(0x30100400002a000,13,42)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1383c3a0f0d83c060f160342a0d1381448050e8142205018142a01140e03a190d86422190a85c36130884c06130e8342a05088040601,24), pos := 0xfc0808f0080000070003e8840c177b0000f003f007, neg := 0x41223c32d5608e4840c52a000000861084112011 }
def cuts : List Bound := [p30155c02aaaa000k6.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p30155c02aaaa000k6.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p30155d02aaaa02ak7

namespace p8245d902eb8002ek6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x8245d902eb8002e, goal := 0x824000006880026, stock := [0x40002080002,0x100008200008,0x4400020800020,0x20008000b80000,0x80401002e000000,0x82000100000002e,0x824080004100004], fuel := 6
  witnesses := [(0x40002080002,1,36),(0x4400020800020,5,36),(0x20008000b80000,19,42),(0x80401002e000000,25,42),(0x82000100000002e,1,42),(0x824080004100004,2,36)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xe85c36170a05c06170a84c4e05120143a050a0140605150082a01158ec363b0a8d4361a0e86436190a85c36130184c2a05018080601,24), pos := 0x2f0207fe07000dc0f80238f7c0240000000810d9, neg := 0x20880012400bc105d02c922481008058577f002000 }
def cuts : List Bound := [p8244d9026980026k6.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p8244d9026980026k6.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p8245d902eb8002ek6

namespace p3055dc02ebae000k7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x3055dc02ebae000, goal := 0x30500000688e000, stock := [0x1008000b80000,0x1040002082000,0x4080004104000,0x104400020820000,0x20401002e000000,0x300100008208000,0x30100400002e000], fuel := 7
  witnesses := [(0x1008000b80000,19,42),(0x1040002082000,13,38),(0x4080004104000,14,38),(0x104400020820000,23,39),(0x20401002e000000,25,42),(0x300100008208000,15,38),(0x30100400002e000,13,42)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xd85c28170885c2a131703c560f1383c3a0f0d83c580e150384c0e160342a0d140e0361a0e8643619088642a170d84c2213170383a0d,24), pos := 0xffe030f82000001e0e00210007102100cedf0001c, neg := 0x20102490cd588183c92900a7440000002000520410 }
def cuts : List Bound := [p30155c02aaaa000k6.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p30155c02aaaa000k6.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p3055dc02ebae000k7

namespace p8254dd0269a6026k7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x8254dd0269a6026, goal := 0x825000006886026, stock := [0x1004000026000,0x1040002082002,0x4400020820020,0x21008000980000,0x804010026000000,0x820001000000026,0x824080004104004], fuel := 7
  witnesses := [(0x1004000026000,13,42),(0x1040002082002,1,36),(0x4400020820020,5,36),(0x21008000980000,19,42),(0x804010026000000,25,42),(0x820001000000026,1,42),(0x824080004104004,2,36)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x120c02830088c0541a1385c3a170a05c2217150384c0e1381448050e814280508814540213008563b0e86422190884c5c0e0e8342201,24), pos := 0x10c1c4003fc1100070ef00080f3e00e0003be0c006, neg := 0x4204408010000408224a2400250a3f108100214299 }
def cuts : List Bound := [p8244d9026980026k6.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p8244d9026980026k6.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p8254dd0269a6026k7

namespace pa211dd00e38e00ek7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xa211dd00e38e00e, goal := 0xa2100000608e006, stock := [0x1040002082002,0x21008000380000,0x200100008208008,0x20100400000e000,0x82000100000000e,0x820080004104004,0xa0001000e000000], fuel := 7
  witnesses := [(0x1040002082002,1,36),(0x21008000380000,19,42),(0x200100008208008,15,38),(0x20100400000e000,13,42),(0x82000100000000e,1,42),(0x820080004104004,2,36),(0xa0001000e000000,25,42)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x150682a190a84c560f1383c360f0183c580e150384c0e160342a0d150084c020a804563b0d8ec2a350d86836190d84c0613018080601,24), pos := 0xc001b081cde2000fc31ff0001e000020004c60321d, neg := 0x400b81001000200070044006732ff681240808800 }
def cuts : List Bound := [p211cd00038e00ek6.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p211cd00038e00ek6.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pa211dd00e38e00ek7

namespace pb045d502e02e02ek7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xb045d502e02e02e, goal := 0xb0400000600e026, stock := [0x40002002002,0x104400020020020,0x30000400002e000,0x300100008008008,0x80000100000002e,0x804080004004004,0xa0401002e000000], fuel := 7
  witnesses := [(0x40002002002,1,36),(0x104400020020020,5,36),(0x30000400002e000,13,42),(0x300100008008008,15,38),(0x80000100000002e,1,42),(0x804080004004004,2,36),(0xa0401002e000000,25,42)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xd83c060f16038540e13038580d120143a05088140605150084c02158ec363b140e0361a0e8643619088645c0e0e8340602088040601,24), pos := 0xde0383d1403fc07c00200fc021803c2000400eb, neg := 0x8107c8000800424005e445450890220180ba102000 }
def cuts : List Bound := [pb0459502c02c02ck6.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pb0459502c02c02ck6.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pb045d502e02e02ek7

namespace pb2459d02cb2c02ck7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xb2459d02cb2c02c, goal := 0xb2400000480c024, stock := [0x20008000b00000,0x104400020820020,0x30000400002c000,0x300100008208008,0x82000100000002c,0x824080004104004,0xa0401002c000000], fuel := 7
  witnesses := [(0x20008000b00000,23,46),(0x104400020820020,5,36),(0x30000400002c000,14,43),(0x300100008208008,15,38),(0x82000100000002c,2,43),(0x824080004104004,2,36),(0xa0401002c000000,26,43)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1703c560f1383c3a0f0d83c060f160384c0e1381448050e814280508814060513008563b0d8ec50380a8d4361a0a85c5c0e0a8140602,24), pos := 0x1900303b500ffa3fc0040ff004400fc4a000028, neg := 0x1820d04011000444010e04bb010a0090280420902a }
def cuts : List Bound := [pb0459502c02c02ck6.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pb0459502c02c02ck6.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pb2459d02cb2c02ck7

namespace pb255dd02ebae02ek9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xb255dd02ebae02e, goal := 0xb2500000688e026, stock := [0x1040002082002,0x21008000b80000,0x104400020820020,0x300100008208008,0x30100400002e000,0x82000100000002e,0x824080004104004,0xa0401002e000000], fuel := 9
  witnesses := [(0x1040002082002,1,36),(0x21008000b80000,19,42),(0x104400020820020,5,36),(0x300100008208008,15,38),(0x30100400002e000,13,42),(0x82000100000002e,1,42),(0x824080004104004,2,36),(0xa0401002e000000,25,42)], count := 193
  forest := fun i => decodeNode 8 21 0x31cb40085a24d2a92694ec40a66205298a28c6394601ca349a4f8ca2546511c0108e19e468ca23066912334881a043b101fd880f8c427b6203d0d01e8668f4f4c743203a18d1d0638e801c746213998f9cd26ce09347019ab80ca5c0c68d693467314338ca19c050ce329603202e19016c680b63345b3202b8d3158668ac31c560082b0cd15467aa633553194a99931186988c3404619a23004119e887e9403a7a61b3d38d588466c40333209998d4cde9c5294129327149900a469c52640277a292bd10958844a6432531f9298d494c424a620251a1128d388929842940203208f18d479e8a3af441d6218eb0fc758723ac381d3218e98dc74c523a6201d19b0ea534712983864c1c3210e0d087187236c381b3208d98dc6cc66366211b3100d8cd86cc68306401731a0b190044c9a1c34c0e19507190434c421a6200d1a0868c7c346361a3150d18a06996831898172510992804b1382529e12935094960499382469c1325108928043d382129e1094108496040d38224a20f250074a783a4d41d2580ec590662c03256018cb00c640064a682a4b4152580a634057a2823d101129a089430449a8224b010c840834c04195020ca0112b0069400332c0199000c6b00694d024968124b008c9a04635023158118800863c0431c0262c80b1040587002958014a000996004c6c02634011a6008cd804650020ff00 i
  links := linkRows #[[(255,0)],
    [(808,1),(822,2),(844,3),(1588,4),(1590,5),(1624,6),(2368,7),(2392,8),(3128,9),(3137,10),(3161,11)],
    [(796,12),(798,13),(1568,14),(1579,15),(1589,16),(1613,17),(2348,18),(2349,19),(2381,20)],
    [(856,21),(1600,22),(1624,23),(2368,24),(2392,25)],
    [(808,26),(810,27),(844,28),(1602,29),(2348,30),(2357,31),(2371,32),(2381,33),(3908,34),(3909,35)],
    [(796,12),(832,26),(1588,36),(2348,37),(2349,38),(2381,39)],
    [(796,13),(844,27),(1600,40),(1624,41),(2392,42),(3160,43),(3161,44)],
    [(810,21),(832,28),(2348,45),(2357,46),(2381,43),(2383,47),(4688,48),(4689,49)],
    [(810,22),(846,50),(1576,36),(1578,40),(2348,51),(2369,52),(2383,53),(3918,54),(4688,55),(4689,56)],
    [(810,23),(846,57),(1578,41),(1614,58),(2348,59),(2357,60),(2383,61),(3150,62),(4688,63),(4689,64)],
    [(808,14),(832,30),(1624,45),(2356,51),(2392,59)],
    [(808,16),(820,24),(832,31),(1612,46),(2380,60),(3148,65)],
    [(808,17),(820,25),(844,33),(1588,42),(1624,43),(1626,66),(2368,52),(3136,65)],
    [(788,67),(789,68),(795,69),(799,70),(833,71),(1568,72),(1569,73),(1601,74)],
    [(810,75),(844,76),(1613,77)],
    [],
    [(796,75)],
    [(1600,78)],
    [(796,76),(1588,78)],
    [(796,72)],
    [(796,73)],
    [(796,74)],
    [(1588,79)],
    [(1600,80)],
    [(1588,81)],
    [(832,79),(1600,81)],
    [(1588,80)],
    [(822,82),(1568,83),(1569,84),(1587,85),(1591,86),(1601,87),(3128,88),(3129,89)],
    [(834,90),(1602,91),(1612,92),(2380,93),(2381,94)],
    [(822,95),(1568,96),(1577,97),(1591,98),(1601,93),(1603,99),(3128,100),(3129,101),(3135,102),(3139,103),(3908,104),(3909,105)],
    [(796,82),(798,90),(832,95),(1589,106),(1601,107)],
    [(844,96)],
    [(832,97),(2368,108)],
    [(808,91),(844,98),(1600,106),(2380,109)],
    [(808,92),(844,93),(846,110),(1602,107),(2356,108),(2370,109)],
    [(820,88),(844,100)],
    [(820,89),(856,101)],
    [(834,111),(1568,112),(1569,113),(1589,114),(1599,115),(1603,116),(3138,117),(3908,118),(3909,119)],
    [(796,67),(832,83),(1576,112)],
    [(796,68),(844,84),(1588,113),(1600,120)],
    [(796,71),(832,87),(1588,114)],
    [(846,121),(1600,122),(1614,123),(2369,124),(3918,125)],
    [],
    [(796,76),(832,92),(1588,122)],
    [(832,93)],
    [(796,77),(844,94),(1600,124)],
    [(820,96)],
    [(808,79),(820,97)],
    [(832,99)],
    [(844,104)],
    [(844,105)],
    [(796,111),(798,121),(1589,126),(1601,127),(3136,128),(3138,129)],
    [],
    [(808,80),(846,126),(1576,122),(3918,130)],
    [(844,127),(1576,123),(3916,131),(3928,130)],
    [(832,128),(834,129),(1576,117),(1578,125),(2369,131),(2381,130)],
    [(2356,118)],
    [(2356,119)],
    [(2368,132)],
    [],
    [],
    [(808,81)],
    [],
    [(832,132),(3908,133)],
    [],
    [(3928,133)],
    [(808,78),(820,108)],
    [(832,110)],
    [],
    [],
    [(16,134),(820,135),(832,136),(844,137),(1612,138)],
    [],
    [(794,138)],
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
    [(809,139),(821,140),(829,141)],
    [],
    [(820,142)],
    [(16,143),(796,144),(820,145),(844,146)],
    [(820,139),(1600,147)],
    [(822,140),(1590,147)],
    [],
    [],
    [(820,148),(832,149),(1600,150)],
    [(820,148),(1600,151)],
    [(822,149)],
    [(822,150),(1590,151)],
    [],
    [(809,152),(821,150)],
    [],
    [],
    [(820,152),(1600,151)],
    [],
    [],
    [],
    [(40,153),(808,154),(1576,155),(2356,156)],
    [],
    [],
    [],
    [(796,148),(820,152),(1588,157)],
    [(796,149),(832,150),(1588,157)],
    [],
    [(832,151),(1588,157)],
    [],
    [(809,158),(821,159),(2356,160),(2358,161)],
    [],
    [],
    [(834,158),(1598,162),(3138,163)],
    [(28,164),(796,165),(1588,166),(1600,167),(2368,162),(3916,168)],
    [(832,159),(3148,163)],
    [(820,160),(822,161),(1585,168),(1601,163)],
    [],
    [],
    [(820,142)],
    [(820,169),(832,170),(3136,171)],
    [(834,169),(3138,172)],
    [(832,170),(3136,173),(3148,172)],
    [],
    [(832,171),(1600,173),(1612,172)],
    [(796,169),(3136,174)],
    [(796,170),(3136,174)],
    [(796,160),(798,171),(1601,174)],
    [(796,161)],
    [(832,174),(1576,172)],
    [(1576,173)],
    [],
    [],
    [(832,175)],
    [(820,176)],
    [(820,177)],
    [],
    [(16,175),(808,176),(820,177)],
    [(808,178)],
    [(808,178),(828,179)],
    [(16,180),(808,181),(1600,179)],
    [],
    [],
    [],
    [],
    [],
    [(808,178)],
    [(808,182)],
    [],
    [(808,182)],
    [(808,182)],
    [(808,182)],
    [],
    [],
    [],
    [],
    [(808,182)],
    [(2356,183)],
    [(2368,183)],
    [(821,183)],
    [],
    [(28,184),(796,185),(1576,186)],
    [(820,183)],
    [(1588,184),(3136,187)],
    [(820,185),(3136,188)],
    [(1576,186),(2356,189)],
    [],
    [(28,187),(796,188),(1588,189)],
    [(2356,190)],
    [(2356,190)],
    [(832,190)],
    [(820,190)],
    [],
    [(796,190)],
    [],
    [],
    [],
    [],
    [(16,191),(796,192)],
    [(820,191)],
    [(808,192)],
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
  sample := (0xa0142205018145402130082a01158ec363b140e02a350d8683a190d86422190a85c36130884c0613170383a0d0a8140602088040601,24), pos := 0x33c001b6024ff400f008030008000e082080043c0041dd3, neg := 0x1b910820000200045480482256b4d4014b2844208100000 }
def cuts : List Bound := [pb2459d02cb2c02ck7.c.fact,p3055dc02ebae000k7.c.fact,p8254dd0269a6026k7.c.fact,pa211dd00e38e00ek7.c.fact,pb045d502e02e02ek7.c.fact,p1215cd000bae02ek7.c.fact,p30155d02aaaa02ak7.c.fact,p8245d902eb8002ek6.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown p8245d902eb8002ek6.claim) p30155d02aaaa02ak7.claim) p1215cd000bae02ek7.claim) pb045d502e02e02ek7.claim) pa211dd00e38e00ek7.claim) p8254dd0269a6026k7.claim) p3055dc02ebae000k7.claim) pb2459d02cb2c02ck7.claim)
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
theorem block192 : treeBlock 192 1 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge block12 (treeBlock_merge block16 block20))) (treeBlock_merge (treeBlock_merge block24 (treeBlock_merge block28 block32)) (treeBlock_merge block36 (treeBlock_merge block40 block44)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block48 (treeBlock_merge block52 block56)) (treeBlock_merge block60 (treeBlock_merge block64 block68))) (treeBlock_merge (treeBlock_merge block72 (treeBlock_merge block76 block80)) (treeBlock_merge block84 (treeBlock_merge block88 block92))))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block96 (treeBlock_merge block100 block104)) (treeBlock_merge block108 (treeBlock_merge block112 block116))) (treeBlock_merge (treeBlock_merge block120 (treeBlock_merge block124 block128)) (treeBlock_merge block132 (treeBlock_merge block136 block140)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block144 (treeBlock_merge block148 block152)) (treeBlock_merge block156 (treeBlock_merge block160 block164))) (treeBlock_merge (treeBlock_merge block168 (treeBlock_merge block172 block176)) (treeBlock_merge (treeBlock_merge block180 block184) (treeBlock_merge block188 block192))))))
end pb255dd02ebae02ek9

namespace p3ba55df02ebaebaek10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x3ba55df02ebaebae, goal := 0x3ba500000688e826, stock := [0x21008000b80000,0x184400020820820,0x300100008208208,0x82000100000002e,0xa0401002e000000,0x1081040002082082,0x2824080004104104,0x3080002000000b80,0x330100400002e000], fuel := 10
  witnesses := [(0x21008000b80000,19,42),(0x184400020820820,5,36),(0x300100008208208,15,38),(0x82000100000002e,1,42),(0xa0401002e000000,25,42),(0x1081040002082082,1,36),(0x2824080004104104,2,36),(0x3080002000000b80,11,46),(0x330100400002e000,13,42)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xe86436190886412190a85c0e170d84c22130184c0e0f170383a0d04834560b0d82c120b0182c4a050a8140e05018082201048040601,24), pos := 0x7800000780002008f39807f0000000007f0040000c07f00f8000, neg := 0x210004144952000400044010c212000080895a8baba13004080020 }
def cuts : List Bound := [pb255dd02ebae02ek9.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pb255dd02ebae02ek9.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p3ba55df02ebaebaek10

namespace p3fad7df03efbefbek11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x3fad7df03efbefbe, goal := 0x3fad00000689e826, stock := [0x29008000f80000,0x300100008208208,0x408200010410410,0x584400020820820,0x82000100000003e,0xa0401003e000000,0x1089040002082082,0x2824080004104104,0x3080002000000f80,0x370100400003e000], fuel := 11
  witnesses := [(0x29008000f80000,19,42),(0x300100008208208,15,38),(0x408200010410410,16,38),(0x584400020820820,5,36),(0x82000100000003e,1,42),(0xa0401003e000000,25,42),(0x1089040002082082,1,36),(0x2824080004104104,2,36),(0x3080002000000f80,11,46),(0x370100400003e000,13,42)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x884c06130a04022100383c5c0e050385a0d0e834120d1582c360b0502c120b0182c4a050a8140e05020141402018082201048040601,24), pos := 0x3fc000003e00060018c1c0070000000001ff003fe0300000080000c00000, neg := 0x9000040a4d5220200008004000900040022994800403083040568b200080 }
def cuts : List Bound := [p3ba55df02ebaebaek10.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p3ba55df02ebaebaek10.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p3fad7df03efbefbek11

namespace p3fedfdf03fffffffk12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x3fedfdf03fffffff, goal := 0x3fed8000078df867, stock := [0x40800001041041,0x69008000fc0000,0x300100008208208,0x408200010410410,0x584400020820820,0x82080100000003f,0xa0401003f000000,0x1089040002082082,0x2864080004104104,0x3080002000000fc0,0x370180400003f000], fuel := 12
  witnesses := [(0x40800001041041,0,36),(0x69008000fc0000,19,42),(0x300100008208208,15,38),(0x408200010410410,16,38),(0x584400020820820,5,36),(0x82080100000003f,1,42),(0xa0401003f000000,25,42),(0x1089040002082082,1,36),(0x2864080004104104,2,36),(0x3080002000000fc0,11,46),(0x370180400003f000,13,42)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x16030380c04030080c1582c360b0502c120b0182c4c060b0180e06020184a050a8140e05020141402018082201048040601040000800,24), pos := 0xf000000ff80000006000001c0000000007ff0f8780000000000000000000f07803, neg := 0x401023154a2800020011004400001088a50000105228c185822c002200000000 }
def cuts : List Bound := [p3fad7df03efbefbek11.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p3fad7df03efbefbek11.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p3fedfdf03fffffffk12

namespace pffffffffffffffffk12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xffffffffffffffff, goal := 0xffff8000478df867, stock := [0x69008000fc0000,0x300100208208208,0x418200410410410,0x584400820820820,0x82080100000003f,0x2864080104104104,0x3080002000000fc0,0x370380400003f000,0x4052800041041041,0x9089040082082082,0xc012020fc0000000,0xca0401003f000000], fuel := 12
  witnesses := [(0x69008000fc0000,19,42),(0x300100208208208,15,38),(0x418200410410410,16,38),(0x584400820820820,5,36),(0x82080100000003f,1,42),(0x2864080104104104,2,36),(0x3080002000000fc0,11,46),(0x370380400003f000,13,42),(0x4052800041041041,0,36),(0x9089040082082082,1,36),(0xca0401003f000000,25,42)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x2030560b0d82c140b0482c060b130182c06038180806128142a05038140805110081402018084201088041201018044000040000800,24), pos := 0x7883c0078000007fc000000380003fff7c3c00000000000000000000, neg := 0x20000000024400880000000002002018a9124000068444890000209147012c10d8011000 }
def cuts : List Bound := [p3fedfdf03fffffffk12.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p3fedfdf03fffffffk12.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pffffffffffffffffk12



open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def BitBelow (a b : Bool) : Prop := a = true → b = true

def InputsBelow (a b : List Bool) : Prop := List.Forall₂ BitBelow a b

theorem belowGet {a b : List Bool} (h : InputsBelow a b) (i : Nat) :
    BitBelow (a.getD i false) (b.getD i false) := by
  induction h generalizing i with
  | nil => simp [BitBelow]
  | cons hb _ ih =>
    cases i with
    | zero => simpa [List.getD_cons_zero] using hb
    | succ i => simpa [List.getD_cons_succ] using ih i

theorem belowAppend {a b : List Bool} {x y : Bool} (h : InputsBelow a b) (hb : BitBelow x y) :
    InputsBelow (a ++ [x]) (b ++ [y]) := by
  induction h with
  | nil => exact .cons hb .nil
  | cons hbit _ ih => exact .cons hbit ih

theorem evalGateBelow {g : Gate} {a b : List Bool} (orders : InputsBelow a b)
    (hm : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    BitBelow (g.op.eval (g.inputs.map fun j => a.getD j false))
      (g.op.eval (g.inputs.map fun j => b.getD j false)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with h | h
  · rw [h]
    simp only [BitBelow, GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
    intro hyp v hv
    obtain ⟨i,hi,rfl⟩ := hv
    exact belowGet orders i (hyp _ ⟨i,hi,rfl⟩)
  · rw [h]
    simp only [BitBelow, GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
    rintro ⟨v,⟨i,hi,rfl⟩,hp⟩
    exact ⟨_,⟨i,hi,rfl⟩,belowGet orders i hp⟩

theorem foldBelow (gs : List Gate) {a b : List Bool} (h : InputsBelow a b)
    (mono : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    InputsBelow (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a)
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    exact ih (belowAppend h (evalGateBelow h (mono g (by simp))))
      (fun z hz => mono z (List.mem_cons_of_mem _ hz))

theorem evalBelow (C : Circuit) (mono : Monotone2 C) {a b : List Bool} (h : InputsBelow a b) :
    BitBelow (C.eval a) (C.eval b) :=
  belowGet (foldBelow C.gates h (fun g hg => (mono g hg).1)) C.output

def inputWords : List (BitVec 64) := [0x82080100000003f, 0x3080002000000fc0, 0x370380400003f000, 0x69008000fc0000, 0xca0401003f000000, 0xc012020fc0000000, 0x4052800041041041, 0x9089040082082082, 0x2864080104104104, 0x300100208208208, 0x418200410410410, 0x584400820820820]
def targetWord : BitVec 64 := 0xffff8000478df867
def anchors : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 3, 7, 17, 20, 27, 31, 7, 8, 3, 4, 17, 0, 13, 12, 26, 19, 30, 2, 18, 11, 15, 15, 16, 2, 13, 14, 24, 25]

def anchorRow (k : Fin 64) : Fin 6 := ⟨(anchors.getD k.val 0 / 6) % 6, Nat.mod_lt _ (by decide)⟩
def anchorColumn (k : Fin 64) : Fin 6 := ⟨anchors.getD k.val 0 % 6, Nat.mod_lt _ (by decide)⟩
def sampleBits (k : Fin 64) : List Bool := inputWords.map (fun w => w.getLsbD k.val)

set_option maxRecDepth 8000 in
theorem sampleAnchors : ∀ k : Fin 64,
    Nat.testBit 1200486503 (6 * (anchorRow k).val + (anchorColumn k).val) = targetWord.getLsbD k.val ∧
    (targetWord.getLsbD k.val = true → InputsBelow (PEqualNP.Represents.oneEach (anchorRow k) (anchorColumn k)) (sampleBits k)) ∧
    (targetWord.getLsbD k.val = false → InputsBelow (sampleBits k) (PEqualNP.Represents.oneEach (anchorRow k) (anchorColumn k))) := by
  unfold InputsBelow BitBelow
  decide +kernel

theorem allSamples (C : Circuit) (mono : Monotone2 C)
    (rep : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1200486503 (6 * i.val + j.val)) C)
    (k : Fin 64) : C.eval (sampleBits k) = targetWord.getLsbD k.val := by
  obtain ⟨e,up,down⟩ := sampleAnchors k
  have h := (rep (anchorRow k) (anchorColumn k)).trans e
  cases hz : C.eval (sampleBits k) <;> cases hbit : targetWord.getLsbD k.val <;> try rfl
  · have hh := evalBelow C mono (up hbit) (h.trans hbit)
    simp [hz] at hh
  · have hh := evalBelow C mono (down hbit) hz
    exact hh.symm.trans (h.trans hbit)

theorem fanOfMono (C : Circuit) (mono : Monotone2 C) : FanInTwo C := by
  intro g hg
  obtain ⟨hop,n⟩ := mono g hg
  refine ⟨?_,n⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
  rcases hop with a | b
  · exact Or.inl a
  · exact Or.inr (Or.inl b)


theorem transfer (cert : Lower (fullMask 64) (inputWords.map BitVec.toNat) targetWord.toNat 13)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (mono : PEqualNP.MetaComplexity.Monotone2 C)
    (rep : PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1200486503 (6 * i.val + j.val)) C) :
    13 ≤ C.size := by
  have fan := fanOfMono C mono
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds inputWords C.gates fan
  let eb := C.gates.foldl hcsStep inputWords
  have same : eb.getD C.output 0 = targetWord := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let k : Fin 64 := ⟨j, hj⟩
    have hbits := hcsFoldBits inputWords k C.gates fan
    have hv := allSamples C mono rep k
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun z => w.getD z false)])
      (inputWords.map fun w => w.getLsbD k.val)).getD C.output false = targetWord.getLsbD k.val at hv
    rw [← hbits] at hv
    change (eb.getD C.output 0).getLsbD k.val = targetWord.getLsbD k.val
    rw [← hv, ← hcsGetDBit]
  have av : AvailableWord (fullMask 64) (vs ++ inputWords.map BitVec.toNat) targetWord.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := cert vs built av
  change 13 ≤ C.gates.length
  omega

theorem wordLower : Lower (fullMask 64) (inputWords.map BitVec.toNat) targetWord.toNat 13 := by
  have h : Lower (fullMask 64) pffffffffffffffffk12.c.stock targetWord.toNat 13 :=
    hcsLowerEq (by decide +kernel) rfl (by decide +kernel) pffffffffffffffffk12.claim
  apply lowerWeaken h
  have inc : (inputWords.map BitVec.toNat).all (fun w => decide (w ∈ pffffffffffffffffk12.c.stock)) = true :=
    by decide +kernel
  intro w hw
  exact Or.inr (Or.inr (of_decide_eq_true ((List.all_eq_true.mp inc) w hw)))


end PEqualNP.Outside.V_meta_124109__k13.Certificates
namespace PEqualNP.Outside.V_meta_124109__k13

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit where
  gates := [⟨.or, [3, 0]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [13, 18]⟩, ⟨.and, [15, 19]⟩, ⟨.or, [6, 20]⟩, ⟨.or, [7, 18]⟩, ⟨.and, [17, 22]⟩, ⟨.or, [21, 23]⟩]
  output := 24

theorem witnessLegal : Monotone2 witness := by
  intro z hz
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem readsBack : NestedCover.ReadsBack 12 witness := by
  intro k hk a ha
  change k < 13 at hk
  interval_cases k <;> simp [witness, NestedCover.gateAt] at ha ⊢ <;> omega

theorem witnessSize : witness.size = 13 := by rfl

set_option maxRecDepth 8000 in
theorem computes : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1200486503 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.V_meta_124109__k13

open PEqualNP.Outside.V_meta_124109__k13

theorem PEqualNP.Outside.V_meta_124109__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1200486503 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1200486503 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨witness, witnessLegal, readsBack, witnessSize.le, computes⟩, ?_⟩
  intro C fan _ rep
  exact PEqualNP.Outside.V_meta_124109__k13.Certificates.transfer PEqualNP.Outside.V_meta_124109__k13.Certificates.wordLower C fan rep
