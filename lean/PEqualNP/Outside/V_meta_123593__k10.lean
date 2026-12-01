import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123593__k10

def packDigits (digits : List Nat) : Nat :=
  digits.foldr (fun digit rest => digit ||| (rest <<< 60)) 0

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
theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]
theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))
theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]
theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]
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
theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i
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
def full : ℕ := (1152921504606846975 + 2 ^ 60 * (1152921504606846975 + 2 ^ 60 * 16777215))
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
def rowM : ℕ := (281543712968705 + 2 ^ 60 * (281543712968705 + 2 ^ 60 * 4097))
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
def DagAuto (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal
def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w
theorem maskedBelow {mask w : Nat} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]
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
def dagLocal (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal)) || cut state))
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
def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
    treeBlock 0 n (fun a =>
      let visit := fun b op retains =>
        dagForceWord (state.2.1.getD a 0) (fun x =>
          dagForceWord (state.2.1.getD b 0) (fun y =>
            dagForceWord (dagGateWord mask op x y) (fun out =>
              treeBlock 0 retains (fun keep =>
                let token := gateToken a b op keep
                if dagTooWide n state.1 token then true else
                  match dagDirectChild mask state a b op keep x y out with
                  | none => true
                  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                      let child := (fuel, forced, history)
                      reference token child || dagLocal mask goal chart cut child)))))
      visit a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
        treeBlock 0 2 (fun op => visit b op 4)))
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
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,openChild,Bool.or_false] using atKeep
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
def lookupIndexed (index data : Nat → Nat) (sizeBits tokenBits trials : Nat) :
    Nat → Nat → Option (Nat × Nat) := fun parent token =>
  let entry := index parent
  let offset := entry >>> sizeBits
  let size := entry &&& ((1 <<< sizeBits) - 1)
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := data mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then some (code >>> tokenBits, 0)
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)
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
abbrev BoundsList := List (Nat × List Nat × Nat × Nat)
abbrev ForestFn := Nat → Nat × Nat
abbrev LinksFn := Nat → Nat → Option (Nat × Nat)
def rootAt (mask goal : Nat) (stock : List Nat) (fuel count : Nat) (bounds : BoundsList)
    (forest : ForestFn) (links : LinksFn) (token : Nat) : Bool :=
  let state := rootState stock fuel token
  dagLocal mask goal none (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) #[] links 0 token state
def nodeAt (mask goal : Nat) (stock : List Nat) (fuel count : Nat) (bounds : BoundsList)
    (forest : ForestFn) (links : LinksFn) : Nat → Bool :=
  dagCheckNode mask goal none (dagKnownCloses goal bounds) count
    (dagTrace mask stock fuel forest) #[] links (0,0) (fun _ => [])
def inputsOK (mask goal : Nat) (stock : List Nat) (bounds : BoundsList) : Bool :=
  (mask &&& fullMask 25 == mask) && (goal &&& mask == goal) &&
    (goal != 0 && goal != mask) && stock.all (fun w => w &&& mask == w) &&
    decide stock.Nodup && bounds.all (fun b => mask &&& b.1 == b.1)
theorem checkedBound {mask goal fuel count : Nat} {stock : List Nat} {bounds : BoundsList}
    {forest : ForestFn} {links : LinksFn} (known : Known bounds)
    (ok : inputsOK mask goal stock bounds = true)
    (roots : treeBlock 0 (2^stock.length) (rootAt mask goal stock fuel count bounds forest links) = true)
    (nodes : treeBlock 0 count (nodeAt mask goal stock fuel count bounds forest links) = true) :
    Lower mask stock goal (fuel+1) := by
  simp only [inputsOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hm,hg⟩,proper⟩,hs⟩,nd⟩,sub⟩ := ok
  apply lowerDag (width := 25) (chart := none) (moves := #[]) (witnesses := [])
    (sample := (0,0)) (tags := fun _ => []) (forest := forest) (links := links)
    hm hg proper (by simp) (by intro i v hv; simp at hv) (stockMaskedOfCheck hs) nd
    (by rfl) known (fun b hb => beq_iff_eq.mp (List.all_eq_true.mp sub b hb)) _ nodes
  exact roots

def m10485770stock : List Nat := [10, 2097154, 8388616, 10485760]
def m10485770fact : Nat × List Nat × Nat × Nat := (10485770, m10485770stock, 3, 8388610)
def m10485770bounds : BoundsList := []
def m10485770forest : ForestFn := fun i => decodeNode 1 5 0xc5146 i
def m10485770links : LinksFn := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def m10485770root := rootAt 10485770 8388610 m10485770stock 2 4 m10485770bounds m10485770forest m10485770links
def m10485770node := nodeAt 10485770 8388610 m10485770stock 2 4 m10485770bounds m10485770forest m10485770links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10485770roots_0 : treeBlock 0 16 m10485770root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10485770roots : treeBlock 0 16 m10485770root = true := m10485770roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10485770nodes_0 : treeBlock 0 4 m10485770node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10485770nodes : treeBlock 0 4 m10485770node = true := m10485770nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10485770lower : Lower 10485770 m10485770stock 8388610 3 :=
  checkedBound (bounds := m10485770bounds) (count := 4) (fuel := 2) (forest := m10485770forest) (links := m10485770links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m10485770roots m10485770nodes
def m3145731stock : List Nat := [3, 1048577, 2097154, 3145728]
def m3145731fact : Nat × List Nat × Nat × Nat := (3145731, m3145731stock, 3, 1048578)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m3145731lower : Lower 3145731 m3145731stock 1048578 3 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x108421084200822, 0xa0aa21084210842, 0x2]) 5 i.val)) m10485770lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m11534347stock : List Nat := [11, 1048577, 2097154, 8388616, 11534336]
def m11534347fact : Nat × List Nat × Nat × Nat := (11534347, m11534347stock, 4, 9437186)
def m11534347bounds : BoundsList := [m10485770fact, m3145731fact]
def m11534347forest : ForestFn := fun i => decodeNode 1 6 0x2aa0a i
def m11534347links : LinksFn := dagLookupLinks 0xccc3 0x553405 4 2 5 2 1 3
def m11534347root := rootAt 11534347 9437186 m11534347stock 3 3 m11534347bounds m11534347forest m11534347links
def m11534347node := nodeAt 11534347 9437186 m11534347stock 3 3 m11534347bounds m11534347forest m11534347links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11534347roots_0 : treeBlock 0 32 m11534347root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11534347roots : treeBlock 0 32 m11534347root = true := m11534347roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11534347nodes_0 : treeBlock 0 3 m11534347node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11534347nodes : treeBlock 0 3 m11534347node = true := m11534347nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11534347lower : Lower 11534347 m11534347stock 9437186 4 :=
  checkedBound (bounds := m11534347bounds) (count := 3) (fuel := 3) (forest := m11534347forest) (links := m11534347links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m3145731lower) m10485770lower) (by decide +kernel) m11534347roots m11534347nodes
def m3244035stock : List Nat := [3, 98304, 1081345, 2162690, 3145728]
def m3244035fact : Nat × List Nat × Nat × Nat := (3244035, m3244035stock, 4, 1081346)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m3244035lower : Lower 3244035 m3244035stock 1081346 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x1084210842a8830, 0xa080f1084210842, 0x2]) 5 i.val)) m11534347lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m98307stock : List Nat := [3, 32769, 65538, 98304]
def m98307fact : Nat × List Nat × Nat × Nat := (98307, m98307stock, 3, 32770)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m98307lower : Lower 98307 m98307stock 32770 3 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x108421084200822, 0x78a021084210842, 0x2]) 5 i.val)) m10485770lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m11894795stock : List Nat := [11, 360448, 1081345, 2162690, 8650760, 11534336]
def m11894795fact : Nat × List Nat × Nat × Nat := (11894795, m11894795stock, 6, 9469954)
def m11894795bounds : BoundsList := [m11534347fact, m3244035fact, m98307fact, m10485770fact]
def m11894795forest : ForestFn := fun i => decodeNode 6 18 (packDigits [0xc07410110403c0, 0x5c032a04ca01328, 0x31e200a4801b000, 0xca0b31c2c07c0, 0x44e01c3c020e02d, 0x3144cca0e314380, 0x38ca8e329398813, 0xa9a02e018a4e620, 0x1c74071c02f00c, 0x840d4063470ca1c, 0xdc001c8c0d80329, 0x1c9c0e40328940, 0xca6701d9c0768, 0xd2d028b40ec003a, 0x328c40a3003d024, 0xd40f80634c0cd30, 0x73801cdc0fc0028, 0x328ec0937634e00, 0xdcca37634f40d37, 0x25037334]) i
def m11894795links : LinksFn := dagLookupLinks (packDigits [0x2a0281280204010, 0x3002c22c02c02a1, 0x349340340302300, 0x483480480480461, 0x4e14e04e04e04e0, 0x5c1563541502500, 0x6416026005e15e0, 0x6a46a0681680661, 0x760741740740721, 0x8017a37a07a0762, 0x860841821820820, 0x961960960922866, 0x9c19a19a0981980, 0x9e2]) (packDigits [0x701b060170000f, 0x1902e0d02d0a01f, 0x22036200351b02f, 0x2b03a2603924037, 0x3403e2f03d2c03b, 0x201d010113603f, 0x33280532a04328, 0x931e0802903011, 0xe0080c3280b31c, 0x123281131410011, 0x176201632a15329, 0xf01c0192c18629, 0x14620133140f008, 0x1a32a0e02a13328, 0x1e3281c01c0f01c, 0x1d0101d01c1f634, 0x1331c213291731d, 0x2701c253282301c, 0x2a3291131d2901d, 0x2d0282801c2801d, 0x32334300282e934, 0x3101c3132833634, 0x3a0243701c35028, 0x3f3343e3283c034, 0x396343801c40940, 0x380103d6343b328, 0x3d0283901c3b018]) 12 5 12 7 1 6
def m11894795root := rootAt 11894795 9469954 m11894795stock 5 65 m11894795bounds m11894795forest m11894795links
def m11894795node := nodeAt 11894795 9469954 m11894795stock 5 65 m11894795bounds m11894795forest m11894795links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11894795roots_0 : treeBlock 0 64 m11894795root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11894795roots : treeBlock 0 64 m11894795root = true := m11894795roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11894795nodes_0 : treeBlock 0 8 m11894795node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11894795nodes_8 : treeBlock 8 8 m11894795node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11894795nodes_16 : treeBlock 16 8 m11894795node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11894795nodes_24 : treeBlock 24 8 m11894795node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11894795nodes_32 : treeBlock 32 8 m11894795node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11894795nodes_40 : treeBlock 40 8 m11894795node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11894795nodes_48 : treeBlock 48 8 m11894795node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11894795nodes_56 : treeBlock 56 9 m11894795node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11894795nodes : treeBlock 0 65 m11894795node = true := (@treeBlock_merge 0 32 33 m11894795node (@treeBlock_merge 0 16 16 m11894795node (@treeBlock_merge 0 8 8 m11894795node m11894795nodes_0 m11894795nodes_8) (@treeBlock_merge 16 8 8 m11894795node m11894795nodes_16 m11894795nodes_24)) (@treeBlock_merge 32 16 17 m11894795node (@treeBlock_merge 32 8 8 m11894795node m11894795nodes_32 m11894795nodes_40) (@treeBlock_merge 48 8 9 m11894795node m11894795nodes_48 m11894795nodes_56)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11894795lower : Lower 11894795 m11894795stock 9469954 6 :=
  checkedBound (bounds := m11894795bounds) (count := 65) (fuel := 5) (forest := m11894795forest) (links := m11894795links)
    (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10485770lower) m98307lower) m3244035lower) m11534347lower) (by decide +kernel) m11894795roots m11894795nodes
def m7569415stock : List Nat := [7, 229376, 1081345, 2162690, 4325380, 7340032]
def m7569415fact : Nat × List Nat × Nat × Nat := (7569415, m7569415stock, 6, 1212418)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7569415lower : Lower 7569415 m7569415stock 1212418 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x18c6318c6310c20, 0x88e0f1d875a0c63, 0x3]) 5 i.val)) m11894795lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m16220175stock : List Nat := [15, 491520, 1081345, 2162690, 4325380, 8650760, 15728640]
def m16220175fact : Nat × List Nat × Nat × Nat := (16220175, m16220175stock, 7, 9601026)
def m16220175bounds : BoundsList := [m11894795fact, m7569415fact]
def m16220175forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m16220175links : LinksFn := fun _ _ => none
def m16220175root := rootAt 16220175 9601026 m16220175stock 6 0 m16220175bounds m16220175forest m16220175links
def m16220175node := nodeAt 16220175 9601026 m16220175stock 6 0 m16220175bounds m16220175forest m16220175links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220175roots_0 : treeBlock 0 128 m16220175root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220175roots : treeBlock 0 128 m16220175root = true := m16220175roots_0
theorem m16220175nodes : treeBlock 0 0 m16220175node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220175lower : Lower 16220175 m16220175stock 9601026 7 :=
  checkedBound (bounds := m16220175bounds) (count := 0) (fuel := 6) (forest := m16220175forest) (links := m16220175links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m7569415lower) m11894795lower) (by decide +kernel) m16220175roots m16220175nodes
def m10496000stock : List Nat := [10240, 2099200, 8396800, 10485760]
def m10496000fact : Nat × List Nat × Nat × Nat := (10496000, m10496000stock, 3, 8390656)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10496000lower : Lower 10496000 m10496000stock 8390656 3 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x68160, 0xb82a00000000000]) 5 i.val)) m10485770lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m11545600stock : List Nat := [11264, 1049600, 2099200, 8396800, 11534336]
def m11545600fact : Nat × List Nat × Nat × Nat := (11545600, m11545600stock, 4, 9440256)
def m11545600bounds : BoundsList := [m10496000fact]
def m11545600forest : ForestFn := fun i => decodeNode 1 6 0xe1a i
def m11545600links : LinksFn := dagLookupLinks 0x882 0x1e0d 4 2 5 1 1 3
def m11545600root := rootAt 11545600 9440256 m11545600stock 3 2 m11545600bounds m11545600forest m11545600links
def m11545600node := nodeAt 11545600 9440256 m11545600stock 3 2 m11545600bounds m11545600forest m11545600links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545600roots_0 : treeBlock 0 32 m11545600root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545600roots : treeBlock 0 32 m11545600root = true := m11545600roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545600nodes_0 : treeBlock 0 2 m11545600node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545600nodes : treeBlock 0 2 m11545600node = true := m11545600nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545600lower : Lower 11545600 m11545600stock 9440256 4 :=
  checkedBound (bounds := m11545600bounds) (count := 2) (fuel := 3) (forest := m11545600forest) (links := m11545600links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10496000lower) (by decide +kernel) m11545600roots m11545600nodes
def m10496010stock : List Nat := [10, 10240, 2099202, 8396808, 10485760]
def m10496010fact : Nat × List Nat × Nat × Nat := (10496010, m10496010stock, 4, 8390658)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10496010lower : Lower 10496010 m10496010stock 8390658 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x682e3, 0x582a10000000000]) 5 i.val)) m11534347lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m3148803stock : List Nat := [3, 3072, 1049601, 2099202, 3145728]
def m3148803fact : Nat × List Nat × Nat × Nat := (3148803, m3148803stock, 4, 1051650)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m3148803lower : Lower 3148803 m3148803stock 1051650 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xa28421084210842, 0x8aab1084210802, 0x2]) 5 i.val)) m11545600lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m11545611stock : List Nat := [11, 11264, 1049601, 2099202, 8396808, 11534336]
def m11545611fact : Nat × List Nat × Nat × Nat := (11545611, m11545611stock, 6, 9440258)
def m11545611bounds : BoundsList := [m11545600fact, m11534347fact, m10496010fact, m3148803fact, m3145731fact, m10496000fact]
def m11545611forest : ForestFn := fun i => decodeNode 6 18 (packDigits [0xc7020170003c0, 0xb4031c1407c001b, 0x3281c0a0801e1c0, 0x30078c02e00ca87, 0xd0f01c3c0bc032a, 0x37000d80035018, 0x58049603900c714, 0xe8062a58c51801c, 0x126cc79c0106c0, 0x800a2003b018a9b, 0xf40934818a2231c, 0x28940a2601c940, 0xa8072a03e00cd25, 0xd2e01cb40fc0028, 0x334b58d30034b58, 0x940b58d32]) i
def m11545611links : LinksFn := dagLookupLinks (packDigits [0xa2044080500010, 0xb05602a14869011, 0x644c81902e25c0, 0xc03616c0d81b036, 0x7002003e17c0e0d, 0xa39032024046180, 0x6a1d21a41406804, 0x4178ae0dc0b8168, 0x6c1d81a8712620c, 0x703e01b8770]) (packDigits [0xe0c06c080b8000f, 0xbc58170602d0803, 0x1b920362206a380, 0x3b34074540e498, 0x807ea40f9201e9f, 0x1c078298e0231c5, 0x840140a32a12650, 0xe0d32a1803c2004, 0x1228638418d0780, 0x628658a8b80e160, 0x98a8e8091b01030, 0x141c0103863c7, 0x226284726884c71, 0x44e05094071118e, 0x389804130142833, 0xd1680e2b028540, 0x31a3394062668bc, 0xe01c64c68c18d17, 0xc8ca180142]) 11 5 12 6 1 6
def m11545611root := rootAt 11545611 9440258 m11545611stock 5 52 m11545611bounds m11545611forest m11545611links
def m11545611node := nodeAt 11545611 9440258 m11545611stock 5 52 m11545611bounds m11545611forest m11545611links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545611roots_0 : treeBlock 0 64 m11545611root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545611roots : treeBlock 0 64 m11545611root = true := m11545611roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545611nodes_0 : treeBlock 0 6 m11545611node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545611nodes_6 : treeBlock 6 7 m11545611node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545611nodes_13 : treeBlock 13 6 m11545611node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545611nodes_19 : treeBlock 19 7 m11545611node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545611nodes_26 : treeBlock 26 6 m11545611node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545611nodes_32 : treeBlock 32 7 m11545611node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545611nodes_39 : treeBlock 39 6 m11545611node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545611nodes_45 : treeBlock 45 7 m11545611node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545611nodes : treeBlock 0 52 m11545611node = true := (@treeBlock_merge 0 26 26 m11545611node (@treeBlock_merge 0 13 13 m11545611node (@treeBlock_merge 0 6 7 m11545611node m11545611nodes_0 m11545611nodes_6) (@treeBlock_merge 13 6 7 m11545611node m11545611nodes_13 m11545611nodes_19)) (@treeBlock_merge 26 13 13 m11545611node (@treeBlock_merge 26 6 7 m11545611node m11545611nodes_26 m11545611nodes_32) (@treeBlock_merge 39 6 7 m11545611node m11545611nodes_39 m11545611nodes_45)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545611lower : Lower 11545611 m11545611stock 9440258 6 :=
  checkedBound (bounds := m11545611bounds) (count := 52) (fuel := 5) (forest := m11545611forest) (links := m11545611links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10496000lower) m3145731lower) m3148803lower) m10496010lower) m11534347lower) m11545600lower) (by decide +kernel) m11545611roots m11545611nodes
def m7347207stock : List Nat := [7, 7168, 1049601, 2099202, 4198404, 7340032]
def m7347207fact : Nat × List Nat × Nat × Nat := (7347207, m7347207stock, 5, 1051650)
def m7347207bounds : BoundsList := [m3148803fact]
def m7347207forest : ForestFn := fun i => decodeNode 3 15 (packDigits [0x2f005c00b40078, 0x126918a280e4]) i
def m7347207links : LinksFn := dagLookupLinks 0xe78c62820804 (packDigits [0x2f202e102d000f, 0x1c56286934401c3, 0x50]) 6 3 12 3 1 4
def m7347207root := rootAt 7347207 1051650 m7347207stock 4 7 m7347207bounds m7347207forest m7347207links
def m7347207node := nodeAt 7347207 1051650 m7347207stock 4 7 m7347207bounds m7347207forest m7347207links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7347207roots_0 : treeBlock 0 64 m7347207root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7347207roots : treeBlock 0 64 m7347207root = true := m7347207roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7347207nodes_0 : treeBlock 0 7 m7347207node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7347207nodes : treeBlock 0 7 m7347207node = true := m7347207nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7347207lower : Lower 7347207 m7347207stock 1051650 5 :=
  checkedBound (bounds := m7347207bounds) (count := 7) (fuel := 4) (forest := m7347207forest) (links := m7347207links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m3148803lower) (by decide +kernel) m7347207roots m7347207nodes
def m14694414stock : List Nat := [14, 14336, 2099202, 4198404, 8396808, 14680064]
def m14694414fact : Nat × List Nat × Nat × Nat := (14694414, m14694414stock, 4, 8390658)
def m14694414bounds : BoundsList := [m10496010fact]
def m14694414forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m14694414links : LinksFn := fun _ _ => none
def m14694414root := rootAt 14694414 8390658 m14694414stock 3 0 m14694414bounds m14694414forest m14694414links
def m14694414node := nodeAt 14694414 8390658 m14694414stock 3 0 m14694414bounds m14694414forest m14694414links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694414roots_0 : treeBlock 0 64 m14694414root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694414roots : treeBlock 0 64 m14694414root = true := m14694414roots_0
theorem m14694414nodes : treeBlock 0 0 m14694414node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694414lower : Lower 14694414 m14694414stock 8390658 4 :=
  checkedBound (bounds := m14694414bounds) (count := 0) (fuel := 3) (forest := m14694414forest) (links := m14694414links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10496010lower) (by decide +kernel) m14694414roots m14694414nodes
def m13644813stock : List Nat := [13, 13312, 1049601, 4198404, 8396808, 13631488]
def m13644813fact : Nat × List Nat × Nat × Nat := (13644813, m13644813stock, 4, 9438208)
def m13644813bounds : BoundsList := []
def m13644813forest : ForestFn := fun i => decodeNode 1 7 0x1cec i
def m13644813links : LinksFn := dagLookupLinks 0x119 0x5c36 3 1 6 1 1 2
def m13644813root := rootAt 13644813 9438208 m13644813stock 3 2 m13644813bounds m13644813forest m13644813links
def m13644813node := nodeAt 13644813 9438208 m13644813stock 3 2 m13644813bounds m13644813forest m13644813links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13644813roots_0 : treeBlock 0 64 m13644813root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13644813roots : treeBlock 0 64 m13644813root = true := m13644813roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13644813nodes_0 : treeBlock 0 2 m13644813node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13644813nodes : treeBlock 0 2 m13644813node = true := m13644813nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13644813lower : Lower 13644813 m13644813stock 9438208 4 :=
  checkedBound (bounds := m13644813bounds) (count := 2) (fuel := 3) (forest := m13644813forest) (links := m13644813links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m13644813roots m13644813nodes
def m15744015stock : List Nat := [15, 15360, 1049601, 2099202, 4198404, 8396808, 15728640]
def m15744015fact : Nat × List Nat × Nat × Nat := (15744015, m15744015stock, 7, 9440258)
def m15744015bounds : BoundsList := [m11545611fact, m7347207fact, m14694414fact, m13644813fact, m3148803fact, m10496010fact]
def m15744015forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 49 then (if Nat.blt i 24 then (unpack (packDigits [0x602204020081780, 0x40d02809010340, 0x81a810340e03a, 0x13350263c04c5, 0x6d01258058d40b1, 0x50480448004100, 0x4020a8141001e20, 0x292a03c5]) 19 i) else (unpack (packDigits [0xc4054ca8a98a15, 0x40c50801b100292, 0x819a903343e652, 0xf2406e00c6c4188, 0x144c010980a1200, 0xc40998814995263, 0xc512014a492d4c, 0x31b24620486529]) 19 (i - 24))) else (if Nat.blt i 73 then (unpack (packDigits [0x987290ca1949631, 0xdc071b037803346, 0x1d194b763470052, 0xab76346f260e98d, 0x348003ad98d9bb1, 0x3cda502031a410, 0xccd2231a4503488, 0x63488c691]) 19 (i - 49)) else (unpack (packDigits [0x8068da502231a49, 0x3807273134d6349, 0x5b31b4c63598639, 0x5553346d2814c0d, 0x35aac6954cd2b01, 0x2816ccd5b31b556, 0xb0f2eca05d6356d, 0x4a1369416d280d]) 19 (i - 73)))) i; (w &&& 127, w >>> 7)
def m15744015links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 49 then (if Nat.blt i 24 then (unpack (packDigits [0x1000f10f004b004, 0x122120111110101, 0x150150141140140, 0x23022122015d150, 0x2a02a0237230]) 12 i) else (unpack (packDigits [0x2a12a02a02a02a0, 0x2d22d02c12b12b0, 0x3d63d031c3012f1, 0x440440431430430, 0x461460451450441]) 12 (i - 24))) else (if Nat.blt i 74 then (unpack (packDigits [0x4e14b34b0492472, 0x6126106015b54fc, 0x650650632630630, 0x694681680671652, 0x7017006e26e06d1]) 12 (i - 49)) else (unpack (packDigits [0x7c2793745713710, 0x7e27e07e07e07e0, 0x872870861815801, 0x9048d3894890890, 0xa33a03979961942]) 12 (i - 74)))) (fun i : Nat => if Nat.blt i 83 then (if Nat.blt i 41 then (unpack (packDigits [0xe8c1b878368002f, 0x481008810086a0d, 0x8a080350c03a100, 0x6201666a28c7849, 0x60683a4b06b1a8c, 0xc040381a050340, 0x48004050100e038, 0x4940282603c4404, 0x143806c240d4d81, 0xc4080cd4f1949d3, 0x80a0161c2263642, 0xb8149601e2a0104, 0x1a6203265460c50]) 19 i) else (unpack (packDigits [0x85407090080392c, 0x70f994170283e66, 0xf1c00832038600, 0x3558052940a120, 0xc652b4c50801b01, 0x130e1831b2f6205, 0x9398a2600867872, 0x68592c54c40a0ca, 0x1c52c68a58815c9, 0x258a0071380e260, 0xc0d191942902863, 0x931a3194068668a, 0x3f01d6c038cc049, 0x2180f]) 19 (i - 41))) else (if Nat.blt i 124 then (unpack (packDigits [0xb50cd2901acb034, 0x6fca05c635b466, 0x94b7029c3285825, 0x6367ac6af18d1c9, 0x7260e98d1c31a3e, 0xd1d18eb801d7, 0x208144163485281, 0x486348c669100d, 0x308ec69158d254a, 0x651140a24b1a3b9, 0xca5a014c96288e, 0x8b1b5063598c692, 0x4d6269263ac8076]) 19 (i - 83)) else (unpack (packDigits [0x100072798e4e01c, 0xaa20094101ca728, 0x1b58635aec69540, 0x1e8a02558cd2cb, 0x8068dc071580856, 0xe007148085b9406, 0x2401a4601c64050, 0x44701cbd8797650, 0x1c62024ec072481, 0x512807a100ebc0, 0xcca6b9945302998, 0x801a3d01cbac536, 0x510287c03960cd2, 0x2c994]) 19 (i - 124)))) 4 12 5
def m15744015root := rootAt 15744015 9440258 m15744015stock 6 98 m15744015bounds m15744015forest m15744015links
def m15744015node := nodeAt 15744015 9440258 m15744015stock 6 98 m15744015bounds m15744015forest m15744015links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015roots_0 : treeBlock 0 128 m15744015root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015roots : treeBlock 0 128 m15744015root = true := m15744015roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015nodes_0 : treeBlock 0 12 m15744015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015nodes_12 : treeBlock 12 12 m15744015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015nodes_24 : treeBlock 24 12 m15744015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015nodes_36 : treeBlock 36 6 m15744015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015nodes_42 : treeBlock 42 7 m15744015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015nodes_49 : treeBlock 49 12 m15744015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015nodes_61 : treeBlock 61 12 m15744015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015nodes_73 : treeBlock 73 12 m15744015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015nodes_85 : treeBlock 85 6 m15744015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015nodes_91 : treeBlock 91 7 m15744015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015nodes : treeBlock 0 98 m15744015node = true := (@treeBlock_merge 0 49 49 m15744015node (@treeBlock_merge 0 24 25 m15744015node (@treeBlock_merge 0 12 12 m15744015node m15744015nodes_0 m15744015nodes_12) (@treeBlock_merge 24 12 13 m15744015node m15744015nodes_24 (@treeBlock_merge 36 6 7 m15744015node m15744015nodes_36 m15744015nodes_42))) (@treeBlock_merge 49 24 25 m15744015node (@treeBlock_merge 49 12 12 m15744015node m15744015nodes_49 m15744015nodes_61) (@treeBlock_merge 73 12 13 m15744015node m15744015nodes_73 (@treeBlock_merge 85 6 7 m15744015node m15744015nodes_85 m15744015nodes_91))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015lower : Lower 15744015 m15744015stock 9440258 7 :=
  checkedBound (bounds := m15744015bounds) (count := 98) (fuel := 6) (forest := m15744015forest) (links := m15744015links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10496010lower) m3148803lower) m13644813lower) m14694414lower) m7347207lower) m11545611lower) (by decide +kernel) m15744015roots m15744015nodes
def m16235535stock : List Nat := [15, 15360, 491520, 1082369, 2164738, 4329476, 8658952, 15728640]
def m16235535fact : Nat × List Nat × Nat × Nat := (16235535, m16235535stock, 8, 9604098)
def m16235535bounds : BoundsList := [m16220175fact, m15744015fact]
def m16235535forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m16235535links : LinksFn := fun _ _ => none
def m16235535root := rootAt 16235535 9604098 m16235535stock 7 0 m16235535bounds m16235535forest m16235535links
def m16235535node := nodeAt 16235535 9604098 m16235535stock 7 0 m16235535bounds m16235535forest m16235535links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235535roots_0 : treeBlock 0 256 m16235535root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235535roots : treeBlock 0 256 m16235535root = true := m16235535roots_0
theorem m16235535nodes : treeBlock 0 0 m16235535node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235535lower : Lower 16235535 m16235535stock 9604098 8 :=
  checkedBound (bounds := m16235535bounds) (count := 0) (fuel := 7) (forest := m16235535forest) (links := m16235535links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m15744015lower) m16220175lower) (by decide +kernel) m16235535roots m16235535nodes
def m777239stock : List Nat := [23, 23552, 33793, 67586, 135172, 540688, 753664]
def m777239fact : Nat × List Nat × Nat × Nat := (777239, m777239stock, 7, 166914)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m777239lower : Lower 777239 m777239stock 166914 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5a86318c6311020, 0x8ce0f18c6318d8e, 0x3]) 5 i.val)) m15744015lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m28339227stock : List Nat := [27, 27648, 1049601, 2099202, 8396808, 16793616, 28311552]
def m28339227fact : Nat × List Nat × Nat × Nat := (28339227, m28339227stock, 7, 9440258)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28339227lower : Lower 28339227 m28339227stock 9440258 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5a8421084219020, 0xbe2b410842109ae, 0x2]) 5 i.val)) m15744015lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m33553439stock : List Nat := [31, 31744, 1015808, 1082369, 2164738, 4329476, 8658952, 17317904, 32505856]
def m33553439fact : Nat × List Nat × Nat × Nat := (33553439, m33553439stock, 9, 9604098)
def m33553439bounds : BoundsList := [m16235535fact, m777239fact, m28339227fact]
def m33553439forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m33553439links : LinksFn := fun _ _ => none
def m33553439root := rootAt 33553439 9604098 m33553439stock 8 0 m33553439bounds m33553439forest m33553439links
def m33553439node := nodeAt 33553439 9604098 m33553439stock 8 0 m33553439bounds m33553439forest m33553439links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439roots_0 : treeBlock 0 256 m33553439root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439roots_256 : treeBlock 256 256 m33553439root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439roots : treeBlock 0 512 m33553439root = true := (@treeBlock_merge 0 256 256 m33553439root m33553439roots_0 m33553439roots_256)
theorem m33553439nodes : treeBlock 0 0 m33553439node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439lower : Lower 33553439 m33553439stock 9604098 9 :=
  checkedBound (bounds := m33553439bounds) (count := 0) (fuel := 8) (forest := m33553439forest) (links := m33553439links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m28339227lower) m777239lower) m16235535lower) (by decide +kernel) m33553439roots m33553439nodes
def m33522687stock : List Nat := [31, 992, 1015808, 1081377, 2162754, 4325508, 8651016, 17302032, 32505856]
def m33522687fact : Nat × List Nat × Nat × Nat := (33522687, m33522687stock, 9, 9601122)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33522687lower : Lower 33522687 m33522687stock 9601122 9 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x3154a5294418820, 0xbdab49ca307a507, 0x18]) 5 i.val)) m33553439lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m16220655stock : List Nat := [15, 480, 491520, 1081377, 2162754, 4325508, 8651016, 15728640]
def m16220655fact : Nat × List Nat × Nat × Nat := (16220655, m16220655stock, 8, 9601122)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655lower : Lower 16220655 m16220655stock 9601122 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x314842108418820, 0xbdab424a3079107, 0x4]) 5 i.val)) m16235535lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m202752stock : List Nat := [6144, 67584, 135168, 196608]
def m202752fact : Nat × List Nat × Nat × Nat := (202752, m202752stock, 3, 133120)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m202752lower : Lower 202752 m202752stock 133120 3 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x60160, 0x882000000000000]) 5 i.val)) m10485770lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m12976128stock : List Nat := [393216, 4325376, 8650752, 12582912]
def m12976128fact : Nat × List Nat × Nat × Nat := (12976128, m12976128stock, 3, 8519680)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12976128lower : Lower 12976128 m12976128stock 8519680 3 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x90220, 0xb82c00000000000]) 5 i.val)) m10485770lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15153152stock : List Nat := [14336, 458752, 2164736, 4329472, 8658944, 14680064]
def m15153152fact : Nat × List Nat × Nat × Nat := (15153152, m15153152stock, 5, 8521728)
def m15153152bounds : BoundsList := [m202752fact, m10496000fact, m12976128fact]
def m15153152forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15153152links : LinksFn := fun _ _ => none
def m15153152root := rootAt 15153152 8521728 m15153152stock 4 0 m15153152bounds m15153152forest m15153152links
def m15153152node := nodeAt 15153152 8521728 m15153152stock 4 0 m15153152bounds m15153152forest m15153152links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153152roots_0 : treeBlock 0 64 m15153152root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153152roots : treeBlock 0 64 m15153152root = true := m15153152roots_0
theorem m15153152nodes : treeBlock 0 0 m15153152node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153152lower : Lower 15153152 m15153152stock 8521728 5 :=
  checkedBound (bounds := m15153152bounds) (count := 0) (fuel := 4) (forest := m15153152forest) (links := m15153152links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m12976128lower) m10496000lower) m202752lower) (by decide +kernel) m15153152roots m15153152nodes
def m236544stock : List Nat := [7168, 33792, 67584, 135168, 229376]
def m236544fact : Nat × List Nat × Nat × Nat := (236544, m236544stock, 4, 166912)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m236544lower : Lower 236544 m236544stock 166912 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5a8000000000000, 0x8820f0000000180]) 5 i.val)) m11545600lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m16235520stock : List Nat := [15360, 491520, 1082368, 2164736, 4329472, 8658944, 15728640]
def m16235520fact : Nat × List Nat × Nat × Nat := (16235520, m16235520stock, 6, 9604096)
def m16235520bounds : BoundsList := [m15153152fact, m236544fact, m11545600fact]
def m16235520forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m16235520links : LinksFn := fun _ _ => none
def m16235520root := rootAt 16235520 9604096 m16235520stock 5 0 m16235520bounds m16235520forest m16235520links
def m16235520node := nodeAt 16235520 9604096 m16235520stock 5 0 m16235520bounds m16235520forest m16235520links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235520roots_0 : treeBlock 0 128 m16235520root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235520roots : treeBlock 0 128 m16235520root = true := m16235520roots_0
theorem m16235520nodes : treeBlock 0 0 m16235520node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235520lower : Lower 16235520 m16235520stock 9604096 6 :=
  checkedBound (bounds := m16235520bounds) (count := 0) (fuel := 5) (forest := m16235520forest) (links := m16235520links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m11545600lower) m236544lower) m15153152lower) (by decide +kernel) m16235520roots m16235520nodes
def m16220640stock : List Nat := [480, 491520, 1081376, 2162752, 4325504, 8651008, 15728640]
def m16220640fact : Nat × List Nat × Nat × Nat := (16220640, m16220640stock, 6, 9601120)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220640lower : Lower 16220640 m16220640stock 9601120 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x314000000000000, 0xbdab404a3078107]) 5 i.val)) m16235520lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15139264stock : List Nat := [448, 458752, 2162752, 4325504, 8651008, 14680064]
def m15139264fact : Nat × List Nat × Nat × Nat := (15139264, m15139264stock, 5, 8519744)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15139264lower : Lower 15139264 m15139264stock 8519744 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x300000000000000, 0xbdaa004a3000107]) 5 i.val)) m15153152lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m202944stock : List Nat := [192, 6144, 67648, 135296, 196608]
def m202944fact : Nat × List Nat × Nat × Nat := (202944, m202944stock, 4, 133184)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m202944lower : Lower 202944 m202944stock 133184 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x60227, 0x582060000000000]) 5 i.val)) m11534347lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m10496320stock : List Nat := [320, 10240, 2099264, 8397056, 10485760]
def m10496320fact : Nat × List Nat × Nat × Nat := (10496320, m10496320stock, 4, 8390720)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10496320lower : Lower 10496320 m10496320stock 8390720 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x682e8, 0x582a60000000000]) 5 i.val)) m11534347lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15153600stock : List Nat := [448, 14336, 458752, 2164800, 4329600, 8659200, 14680064]
def m15153600fact : Nat × List Nat × Nat × Nat := (15153600, m15153600stock, 6, 8521792)
def m15153600bounds : BoundsList := [m15153152fact, m15139264fact, m202944fact, m10496320fact]
def m15153600forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15153600links : LinksFn := fun _ _ => none
def m15153600root := rootAt 15153600 8521792 m15153600stock 5 0 m15153600bounds m15153600forest m15153600links
def m15153600node := nodeAt 15153600 8521792 m15153600stock 5 0 m15153600bounds m15153600forest m15153600links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153600roots_0 : treeBlock 0 128 m15153600root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153600roots : treeBlock 0 128 m15153600root = true := m15153600roots_0
theorem m15153600nodes : treeBlock 0 0 m15153600node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153600lower : Lower 15153600 m15153600stock 8521792 6 :=
  checkedBound (bounds := m15153600bounds) (count := 0) (fuel := 5) (forest := m15153600forest) (links := m15153600links)
    (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10496320lower) m202944lower) m15139264lower) m15153152lower) (by decide +kernel) m15153600roots m15153600nodes
def m229600stock : List Nat := [224, 32800, 65600, 131200, 229376]
def m229600fact : Nat × List Nat × Nat × Nat := (229600, m229600stock, 4, 163936)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m229600lower : Lower 229600 m229600stock 163936 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x314000000000000, 0x8820f00000000e0]) 5 i.val)) m11545600lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m236768stock : List Nat := [224, 7168, 33824, 67648, 135296, 229376]
def m236768fact : Nat × List Nat × Nat × Nat := (236768, m236768stock, 5, 167008)
def m236768bounds : BoundsList := [m236544fact, m229600fact, m202944fact]
def m236768forest : ForestFn := fun i => decodeNode 1 11 0x18f41a870 i
def m236768links : LinksFn := dagLookupLinks 0xcc61 0x2c78834038 4 2 10 2 1 3
def m236768root := rootAt 236768 167008 m236768stock 4 3 m236768bounds m236768forest m236768links
def m236768node := nodeAt 236768 167008 m236768stock 4 3 m236768bounds m236768forest m236768links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m236768roots_0 : treeBlock 0 64 m236768root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m236768roots : treeBlock 0 64 m236768root = true := m236768roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m236768nodes_0 : treeBlock 0 3 m236768node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m236768nodes : treeBlock 0 3 m236768node = true := m236768nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m236768lower : Lower 236768 m236768stock 167008 5 :=
  checkedBound (bounds := m236768bounds) (count := 3) (fuel := 4) (forest := m236768forest) (links := m236768links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m202944lower) m229600lower) m236544lower) (by decide +kernel) m236768roots m236768nodes
def m16236000stock : List Nat := [480, 15360, 491520, 1082400, 2164800, 4329600, 8659200, 15728640]
def m16236000fact : Nat × List Nat × Nat × Nat := (16236000, m16236000stock, 7, 9604192)
def m16236000bounds : BoundsList := [m16235520fact, m16220640fact, m15153600fact, m236768fact]
def m16236000forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m16236000links : LinksFn := fun _ _ => none
def m16236000root := rootAt 16236000 9604192 m16236000stock 6 0 m16236000bounds m16236000forest m16236000links
def m16236000node := nodeAt 16236000 9604192 m16236000stock 6 0 m16236000bounds m16236000forest m16236000links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000roots_0 : treeBlock 0 256 m16236000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000roots : treeBlock 0 256 m16236000root = true := m16236000roots_0
theorem m16236000nodes : treeBlock 0 0 m16236000node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000lower : Lower 16236000 m16236000stock 9604192 7 :=
  checkedBound (bounds := m16236000bounds) (count := 0) (fuel := 6) (forest := m16236000forest) (links := m16236000links)
    (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m236768lower) m15153600lower) m16220640lower) m16235520lower) (by decide +kernel) m16236000roots m16236000nodes
def m15744495stock : List Nat := [15, 480, 15360, 1049633, 2099266, 4198532, 8397064, 15728640]
def m15744495fact : Nat × List Nat × Nat × Nat := (15744495, m15744495stock, 7, 9440354)
def m15744495bounds : BoundsList := [m15744015fact]
def m15744495forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15744495links : LinksFn := fun _ _ => none
def m15744495root := rootAt 15744495 9440354 m15744495stock 6 0 m15744495bounds m15744495forest m15744495links
def m15744495node := nodeAt 15744495 9440354 m15744495stock 6 0 m15744495bounds m15744495forest m15744495links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744495roots_0 : treeBlock 0 256 m15744495root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744495roots : treeBlock 0 256 m15744495root = true := m15744495roots_0
theorem m15744495nodes : treeBlock 0 0 m15744495node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744495lower : Lower 15744495 m15744495stock 9440354 7 :=
  checkedBound (bounds := m15744495bounds) (count := 0) (fuel := 6) (forest := m15744495forest) (links := m15744495links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m15744015lower) (by decide +kernel) m15744495roots m15744495nodes
def m507375stock : List Nat := [15, 480, 15360, 33825, 67650, 135300, 270600, 491520]
def m507375fact : Nat × List Nat × Nat × Nat := (507375, m507375stock, 7, 167010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375lower : Lower 507375 m507375stock 167010 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5a887418a410c20, 0x8ca0f210842118d, 0x4]) 5 i.val)) m15744495lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m11906059stock : List Nat := [11, 11264, 360448, 1082369, 2164738, 8658952, 11534336]
def m11906059fact : Nat × List Nat × Nat × Nat := (11906059, m11906059stock, 7, 9473026)
def m11906059bounds : BoundsList := [m11894795fact, m11545611fact]
def m11906059forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m11906059links : LinksFn := fun _ _ => none
def m11906059root := rootAt 11906059 9473026 m11906059stock 6 0 m11906059bounds m11906059forest m11906059links
def m11906059node := nodeAt 11906059 9473026 m11906059stock 6 0 m11906059bounds m11906059forest m11906059links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906059roots_0 : treeBlock 0 128 m11906059root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906059roots : treeBlock 0 128 m11906059root = true := m11906059roots_0
theorem m11906059nodes : treeBlock 0 0 m11906059node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906059lower : Lower 11906059 m11906059stock 9473026 7 :=
  checkedBound (bounds := m11906059bounds) (count := 0) (fuel := 6) (forest := m11906059forest) (links := m11906059links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m11545611lower) m11894795lower) (by decide +kernel) m11906059roots m11906059nodes
def m11906411stock : List Nat := [11, 352, 11264, 360448, 1082401, 2164802, 8659208, 11534336]
def m11906411fact : Nat × List Nat × Nat × Nat := (11906411, m11906411stock, 7, 9473122)
def m11906411bounds : BoundsList := [m11906059fact]
def m11906411forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m11906411links : LinksFn := fun _ _ => none
def m11906411root := rootAt 11906411 9473122 m11906411stock 6 0 m11906411bounds m11906411forest m11906411links
def m11906411node := nodeAt 11906411 9473122 m11906411stock 6 0 m11906411bounds m11906411forest m11906411links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906411roots_0 : treeBlock 0 256 m11906411root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906411roots : treeBlock 0 256 m11906411root = true := m11906411roots_0
theorem m11906411nodes : treeBlock 0 0 m11906411node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906411lower : Lower 11906411 m11906411stock 9473122 7 :=
  checkedBound (bounds := m11906411bounds) (count := 0) (fuel := 6) (forest := m11906411forest) (links := m11906411links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m11906059lower) (by decide +kernel) m11906411roots m11906411nodes
def m7576807stock : List Nat := [7, 224, 7168, 229376, 1082401, 2164802, 4329604, 7340032]
def m7576807fact : Nat × List Nat × Nat × Nat := (7576807, m7576807stock, 7, 1215586)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7576807lower : Lower 7576807 m7576807stock 1215586 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5a867198a310c20, 0x88e0f1d875a0d83, 0x3]) 5 i.val)) m11906411lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15153614stock : List Nat := [14, 448, 14336, 458752, 2164802, 4329604, 8659208, 14680064]
def m15153614fact : Nat × List Nat × Nat × Nat := (15153614, m15153614stock, 6, 8521794)
def m15153614bounds : BoundsList := [m15153600fact]
def m15153614forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15153614links : LinksFn := fun _ _ => none
def m15153614root := rootAt 15153614 8521794 m15153614stock 5 0 m15153614bounds m15153614forest m15153614links
def m15153614node := nodeAt 15153614 8521794 m15153614stock 5 0 m15153614bounds m15153614forest m15153614links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153614roots_0 : treeBlock 0 256 m15153614root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153614roots : treeBlock 0 256 m15153614root = true := m15153614roots_0
theorem m15153614nodes : treeBlock 0 0 m15153614node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153614lower : Lower 15153614 m15153614stock 8521794 6 :=
  checkedBound (bounds := m15153614bounds) (count := 0) (fuel := 5) (forest := m15153614forest) (links := m15153614links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m15153600lower) (by decide +kernel) m15153614roots m15153614nodes
def m14057485stock : List Nat := [13, 425984, 1081345, 4325380, 8650760, 13631488]
def m14057485fact : Nat × List Nat × Nat × Nat := (14057485, m14057485stock, 5, 9601024)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057485lower : Lower 14057485 m14057485stock 9601024 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x7d0210842108a36, 0x8e570842108420, 0x1]) 5 i.val)) m7347207lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m14070797stock : List Nat := [13, 13312, 425984, 1082369, 4329476, 8658952, 13631488]
def m14070797fact : Nat × List Nat × Nat × Nat := (14070797, m14070797stock, 6, 9602048)
def m14070797bounds : BoundsList := [m14057485fact]
def m14070797forest : ForestFn := fun i => decodeNode 4 15 (packDigits [0xc682ca0814085d0, 0x638a041814286d0, 0xa240e48750]) i
def m14070797links : LinksFn := dagLookupLinks (packDigits [0xba9a25799615383, 0xd34]) (packDigits [0x8284075206d005d, 0x28101c13281e340, 0xc301c30103b1c28, 0x5028481]) 6 2 11 4 1 3
def m14070797root := rootAt 14070797 9602048 m14070797stock 5 11 m14070797bounds m14070797forest m14070797links
def m14070797node := nodeAt 14070797 9602048 m14070797stock 5 11 m14070797bounds m14070797forest m14070797links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14070797roots_0 : treeBlock 0 128 m14070797root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14070797roots : treeBlock 0 128 m14070797root = true := m14070797roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14070797nodes_0 : treeBlock 0 11 m14070797node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14070797nodes : treeBlock 0 11 m14070797node = true := m14070797nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14070797lower : Lower 14070797 m14070797stock 9602048 6 :=
  checkedBound (bounds := m14070797bounds) (count := 11) (fuel := 5) (forest := m14070797forest) (links := m14070797links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14057485lower) (by decide +kernel) m14070797roots m14070797nodes
def m14071213stock : List Nat := [13, 416, 13312, 425984, 1082401, 4329604, 8659208, 13631488]
def m14071213fact : Nat × List Nat × Nat × Nat := (14071213, m14071213stock, 6, 9602080)
def m14071213bounds : BoundsList := [m14070797fact]
def m14071213forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m14071213links : LinksFn := fun _ _ => none
def m14071213root := rootAt 14071213 9602080 m14071213stock 5 0 m14071213bounds m14071213forest m14071213links
def m14071213node := nodeAt 14071213 9602080 m14071213stock 5 0 m14071213bounds m14071213forest m14071213links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14071213roots_0 : treeBlock 0 256 m14071213root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14071213roots : treeBlock 0 256 m14071213root = true := m14071213roots_0
theorem m14071213nodes : treeBlock 0 0 m14071213node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14071213lower : Lower 14071213 m14071213stock 9602080 6 :=
  checkedBound (bounds := m14071213bounds) (count := 0) (fuel := 5) (forest := m14071213forest) (links := m14071213links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14070797lower) (by decide +kernel) m14071213roots m14071213nodes
def m229607stock : List Nat := [7, 224, 32801, 65602, 131204, 229376]
def m229607fact : Nat × List Nat × Nat × Nat := (229607, m229607stock, 6, 163938)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m229607lower : Lower 229607 m229607stock 163938 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x3146318c6310c20, 0x88e0f18c6318ce3, 0x3]) 5 i.val)) m11545611lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m11534699stock : List Nat := [11, 352, 1048609, 2097218, 8388872, 11534336]
def m11534699fact : Nat × List Nat × Nat × Nat := (11534699, m11534699stock, 6, 9437282)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11534699lower : Lower 11534699 m11534699stock 9437282 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x314421084218820, 0xb8ab41084210902, 0x2]) 5 i.val)) m11545611lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m16236015stock : List Nat := [15, 480, 15360, 491520, 1082401, 2164802, 4329604, 8659208, 15728640]
def m16236015fact : Nat × List Nat × Nat × Nat := (16236015, m16236015stock, 9, 9604194)
def m16236015bounds : BoundsList := [m16235535fact, m16220655fact, m16236000fact, m15744495fact, m507375fact, m11906411fact, m7576807fact, m15153614fact, m14071213fact, m16220175fact, m229607fact, m11534699fact, m15153600fact]
def m16236015forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 231 then (if Nat.blt i 115 then (if Nat.blt i 57 then (if Nat.blt i 28 then (unpack (packDigits [0x950080a8022f200, 0xd80a68002634019, 0x8010038140180, 0x2992028c700c03, 0x158800a6380c336, 0xac520592c07b140, 0xc38029940498c80, 0x9a80a4d00525802, 0xb03263c1803400c, 0x32a0c49a8664]) 21 i) else (unpack (packDigits [0x8e8718d03a6281c, 0xd438c68206200e1, 0x8249340e4960718, 0x1399a0624d43925, 0xa0074500102802a, 0xc40283261418a0, 0x3141798a09e4b05, 0x9589cc7c4f2582f, 0xb068c4a34620139, 0xe279301bb1089e4, 0xc4]) 21 (i - 28))) else (if Nat.blt i 86 then (unpack (packDigits [0x1589cc707203839, 0xb44e0543d92c13b, 0xa40620203100624, 0xc4960618ac30c6, 0x1e4d4312804592d, 0x4c684962a0099b1, 0x336263200040a89, 0x9413cc749a6284d, 0xb09a6524d630279, 0x4cc382680814e4, 0xc4]) 21 (i - 57)) else (unpack (packDigits [0x14930040af87056, 0xe0b2c6c5902a2cb, 0x4c637260081730, 0x2600917c040bf87, 0x64b00202062c39, 0xe3720003632c9a8, 0x8348081a00a8c, 0x1a1b0044d26386a, 0xa0d86306e01c368, 0xa690283880c9a4c, 0x6]) 21 (i - 86)))) else (if Nat.blt i 173 then (if Nat.blt i 144 then (unpack (packDigits [0x101a5890e8c5073, 0xa8d0c526962834b, 0x86892c3431a1e4c, 0x3f01a19e4d4d126, 0x21000107f010, 0x80127f31d4018a2, 0x34430099fc0d10, 0x1a220071100367f, 0x51160108b01e3f8, 0x27f01f3fb1022cc, 0x5]) 21 (i - 115)) else (unpack (packDigits [0x132418812062890, 0x512a6287f92c483, 0x4986203f98f9fcc, 0x3f00c269884fe03, 0x70079380249c02a, 0xcc409c3144e0152, 0x32a3f496288c78f, 0x8ea90c5148054a4, 0x80fd258a4620521, 0x87e62b3f3102a98, 0x125]) 21 (i - 144))) else (if Nat.blt i 202 then (unpack (packDigits [0x8a2bcc70cf25a7e, 0x4562010b1028581, 0xab0314580152c00, 0x5c01a2dcc555e63, 0xecc7d5e680b7034, 0xec68bb3285e1a02, 0x6295fb102fccd55, 0x102bf0e17f260c1, 0xa8ce054c562957b, 0x86702a6431a31d8, 0x125]) 21 (i - 173)) else (unpack (packDigits [0xec8000d99726a67, 0xd19e054ce334668, 0xcf92c6818a340c, 0x6a8153518d19cc4, 0x61881a8c40d5314, 0x6c4ed46216a4963, 0x3286e98e36c071b, 0x963518ada9268db, 0xb59d258ce92d6a4, 0x8e603672ca03364, 0x125]) 21 (i - 202))))) else (if Nat.blt i 346 then (if Nat.blt i 288 then (if Nat.blt i 259 then (unpack (packDigits [0xf48030e5cb870e5, 0xa1d6c40eb01e750, 0x8eb63477314bad8, 0x790143a98d5d6c6, 0xccc75e6628f3314, 0x4c68f731f7919ab, 0x6357cb103e4ca5e, 0x143f5885e4c40f2, 0xd600c52f26407eb, 0x9368131abc98]) 21 (i - 231)) else (unpack (packDigits [0x44140aa08068ea, 0xaa0a63d05011828, 0xd0b31482310414c, 0x8718ec118821663, 0x118a2206570492c, 0x925904620893154, 0x629753103aa4b60, 0x1a45ccd23005517, 0xda38c6aea02a8d3, 0x11f0288f0fc8000, 0x2]) 21 (i - 259))) else (if Nat.blt i 317 then (unpack (packDigits [0x6c80cd24201120, 0xd24665124028918, 0xb206349380ec818, 0x9019a4a8c524006, 0xb80925a6552c634, 0x20691f92c960084, 0x1e990044c80d26, 0x134c80726ac4934, 0xaa64c41320109b8, 0x93c31498c964c98, 0x66]) 21 (i - 288)) else (unpack (packDigits [0x1a4c4cd27c65531, 0xb280c414032aa03, 0xd453408fc964c64, 0xa4199514c528a06, 0x7f0e28b26d4531c, 0xd2811f640a63104, 0x2a8f61c5398da9, 0xa05498d2a402151, 0x2aa08155040a8c, 0x951628ac1a65465, 0x126]) 21 (i - 317)))) else (if Nat.blt i 404 then (if Nat.blt i 375 then (unpack (packDigits [0x1a47b132a328151, 0xaaba6695e31eae8, 0x15d940b031a580c, 0xb198a58c0dac668, 0x8e4c2cec4163329, 0x66396a632b1b14d, 0x28b6e1c58e4dac, 0x965758d6bac415d, 0x23d2835d935aec, 0x176008ba8085d01, 0xc5]) 21 (i - 346)) else (unpack (packDigits [0xe5e4096ea03b75, 0x52ea06b7502aba8, 0x97562aba98edd4c, 0xba01b5d00930125, 0x14cdae86518331e, 0x8c5374620ba3146, 0x31c8f61c5d24dae, 0x9a6340d3186298b, 0x3206538b640c61, 0x193620c59a0e2e5, 0xc8]) 21 (i - 375))) else (if Nat.blt i 433 then (unpack (packDigits [0x1ae2d8d32ac538b, 0xdb332818b940cbb, 0x11ec38ccb1b6640, 0xcf0206780db3a68, 0x84ca34263d9d640, 0x8629a4340ceca06, 0x92cd2195690c774, 0x86ab0e34926da4, 0xa73ac81ac620ce8, 0x19d640d7b1b6758, 0x128]) 21 (i - 404)) else (unpack (packDigits [0x966c58db6206db1, 0xaa3d8719dc38d8c, 0x1b9640dbb1a6dd8, 0xde32647b1336f28, 0xfd8a778c41bc342, 0x9885bc635de31a6, 0x92c8f00870fd137, 0xa071e4d63d299c5, 0x323d899c99418f4, 0x9cb942e582172f1, 0x1e8]) 21 (i - 433)))))) i; (w &&& 511, w >>> 9)
def m16236015links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 231 then (if Nat.blt i 115 then (if Nat.blt i 57 then (if Nat.blt i 28 then (unpack (packDigits [0x4040b50158005, 0xb10684182045c11, 0x1f207841c207001, 0x250088c2200844, 0xc42610980251094, 0xd082b90a4828109, 0xd803600]) 14 i) else (unpack (packDigits [0x10f803e00f44367, 0xf30fc03f00fc03e, 0x4e710b042010803, 0x56015805511540, 0x805a01590560158, 0x8005c416885a016, 0x62018086001]) 14 (i - 28))) else (if Nat.blt i 86 then (unpack (packDigits [0x419006401900622, 0xd11a506811a0064, 0x7431c4c6f21b846, 0x47e21f807861dc4, 0x48972060810200, 0x54c950250491324, 0x9a126809822]) 14 (i - 57)) else (unpack (packDigits [0x2814a0027889b3, 0x942a40a722948a5, 0xb532d40b322b58a, 0x8bf22ed0b922e04, 0xd31331cc75305, 0x600d713584d4235, 0xda03644d813]) 14 (i - 86)))) else (if Nat.blt i 173 then (if Nat.blt i 144 then (unpack (packDigits [0x337c0de13708da2, 0x3138c0e213880df, 0xf0c39e4e523904e, 0x500040010003f10, 0x90314049010400, 0x241063418106041, 0x109042410904]) 14 (i - 115)) else (unpack (packDigits [0x44011004401097, 0x444501140441110, 0x1a6468118246011, 0x520148012004801, 0xc12474901222484, 0xb412c14b012b14a, 0x13224c452d44]) 14 (i - 144))) else (if Nat.blt i 202 then (unpack (packDigits [0x250993a84dcd343, 0xa252814a0528148, 0x52054454e353094, 0x95b1560d5445489, 0x4166359455e7570, 0xc816d55a8d6915a, 0x17505d057225]) 14 (i - 173)) else (unpack (packDigits [0x45f497b25dd1752, 0x7061c185260c97f, 0x920640988861c58, 0xd94165019226481, 0x459906605980654, 0x7859d166c99a166, 0x1a5268519f26]) 14 (i - 202))))) else (if Nat.blt i 347 then (if Nat.blt i 289 then (if Nat.blt i 260 then (unpack (packDigits [0x56ad9a926a05a71, 0x706d85b606d81b1, 0xc036e21b716dc1b, 0x1c3170c1c3070c1, 0x89c607181c42710, 0x291ca07281c8271, 0x1d307395ce07]) 14 (i - 231)) else (unpack (packDigits [0x7801e0076d5d38, 0x30780de007801e0, 0xe517941e3278c1e, 0x9ea27a81e647981, 0x41f417c11ee27b0, 0xec5f747dc1f527d, 0x20d68215fcc7]) 14 (i - 260))) else (if Nat.blt i 318 then (unpack (packDigits [0x85861428502131, 0x91864218185c617, 0x21186da1b086861, 0xa23588c22308886, 0x22f18b862e08a1, 0xc423108c423018c, 0x23308c4a3108]) 14 (i - 289)) else (unpack (packDigits [0x8e823558d42332, 0x218f1a3a28e823a, 0x471918644290c64, 0xa4f5934a4949206, 0x25e2961a562950, 0x882620980a60098, 0x264199026229]) 14 (i - 318)))) else (if Nat.blt i 405 then (if Nat.blt i 376 then (unpack (packDigits [0x9c46689998a651, 0x4a9d027409c8a72, 0x7e19f827e09f827, 0x28009fc67f09fc2, 0x8a811a042801a00, 0x226871a14a841a0, 0x29c0a6c691aa]) 14 (i - 347)) else (unpack (packDigits [0xa7429d0a7069c0, 0xd1a7429d0a7429d, 0xa00a7c69e1a7829, 0xaa32a886a20a80a, 0x86b24aa2aa71a94, 0xf06b93adcab70ad, 0x2c20b00abd3a]) 14 (i - 376))) else (if Nat.blt i 434 then (unpack (packDigits [0x9b1c2c43b102c22, 0x3ab486d11b406c7, 0xe22b846e01b74ed, 0x2ed0b926e40b902, 0xaef1bb86ed1bb4, 0xd0af40bc8af20bc, 0x2faabe46f63b]) 14 (i - 405)) else (unpack (packDigits [0x3c1c7061c147041, 0x50c4cb112c2db08, 0x242c84f17ac54b1, 0x32b3ca4b290c98f, 0xdf392ccdb321cb9, 0x36b4b2d11f422ce, 0x35d3d68f573d]) 14 (i - 434)))))) (fun i : Nat => if Nat.blt i 432 then (if Nat.blt i 216 then (if Nat.blt i 108 then (if Nat.blt i 54 then (if Nat.blt i 27 then (unpack (packDigits [0x30764cc37200179, 0x20551d1f9748f4b, 0x6402431505c0d00, 0x951924d4c72584b, 0xd02925804340011, 0xc036340b49a8564, 0x6b1002ccd80a06, 0x458c820c520e628, 0x26380602809e1c0, 0x1c0401]) 21 i) else (unpack (packDigits [0x28c900e03808018, 0x8638060280400e0, 0x32a0481501c0701, 0x9a048ca01f2580c, 0xa01c6680d34007c, 0x41831e081a000cc, 0x1fb10098cd03665, 0xe4b084c5615629, 0x325846935224969, 0x6a4d43]) 21 (i - 27))) else (if Nat.blt i 81 then (unpack (packDigits [0x7d8803c63a1c314, 0x72682292c10b1a8, 0x6340eb1a0964d44, 0x960818803a62820, 0x745c6282702a124, 0x3232b1898f838c, 0x1c3138d988466c4, 0xf24b076c5623629, 0x2022280081f4968, 0xa40741]) 21 (i - 54)) else (unpack (packDigits [0xb18805664c2a314, 0x540701016c960, 0x92c0e9948bcc505, 0x15030c705205030, 0xb068c4a2f314150, 0x8379301031a0d64, 0x1e8150e8c707203, 0xd64b01ec5230620, 0xc6681c31e1619a0, 0x1018805]) 21 (i - 81)))) else (if Nat.blt i 162 then (if Nat.blt i 135 then (unpack (packDigits [0x74cd05e66841635, 0x263c313400f1940, 0x328203100cccd03, 0x9a1165006c6801f, 0xd0426541a31e101, 0x8416202399b08cc, 0x24b1a0600d08b25, 0x980a00803c4a02a, 0xc52556202619b0, 0x1758dcb]) 21 (i - 108)) else (unpack (packDigits [0x14048c38725ec38, 0xc63a4d3141380e0, 0xc3829496144ca49, 0x940240705002054, 0x400e02050630279, 0x4f31c1480e0180, 0x168140b00a0a602, 0x5b0e09a66c2e01c, 0xc050300282b8081, 0x1640a81]) 21 (i - 135))) else (if Nat.blt i 189 then (unpack (packDigits [0x6f0e0b4c6c4e336, 0x80204f3280600e1, 0x280580e03c0d0b, 0x81698a0a266832, 0xd026054600122f8, 0x5b9352b4960f00, 0x310081718a4aec4, 0x4ccd0a4c803e034, 0xa068556401f8141, 0x1940d82]) 21 (i - 162)) else (unpack (packDigits [0x28c70b0c8049628, 0xa0686702a2c9a01, 0x92c633152b8c70f, 0x951a00419526ac9, 0xd4f72687a92c3c1, 0x26b011348041f24, 0x3ab101c80d4e003, 0xa8c70eec5276628, 0xa0386f3283601a1, 0x1b8c60d]) 21 (i - 189))))) else (if Nat.blt i 324 then (if Nat.blt i 270 then (if Nat.blt i 243 then (unpack (packDigits [0xb0040e20506d028, 0x8c486d01039b141, 0x11350041b8040e, 0x81e58d0e60526f, 0xa0ee020760103a8, 0xc9b02a3f0081e4c, 0x54b1028cca94263, 0xb24b156c567b629, 0x60127f00856c96a, 0x21404d0]) 21 (i - 216)) else (unpack (packDigits [0x3807d1403c8701b, 0xc63a9431447814a, 0x6214bb10258c7ce, 0x8a1a80450001099, 0xd1080688231d409, 0x86d01c379942180, 0x458042240d11003, 0x100211ac408c314, 0x663a90314430092, 0x245880e]) 21 (i - 243))) else (if Nat.blt i 297 then (unpack (packDigits [0x212725892626, 0xa62890029458092, 0x294c00d2040212, 0x142680612a62891, 0xa13a03c9c012460, 0x9f3144f0152280, 0x4601422c07140c4, 0x74079452589c02a, 0xa628a402a450142, 0x298c754]) 21 (i - 270)) else (unpack (packDigits [0x2c07151258a7620, 0xe03c94010460142, 0x1055310294c793, 0x8298ca12c02095, 0x4154c40a231e4b8, 0xca73345001a2640, 0x5798a1f80a0d003, 0xf8cd57463eb6315, 0x2024c462961b102, 0x1fc070d]) 21 (i - 297)))) else (if Nat.blt i 378 then (if Nat.blt i 351 then (unpack (packDigits [0xd0c5166054b0028, 0x4022b10085a98ea, 0x1c588142000416, 0x1a20c0a1640506a, 0x7170068b93405b8, 0x86b01c5c0142100, 0x5eb1a2ecd010a06, 0xf0ca10c0506c010, 0x86686f0283680e2, 0x1c80797]) 21 (i - 324)) else (unpack (packDigits [0xecc79726288f028, 0x5870c06295fb102, 0x31c398142400718, 0xe24c0d183260bc, 0xa17e66ab43144a0, 0xab5314628151d80, 0x5081a300cd57a63, 0xa40a190054c7634, 0x606c7b0346198e2, 0x310c719]) 21 (i - 351))) else (if Nat.blt i 405 then (unpack (packDigits [0x20c718a020c7628, 0xc054e49406699a3, 0x92d7149634d8d19, 0x8a3498819e668e3, 0x79a0668d192c681, 0x2d76206a01533c0, 0x6fb15b6989db2c4, 0x54c51c325ae092c, 0x1258d502a6b3103, 0x3400a1b]) 21 (i - 378)) else (unpack (packDigits [0x7a4d1b8638db01c, 0xcc48dd31c6e9943, 0x346c4963440a9b, 0x203480d1aec68d6, 0xe1a6650e50366cb, 0x8d401c7461cb9f0, 0x7031a358ca1cd25, 0xa8079c2c68e6040, 0xac4103034788143, 0x4598a62]) 21 (i - 405)))))) else (if Nat.blt i 648 then (if Nat.blt i 540 then (if Nat.blt i 486 then (if Nat.blt i 459 then (unpack (packDigits [0xb18a1d6c411b635, 0xc6aef63476b14b, 0x314773143b98d1e, 0x94bd8c7dd863af2, 0xa5f8c42fb6207c1, 0xaf331480b1abfd8, 0x7bb1a3d4cd5e863, 0xccc51f4c6af9620, 0xcc80fd6287c98eb, 0x3d0c51f]) 21 (i - 432)) else (unpack (packDigits [0x18d5fac40f731d, 0xcc40fa3297a98a4, 0x2a8149b4018a5f, 0x94c34c761462904, 0xb222c550f32b779, 0x3050088a496c4e4, 0x8419541cc7a0c02, 0x2cc7a0a03d09620, 0xd2590602a863104, 0x4418a21]) 21 (i - 459))) else (if Nat.blt i 513 then (unpack (packDigits [0x40c76166290701e, 0xc63b0c314893104, 0x1c8931a4240d21, 0x153b00a214050f2, 0xd232c690d0348b8, 0x11a02a8c00f460c, 0x8e01b3bc0d1f005, 0x780a23463919628, 0x60815c034a80154, 0x628c72e]) 21 (i - 486)) else (unpack (packDigits [0xed9336cc559c340, 0x1283c6935e24966, 0x348f80872b1339, 0xa052d8828868130, 0x764401b20008a6c, 0x9293149401ac980, 0x91814484cd256c6, 0x900724865125634, 0x46692763493b1a4, 0x4840225]) 21 (i - 513)))) else (if Nat.blt i 594 then (if Nat.blt i 567 then (unpack (packDigits [0xa8c524e0532500d, 0xa0492f92c961954, 0x3149881a4b80425, 0x964fd8d27a6553b, 0x9a6603d32008a1c, 0x93962a9c3104d80, 0x9a80e4d18927525, 0xf0cd26406937010, 0x86293e3349981a4, 0x4f8c7a7]) 21 (i - 540)) else (unpack (packDigits [0xa4b282c414032a, 0x2051416349c01a5, 0x332a318a5140da6, 0x1a52b0e29326d47, 0x726c0513201c9cb, 0x9390349b80e520c, 0x9d8144a40427466, 0xa804298c8146340, 0xe0512b0109e00e4, 0x5318827]) 21 (i - 567))) else (if Nat.blt i 621 then (unpack (packDigits [0xb00429f8714e636, 0x46692f31ca000e4, 0x34caa0205440428, 0x2656a502b326957, 0x2a728152634ade, 0x155034ab4a05541, 0xa9008560d02b0c5, 0x74c7aac06953010, 0xcc4162340af9955, 0x5658a6d]) 21 (i - 594)) else (unpack (packDigits [0xc64d6e12596f635, 0xc695e334b94a0d, 0x314b181b586502c, 0x10594ca6b063b64, 0xd6d2c6568629b33, 0x16cc38b5c9b5858, 0xb68145a8c72cf26, 0x94d02bc63964340, 0x68160328b31a05, 0x584d02d]) 21 (i - 621))))) else (if Nat.blt i 756 then (if Nat.blt i 702 then (if Nat.blt i 675 then (unpack (packDigits [0x8c7b0206d74010, 0xec5386620c219b6, 0xc38c449b5698d70, 0x12ddc076ea01189, 0x52f606b7a02abc0, 0x552329be98edf0c, 0xbb3145fe4b2fcc5, 0xe80d3000497901c, 0xac517a034c19945, 0x5f00430]) 21 (i - 648)) else (unpack (packDigits [0xf8043066397d010, 0xe0397f010c29945, 0x314ba01a54407a3, 0x10644d071e6538b, 0x32cc6b94629c93, 0x975028900086625, 0xc699a6399031806, 0x980731a05121010, 0xe03990940bb81a4, 0x4a00724]) 21 (i - 675))) else (if Nat.blt i 729 then (unpack (packDigits [0xf00a3212817b034, 0xac697d034c9b205, 0x940cab145480d32, 0x1b54c07a5603997, 0x832066b8e314cc8, 0x19a636cbb14e4d8, 0x9601a4b0cd33787, 0x5007a600392f028, 0x6681a031ece81b5, 0x6ad8834]) 21 (i - 702)) else (unpack (packDigits [0xc25035cc6dad629, 0xa6699e040dae1c6, 0x3289981467d9027, 0x868a503426513e, 0x533c05555012988, 0x9a632ad298ee90c, 0xd4e1c6a24db4f25, 0xe40427002133028, 0x86813a01cd50084, 0x6b19034]) 21 (i - 729)))) else (if Nat.blt i 810 then (if Nat.blt i 783 then (unpack (packDigits [0xf40d34a681a131c, 0xc051af640d31a04, 0x2aab00f4fc0727, 0x10688c7b6206d9f, 0xb364c6daf62ad63, 0x940334da61c6ce4, 0xa10145040728006, 0xce5034e6814301c, 0x68182040ae81a6, 0x6dd8d34]) 21 (i - 756)) else (unpack (packDigits [0xc0d375899b8640, 0x32815e028d099a6, 0x1cdcb1a688cd37, 0x9a5880a2ae03d44, 0xa77ac41bc342d19, 0x9c1c42e031aef98, 0xb180e51404385e8, 0x90ca2c8039a8940, 0xec69a5334ac0146, 0x5940a37]) 21 (i - 783))) else (if Nat.blt i 837 then (unpack (packDigits [0xac0a292039bf628, 0x4051c3010d41a05, 0x334d4b205b00d29, 0x8e6180d2dc051aa, 0x337ac99ab334c91, 0x9ac328c998e7165, 0xca18e61c102b206, 0xf99336ec51ad340, 0xec819531ce3ca06, 0x5bc0d37]) 21 (i - 810)) else (unpack (packDigits [0xe18a32c6395a040, 0x3899c7934e03266, 0x28dcb1465cc739, 0x8e72c10ab60554d, 0xb374c55b0334cc1, 0x9cc942e4c9af164, 0xd88146640439be8, 0x68c729c0814e640, 0x6c514f034d91946, 0x6d19033]) 21 (i - 837))))))) 4 12 5
def m16236015root := rootAt 16236015 9604194 m16236015stock 8 462 m16236015bounds m16236015forest m16236015links
def m16236015node := nodeAt 16236015 9604194 m16236015stock 8 462 m16236015bounds m16236015forest m16236015links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015roots_0 : treeBlock 0 256 m16236015root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015roots_256 : treeBlock 256 256 m16236015root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015roots : treeBlock 0 512 m16236015root = true := (@treeBlock_merge 0 256 256 m16236015root m16236015roots_0 m16236015roots_256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_0 : treeBlock 0 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_7 : treeBlock 7 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_14 : treeBlock 14 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_21 : treeBlock 21 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_28 : treeBlock 28 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_35 : treeBlock 35 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_42 : treeBlock 42 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_49 : treeBlock 49 8 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_57 : treeBlock 57 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_64 : treeBlock 64 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_71 : treeBlock 71 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_78 : treeBlock 78 8 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_86 : treeBlock 86 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_93 : treeBlock 93 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_100 : treeBlock 100 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_107 : treeBlock 107 8 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_115 : treeBlock 115 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_122 : treeBlock 122 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_129 : treeBlock 129 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_136 : treeBlock 136 8 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_144 : treeBlock 144 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_151 : treeBlock 151 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_158 : treeBlock 158 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_165 : treeBlock 165 8 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_173 : treeBlock 173 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_180 : treeBlock 180 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_187 : treeBlock 187 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_194 : treeBlock 194 8 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_202 : treeBlock 202 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_209 : treeBlock 209 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_216 : treeBlock 216 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_223 : treeBlock 223 8 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_231 : treeBlock 231 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_238 : treeBlock 238 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_245 : treeBlock 245 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_252 : treeBlock 252 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_259 : treeBlock 259 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_266 : treeBlock 266 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_273 : treeBlock 273 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_280 : treeBlock 280 8 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_288 : treeBlock 288 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_295 : treeBlock 295 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_302 : treeBlock 302 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_309 : treeBlock 309 8 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_317 : treeBlock 317 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_324 : treeBlock 324 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_331 : treeBlock 331 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_338 : treeBlock 338 8 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_346 : treeBlock 346 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_353 : treeBlock 353 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_360 : treeBlock 360 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_367 : treeBlock 367 8 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_375 : treeBlock 375 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_382 : treeBlock 382 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_389 : treeBlock 389 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_396 : treeBlock 396 8 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_404 : treeBlock 404 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_411 : treeBlock 411 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_418 : treeBlock 418 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_425 : treeBlock 425 8 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_433 : treeBlock 433 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_440 : treeBlock 440 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_447 : treeBlock 447 7 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_454 : treeBlock 454 8 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes : treeBlock 0 462 m16236015node = true := (@treeBlock_merge 0 231 231 m16236015node (@treeBlock_merge 0 115 116 m16236015node (@treeBlock_merge 0 57 58 m16236015node (@treeBlock_merge 0 28 29 m16236015node (@treeBlock_merge 0 14 14 m16236015node (@treeBlock_merge 0 7 7 m16236015node m16236015nodes_0 m16236015nodes_7) (@treeBlock_merge 14 7 7 m16236015node m16236015nodes_14 m16236015nodes_21)) (@treeBlock_merge 28 14 15 m16236015node (@treeBlock_merge 28 7 7 m16236015node m16236015nodes_28 m16236015nodes_35) (@treeBlock_merge 42 7 8 m16236015node m16236015nodes_42 m16236015nodes_49))) (@treeBlock_merge 57 29 29 m16236015node (@treeBlock_merge 57 14 15 m16236015node (@treeBlock_merge 57 7 7 m16236015node m16236015nodes_57 m16236015nodes_64) (@treeBlock_merge 71 7 8 m16236015node m16236015nodes_71 m16236015nodes_78)) (@treeBlock_merge 86 14 15 m16236015node (@treeBlock_merge 86 7 7 m16236015node m16236015nodes_86 m16236015nodes_93) (@treeBlock_merge 100 7 8 m16236015node m16236015nodes_100 m16236015nodes_107)))) (@treeBlock_merge 115 58 58 m16236015node (@treeBlock_merge 115 29 29 m16236015node (@treeBlock_merge 115 14 15 m16236015node (@treeBlock_merge 115 7 7 m16236015node m16236015nodes_115 m16236015nodes_122) (@treeBlock_merge 129 7 8 m16236015node m16236015nodes_129 m16236015nodes_136)) (@treeBlock_merge 144 14 15 m16236015node (@treeBlock_merge 144 7 7 m16236015node m16236015nodes_144 m16236015nodes_151) (@treeBlock_merge 158 7 8 m16236015node m16236015nodes_158 m16236015nodes_165))) (@treeBlock_merge 173 29 29 m16236015node (@treeBlock_merge 173 14 15 m16236015node (@treeBlock_merge 173 7 7 m16236015node m16236015nodes_173 m16236015nodes_180) (@treeBlock_merge 187 7 8 m16236015node m16236015nodes_187 m16236015nodes_194)) (@treeBlock_merge 202 14 15 m16236015node (@treeBlock_merge 202 7 7 m16236015node m16236015nodes_202 m16236015nodes_209) (@treeBlock_merge 216 7 8 m16236015node m16236015nodes_216 m16236015nodes_223))))) (@treeBlock_merge 231 115 116 m16236015node (@treeBlock_merge 231 57 58 m16236015node (@treeBlock_merge 231 28 29 m16236015node (@treeBlock_merge 231 14 14 m16236015node (@treeBlock_merge 231 7 7 m16236015node m16236015nodes_231 m16236015nodes_238) (@treeBlock_merge 245 7 7 m16236015node m16236015nodes_245 m16236015nodes_252)) (@treeBlock_merge 259 14 15 m16236015node (@treeBlock_merge 259 7 7 m16236015node m16236015nodes_259 m16236015nodes_266) (@treeBlock_merge 273 7 8 m16236015node m16236015nodes_273 m16236015nodes_280))) (@treeBlock_merge 288 29 29 m16236015node (@treeBlock_merge 288 14 15 m16236015node (@treeBlock_merge 288 7 7 m16236015node m16236015nodes_288 m16236015nodes_295) (@treeBlock_merge 302 7 8 m16236015node m16236015nodes_302 m16236015nodes_309)) (@treeBlock_merge 317 14 15 m16236015node (@treeBlock_merge 317 7 7 m16236015node m16236015nodes_317 m16236015nodes_324) (@treeBlock_merge 331 7 8 m16236015node m16236015nodes_331 m16236015nodes_338)))) (@treeBlock_merge 346 58 58 m16236015node (@treeBlock_merge 346 29 29 m16236015node (@treeBlock_merge 346 14 15 m16236015node (@treeBlock_merge 346 7 7 m16236015node m16236015nodes_346 m16236015nodes_353) (@treeBlock_merge 360 7 8 m16236015node m16236015nodes_360 m16236015nodes_367)) (@treeBlock_merge 375 14 15 m16236015node (@treeBlock_merge 375 7 7 m16236015node m16236015nodes_375 m16236015nodes_382) (@treeBlock_merge 389 7 8 m16236015node m16236015nodes_389 m16236015nodes_396))) (@treeBlock_merge 404 29 29 m16236015node (@treeBlock_merge 404 14 15 m16236015node (@treeBlock_merge 404 7 7 m16236015node m16236015nodes_404 m16236015nodes_411) (@treeBlock_merge 418 7 8 m16236015node m16236015nodes_418 m16236015nodes_425)) (@treeBlock_merge 433 14 15 m16236015node (@treeBlock_merge 433 7 7 m16236015node m16236015nodes_433 m16236015nodes_440) (@treeBlock_merge 447 7 8 m16236015node m16236015nodes_447 m16236015nodes_454))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015lower : Lower 16236015 m16236015stock 9604194 9 :=
  checkedBound (bounds := m16236015bounds) (count := 462) (fuel := 8) (forest := m16236015forest) (links := m16236015links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m15153600lower) m11534699lower) m229607lower) m16220175lower) m14071213lower) m15153614lower) m7576807lower) m11906411lower) m507375lower) m15744495lower) m16236000lower) m16220655lower) m16235535lower) (by decide +kernel) m16236015roots m16236015nodes
def m29223963stock : List Nat := [27, 27648, 884736, 1082369, 2164738, 8658952, 17317904, 28311552]
def m29223963fact : Nat × List Nat × Nat × Nat := (29223963, m29223963stock, 7, 9473026)
def m29223963bounds : BoundsList := [m28339227fact]
def m29223963forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m29223963links : LinksFn := fun _ _ => none
def m29223963root := rootAt 29223963 9473026 m29223963stock 6 0 m29223963bounds m29223963forest m29223963links
def m29223963node := nodeAt 29223963 9473026 m29223963stock 6 0 m29223963bounds m29223963forest m29223963links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223963roots_0 : treeBlock 0 256 m29223963root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223963roots : treeBlock 0 256 m29223963root = true := m29223963roots_0
theorem m29223963nodes : treeBlock 0 0 m29223963node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223963lower : Lower 29223963 m29223963stock 9473026 7 :=
  checkedBound (bounds := m29223963bounds) (count := 0) (fuel := 6) (forest := m29223963forest) (links := m29223963links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m28339227lower) (by decide +kernel) m29223963roots m29223963nodes
def m29197179stock : List Nat := [27, 864, 884736, 1081377, 2162754, 8651016, 17302032, 28311552]
def m29197179fact : Nat × List Nat × Nat × Nat := (29197179, m29197179stock, 7, 9470050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29197179lower : Lower 29197179 m29197179stock 9470050 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x314421084418820, 0xb8ab49c8507a502, 0x18]) 5 i.val)) m29223963lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m28340091stock : List Nat := [27, 864, 27648, 1049633, 2099266, 8397064, 16794128, 28311552]
def m28340091fact : Nat × List Nat × Nat × Nat := (28340091, m28340091stock, 7, 9440354)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28340091lower : Lower 28340091 m28340091stock 9440354 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5a848498a219020, 0xbe2b410842109ae, 0x2]) 5 i.val)) m15744495lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m29224827stock : List Nat := [27, 864, 27648, 884736, 1082401, 2164802, 8659208, 17318416, 28311552]
def m29224827fact : Nat × List Nat × Nat × Nat := (29224827, m29224827stock, 8, 9473122)
def m29224827bounds : BoundsList := [m29223963fact, m29197179fact, m28340091fact]
def m29224827forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m29224827links : LinksFn := fun _ _ => none
def m29224827root := rootAt 29224827 9473122 m29224827stock 7 0 m29224827bounds m29224827forest m29224827links
def m29224827node := nodeAt 29224827 9473122 m29224827stock 7 0 m29224827bounds m29224827forest m29224827links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29224827roots_0 : treeBlock 0 256 m29224827root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29224827roots_256 : treeBlock 256 256 m29224827root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29224827roots : treeBlock 0 512 m29224827root = true := (@treeBlock_merge 0 256 256 m29224827root m29224827roots_0 m29224827roots_256)
theorem m29224827nodes : treeBlock 0 0 m29224827node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29224827lower : Lower 29224827 m29224827stock 9473122 8 :=
  checkedBound (bounds := m29224827bounds) (count := 0) (fuel := 7) (forest := m29224827forest) (links := m29224827links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m28340091lower) m29197179lower) m29223963lower) (by decide +kernel) m29224827roots m29224827nodes
def m24895223stock : List Nat := [23, 736, 23552, 753664, 1082401, 2164802, 4329604, 17318416, 24117248]
def m24895223fact : Nat × List Nat × Nat × Nat := (24895223, m24895223stock, 8, 1215586)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223lower : Lower 24895223 m24895223stock 1215586 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5a927198a410c20, 0x88e0fc5875a3983, 0x13]) 5 i.val)) m29224827lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m33554400stock : List Nat := [992, 31744, 1015808, 1082400, 2164800, 4329600, 8659200, 17318400, 32505856]
def m33554400fact : Nat × List Nat × Nat × Nat := (33554400, m33554400stock, 7, 9604192)
def m33554400bounds : BoundsList := [m16236000fact]
def m33554400forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m33554400links : LinksFn := fun _ _ => none
def m33554400root := rootAt 33554400 9604192 m33554400stock 6 0 m33554400bounds m33554400forest m33554400links
def m33554400node := nodeAt 33554400 9604192 m33554400stock 6 0 m33554400bounds m33554400forest m33554400links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400roots_0 : treeBlock 0 256 m33554400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400roots_256 : treeBlock 256 256 m33554400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400roots : treeBlock 0 512 m33554400root = true := (@treeBlock_merge 0 256 256 m33554400root m33554400roots_0 m33554400roots_256)
theorem m33554400nodes : treeBlock 0 0 m33554400node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400lower : Lower 33554400 m33554400stock 9604192 7 :=
  checkedBound (bounds := m33554400bounds) (count := 0) (fuel := 6) (forest := m33554400forest) (links := m33554400links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m16236000lower) (by decide +kernel) m33554400roots m33554400nodes
def m32537631stock : List Nat := [31, 31744, 1049601, 2099202, 4198404, 8396808, 16793616, 32505856]
def m32537631fact : Nat × List Nat × Nat × Nat := (32537631, m32537631stock, 7, 9440258)
def m32537631bounds : BoundsList := [m28339227fact]
def m32537631forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m32537631links : LinksFn := fun _ _ => none
def m32537631root := rootAt 32537631 9440258 m32537631stock 6 0 m32537631bounds m32537631forest m32537631links
def m32537631node := nodeAt 32537631 9440258 m32537631stock 6 0 m32537631bounds m32537631forest m32537631links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32537631roots_0 : treeBlock 0 256 m32537631root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32537631roots : treeBlock 0 256 m32537631root = true := m32537631roots_0
theorem m32537631nodes : treeBlock 0 0 m32537631node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32537631lower : Lower 32537631 m32537631stock 9440258 7 :=
  checkedBound (bounds := m32537631bounds) (count := 0) (fuel := 6) (forest := m32537631forest) (links := m32537631links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m28339227lower) (by decide +kernel) m32537631roots m32537631nodes
def m32538623stock : List Nat := [31, 992, 31744, 1049633, 2099266, 4198532, 8397064, 16794128, 32505856]
def m32538623fact : Nat × List Nat × Nat × Nat := (32538623, m32538623stock, 7, 9440354)
def m32538623bounds : BoundsList := [m32537631fact]
def m32538623forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m32538623links : LinksFn := fun _ _ => none
def m32538623root := rootAt 32538623 9440354 m32538623stock 6 0 m32538623bounds m32538623forest m32538623links
def m32538623node := nodeAt 32538623 9440354 m32538623stock 6 0 m32538623bounds m32538623forest m32538623links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623roots_0 : treeBlock 0 256 m32538623root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623roots_256 : treeBlock 256 256 m32538623root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623roots : treeBlock 0 512 m32538623root = true := (@treeBlock_merge 0 256 256 m32538623root m32538623roots_0 m32538623roots_256)
theorem m32538623nodes : treeBlock 0 0 m32538623node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623lower : Lower 32538623 m32538623stock 9440354 7 :=
  checkedBound (bounds := m32538623bounds) (count := 0) (fuel := 6) (forest := m32538623forest) (links := m32538623links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m32537631lower) (by decide +kernel) m32538623roots m32538623nodes
def m1048575stock : List Nat := [31, 992, 31744, 33825, 67650, 135300, 270600, 541200, 1015808]
def m1048575fact : Nat × List Nat × Nat × Nat := (1048575, m1048575stock, 7, 167010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m1048575lower : Lower 1048575 m1048575stock 167010 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5a927418a410c20, 0x8ca0fa5294a398d, 0x13]) 5 i.val)) m32538623lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m32472000stock : List Nat := [960, 30720, 983040, 2164800, 4329600, 8659200, 17318400, 31457280]
def m32472000fact : Nat × List Nat × Nat × Nat := (32472000, m32472000stock, 6, 8521792)
def m32472000bounds : BoundsList := [m15153600fact]
def m32472000forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m32472000links : LinksFn := fun _ _ => none
def m32472000root := rootAt 32472000 8521792 m32472000stock 5 0 m32472000bounds m32472000forest m32472000links
def m32472000node := nodeAt 32472000 8521792 m32472000stock 5 0 m32472000bounds m32472000forest m32472000links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000roots_0 : treeBlock 0 256 m32472000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000roots : treeBlock 0 256 m32472000root = true := m32472000roots_0
theorem m32472000nodes : treeBlock 0 0 m32472000node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000lower : Lower 32472000 m32472000stock 8521792 6 :=
  checkedBound (bounds := m32472000bounds) (count := 0) (fuel := 5) (forest := m32472000forest) (links := m32472000links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m15153600lower) (by decide +kernel) m32472000roots m32472000nodes
def m32471070stock : List Nat := [30, 30720, 983040, 2164738, 4329476, 8658952, 17317904, 31457280]
def m32471070fact : Nat × List Nat × Nat × Nat := (32471070, m32471070stock, 6, 8521730)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471070lower : Lower 32471070 m32471070stock 8521730 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x580831040000000, 0xbdaa09ca30039ac, 0x18]) 5 i.val)) m32472000lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m32441310stock : List Nat := [30, 960, 983040, 2162754, 4325508, 8651016, 17302032, 31457280]
def m32441310fact : Nat × List Nat × Nat × Nat := (32441310, m32441310stock, 6, 8519746)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32441310lower : Lower 32441310 m32441310stock 8519746 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x300831040000000, 0xbdaa09ca3002507, 0x18]) 5 i.val)) m32472000lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m10824000stock : List Nat := [320, 10240, 327680, 2164800, 8659200, 10485760]
def m10824000fact : Nat × List Nat × Nat × Nat := (10824000, m10824000stock, 4, 8390720)
def m10824000bounds : BoundsList := [m10496320fact]
def m10824000forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m10824000links : LinksFn := fun _ _ => none
def m10824000root := rootAt 10824000 8390720 m10824000stock 3 0 m10824000bounds m10824000forest m10824000links
def m10824000node := nodeAt 10824000 8390720 m10824000stock 3 0 m10824000bounds m10824000forest m10824000links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10824000roots_0 : treeBlock 0 64 m10824000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10824000roots : treeBlock 0 64 m10824000root = true := m10824000roots_0
theorem m10824000nodes : treeBlock 0 0 m10824000node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10824000lower : Lower 10824000 m10824000stock 8390720 4 :=
  checkedBound (bounds := m10824000bounds) (count := 0) (fuel := 3) (forest := m10824000forest) (links := m10824000links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10496320lower) (by decide +kernel) m10824000roots m10824000nodes
def m10823690stock : List Nat := [10, 10240, 327680, 2164738, 8658952, 10485760]
def m10823690fact : Nat × List Nat × Nat × Nat := (10823690, m10823690stock, 4, 8390658)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10823690lower : Lower 10823690 m10823690stock 8390658 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x580030040000000, 0xb82a004810001a0]) 5 i.val)) m10824000lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m10813770stock : List Nat := [10, 320, 327680, 2162754, 8651016, 10485760]
def m10813770fact : Nat × List Nat × Nat × Nat := (10813770, m10813770stock, 4, 8388674)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10813770lower : Lower 10813770 m10813770stock 8388674 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x300030040000000, 0xb82a00481000100]) 5 i.val)) m10824000lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m10496330stock : List Nat := [10, 320, 10240, 2099266, 8397064, 10485760]
def m10496330fact : Nat × List Nat × Nat × Nat := (10496330, m10496330stock, 4, 8390722)
def m10496330bounds : BoundsList := [m10496320fact]
def m10496330forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m10496330links : LinksFn := fun _ _ => none
def m10496330root := rootAt 10496330 8390722 m10496330stock 3 0 m10496330bounds m10496330forest m10496330links
def m10496330node := nodeAt 10496330 8390722 m10496330stock 3 0 m10496330bounds m10496330forest m10496330links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10496330roots_0 : treeBlock 0 64 m10496330root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10496330roots : treeBlock 0 64 m10496330root = true := m10496330roots_0
theorem m10496330nodes : treeBlock 0 0 m10496330node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10496330lower : Lower 10496330 m10496330stock 8390722 4 :=
  checkedBound (bounds := m10496330bounds) (count := 0) (fuel := 3) (forest := m10496330forest) (links := m10496330links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10496320lower) (by decide +kernel) m10496330roots m10496330nodes
def m10824010stock : List Nat := [10, 320, 10240, 327680, 2164802, 8659208, 10485760]
def m10824010fact : Nat × List Nat × Nat × Nat := (10824010, m10824010stock, 5, 8390722)
def m10824010bounds : BoundsList := [m10824000fact, m10823690fact, m10813770fact, m10496330fact]
def m10824010forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m10824010links : LinksFn := fun _ _ => none
def m10824010root := rootAt 10824010 8390722 m10824010stock 4 0 m10824010bounds m10824010forest m10824010links
def m10824010node := nodeAt 10824010 8390722 m10824010stock 4 0 m10824010bounds m10824010forest m10824010links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10824010roots_0 : treeBlock 0 128 m10824010root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10824010roots : treeBlock 0 128 m10824010root = true := m10824010roots_0
theorem m10824010nodes : treeBlock 0 0 m10824010node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10824010lower : Lower 10824010 m10824010stock 8390722 5 :=
  checkedBound (bounds := m10824010bounds) (count := 0) (fuel := 4) (forest := m10824010forest) (links := m10824010links)
    (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10496330lower) m10813770lower) m10823690lower) m10824000lower) (by decide +kernel) m10824010roots m10824010nodes
def m28142426stock : List Nat := [26, 832, 26624, 851968, 2164802, 8659208, 17318416, 27262976]
def m28142426fact : Nat × List Nat × Nat × Nat := (28142426, m28142426stock, 5, 8390722)
def m28142426bounds : BoundsList := [m10824010fact]
def m28142426forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m28142426links : LinksFn := fun _ _ => none
def m28142426root := rootAt 28142426 8390722 m28142426stock 4 0 m28142426bounds m28142426forest m28142426links
def m28142426node := nodeAt 28142426 8390722 m28142426stock 4 0 m28142426bounds m28142426forest m28142426links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28142426roots_0 : treeBlock 0 256 m28142426root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28142426roots : treeBlock 0 256 m28142426root = true := m28142426roots_0
theorem m28142426nodes : treeBlock 0 0 m28142426node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28142426lower : Lower 28142426 m28142426stock 8390722 5 :=
  checkedBound (bounds := m28142426bounds) (count := 0) (fuel := 4) (forest := m28142426forest) (links := m28142426links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10824010lower) (by decide +kernel) m28142426roots m28142426nodes
def m23812822stock : List Nat := [22, 704, 22528, 720896, 2164802, 4329604, 17318416, 23068672]
def m23812822fact : Nat × List Nat × Nat × Nat := (23812822, m23812822stock, 5, 133186)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812822lower : Lower 23812822 m23812822stock 133186 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x581270180410020, 0x88200c581503980, 0x13]) 5 i.val)) m28142426lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m6494406stock : List Nat := [6, 192, 6144, 196608, 2164802, 4329604, 6291456]
def m6494406fact : Nat × List Nat × Nat × Nat := (6494406, m6494406stock, 5, 133186)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m6494406lower : Lower 6494406 m6494406stock 133186 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x580070180010020, 0x882000581500180]) 5 i.val)) m10824010lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m196806stock : List Nat := [6, 192, 65602, 131204, 196608]
def m196806fact : Nat × List Nat × Nat × Nat := (196806, m196806stock, 4, 131138)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m196806lower : Lower 196806 m196806stock 131138 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x38222, 0x302010000000000]) 5 i.val)) m11534347lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m10486090stock : List Nat := [10, 320, 2097218, 8388872, 10485760]
def m10486090fact : Nat × List Nat × Nat × Nat := (10486090, m10486090stock, 4, 8388674)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10486090lower : Lower 10486090 m10486090stock 8388674 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x402e3, 0x302a10000000000]) 5 i.val)) m11534347lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m32472030stock : List Nat := [30, 960, 30720, 983040, 2164802, 4329604, 8659208, 17318416, 31457280]
def m32472030fact : Nat × List Nat × Nat × Nat := (32472030, m32472030stock, 7, 8521794)
def m32472030bounds : BoundsList := [m32472000fact, m32471070fact, m32441310fact, m15153614fact, m28142426fact, m23812822fact, m6494406fact, m10824010fact, m196806fact, m10486090fact]
def m32472030forest : ForestFn := fun i => decodeNode 2 13 0xc68b2881425e0 i
def m32472030links : LinksFn := dagLookupLinks 0x11834c1 (packDigits [0xc4ca1e3420a0178, 0x101]) 5 2 11 2 1 3
def m32472030root := rootAt 32472030 8521794 m32472030stock 6 4 m32472030bounds m32472030forest m32472030links
def m32472030node := nodeAt 32472030 8521794 m32472030stock 6 4 m32472030bounds m32472030forest m32472030links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472030roots_0 : treeBlock 0 256 m32472030root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472030roots_256 : treeBlock 256 256 m32472030root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472030roots : treeBlock 0 512 m32472030root = true := (@treeBlock_merge 0 256 256 m32472030root m32472030roots_0 m32472030roots_256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472030nodes_0 : treeBlock 0 4 m32472030node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472030nodes : treeBlock 0 4 m32472030node = true := m32472030nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472030lower : Lower 32472030 m32472030stock 8521794 7 :=
  checkedBound (bounds := m32472030bounds) (count := 4) (fuel := 6) (forest := m32472030forest) (links := m32472030links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10486090lower) m196806lower) m10824010lower) m6494406lower) m23812822lower) m28142426lower) m15153614lower) m32441310lower) m32471070lower) m32472000lower) (by decide +kernel) m32472030roots m32472030nodes
def m492015stock : List Nat := [15, 480, 32801, 65602, 131204, 262408, 491520]
def m492015fact : Nat × List Nat × Nat × Nat := (492015, m492015stock, 7, 163938)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m492015lower : Lower 492015 m492015stock 163938 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x314842108410c20, 0x8ca0f21084210e8, 0x4]) 5 i.val)) m15744015lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m754423stock : List Nat := [23, 736, 32801, 65602, 131204, 524816, 753664]
def m754423fact : Nat × List Nat × Nat × Nat := (754423, m754423stock, 7, 163938)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m754423lower : Lower 754423 m754423stock 163938 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x3146318c6311020, 0x8ce0f18c6318ce9, 0x3]) 5 i.val)) m15744015lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m7569639stock : List Nat := [7, 224, 229376, 1081377, 2162754, 4325508, 7340032]
def m7569639fact : Nat × List Nat × Nat × Nat := (7569639, m7569639stock, 7, 1212514)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7569639lower : Lower 7569639 m7569639stock 1212514 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x3146318c6310c20, 0x88e0f1d875a0ce3, 0x3]) 5 i.val)) m11906059lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m11895147stock : List Nat := [11, 352, 360448, 1081377, 2162754, 8651016, 11534336]
def m11895147fact : Nat × List Nat × Nat × Nat := (11895147, m11895147stock, 7, 9470050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11895147lower : Lower 11895147 m11895147stock 9470050 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x314421084218820, 0xb8ab41485078902, 0x2]) 5 i.val)) m11906059lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15729135stock : List Nat := [15, 480, 1048609, 2097218, 4194436, 8388872, 15728640]
def m15729135fact : Nat × List Nat × Nat × Nat := (15729135, m15729135stock, 7, 9437282)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15729135lower : Lower 15729135 m15729135stock 9437282 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x314842108418820, 0xbdab42108421107, 0x4]) 5 i.val)) m15744015lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m28312443stock : List Nat := [27, 864, 1048609, 2097218, 8388872, 16777744, 28311552]
def m28312443fact : Nat × List Nat × Nat × Nat := (28312443, m28312443stock, 7, 9437282)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28312443lower : Lower 28312443 m28312443stock 9437282 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x314421084219020, 0xbe2b41084210909, 0x2]) 5 i.val)) m15744015lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m33554431stock : List Nat := [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856]
def m33554431fact : Nat × List Nat × Nat × Nat := (33554431, m33554431stock, 10, 9604194)
def m33554431bounds : BoundsList := [m33553439fact, m33522687fact, m16236015fact, m29224827fact, m24895223fact, m33554400fact, m32538623fact, m1048575fact, m32472030fact, m492015fact, m754423fact, m7569639fact, m11895147fact, m15729135fact, m16220175fact, m28312443fact]
def m33554431forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 720 then (if Nat.blt i 360 then (if Nat.blt i 180 then (if Nat.blt i 90 then (if Nat.blt i 45 then (unpack (packDigits [0x200400117c800, 0x14004014003009, 0x6192006194005, 0x318005198005312, 0x449800b31a004, 0x1400e02000331e, 0x1119a00331800f, 0x49e01131801231a, 0x1601a0024a0003, 0x881619a017004, 0x1631a01900e019, 0x19e01c00e01c009, 0x81631a01c31a01e, 0x49802231a02100e, 0x1601a81631e021, 0x18e81619a02618a, 0x1619a029195016, 0x31002b19502b31a]) 24 i) else (unpack (packDigits [0x249601649602b, 0x18e80232003018a, 0x3419a032194032, 0x18f0024a003231a, 0x3919a037194037, 0x4a003b32403731a, 0x3e1948024a0037, 0x31804031a03f19a, 0x3f31e03f498040, 0x61e0454a003e49e, 0x4819a8024a403e, 0x4a004849e0491a0, 0x80262404849e04b, 0x32004f3100021a0, 0x80231a051314802, 0x4a00024a005331a, 0x80161c05531b055, 0x9059020058008]) 24 (i - 45))) else (if Nat.blt i 135 then (unpack (packDigits [0x5a31a05b01405a, 0x208594a005a020, 0x85932006018a059, 0x4a006219406218e, 0x6519406518f059, 0x4a00681948594a0, 0x6a31406a19b059, 0x3100591a0859320, 0x7031485932006e, 0x49b059008071012, 0x7431b0744a0059, 0x61c05961c074496, 0x7901a879026058, 0x19407c18e87918a, 0x7f18f07919a07c, 0x19487919a07f194, 0x7919a87919a082, 0x31a086314879310]) 24 (i - 90)) else (unpack (packDigits [0x584a107931a879, 0x19a08b19a08a18f, 0x8a4a008b31a08c, 0x32008a19a08f1a6, 0x5862608a4a0091, 0x32009518a0941a0, 0x9719409718e894, 0x19409a18f0944a0, 0x9d1948944a009a, 0x3100941a08944a0, 0x943148943200a0, 0x61c0a331b0a34a0, 0x8586260a61a0858, 0x4a60a93100581a6, 0xab31a0ab314858, 0x6260ab4a00ad320, 0xb031a0b0315058, 0x6260b04a00b2320]) 24 (i - 135)))) else (if Nat.blt i 270 then (if Nat.blt i 225 then (unpack (packDigits [0xb63200b531a858, 0x3208586260b54a0, 0x8586260b93260b9, 0x4a60bd496058326, 0xc01980bf49a858, 0x4a08584a00bf18e, 0xc56260586260c3, 0xe8017a20c54a1, 0xca0200c90150c8, 0x49a0c94a00ca314, 0xc94a00ce4a00c9, 0x90d101a0c8626, 0xd20140d30200d2, 0x40d601a0d119a, 0xd601a8d60090d6, 0x3100d61950d618a, 0xd14960d631a8d6, 0x19a8d118f0d118a]) 24 (i - 180)) else (unpack (packDigits [0xd11a08d11a00e1, 0x4960d131a8d1310, 0xc84a08d149a8d1, 0x140ea0090e9020, 0xea0200ea31a0eb, 0x3200ef01b0e94a0, 0xe93200f118a0e9, 0x1948e94a00f318f, 0xe91a08e94a00f5, 0x3148e93200f8310, 0xfc4a00e949b0e9, 0x61c0fc4960fc31b, 0x10118f0c861c0e9, 0x31a10319a10219a, 0x1061a61014a0102, 0x4a010832010119a, 0x10b1a00c8626101, 0x18f10b32010c18a]) 24 (i - 225))) else (if Nat.blt i 315 then (unpack (packDigits [0x11019490b4a010e, 0x31010b1a090b4a0, 0x10b31490b320113, 0x4a010b32011631b, 0x11849611831b118, 0x3100c861c10b61c, 0x11f3150c84a611d, 0x32012131a8c8626, 0x8c86261214a0122, 0x626125326125320, 0x1294960c83268c8, 0x4a012b49a8c84a6, 0xc862612d4a08c8, 0x7a212f4a112f626, 0x13302013200f801, 0x14135020134008, 0x13802013319a134, 0x1a01331a0138020]) 24 (i - 270)) else (unpack (packDigits [0x13d1a61331a013b, 0x32613332013319a, 0x142008141026132, 0x19a1414a0142014, 0x1411a61414a0145, 0x18e13262614131a, 0x14c19a14b19a14a, 0x1a614a4a014b31a, 0x15132014a19a14f, 0x1a613262614a4a0, 0x1544a015519a154, 0x4a015831a1541a6, 0x132626154326154, 0x4a015d32015c320, 0x16032613262615c, 0x3261604a016131a, 0x16532c132626160, 0x6261674a0132320]) 24 (i - 315))))) else (if Nat.blt i 540 then (if Nat.blt i 450 then (if Nat.blt i 405 then (unpack (packDigits [0x1326261694a6132, 0x150017ac1324ac, 0x16f00e16e00916d, 0x19416f31a17001a, 0x16e4a016f19a16f, 0x31a17601a17501a, 0x16e4a017531a175, 0x31417a01a17a026, 0x17e1a016e31a17a, 0x19218049a16e4a0, 0x16d62616e4a016e, 0x320185004184020, 0x188014187008984, 0x4a018702018731a, 0x18c01418c009184, 0x19418f00f1844a0, 0x1920149844a018f, 0x18a1840209844a0]) 24 (i - 360)) else (unpack (packDigits [0x184194984320195, 0x31018432019819b, 0x18431498432019a, 0x4a018432019d31b, 0x19f31b19f19b19f, 0x61c18461c19f496, 0x1a53141a518a16d, 0x18e96d4a61a531a, 0x1aa19a1aa19a1a9, 0x1941ad1a01a94a0, 0x1b01a61a94a01ad, 0x31a1a919a1b0194, 0x16d6261a93201a9, 0x19a1b719a1b618f, 0x1b91941b91a01b6, 0x3201b631a1b64a0, 0x1bf19516d6261b6, 0x4a01c13201bf31a]) 24 (i - 405))) else (if Nat.blt i 495 then (unpack (packDigits [0x1c419a96d6261bf, 0x4a01c44a01c51a0, 0x1c91a096d6261c4, 0x49a1c93141ca1a6, 0x1ce1a696d6261c9, 0x61e1d04a01ce49a, 0x1d23141d231016d, 0x31a96d4a61d231a, 0x96d4a01d63201d6, 0x6261d949a1d9320, 0x16d4a61dc49616d, 0x49a9de4961de49a, 0x16d4a01e149a96d, 0x61c1e349b1e34a0, 0x16d6261e64a096d, 0x4a11e83211e8626, 0x1ec0158017a21e8, 0x4a01ed0201ed020]) 24 (i - 450)) else (unpack (packDigits [0x1f049a1f00261ec, 0x49a1f31a61ec626, 0x1ec6201ec6261f3, 0x7ac1ec6261f7626, 0x1fb0091fa01a001, 0x201fb19a1fc00f, 0x2000089fe0041fe, 0x19420200c9fe014, 0x9fe18a1fe0149fe, 0x3101fe19b1fe194, 0x1fb61c1fe3149fe, 0x19a20c18e9fb18a, 0x20f1929fb1a020c, 0x1a09fb19a9fb31a, 0x1fb31a9fb3101fb, 0x4a09fb49a9fb496, 0xa1818a21818a1fa, 0x314a18310218194]) 24 (i - 495)))) else (if Nat.blt i 630 then (if Nat.blt i 585 then (unpack (packDigits [0x21e18e9fa320a18, 0x31021f01521f19a, 0xa1e49621e31aa1f, 0x18f1fa4a0a1e49a, 0x22819a22618a226, 0x31aa28315228310, 0xa2649622619aa26, 0x18f9fa4a0a2649a, 0x2321a62301a0230, 0x1951fa32023019a, 0xa3519423618a235, 0x19aa3549a23818e, 0x23c31a235310235, 0x49623c31aa3c310, 0xa3532024031aa35, 0x49aa35496235320, 0x9fa4a0a354a0244, 0x4a02481a0247195]) 24 (i - 540)) else (unpack (packDigits [0x24a31a24a1a6247, 0x6202474a024749a, 0x25019a9fa626247, 0x1a025002025101b, 0x25301425401b253, 0x31025319b25318a, 0x25031025061c253, 0x1a09fa4a0a50496, 0x25d19a25e02125d, 0x32125d31aa5d310, 0x25d49aa5d49625d, 0x3102663101fa7a2, 0xa66319266314a66, 0x31a26b3109fa320, 0x26d4a026d3159fa, 0x49627031a9fa620, 0x2734a0a7049b270, 0x4961fa19a27461e]) 24 (i - 585))) else (if Nat.blt i 675 then (unpack (packDigits [0x9fa31aa76199276, 0x4a627949a279496, 0xa7c19b27c49a9fa, 0x4a09fa61c27c4a0, 0x28202028101a801, 0x1b282020283009, 0x28218ea8218a282, 0x19b28219528218f, 0x2823102821a0a82, 0x61c2824a0a82496, 0x291009290026281, 0x429301a29019a, 0x293009293008a93, 0x19529318a29300f, 0x290496293310293, 0x18ea9018a290021, 0x2a018f29019a29e, 0x31a2a219529019a]) 24 (i - 630)) else (unpack (packDigits [0xa9031029019aa90, 0x49aa9049629031a, 0x2aa1a62a918f281, 0x4a02ac3202a919a, 0x2af1a02816262a9, 0x18eaaf3202b018a, 0x2b418f2af4a02b2, 0x1a0aaf1952af4a0, 0x2af3202b83102af, 0x4962af3202ba31b, 0x2bd18e2bd4992af, 0x4962c04a02af1a0, 0x28161c2af4a0aaf, 0x314a814a62c4310, 0x2c64a02c73202c6, 0x3202ca315281626, 0x2816262ca4a02cb, 0x320a814a02ce31b]) 24 (i - 675)))))) else (if Nat.blt i 1080 then (if Nat.blt i 900 then (if Nat.blt i 810 then (if Nat.blt i 765 then (unpack (packDigits [0xa816262d03262d0, 0x4a62d4496281326, 0x2816262d64a0a81, 0x626281620a8161c, 0x2dc020001626a81, 0x1942de00f2dd009, 0xae00042e00142dd, 0x152e001a2e2008, 0x2e018a2e001aae0, 0x4962e031aae0315, 0x2dd3142ea01b2dd, 0x8aec0042ec020, 0x2ec18eaec18a2ec, 0x3152ec1942f119b, 0x2ec3122f431b2ec, 0x61c2ec4992ec496, 0x2fa18eadd18a2dd, 0x1a0add19b2dd1a0]) 24 (i - 720)) else (unpack (packDigits [0x2dd314add3102dd, 0x1b2dc61c2dd49b, 0x304008b02004302, 0xe30600930200e, 0x30901530200eb02, 0x18a302020b0218e, 0x30231530218eb02, 0x18a31018a2dc496, 0x31031531018eb10, 0x19431518eadc496, 0x31549631631ab16, 0x18f2dc61c31549b, 0xb1d19431b18a31b, 0x194b1b49631d314, 0xadc61c31b49b31b, 0x1a632319a32318f, 0xadc31a323194325, 0x31032819b328194]) 24 (i - 765))) else (if Nat.blt i 855 then (unpack (packDigits [0x3284a0b2849b328, 0x1b32e19b2dc61c, 0x32e19432f18e32f, 0x18eb2e18e33218a, 0x32e194b2e314334, 0x496337310337314, 0x32e31b32e31532e, 0x19badc61c32e496, 0x3401a0adc49a33e, 0x31034019a341021, 0x345321340314b40, 0x4a134049b34031a, 0x34061c340498348, 0x3102dc7a234061f, 0x34d49634d31534d, 0x314351310adc499, 0x35349ab53314adc, 0x31badc61c35349b]) 24 (i - 810)) else (unpack (packDigits [0x35949b2dc49a357, 0x61c35949635919b, 0xb5d19935d61c2dc, 0x2080161cadc31a, 0x36319a36218f361, 0x6263621a63624a0, 0x3614a63671a1361, 0x314b614a6369310, 0x36162636b31a36b, 0x62636e31a36e315, 0x36162637131ab61, 0x4a637349a373321, 0x377496361326b61, 0x62136149ab614a6, 0x37b4a137b626361, 0x19a37e61f37b61c, 0x3617a237b31a37e, 0x18f3830268017a2]) 24 (i - 855)))) else (if Nat.blt i 990 then (if Nat.blt i 945 then (unpack (packDigits [0x38419a38519a384, 0x18a3881a0383320, 0x38819438a18eb88, 0x194b8819438c18f, 0x388314b88310388, 0x61c3884a138831b, 0xb833103831a7383, 0x32039631a396314, 0x39931a399315383, 0x32039c31ab83320, 0xb83496383320b83, 0x4a0b834a03a049a, 0x3833203a37a43a2, 0x1953a618f001627, 0x3a81943a81a03a7, 0x3203a731a3a74a0, 0x3a66263a74a03ac, 0xe3b00133af19a]) 24 (i - 900)) else (unpack (packDigits [0x3b11943b20143b1, 0x19a3b001a3b031a, 0x3af4a03b031a3b6, 0x18ebaf3203b918a, 0x3bb31a3bc19a3bb, 0x19a3af4a03bb1a0, 0x3c20083c10133c0, 0x18a3c031a3c1194, 0x3c731a3c019a3c5, 0x4963c700e3c8310, 0x3c031abc00083ca, 0x19abaf0143cd496, 0x3af1a0baf4a03cf, 0x31abaf3203d2310, 0x3af49abaf4a03d4, 0x83d861c3d74a0, 0x3db1a63a64a0baf, 0x19a3dd18ebdb18a]) 24 (i - 945))) else (if Nat.blt i 1035 then (unpack (packDigits [0x3e00133df19a3db, 0x18ebdf18a3df008, 0x3df1943e419b3df, 0x143e74963df31b, 0x3db19abdb61c3df, 0x31a3ec314bdb310, 0x3ef3213db31abdb, 0x7a23db4a13db31a, 0xba64a63f33103a6, 0x4a03f63203f5314, 0x3a66263f53263f5, 0xe3fb0193fa320, 0x3fa4a03fb31a3fc, 0x314bfa3203ff310, 0x40201b4024a03fa, 0x31b40219440419b, 0x402014407496402, 0x1a40a61c3fa61c]) 24 (i - 990)) else (unpack (packDigits [0xba662640c320ba6, 0x4a640f4963a6326, 0xba64a041149aba6, 0x6263a66264134a0, 0x4171a1415021415, 0x7a24154a141531a, 0x41c01b41b1a0001, 0x8c1c1a041d004, 0x41c32041f00e41f, 0x32042200e422009, 0x42531842500ec1c, 0x18a41c020c1c320, 0x41c18ec1c1a0429, 0x32041c1a042c195, 0x42e31042e19b42e, 0x1bc1b49641c61c, 0x43518a41b4a6433, 0x18ec351a043618a]) 24 (i - 1035))))) else (if Nat.blt i 1260 then (if Nat.blt i 1170 then (if Nat.blt i 1125 then (unpack (packDigits [0x4351a0439195435, 0x19b43b01b43b320, 0x43561c43b31043b, 0xd44118ec1b496, 0x442194442014442, 0xd4461944414a0, 0x44149644631ac46, 0x49644a01b44a4a0, 0x41b61c44161c44a, 0x1445000d44f18f, 0x44f4a0450194450, 0x19444f32045418a, 0xc4f49645600f456, 0x1b45a4a044f194, 0x44f61c45a49645a, 0x19a45f18fc1b61c, 0x4621a645f4a0460, 0x62645f31a45f194]) 24 (i - 1080)) else (unpack (packDigits [0x467013466194c1b, 0x4a046731a46800e, 0x46c19446b19b466, 0x31046632046b19a, 0x47131b46632046f, 0x4964734a0466320, 0xc6600847561c473, 0x19bc1b61c4664a0, 0x47919447a1a6479, 0x4a647932047c31a, 0xc7f31047f1a0c1b, 0x32147f31b47f314, 0x47f4a147f31a483, 0x31041b7a247f61c, 0x488320489019488, 0x31048b01b48b320, 0xc1b49648861c48b, 0x4a6490314490310]) 24 (i - 1125))) else (if Nat.blt i 1215 then (unpack (packDigits [0x493015493314c1b, 0x1b49631b41b61c, 0x4993204961a0497, 0x49649931049901b, 0x49e498c9949a49c, 0x61c49949b499194, 0x4a34964961984a1, 0x31a4a561c49631a, 0x4a831bc1b6204a5, 0x19a4aa61e4a94a6, 0x4ad01b4ac4a041b, 0x4964ad3104ad195, 0x4b219bcac01bcac, 0x1b4b431b4ac31a, 0x4b43184b63104b4, 0x4964b418e4b8319, 0xcac1944bb61c4b4, 0x1944be49e4bd31b]) 24 (i - 1170)) else (unpack (packDigits [0xcac61c4c04964ac, 0x144c3499cac496, 0x4c331a4c51944c3, 0x49bcac6204c3314, 0x41b61ccac61c4ac, 0x61cc1b49b4cc61c, 0x4d03100014a04ce, 0x314cd03264d1310, 0x4d531acd031a4d3, 0x214d74a64d04a6, 0x8017a24d73214d7, 0x1a4dc0134db314, 0x4df0204dc19a4dd, 0x31a4dc4a04df194, 0x4dc4a04e33204dc, 0x134e631a4db626, 0xce649ace601a4e7, 0x194eb3204db4a0]) 24 (i - 1215)))) else (if Nat.blt i 1350 then (if Nat.blt i 1305 then (unpack (packDigits [0x4eb4a04ec0144ec, 0x49b4eb3204ef19b, 0x4f201b4f24a04eb, 0x214f56264db61c, 0x4f83150017a24f5, 0x19a4fa01a4f9013, 0x4fc1944fc0204f9, 0x3204f931a4f94a0, 0x4f86264f94a0500, 0x31a4f84a6503310, 0xd0531a506015505, 0x32050931acf849a, 0x50c01b50b3204f8, 0x49b50b32050c314, 0x51001b5104a050b, 0x626513320cf861c, 0x5150215156264f8, 0x3205183158017a2]) 24 (i - 1260)) else (unpack (packDigits [0x5194a051a320519, 0x31a51d326518626, 0x52032c51862651d, 0x4a051832052031a, 0x5186265244a6518, 0x1952731a8017ac, 0x52a19a529014528, 0x205284a052931a, 0x5284a052e320528, 0x19531320527626, 0x53231a53300e532, 0x32053619b5314a0, 0x531320538310531, 0x853b61c53a4a0, 0x53e4965274a0d31, 0x6265404a0d274a6, 0x543626527620d27, 0x626d270085447a2]) 24 (i - 1305))) else (if Nat.blt i 1395 then (unpack (packDigits [0x54801f547320801, 0x4a05491a0549014, 0x5481a054c01a548, 0x1a1547626548326, 0x5474a65501a6550, 0x19a5541a1553326, 0x553314d53310553, 0x49b55331a558321, 0x5477a25534a1553, 0x49ad474a655d496, 0x561626547621547, 0x32156149e562021, 0x5614a156131a564, 0x1a75683268017a2, 0xd68496568320569, 0x4a0d684a056c49a, 0x5684a056f4a7568, 0x496001928568627]) 24 (i - 1350)) else (unpack (packDigits [0x5734a657401f573, 0x7a25760215764a6, 0x57949a579496801, 0x62c5794a657b4a0, 0x57f01b57e49a801, 0x4a057e4a057f320, 0xd7e4a0d7e01b582, 0x215864a0801620, 0x5864a658749a587, 0x2158b626586621, 0x58e6260017a258b, 0x61c58f31b58f021, 0x593321d8e021d8e, 0x215954a158e4a0, 0x59519a59761c595, 0x19a59918e5997a2, 0xd9d7a258e4a1d8e, 0x1a059f7a2d8e1a0]) 24 (i - 1395))))))) i; (w &&& 2047, w >>> 11)
def m33554431links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 720 then (if Nat.blt i 360 then (if Nat.blt i 180 then (if Nat.blt i 90 then (if Nat.blt i 45 then (unpack (packDigits [0x6200d3000720001, 0x18080b46054302, 0x9840c8206400320, 0x80dc406c1034101, 0xf8807a103b101c8, 0x408a30440821080, 0xac005508252c120, 0x3058002c0015840, 0x5c002d8416c00b0, 0x8308817480b810, 0x340419840c82063, 0x801a820d2106900, 0xea006b5035]) 17 i) else (unpack (packDigits [0x6103a841d400ea0, 0x83e841e480f0107, 0x941fc40fe007e0, 0x8220010e1086084, 0x38c116308a08440, 0x21361098184a102, 0x42409f104e88270, 0x30ac30541029461, 0xbb105b902d44164, 0x86288304817a40, 0x658c32c019030c7, 0x84368219eb0ce08, 0x1d8d0dc806d]) 17 (i - 45))) else (if Nat.blt i 135 then (unpack (packDigits [0xd087e803f021f23, 0x7f843fc01fc10f, 0x100408020021000, 0xc41002080102108, 0x280210210708820, 0x218110a1085004, 0x20010f088688434, 0x11b0088a844022, 0x1c508d8446c0236, 0x9308498024c01, 0x95004a042500128, 0x84b00254212a00, 0x25c212e0096]) 17 (i - 90)) else (unpack (packDigits [0x22899004c042600, 0x9d804e8226e313, 0x8c500227a313b1, 0x4521228a314408a, 0x5002a4215200a88, 0x2ac015410aa005, 0xb4215908ab0c558, 0x815d08ae8057022, 0x6610b30059802bc, 0x10b4905a022d001, 0xbc085d462de616d, 0x8c5f4c2f4317a00, 0x310018610c1]) 17 (i - 135)))) else (if Nat.blt i 270 then (if Nat.blt i 225 then (unpack (packDigits [0x508c90c62ce3103, 0x8d008668c32c419, 0x7086a8834a51a21, 0x46e0236c21b030d, 0xfda37c11ba20dc8, 0x83a0e1ce10e6086, 0xc801e400f108778, 0x21e600f28479023, 0xf608fa087a183cc, 0xfc287dc23ee01, 0x18080824040202, 0x8080c0406020301, 0x40812030901]) 17 (i - 180)) else (unpack (packDigits [0xb09040c81c240a2, 0x906808302418020, 0xe84868641cc20d0, 0x487c243c121e010, 0x880442122101100, 0x244622230111048, 0x520228091308894, 0x2295114808a404, 0x330919808cc0466, 0x11e848e8646862, 0x2208900847c223e, 0x3092c6494124621, 0x4b8025a1127]) 17 (i - 225))) else (if Nat.blt i 315 then (unpack (packDigits [0x92f0897804b82, 0x9330099044c2326, 0x4a89a404ce22660, 0x89cc04e60273013, 0xec84f2227521398, 0x250c2281293f889, 0x24328d294490a20, 0x229d214b98a5445, 0xa7215380a8c8542, 0x115c08ab1855612, 0x6708b20c578c2ba, 0xcb4425a202d009, 0x5aa12d50169]) 17 (i - 270)) else (unpack (packDigits [0xb016c88b6025ac2, 0x16f98b7065b612d, 0x388b9c05ce02e51, 0xcbb025d422e9097, 0xe425ec32f031768, 0x45f632fa097d00b, 0xa3304098010bf8, 0x3312098808c2106, 0x19198c04c584626, 0x99288c80a63843, 0x9888cb0a6504327, 0x98cdc4668333309, 0x684533f199c]) 17 (i - 315))))) else (if Nat.blt i 540 then (if Nat.blt i 450 then (if Nat.blt i 405 then (unpack (packDigits [0x129a788d28a68e3, 0x1b81cd7a46ac835, 0xe00df006f613772, 0x4df466f8137c01b, 0x42702038101c00, 0x70e038609c110e, 0x1a338b11c390e1c, 0xf39319c80ce4007, 0xa621d300e94272c, 0x11d584eac075413, 0xd800ec0075c23ac, 0xcec8076403b011, 0x76e33b511d9]) 17 (i - 360)) else (unpack (packDigits [0xc09dd84eec07741, 0x9df00ef4277a03b, 0x38f00077e13be0, 0xf38079c03ce01e, 0x4c079e43ce09e70, 0x67a883d309e980f, 0xc033df09ef80f70, 0x3e421f184f8c07, 0xeb19f40cfa007d0, 0x1fc08fc8c7dc43, 0xfe00ff007f423fa, 0x10ff847fa13fc09, 0x80a14040a00]) 17 (i - 405))) else (if Nat.blt i 495 then (unpack (packDigits [0xe120419018480c0, 0x209910444820140, 0x9080083a34173, 0xd0b0684a74221a1, 0xd80864443202178, 0x86e44360a1b010, 0x80143c221d850ec, 0xa4440a210910428, 0x4f1a278113c088a, 0x22e0114948a404, 0x303d17c28b8345c, 0x211c428e0146f0a, 0x8fa147a1a39]) 17 (i - 450)) else (unpack (packDigits [0x10a40811f868fc0, 0xa440921c2904548, 0x895240291a348a1, 0x12d44950d496924, 0x8298404b75a5b8, 0x498804c30a61813, 0x8c04c6026301310, 0x14c602630131809, 0xcb02650531c698c, 0xa670d334299624, 0x6a8534c49a414d1, 0x8135cc9ae04d60a, 0x9ba04dd026e]) 17 (i - 495)))) else (if Nat.blt i 630 then (if Nat.blt i 585 then (unpack (packDigits [0x11a6e9137409ba0, 0xa720139009c804e, 0x31d39429ca04e40, 0x13c009da34ed027, 0xc429e014f002780, 0x29e654f20a79013, 0xf624fb027c893e0, 0x15080283853f549, 0xa0284854240a10, 0x2878143c0a1455, 0x88054400a1e150f, 0x8944c0a2415110a, 0xa3415152a89]) 17 (i - 540)) else (unpack (packDigits [0xd028e8146c4a360, 0x28f854782a3a151, 0x6254b00a5425205, 0x54d80a6c05350a9, 0xdc2a6e0537029b0, 0x4a78d53a129c094, 0x9c254c12a585524, 0x25551aa9895406a, 0x630ab1815692ab0, 0x2b20d5900ac805, 0xb5055a80ace3567, 0x95e42af0156b6a, 0xafa057c0abd]) 17 (i - 585))) else (if Nat.blt i 675 then (unpack (packDigits [0x71ac38161c0afaa, 0x2c5416280b14058, 0xe2d66c2b34159a0, 0x17304b7905a7aac, 0x380b9c05ce02e70, 0x4b9c05ce02e7017, 0xa005d002e801738, 0x15dd12e8357400b, 0xea02f5017814bbe, 0x2f5017a80bd405, 0xf5017a80bd405ea, 0x897b40bd625ea0a, 0xbde25ef02f6]) 17 (i - 630)) else (unpack (packDigits [0x512fa057c46be20, 0x2fc9d7e02bee15f, 0x585818ac0826002, 0x18844c1d360c130, 0x946c4a062313118, 0x6c5246280b14018, 0x6606301b18018b4, 0x637031a898cc4c, 0x3f0b1f818dd0c6e, 0x2b238590c8c8036, 0x278993c0c9a2648, 0x899640cae265133, 0xcbe165b232c]) 17 (i - 675)))))) else (if Nat.blt i 1080 then (if Nat.blt i 900 then (if Nat.blt i 810 then (if Nat.blt i 765 then (unpack (packDigits [0xf3b360d9a08cc08, 0xb3e159ec2cec566, 0x4a5a186d0446810, 0x9a9dad2b26921b4, 0xfc0d6c96b6035a0, 0x2d8006c0035f85a, 0x8206c1036081b00, 0xb6c3036089b040d, 0xce036701b380d86, 0x36781b382d9c06, 0x6881b440d9e26cf, 0xdb484da406d10b, 0xdb016d70b6a]) 17 (i - 720)) else (unpack (packDigits [0xf1b6e89b6c4db22, 0xb7781b916dc426d, 0x881bc02de006ef0, 0x1bd00de616f1137, 0xd82de826f4037a0, 0xdfa06f7337b81b, 0xfa46fd037e81bf4, 0x704038201c046d, 0xc03829dc102e08, 0xb8781c3c0e1837, 0x8895c402e20070f, 0x89c640e2e27160b, 0xe4a171b538c]) 17 (i - 765))) else (if Nat.blt i 855 then (unpack (packDigits [0xa139409c9c2e4c1, 0x39c01cd84e58a72, 0xc85ce40e7017380, 0x1cecae74173a039, 0x42e80174003a00, 0x2e8657420ba101d, 0xae07560ba4b5d20, 0x175a1bac09d5c2e, 0x620baf8dd782eba, 0x4bb305d904ec617, 0xb881dc40ee01767, 0x85dd1aee807711b, 0xf0617820bc0]) 17 (i - 810)) else (unpack (packDigits [0x703c3c1e1c0f083, 0x3cc29e5c2f2e079, 0x2d5e886f4407a20, 0x1f144f8247ba3bd, 0x482f9e37cb23e39, 0x4fb257d713e991f, 0xd027e233f009f78, 0x47f52bf6a1fa86f, 0x3bff85ff82ff4, 0x1c0796030700e58, 0x168a0a8702f3814, 0x8e0c41062082f14, 0x107108342418]) 17 (i - 855)))) else (if Nat.blt i 990 then (if Nat.blt i 945 then (unpack (packDigits [0x24278613450905, 0x4318e18450a8d85, 0x48e1a410cc38660, 0x21bc50dc186c143, 0xd090e6187114388, 0xd100387e143c1a1, 0x1c688b1c448a20c, 0x489e244b9e25071, 0xad14539a2983144, 0x3c59562c0515e18, 0x6886344119c38c7, 0xe36011aa38d21c, 0x11da48db946c]) 17 (i - 900)) else (unpack (packDigits [0x40c7a023cc31e22, 0x47b863d451ea08f, 0xe123f011f428f81, 0x6404320209000c7, 0x40321c29035c810, 0x122419110c88824, 0x3a091c0c89a644c, 0x291e0c8f0247432, 0x240c910a484323e, 0x14950649c724a29, 0x96b64b4125a092b, 0x4e4f47278193a14, 0x12ac49531ca0]) 17 (i - 945))) else (if Nat.blt i 1035 then (unpack (packDigits [0xb0cb48a571b2b42, 0x4b6865b412d8196, 0x8865bc52dc196e0, 0x25d492e4397204b, 0x492fa497d04bc9, 0xb31439871cc28a6, 0x3449933cc906634, 0xe9a214cf8e67833, 0xb90cdb0e6c89348, 0x14df866f0737429, 0xe8067401384e9c0, 0x674853a219d104, 0x13aa49d504ea]) 17 (i - 990)) else (unpack (packDigits [0x324f08a770b3b23, 0xcf79a7b453ce69e, 0xfca7f453ec79f50, 0xa85034242a110cf, 0xc97431aa170d0a8, 0x147c2a3e051e868, 0x840a40152002900, 0xa4505210e90814, 0x47052306914348a, 0x552482920348e1a, 0x298294c14a60a49, 0xae95414a81a530d, 0x14c20a600d2a]) 17 (i - 1035))))) else (if Nat.blt i 1260 then (if Nat.blt i 1170 then (if Nat.blt i 1125 then (unpack (packDigits [0x25d310298434c20, 0x536829b414da0a6, 0xb8e9b934da1a6d0, 0x29e814f40a7a053, 0x815040a82053d2, 0x15140a8a054122a, 0x323a8c6d450aa28, 0x1a9c054e02a7015, 0xa4054e9ea741538, 0x552aea9035480a, 0x580aac015600ab0, 0x8eae835702ab235, 0x157c2abe055d]) 17 (i - 1080)) else (unpack (packDigits [0x8156a12b0e35803, 0xd6e8ab6c55b41ad, 0x8ab8035c00adf0, 0xab9835c82ae30d7, 0xdc35ea2af50573b, 0x55fa4afb157c0eb, 0xe1b041d8186c04, 0x2b1c15854ac2056, 0x240d910ac80563c, 0x6d9406c9c364a2b, 0x9bb2cdc166c1b29, 0x86d0c16860b4305, 0x16900b4425a1]) 17 (i - 1125))) else (if Nat.blt i 1215 then (unpack (packDigits [0xb0dad06d2a16902, 0x5b502da436b8db5, 0xc06de016f00b6a7, 0x2de816f21b7905b, 0xec56f60b7a0dbd0, 0x37001b7d1dbe82d, 0x101b851dc10ee04, 0xba855c4fee2417, 0xb205d902ec81764, 0x5dabaed037642b, 0xe206f1017861bc3, 0x2f14378a0bc505, 0x17921bc61de3]) 17 (i - 1170)) else (unpack (packDigits [0x615eb02f2997940, 0x5ee06f7017b04bd, 0xf0af7437ba0bdd0, 0x2fb9d7d82be065e, 0x5b8001bfc25fe0, 0x18264c120e07130, 0x36bc1b060b9305c, 0xcc280e138709838, 0x3d061d8b0d4d852, 0x161f830fc187a2c, 0x218f10c18822c3f, 0x314818a02c4656, 0x18a8ac521629]) 17 (i - 1215)))) else (if Nat.blt i 1350 then (if Nat.blt i 1305 then (unpack (packDigits [0x16300318018bc2, 0x6312318818c40c6, 0x98b1a938d40c6a0, 0xb220d8ef1c75163, 0x4819202c9006470, 0x19282c921649032, 0x3a1c99264b0f258, 0x2caa06538f27939, 0xb34e588b2b0b954, 0x165f832fc19783c, 0x640332019827cbf, 0x8b339b99a1cc82e, 0x19bebcdd166d]) 17 (i - 1260)) else (unpack (packDigits [0x11e78833bc59d45, 0xe7d8b3e459e85cf, 0x51b41c7a083cfd3, 0xf460da2c2d10368, 0xf05a704d313e8f4, 0x7a842d3f1e9f074, 0x9add4926a38b510, 0x2d5f0eae8b5687a, 0x6516b2075885ac0, 0xeb98b5a17ace1d, 0xbe8f5e0baec2d75, 0x3b6185b082d8026, 0x1b343d9626c4]) 17 (i - 1305))) else (if Nat.blt i 1395 then (unpack (packDigits [0xd26db1f68e7b3a6, 0x6e28b70c5b822db, 0x79b72c9b8e4dc70, 0xb76e5bb03dd51ee, 0xcc5be03def0ef68, 0x5bf40df90efa937, 0x62dfe2efe0b7e8, 0x3e0b8f048b8149c, 0x210f0f8b87c1c38, 0x2713578905c442e, 0x241f908dc7e3e3b, 0x93958fca06e4f0f, 0x1ccc5e612f2e]) 17 (i - 1350)) else (unpack (packDigits [0x6f3f879ec9cd70, 0xf47a3a383d1a1e8, 0xe93a741d343e971, 0x7af01d6e5ea1b74, 0x189d8c0ebd4f5e0, 0x3dc65ecdb7650fb, 0xdb0eea1f7487ba0, 0xbeffd77f07bf43d, 0x260f9287c903e32, 0xf9737cac7e4e4f, 0x9f0fcf81e782f3b, 0x3bd0c7e841f410f, 0xd603ea84f5407a3, 0x3]) 17 (i - 1395))))))) (fun i : Nat => if Nat.blt i 1964 then (if Nat.blt i 982 then (if Nat.blt i 491 then (if Nat.blt i 245 then (if Nat.blt i 122 then (if Nat.blt i 61 then (if Nat.blt i 30 then (unpack (packDigits [0x110020080002f9, 0x26201f18e01d0ae, 0x343d602b2d802a, 0x5b60405000353f2, 0x31e70404d6c0041, 0x99e62083434074a, 0x62b9ee62a9b4629, 0xa8c641a4c635a2e, 0x92dae492cace64d, 0xb0a941afa935af0, 0x34004012b1ac4c, 0x6231d05e31402a]) 24 i) else (unpack (packDigits [0x33507a32906c31e, 0x9c62009a34108e, 0x9400a46350a0629, 0x1a0400060280a8, 0x28028940020334, 0x1863c014634008, 0x63001033000a328, 0xe62400c324012, 0x1c00c32800e328, 0xe01c01693000a, 0x28016634010028, 0xa32801463401c, 0x1e630]) 24 (i - 30))) else (if Nat.blt i 91 then (unpack (packDigits [0x3400801c00c328, 0x2693c02263401c, 0x2802463000a028, 0x1e03401201c00c, 0x328014034024634, 0x3001102c008022, 0x2904001d036012, 0x4a314048035020, 0x63405032a04e31d, 0x2e33405c92c054, 0x1c03463403201c, 0x3e63403a33c038]) 24 (i - 61)) else (unpack (packDigits [0x1003c33003c634, 0x42634008028032, 0x93000a01c04663c, 0x1002800e01c044, 0x63401c028044634, 0x3801004c334042, 0x1102e008052334, 0x2201d03e012034, 0x31e04c314042029, 0x5862005632a052, 0x2805863405a92c, 0x2e01c06064002c, 0x30034]) 24 (i - 91)))) else (if Nat.blt i 183 then (if Nat.blt i 152 then (unpack (packDigits [0x940066334064328, 0x6863403202806a, 0x34068328034028, 0x7033406e328036, 0x28078940074648, 0x3a034072634038, 0x2803c028076940, 0x7663c07232803e, 0x31c040034006010, 0x8894007c334064, 0x63400802808c948, 0x8693c08463c07e]) 24 (i - 122)) else (unpack (packDigits [0x93008063000a01c, 0xe01c00c01c082, 0x28082634010028, 0x14010080634012, 0xc3c07e328042028, 0x4402801601008a, 0x34018010082328, 0x8a940084334046, 0x32806631c020034, 0x9494009034007c, 0x63401c028098c48, 0x1e02809293c07e, 0x80634]) 24 (i - 152))) else (if Nat.blt i 214 then (unpack (packDigits [0x33406831c022028, 0x2402809693c07e, 0x328026034080334, 0x96940092340086, 0x33404803401a010, 0x4a028088940090, 0x3404c01c09e640, 0xa263406e31c04e, 0x9400a262807031c, 0x2801207231c0a6, 0x31d060314054028, 0x9432907831e06a, 0x88335]) 24 (i - 183)) else (unpack (packDigits [0x6360a662909e620, 0x5601c0acc380aa, 0x4c0b004005a334, 0x12634011231e0f0, 0x62014e34d14a341, 0x15e62a154629150, 0x64d170641168635, 0x17c93517892c176, 0x12188c4c184941, 0xbe3140bc0410b2, 0x3290c831e0c231d, 0xd83410d23360ce, 0xda620]) 24 (i - 214))))) else (if Nat.blt i 368 then (if Nat.blt i 306 then (if Nat.blt i 275 then (unpack (packDigits [0x9400e49360de629, 0xb40280eec380e6, 0x6340ba9400b8040, 0xb60340b66340b6, 0x9400c43280c0640, 0xcc9400ca3280c6, 0x9400c431c0b4010, 0xd46280b60100d0, 0x9400b80100d6640, 0xe00240dc6400d0, 0x3280e20100ca31c, 0xc03140ba0120d4]) 24 (i - 245)) else (unpack (packDigits [0x32a0cc31e0c631d, 0xdc6200d03350d6, 0xc380ea92c0e8636, 0xf20350ea9400ec, 0x31e0f631d0f4314, 0x1063351023290fc, 0x63510a629108620, 0xf832811094210e, 0x3340fe3280fa334, 0x1043340f831c100, 0x31c1043280fa31c, 0x10031c10c6340fe, 0x10c628]) 24 (i - 275))) else (if Nat.blt i 337 then (unpack (packDigits [0x34c1143340b2040, 0x124c4c12064011c, 0x9401163340b4034, 0xb602811863411a, 0x3340b8034118328, 0x11863411a94011e, 0x94011e340116328, 0xba034118334122, 0x31412263411a340, 0x13231e12c31d128, 0x341120335138329, 0x14262913e62013c, 0x144940]) 24 (i - 306)) else (unpack (packDigits [0x94012e32812a640, 0x136940134328130, 0x94011633412e31c, 0x11e33411832813a, 0x31c14064013a940, 0x13031d12a314134, 0x33512232913631e, 0x14663614062013a, 0xc4c0f204c148c38, 0xbe0340bc04014c, 0x94c1283340f404c, 0x12a3280c0028152, 0xc2040]) 24 (i - 337)))) else (if Nat.blt i 429 then (if Nat.blt i 398 then (unpack (packDigits [0x63412c3400f604c, 0x15cc4c158640156, 0x3340f80400c4034, 0x15a9400fa04012e, 0x6341303340c6034, 0xfc04c0c804015a, 0x640160634132340, 0xca034166c4c162, 0x401343340fe040, 0xcc034164940100, 0x40164634136334, 0x11431c10204c0ce]) 24 (i - 368)) else (unpack (packDigits [0x640156628138340, 0x10404016ec4c16a, 0x32816c940116334, 0x11a31c0d0034118, 0x4c16c63413a334, 0x158628120340106, 0xc4c17264c16a634, 0x16c94011e334174, 0x64015a628122334, 0x11c31c0d804016c, 0xc4c17264013c340, 0x10804c0da03416e, 0x13e334]) 24 (i - 398))) else (if Nat.blt i 460 then (unpack (packDigits [0x3280dc02817a94c, 0x10a04c0de040140, 0x62814234017e330, 0xe0034182940160, 0x400e202818031c, 0x16262810e04c10c, 0x628186c4c182934, 0x12431e0e6034164, 0x62014c335144334, 0x16662a15c629152, 0x92c16e641174635, 0x18a94218693517a, 0x18cf44]) 24 (i - 429)) else (unpack (packDigits [0x401463280e8028, 0x19002a1486400ec, 0x31e1d00401a0034, 0x238620214340200, 0x64124063523c62a, 0x25092c24e64d248, 0xc4c258941254935, 0x19893419204025c, 0x62819ec4c19a940, 0x194034196940194, 0x93419603419c940, 0x1aa0341a201219c, 0x1bc314]) 24 (i - 460)))))) else (if Nat.blt i 736 then (if Nat.blt i 613 then (if Nat.blt i 552 then (if Nat.blt i 521 then (unpack (packDigits [0x3411c03351be31e, 0x1986291c66201c4, 0x9351ca92c1c8635, 0x1a40401ce9411cc, 0x341a60281a8334, 0x1ae0121ac0081a6, 0x3141b00351a8029, 0x1b432a19431d1b2, 0x92c1b86351b6620, 0x1ac0281a60281ba, 0x3401a80341ae034, 0x1a40101a60281c2]) 24 (i - 491)) else (unpack (packDigits [0x281c23341b0034, 0x1b80341b60281b2, 0x3141dc0361d2012, 0x1e83291e431e1e0, 0x6291ee6201ec341, 0x1f493619a6351f2, 0x281fec381f6940, 0x1da9401d80401d4, 0x341d66341d6634, 0x1e26401de6401d6, 0x9401d40101e6940, 0x1d80101d60101ea, 0x1ea940]) 24 (i - 521))) else (if Nat.blt i 582 then (unpack (packDigits [0x2a1da0121f0640, 0x1e631e1e23141de, 0x6291f06201ea335, 0x1fa92c1f863619c, 0x341fa9401fcc38, 0x2023341d20401a2, 0xc4c20e64020a34c, 0x2043341d4034212, 0x28206634208940, 0x1a40282063281d6, 0x94020c3341d8034, 0x2066341a601c208]) 24 (i - 552)) else (unpack (packDigits [0x3402043281a8028, 0x20633421094020c, 0x6342083401da034, 0x1aa02819201e210, 0x32921a31e216314, 0x22234120e33521e, 0x636228629224620, 0x236c3822e94022a, 0x282186401ac01c, 0x20433421c9401ae, 0x28206328220940, 0x22094020c3341b0, 0x1b201c]) 24 (i - 582)))) else (if Nat.blt i 674 then (if Nat.blt i 643 then (unpack (packDigits [0x1c194028226640, 0x19601e22c6401b4, 0x32921c31e218314, 0x226620220335210, 0x92c23063622c62a, 0x1ba028234c38232, 0x341bc028232940, 0x23a94c2163341e0, 0x342183281e2028, 0x21a3401e40401be, 0x3341e603423ec4c, 0x20231c1e804021c]) 24 (i - 613)) else (unpack (packDigits [0xc4c24264021e340, 0x244940204334246, 0x31c1ea034206328, 0x244634220334208, 0x63420e3401c0034, 0x24cc4c24a64c242, 0x94020c3341c2028, 0x244640210334244, 0x31c1ec0401c4034, 0x24a64022234020a, 0x341c6028246c4c, 0x25294c2243341ee, 0x1f0028]) 24 (i - 643))) else (if Nat.blt i 705 then (unpack (packDigits [0x40198034226328, 0x2569402283401f2, 0x93419a0401c8034, 0x19c03425ac4c256, 0x31e1f603419e02a, 0x23a62022e334212, 0x64124c63523e62a, 0x25a93525292c246, 0x28260f4425e942, 0x1fc0402303281f8, 0x4c264040234640, 0x11232829231c280, 0x2a634c]) 24 (i - 674)) else (unpack (packDigits [0x6582be64c2b6640, 0x2d094c2cc9402c8, 0x102d6f582d4958, 0x27434026e040266, 0x64c27c64027834c, 0x26c33426804027e, 0x3426a03426a028, 0x27234027004026c, 0x34026c03426a028, 0x27003426a028276, 0x1027a34027a334, 0x276334272034268, 0x282010]) 24 (i - 705))))) else (if Nat.blt i 859 then (if Nat.blt i 797 then (if Nat.blt i 766 then (unpack (packDigits [0x34c2883340b201c, 0x290c4c28e63428c, 0x10286940284028, 0xb601028a9400b4, 0x1028a9400b8010, 0xba01c286010284, 0x4026603428a340, 0x29c34c294334282, 0x342a4c4c2a0640, 0x29a940296334284, 0x28298328298634, 0x29a94029e334268]) 24 (i - 736)) else (unpack (packDigits [0x2829863426a01c, 0x29e34029632826c, 0x342983342a2940, 0x2a263429a340286, 0x3402a833426e034, 0x2ae6342ac34c2a0, 0xc4c2b264c120640, 0x2aa9401163342b4, 0x334270028118328, 0x2963342aa94011e, 0x282983282b0940, 0x2b094029e334272, 0x2a2334]) 24 (i - 766))) else (if Nat.blt i 828 then (unpack (packDigits [0x6401226342aa340, 0x11431c2880402b0, 0xc4c2b86402a8340, 0x2ba9401163342bc, 0x31c28a034118328, 0x2ba6342aa33411a, 0x6342a0340274034, 0x2c6c4c2c464c2c0, 0x3282c2940296334, 0x29e334276028298, 0x6402a23342c2940, 0x28c0402780342c2, 0x11c31c]) 24 (i - 797)) else (unpack (packDigits [0xc4c2ca6402ac340, 0x11e33427a0282bc, 0x31c28e0402ba940, 0x2c06402ae340294, 0x33429a31c2cec4c, 0x27c0342c26342b0, 0x64c2b8634120340, 0x1223342d2c4c2ca, 0x31c27e0342ba640, 0x2c46402b234029c, 0x31c2900402cec4c, 0x2b43401243282a4, 0x2c6640]) 24 (i - 828)))) else (if Nat.blt i 920 then (if Nat.blt i 889 then (unpack (packDigits [0x94c2d29402bc64c, 0x3060402da0122ce, 0x31e35031d348314, 0x38633537c32a36a, 0x62039a34d390341, 0x3b06413aa6353a2, 0x9353ba9343b692c, 0x3ca9413c49403c0, 0x342dc01c3cec4c, 0x2fa3402f204c2e8, 0xc4c3029402fe934, 0x2e23282de034304]) 24 (i - 859)) else (unpack (packDigits [0x6342e69402e4334, 0x2ea0342e00282e0, 0x6342f09402ee634, 0x2f40342ec0282ec, 0x9402f86342f6628, 0x2de0102ec6342f0, 0x9402f40402ea028, 0x2ec0342e00102fc, 0x3242f60402e201c, 0x2ee0282e401c300, 0x402e601c2f8040, 0x3080082fc3342f0, 0x30c011]) 24 (i - 889))) else (if Nat.blt i 951 then (unpack (packDigits [0x2931c01e316012, 0x3260412fa035322, 0x33632c329328314, 0x33662933262032e, 0xc3833c940338636, 0x30e02830a640346, 0x9403120402de034, 0x310634310634314, 0x283100342e0028, 0x31e32831a940318, 0x3430e010320940, 0x3100103249402ea, 0x2ec028]) 24 (i - 920)) else (unpack (packDigits [0x9402f4034312010, 0x31801032a640324, 0x1c334640330640, 0x30a00833a64031e, 0x1e31a012314011, 0x3240352fc029320, 0x33633032a32a314, 0x33a62a33462033e, 0xc3834292c340636, 0x308034342940344, 0x94c34c63434a628, 0x2dc01030a02834e, 0x30c040]) 24 (i - 951))))))) else (if Nat.blt i 1473 then (if Nat.blt i 1227 then (if Nat.blt i 1104 then (if Nat.blt i 1043 then (if Nat.blt i 1012 then (unpack (packDigits [0x34c358340352334, 0x36664036463435e, 0x33430e034368c4c, 0x310028356940354, 0x94035a3282de034, 0x3120342e002835c, 0x940362334360328, 0x35a3342e2010356, 0x3282e4010360340, 0x2e6010362340354, 0x34035c334314034, 0x36c334316040356]) 24 (i - 982)) else (unpack (packDigits [0x640376634370340, 0x31803437ac4c378, 0x94037232836e334, 0x36e328372334374, 0x4037433431a034, 0x38064037e63431c, 0x94031e034384c4c, 0x382634320034382, 0x31c3220402e8010, 0x38c940388340352, 0x9402ea03438ec4c, 0x2ee0102ec02838a, 0x35431c]) 24 (i - 1012))) else (if Nat.blt i 1073 then (unpack (packDigits [0x31c3240342f0010, 0x2fa04038a334356, 0x34c38833435831c, 0x398c4c396934392, 0x9403946282f4034, 0x39434035a31c38a, 0x34035c31c2fc034, 0x3260402f201038a, 0x93439234035e31c, 0x38ec4c39e94039c, 0x33436031c2f6010, 0x36231c2f8010394]) 24 (i - 1043)) else (unpack (packDigits [0x6283280343a0c3c, 0x3a894c3a66343a4, 0x31c32c04032a028, 0x3ae9403ac64036c, 0x63437031c36e31c, 0x3b4c4c3b29343ac, 0x3437431c37231c, 0x3340283b894c332, 0x31d34a3142fe012, 0x39633537631e364, 0x6353a462039c341, 0x3be9353bc92c3b2, 0x336040]) 24 (i - 1073)))) else (if Nat.blt i 1165 then (if Nat.blt i 1134 then (unpack (packDigits [0x123c294037e328, 0x36631d34c314302, 0x34138c32937831e, 0x3ae6293a662039e, 0x3283c8c383c6936, 0x3ccc4c3c2934380, 0x34304012382328, 0x36831d34e31433c, 0x33538432a37a31e, 0x3a862038e341398, 0x92c3d06423b4635, 0x3d29423cc9353b8]) 24 (i - 1104)) else (unpack (packDigits [0x2833e0283d4f44, 0x19001c344340340, 0x34c3de04c3d8040, 0x3eac4023c6343e4, 0x403f0f583ecc4c, 0x3dc9401be3283da, 0x9341e43281ae01c, 0x1e63283e2c4c3e0, 0x3283da034192010, 0x3e8c4c3e693421a, 0x328196010194010, 0x3e004019801c21c, 0x3e6340]) 24 (i - 1134))) else (if Nat.blt i 1196 then (unpack (packDigits [0xc4c3dc03419a01c, 0x19e01c19c01c3ee, 0x6343e83403e2040, 0x3f40123eec4023e, 0x31e43a31d42e314, 0x46832a45e31f44a, 0x34149e33548c32b, 0x4d46214ca6204b8, 0x6354d862b3ba629, 0x4f092d4ea92c4de, 0x1e4fe9414f6935, 0x4143143fa0403f6, 0x41631d]) 24 (i - 1165)) else (unpack (packDigits [0x34142033541c325, 0x2fe629424620422, 0x93542892c426635, 0x2e232842c94142a, 0x113fc0083f8334, 0x4060294020193fe, 0x3292f631d408314, 0x40e62040c33640a, 0x28412c38410629, 0x400010404328400, 0x403fc040404018, 0x41a3404183343fe, 0x400034]) 24 (i - 1196))))) else (if Nat.blt i 1350 then (if Nat.blt i 1288 then (if Nat.blt i 1257 then (unpack (packDigits [0x33441e634402340, 0x41831c406040404, 0x4041a31c41e324, 0x40a0403f801c408, 0x31441004040e040, 0x43232934a31d430, 0x641436629434620, 0x44492c43c334438, 0x2a448941446935, 0x44263544062043e, 0x314442334440328, 0x44e33437632944c]) 24 (i - 1227)) else (unpack (packDigits [0x93545892c456335, 0x45062045c94145a, 0x32845463545262a, 0x454334450328372, 0x34c4603403f6010, 0x466640364634462, 0x33436032835a328, 0x4643403f8010464, 0x33546e31d46a314, 0x476634474620472, 0x92c48264147e635, 0x48a941486935484, 0x46c328]) 24 (i - 1257))) else (if Nat.blt i 1319 then (unpack (packDigits [0x314470634470934, 0x47862047032946c, 0x64047c92c47a635, 0x478628480634480, 0x93447a634488940, 0x49234c48e340488, 0xc4c49ac40498940, 0x49463449094049c, 0x340494340496934, 0x4a0036490334496, 0x32a46031e43c31c, 0x4b26204a434048e, 0x396629]) 24 (i - 1288)) else (unpack (packDigits [0x94149a9354b492c, 0x4a204043e0104b6, 0x3144a60364a202a, 0x4ac33639431d4aa, 0x6354966294ae620, 0x4a80284b0c38490, 0x31c4aa3404a8028, 0x44231c4ae340440, 0x423fa010490340, 0x49232a46231e4ba, 0x6294be6204a4334, 0x4c26424c063539c, 0x4c492c]) 24 (i - 1319)))) else (if Nat.blt i 1411 then (if Nat.blt i 1380 then (unpack (packDigits [0xf4449c9414c6935, 0x4bc3344a60284c8, 0x3284080104a801c, 0x46431c40a0104aa, 0x3284bc03440c010, 0x4ae32840e0104ac, 0x334494328410010, 0x4b064041231c496, 0x31e430314424012, 0x4be3414b232946a, 0x6324ce6294cc620, 0x46c31c4d26414d0]) 24 (i - 1350)) else (unpack (packDigits [0x6343a462844c31c, 0x4da94046e3284d6, 0x124703284dcc40, 0x44e31c432314426, 0x32a45631e46631d, 0x4d66204c0341472, 0x9354e092c3b2629, 0x4e49414e29364dc, 0x31c45231c45031c, 0x4e83344e6c3c454, 0x31d434314428012, 0x4b432945831e444, 0x4ec332]) 24 (i - 1380))) else (if Nat.blt i 1442 then (unpack (packDigits [0x6294cc6204c4341, 0x4743284ee6354e0, 0x124f494c4f2934, 0x44631d43631442a, 0x32947632845a31e, 0x49a33547e32a498, 0x6204c63414f8336, 0x4dc6354da6294ce, 0xc384fa9414f292c, 0x47c3284803284fc, 0x31d43831442c012, 0x48232a45c31e448, 0x4b6335]) 24 (i - 1411)) else (unpack (packDigits [0x6354d262049c341, 0x4fa9354f492c4e4, 0x2a26401e1a001c, 0x51e04c5020403d8, 0x62055c34055031e, 0x59262a58a629586, 0x64159a6362cc635, 0x5a692c5a464d59e, 0xc385aa9413ea935, 0x5b2c4c5b0c415ae, 0x365040125b4c4d, 0x50c31d50a314508, 0x50e31e]) 24 (i - 1442)))))) else (if Nat.blt i 1718 then (if Nat.blt i 1595 then (if Nat.blt i 1534 then (if Nat.blt i 1503 then (unpack (packDigits [0x33551032a28e329, 0x51434151233627c, 0x6353e0629516620, 0x51a94151892c3dc, 0x4028402851cc38, 0x27a334506010506, 0x42524034520012, 0x53a31d538314536, 0x33554232a53e31e, 0x54862027e341546, 0x93554c92c54a635, 0x52233426804054e]) 24 (i - 1473)) else (unpack (packDigits [0x1152600826a034, 0x52c01e52a012528, 0x314272035522029, 0x53262053032a52e, 0x3452602853492c, 0x52a03453c334528, 0x63452c034540334, 0x53c31c522034544, 0x31c52e028276340, 0x5320284e6c3c540, 0x40266010544328, 0x29433452004c504, 0x55234c]) 24 (i - 1503))) else (if Nat.blt i 1564 then (unpack (packDigits [0x3455ac4c556640, 0x554334268040506, 0x63426a03429a940, 0x52204026c010298, 0x940554340296328, 0x29a340298334558, 0x121aa010558634, 0x5240403da01e26e, 0x31e56231d55e314, 0x56a32a2ae329566, 0x62056c341556335, 0x5726363e662956e]) 24 (i - 1534)) else (unpack (packDigits [0x94057893257692c, 0x584c3858294157e, 0x40560640526040, 0x1ae01c564940528, 0x4056894052a040, 0x27204027001052c, 0x102b0940554334, 0x57064052e0401b2, 0x6405300401b4010, 0x5320401b6010574, 0x31457c34057a31c, 0x56831e56431d560, 0x558329]) 24 (i - 1564)))) else (if Nat.blt i 1656 then (if Nat.blt i 1625 then (unpack (packDigits [0x62a5706202b0335, 0x1b801058092c574, 0x9405340401ba010, 0x53804c50a034580, 0x32858894c55e334, 0x53a04c50c040560, 0xc4c58c640562340, 0x58e94053c040590, 0x2858e634564334, 0x53e04c50e0401be, 0xc4c594640566340, 0x596940540040598]) 24 (i - 1595)) else (unpack (packDigits [0x40596634568334, 0x56a34054204c510, 0x1c54404059c940, 0x54604c27c040274, 0x63458c628556340, 0x5a2c4c5a064c2c0, 0x33427604027a034, 0x5583342c2940554, 0x1c2c264058e628, 0x27e04c514040278, 0x64056c34055231c, 0x1c601c2cec4c5a0, 0x516034]) 24 (i - 1625))) else (if Nat.blt i 1687 then (unpack (packDigits [0x94c56e33454804c, 0x1c801c5703285a8, 0x62854a04c3dc040, 0x5966285acc4c594, 0x4c5180341ca01c, 0x1cc01c57633454c, 0x31e59c63454e04c, 0x58862057e33455a, 0x63559862a590629, 0x5a892c2ce6415a2, 0x401ce01c5ac935, 0x5b801258234051a, 0x602036]) 24 (i - 1656)) else (unpack (packDigits [0x31e62831d61e314, 0x64e32964431f634, 0x34167a33765a336, 0x6a062169862067e, 0x6373c46356a4629, 0x6b8c386b09366ac, 0x285ba01e6bec39, 0x5d60405d20365be, 0x3365f231d5f0314, 0x5fa6205f83415f6, 0x9363026355fc629, 0x5bc328600c385fe, 0x2e4334]) 24 (i - 1687))))) else (if Nat.blt i 1841 then (if Nat.blt i 1779 then (if Nat.blt i 1748 then (unpack (packDigits [0x2a5c20115c0008, 0x5ca3145c80355c6, 0x6355cc62a2ee329, 0x5c40345d092c5ce, 0x6345d46285c4010, 0x5da0115d80085cc, 0x3295de31d5dc314, 0x5e462a5e03362f8, 0x9325ea92c5e6636, 0x5e23285eec385ec, 0x6345e86245e2328, 0x5d80405c001c5e8]) 24 (i - 1718)) else (unpack (packDigits [0x3405da0405c2028, 0x5c601c5c401c5f4, 0x1c5f431c5c8028, 0x5bc01c5dc0405ca, 0x345d40285de040, 0x5d00285e40405cc, 0x116040085ea040, 0x60e01d60a012606, 0x415f603561002a, 0x61831d616314614, 0x1c61c92c61a62a, 0x60801060c01c608, 0x5c6034]) 24 (i - 1748))) else (if Nat.blt i 1810 then (unpack (packDigits [0x63060c01061231c, 0x60402a61201c0e0, 0x32962231d620314, 0x62692c62462a34c, 0x93662a328606036, 0x60802a632c38630, 0x32862e92c62c635, 0x63631460a03662e, 0x33563e329638328, 0x642c38640936378, 0x92c63a62960c02a, 0x63c32836e33463c, 0x5ba010]) 24 (i - 1779)) else (unpack (packDigits [0x63464834c646334, 0x35433436664064c, 0x1036233464a328, 0x5be01064a3405bc, 0x31e62a31c60e036, 0x652620650336646, 0x94165493638c635, 0x5c6034658c38656, 0x105cc0105ca010, 0x5d001062c31c5ce, 0x3661002a62e31c, 0x66631d66231465c, 0x66a329]) 24 (i - 1810)))) else (if Nat.blt i 1902 then (if Nat.blt i 1871 then (unpack (packDigits [0x63667262a66c628, 0x678c3867692c674, 0x31c66032865e31c, 0x668634668628664, 0x32966431465e01e, 0x67092c66e620668, 0x62866002861201c, 0x5f60405d201066e, 0x94067c934650328, 0x5d60105d4010654, 0x31e680042614036, 0x686629684620648]) 24 (i - 1841)) else (unpack (packDigits [0x93668864239e635, 0x692c3868e94268c, 0x334696f44694c3e, 0x5de0105dc010682, 0x345e001064a31c, 0x5e201068a634682, 0x6345e60105e4010, 0x5e801069093068a, 0x9405ec0105ea010, 0x5fa0125ee31c690, 0x31d62031461602a, 0x68434166232a652, 0x69a62a]) 24 (i - 1871))) else (if Nat.blt i 1933 then (unpack (packDigits [0x31c69e93269c92c, 0x6a262863631c664, 0x365fc0123a6634, 0x63831c622314618, 0x33663e31e64c31d, 0x6a2620686341666, 0x9366a69353ae635, 0x63a31c6aac386a8, 0x33463c31c668328, 0x6a89406ae93466a, 0x31461a02a5fe012, 0x64031e63031d624, 0x66c328]) 24 (i - 1902)) else (unpack (packDigits [0x33567232a67c329, 0x68c3416b2336654, 0x6356ae62969a620, 0x6b6c386b492c6a8, 0x314600012670328, 0x64231e63231d626, 0x3416ba332658329, 0x6aa62969c620692, 0x33461c0346bc635, 0xb00106b4934676, 0x2a28001e1d001c, 0x6c231e5020343de, 0x126340]) 24 (i - 1933)))))))) else (if Nat.blt i 2946 then (if Nat.blt i 2455 then (if Nat.blt i 2209 then (if Nat.blt i 2086 then (if Nat.blt i 2025 then (if Nat.blt i 1994 then (unpack (packDigits [0x6296d06206cc342, 0x6e06356da62a6d4, 0x64d6e46422d0641, 0x6f09356ec92c6ea, 0xc4c6f2c423ec941, 0x282010702f446f4, 0x3345040340b201c, 0x1206406c834c6c4, 0x280b40106cac4c, 0x6c6940116334284, 0x101183280b6010, 0x11e3345060280b8]) 24 (i - 1964)) else (unpack (packDigits [0x1c2860106c6940, 0x1226346c63400ba, 0x94c5080281dc010, 0xbe0101de0106ce, 0x94c12833450a028, 0x12a3280c00106d2, 0x34050c0340c2010, 0x6d8c4c6d663412c, 0x1012e3340c4010, 0xc80101303340c6, 0x34050e0341e4028, 0x6dec4c6dc634132, 0xca010]) 24 (i - 1994))) else (if Nat.blt i 2055 then (unpack (packDigits [0x280cc010134334, 0xce0101363341e6, 0x31c28e03428801c, 0x6d66281383406c4, 0x106e2c4c2b8640, 0x6c631c28a01c0d0, 0x102ba63413a334, 0x6e69345120280d2, 0x100d40106e894c, 0x28c01c0d80100d6, 0x3406c831c514034, 0x6e2c4c2ca64013c]) 24 (i - 2025)) else (unpack (packDigits [0x281ee01c0da010, 0x6ee94c13e334516, 0x3281f001c0dc010, 0x1f201c0de010140, 0x6281423403e0034, 0x1f401c0e40106dc, 0x1c0e60106e6634, 0x3e202a29001e1f6, 0x3361443346ca31e, 0x6d86296d26206ce, 0x6362d26356de62a, 0x6ee92c6e26416e8, 0x3ee935]) 24 (i - 2055)))) else (if Nat.blt i 2147 then (if Nat.blt i 2116 then (unpack (packDigits [0xc3e6f8c386f6942, 0xe8010700f446fa, 0x101463281f801c, 0x6fc3341fa01c0ea, 0x280ec01c6fe634, 0xee0101486401fc, 0xc4c51c0341fe01c, 0x51e0340f00106f8, 0x34e70e34070631e, 0x72a629728620726, 0x64173663573062a, 0x73c92c2d464d73a]) 24 (i - 2086)) else (unpack (packDigits [0xc4c74294173e935, 0x520034748c4e5b2, 0x64029c34c708334, 0x70a33455ac4c70c, 0x2829863429a940, 0x29e34070a328522, 0x314524028558940, 0x71631e71231d710, 0x34170c33571a329, 0x71e62971c6202b2, 0x94257e940720636, 0x52601c724c38722, 0x560640]) 24 (i - 2116))) else (if Nat.blt i 2178 then (unpack (packDigits [0x940714328528028, 0x71832852a028564, 0x33471431c568940, 0x52e01c2b094070a, 0x1c71831c570640, 0x534028574640530, 0x10536028580940, 0x7103345380280f4, 0x340f601058894c, 0x72c63471234053a, 0x10590c4c72e640, 0xfa0107143340f8, 0x53c028]) 24 (i - 2147)) else (unpack (packDigits [0x340fc01058e940, 0x73263471634053e, 0x10598c4c734640, 0x1000107183340fe, 0x10596940540028, 0x71a34070831c102, 0xc4c73864072c628, 0x70a3341040102ce, 0x341060102c2940, 0x72e62870c340546, 0xc4c2c464c738634, 0x5480281080105a2, 0x71c334]) 24 (i - 2178))))) else (if Nat.blt i 2332 then (if Nat.blt i 2270 then (if Nat.blt i 2239 then (unpack (packDigits [0x34010a0105a894c, 0x74094073262871e, 0x3410e01010c010, 0x74093473462854a, 0x34744f485acc4c, 0x4e80287466404e6, 0x8722334110010, 0x11201d292011004, 0x353f40342da02a, 0x6c20415b8040550, 0x33474c32a70604d, 0x7e46207b434c75c]) 24 (i - 2209)) else (unpack (packDigits [0x6417f26407e8629, 0x81c92c81a64d816, 0xc4c824941820935, 0x3f60342dc01c828, 0x63474e3405ba040, 0x75ac4c756640754, 0x9407503282de010, 0x2e20282e0010752, 0x287503345bc034, 0x7589402e40343f8, 0x6347523342e601c, 0x114011006008758, 0x2e801e]) 24 (i - 2239))) else (if Nat.blt i 2301 then (unpack (packDigits [0x3429402975e026, 0x7080416c40355be, 0x33477431d770314, 0x7a034179c33577e, 0x9357a66357a2620, 0x7b29417ac9407aa, 0x33476803476001c, 0x76202876e94076a, 0x1c764328766634, 0x76c634762010764, 0x32876601c764010, 0x7726405c002876c, 0x5c2034]) 24 (i - 2270)) else (unpack (packDigits [0x94077a340776334, 0x5c402877863477c, 0x12008008778328, 0x29601d76a01a2ea, 0x35116029780026, 0x78c63478831470a, 0x1079892c796635, 0x784328786634782, 0x878a334784010, 0x78601a2ec01200a, 0x2976c02611801d, 0x78e62078a314298, 0x79292c]) 24 (i - 2301)))) else (if Nat.blt i 2393 then (if Nat.blt i 2362 then (unpack (packDigits [0x1879401079001c, 0x78e63479a02876c, 0x94077631c790328, 0x5c803477831c79e, 0x3285ca02877a31c, 0x78a31c7a4640788, 0x87a89402ee034, 0x2f001e11a011014, 0x3576e0326c6029, 0x77c31d77231429a, 0x62079e32978c328, 0x7aec387a86297a4]) 24 (i - 2332)) else (unpack (packDigits [0x3287926347b0010, 0x5ce03476e024794, 0x1101a008796334, 0x3fa0282f201e11c, 0x355d6034552029, 0x7b631429c0416c8, 0x3357bc3347b831d, 0x7d66297d46207d2, 0x9407dc6427da635, 0x7e2f447e09427ac, 0x6405d80283fc01c, 0x5da0343fe028772, 0x7ba334]) 24 (i - 2362))) else (if Nat.blt i 2424 then (unpack (packDigits [0x63440001c77c940, 0x2f401201c008778, 0x297be02655401d, 0x7c231429e03511e, 0x6347c63367c431d, 0x7cc92c7ca63678c, 0x6347c00107d0c38, 0x78a334784328786, 0x287c83287c8328, 0x79032878e6347ce, 0x9407ba31c406028, 0x5dc02840801c79e, 0x7c2328]) 24 (i - 2393)) else (unpack (packDigits [0x342f60287a4640, 0x7d86347c43345de, 0x6282f803440a028, 0x40c01c7a89407d8, 0x6347c63285e0028, 0x7c831c5e201c7de, 0x6347ca3285e6028, 0x5ee0404120347de, 0x344140287d0640, 0x7b634c7703285f0, 0x347723407e694c, 0x7743345f2040416, 0x7b834c]) 24 (i - 2424)))))) else (if Nat.blt i 2700 then (if Nat.blt i 2577 then (if Nat.blt i 2516 then (if Nat.blt i 2485 then (unpack (packDigits [0xc4c7ee64c7ea640, 0x7763284180287f0, 0x3347ec9407ba340, 0x5f403441a028778, 0x63477c34077a328, 0x2a00110200087ec, 0x325560292fa01e, 0x70c0411200357f4, 0x34077e32874e31e, 0x8006297fc6207bc, 0x1c812c38802940, 0x7be3407803287f6]) 24 (i - 2455)) else (unpack (packDigits [0x3478201c7fa940, 0x7840287f86347c0, 0x31c7863347f801c, 0x7fe6407c2340788, 0x34075031c78a334, 0x2a20110220087c4, 0x297fa0262fc01e, 0x804036558035122, 0x33678c33475231e, 0x80a6367fe620806, 0x328810c3880c92c, 0x80e028808328808, 0x78e334]) 24 (i - 2485))) else (if Nat.blt i 2546 then (unpack (packDigits [0x328814034790028, 0x80c9407cc340798, 0x6347ce03479a01c, 0x79c33442003480e, 0xc4c7ea6287d234c, 0x7ec62879e340818, 0x3345f8040422034, 0x4240287ee6287a0, 0x34c7a23285fa034, 0x81e94c7fc6347d4, 0x347fe6287a4340, 0x7543285fc0402fe]) 24 (i - 2516)) else (unpack (packDigits [0x9408006407d634c, 0x4260347d8340822, 0x334756328302040, 0x8229347da34c7a6, 0x340758328826c4c, 0x2a40110280087a8, 0x3530402a12401d, 0x82a04255a0416ca, 0x3427ac34075a32a, 0x7f06297e662082c, 0x92c818635802634, 0x83094282693581e, 0x832f44]) 24 (i - 2546)))) else (if Nat.blt i 2638 then (if Nat.blt i 2607 then (unpack (packDigits [0x634806328804328, 0x82e33480831c82e, 0x881094080a628, 0x2a601321401102a, 0x293e401f30601e, 0x83603612603555c, 0x31470e041864037, 0x89c31e88031d868, 0x3358ca3298bc31f, 0x8fc3418f03377f2, 0x62991e62190e620, 0x94e63792a636924]) 24 (i - 2577)) else (unpack (packDigits [0xc39996c38956940, 0x83c01183800899a, 0x4184801d842012, 0x85431d85031484e, 0x64033833585632a, 0x83a34086292c85a, 0x1c84064083e01c, 0x83e010846640844, 0x64084c64084a630, 0x84401085234084c, 0x1183a008858340, 0x84c035846012840, 0x852314]) 24 (i - 2607))) else (if Nat.blt i 2669 then (unpack (packDigits [0x33633a32985831e, 0x860c3885e62085c, 0x886694c85e640, 0x55e01d30801202c, 0x4183802a128029, 0x86e31d86a314710, 0x92c87464087032a, 0x87234086c34087e, 0x1d30a01202e008, 0x56003583a01e12a, 0x31e86c314876036, 0x87a620878336872, 0x87cc38]) 24 (i - 2638)) else (unpack (packDigits [0x1a03000887a640, 0x12c035562029882, 0x32871204183c036, 0x89ac3889294088a, 0x940886328884028, 0x88600e032008888, 0x2a12e02988c01a, 0x88e63571403583e, 0x1a03400889092c, 0x84002a130029888, 0x92c894036564035, 0x890328898c38896, 0x896940]) 24 (i - 2669))))) else (if Nat.blt i 2823 then (if Nat.blt i 2761 then (if Nat.blt i 2730 then (unpack (packDigits [0x1a316012036008, 0x56602921a01d89e, 0x41842036132035, 0x8aa3288a6314716, 0xc388b29408b0329, 0x8a23288a00288ba, 0x88a86408a4940, 0x8ac01e8a200e038, 0x3584402a134029, 0x3180108ae92c718, 0x1a31a01203e008, 0x13602921c01d8a4]) 24 (i - 2700)) else (unpack (packDigits [0x3656803584602a, 0x8b692c8a83148b4, 0x9408ae3288b8c38, 0x8be33430c01c8b6, 0x6348c234c74e340, 0x30e0108c8c4c8c6, 0x103100108c0940, 0x8c09408c4328312, 0x1c8c4340750334, 0x8c0340752334314, 0x1e2a8011040008, 0x2ae0298cc026322, 0x138035]) 24 (i - 2730))) else (if Nat.blt i 2792 then (unpack (packDigits [0x31c71a041848036, 0x77e3348be31e88a, 0x6368dc6208d4336, 0x8ec9418e49408e0, 0x31c8ce01c8eec38, 0x8d294076a33488c, 0x1c8d0634762028, 0x76c3288d001c764, 0x3348da6408d6328, 0x7883288d831c8d8, 0x32878a31c8de640, 0x8d831c8e26408d6, 0x42008]) 24 (i - 2761)) else (unpack (packDigits [0x2932401e2aa011, 0x8d203284c02a13a, 0x3288c031e2b0035, 0x8de6208da32a78c, 0xc388e692c8e262a, 0x7926348ea0108e8, 0x31c8d2024794328, 0x89031c79633488e, 0x34c8d43288e6940, 0x8fa94c8f66348f2, 0x3348da6408f4328, 0x8f43408d631c8d8, 0x8f8640]) 24 (i - 2792)))) else (if Nat.blt i 2884 then (if Nat.blt i 2853 then (unpack (packDigits [0x6288da3408d8334, 0x2ac0110480088f8, 0x3556c02932601e, 0x2b204184e03613c, 0x3367bc3348c231e, 0x9006298fe6208f2, 0x940904642902636, 0x90ac389089428e4, 0x6407c232890cf44, 0x7c43348c431c8de, 0x3288e26408f4328, 0x7c831c9066347c6]) 24 (i - 2823)) else (unpack (packDigits [0x9409066347ca328, 0x4a0087d06408e6, 0x2956e01d224011, 0x91003285002a13e, 0x31d86a31471c041, 0x8fe3417fc3298dc, 0x64091c92c914640, 0x22601104c008912, 0x2685201e14001d, 0x916036570035912, 0x3357fe31d86c314, 0x91ac389186208de, 0x918640]) 24 (i - 2853))) else (if Nat.blt i 2915 then (unpack (packDigits [0x6288a631c32801c, 0x32a01c92294c920, 0x1104e0088a831c, 0x3e602932c01e228, 0x3614203592602a, 0x86e31471e041854, 0x31e8c631d8aa31c, 0x9003418003358b0, 0x10928c38920620, 0x500088ae31c8ac, 0x2a57201d22a011, 0x72004192c036856, 0x870314]) 24 (i - 2884)) else (unpack (packDigits [0x3418f63298e031d, 0x94492c930640902, 0x892e340948c38, 0x85801e22c011052, 0x3657403592e02a, 0x8f831d872314932, 0x92c9346208e2335, 0x93e93693a931936, 0x328938934940c38, 0x94663494233093c, 0x64094a634934640, 0x93893494cc40936, 0x938634]) 24 (i - 2915))))))) else (if Nat.blt i 3437 then (if Nat.blt i 3191 then (if Nat.blt i 3068 then (if Nat.blt i 3007 then (if Nat.blt i 2976 then (unpack (packDigits [0x94c33804032e01c, 0x33a03433001c950, 0x8954334952c3c, 0x2b401322e011054, 0x293e801f33c01e, 0x86602b85a02a144, 0x3795803657e035, 0x89231d874314960, 0x3298c831f8b231e, 0x8e43358fa32b802, 0x621914620962337, 0x95062b93062a922]) 24 (i - 2946)) else (unpack (packDigits [0x92c978637966636, 0x98493398292d97e, 0xc39992c38990937, 0x894011876008994, 0x31480401d8b4012, 0x95a32a93231e916, 0x92c95c620340335, 0x96463480632895e, 0x1105600880831c, 0x85c01e14601d230, 0x31496803695a02a, 0x96432980a31d878, 0x96a620]) 24 (i - 2976))) else (if Nat.blt i 3037 then (unpack (packDigits [0x92c93e63596e632, 0x96c630974c38972, 0x1c97632897031c, 0x97a93c34004033e, 0x1105800897c328, 0x58003534201e232, 0x31d87a31495c036, 0x8e63358b631e896, 0xc3896a636918620, 0x93462885e028980, 0x628988328986028, 0x98a63498ec4098c]) 24 (i - 3007)) else (unpack (packDigits [0x93093e64098a328, 0x23401d05a00898e, 0x3614803534402a, 0x89862987c620860, 0x92c8106358b862a, 0x980c3894093691a, 0x897294095e040, 0x34601e23601105c, 0x314724041584029, 0x8ba31e89a31d87e, 0x62090a3418ee329, 0x99893692862991c, 0x97e940]) 24 (i - 3037)))) else (if Nat.blt i 3129 then (if Nat.blt i 3098 then (unpack (packDigits [0x940944634862034, 0x94662898294c99c, 0x1e15001105e008, 0x58602942e028348, 0x4d6d003561e034, 0x9a0620868334728, 0x94c9a86359a4629, 0x62002843001c9ac, 0x31c9a264c86a328, 0x62203434a02886c, 0x289a663486e334, 0x9a662834c034432]) 24 (i - 3068)) else (unpack (packDigits [0x110600089aa94c, 0x6d202934e01e152, 0x3289ae042588041, 0x9aa6299a2620874, 0x1c9b2f449b0642, 0x87c63487831c876, 0x26154011062008, 0x58a03543a0349b6, 0x4d6d4041628040, 0x9ca63488034072a, 0x349e8c4c9d4640, 0x8823409bc0409b8, 0x9c2634]) 24 (i - 3098))) else (if Nat.blt i 3160 then (unpack (packDigits [0x349c8c4c9c4640, 0x9be3289ba334884, 0x3349be0349c0940, 0x9c69409ba028886, 0x6348883349c0034, 0x1560110640089c6, 0x349cc0269c201a, 0x72c0416d603562a, 0x9419d093588a334, 0x88c3349ce0349d2, 0x888e33462c034, 0x9c401a158011066, 0x43c028]) 24 (i - 3129)) else (unpack (packDigits [0x419d603258c029, 0x9e09369dc33672e, 0x9409d80289e2940, 0x9de64043e01c9da, 0x1a15a011068008, 0x58e0359da0269c6, 0xc389de32a9e4036, 0x15c01106a0089e6, 0x416d80359c8026, 0x8923349ea042590, 0x289ecf449e2634, 0x8986409e4328894, 0x9e6940]) 24 (i - 3160))))) else (if Nat.blt i 3314 then (if Nat.blt i 3252 then (if Nat.blt i 3221 then (unpack (packDigits [0x1e15e01106c008, 0x23c0299f002636a, 0x4059203544a034, 0x73004d6da041634, 0x634a0462089c340, 0xa14640a10635a08, 0x34a28c4ca24641, 0x89e3409f60409f2, 0xc4c9fe6409fc634, 0x9f43348a0034a02, 0x349fa9409f8328, 0x9f40288a23349f8]) 24 (i - 3191)) else (unpack (packDigits [0x3349fa034a00940, 0x44c028a006348a4, 0x94c8a6334636034, 0x6e0088a8328a06, 0x2a9fc01a160011, 0x6dc035638034a0a, 0x9358aa334732041, 0xa0c6348ac034a0e, 0x34a0c02863a934, 0x37603436c01c63a, 0x6408b034063e040, 0x36e034372028a12, 0x70008]) 24 (i - 3221))) else (if Nat.blt i 3283 then (unpack (packDigits [0x289fe01a162011, 0xa1603659402944e, 0x940a1c936734041, 0x452634a18628a1e, 0x34a18028a1a640, 0x164011072008452, 0x35a1a02aa0001a, 0xa22c38a20036596, 0x4045603437001c, 0xa26c4ca12634378, 0x1107800837401c, 0xa0202637a01e166, 0x23e029]) 24 (i - 3252)) else (unpack (packDigits [0x425980416de035, 0xa066208b2334a2a, 0xf44a26635a1e634, 0xa203288b4028a2c, 0x28a229408b8640, 0x64404c45e040350, 0x6408bc34c74c31c, 0xa3e658a3864ca30, 0xf58a4694ca44940, 0x64604035201ca4a, 0xc4ca326408be340, 0xa34940354034a36, 0x35601c]) 24 (i - 3283)))) else (if Nat.blt i 3375 then (if Nat.blt i 3344 then (unpack (packDigits [0x1ca346348c0334, 0x74e340460034358, 0x28a3cc4ca3a634, 0x35c01c75033435a, 0x3435e01c752334, 0x8c2340648040462, 0xc4ca42640a40634, 0x64a034360028a36, 0x344640288c4334, 0x364034a34940362, 0x34075431c64c040, 0xa4064ca3a6408c6]) 24 (i - 3314)) else (unpack (packDigits [0x31c366040466034, 0xa4264ca32634756, 0x64075831ca48c4c, 0x75a31c368028a34, 0x64ca3c6408c8340, 0x7a008a48940a36, 0x2a2b601d168011, 0x2cc035a4e032386, 0x4d6e004164e040, 0x8ca34075c31c736, 0x640a3062a9ca628, 0xa7e941a7a92ca60, 0xa82c41]) 24 (i - 3344))) else (if Nat.blt i 3406 then (unpack (packDigits [0x28a8ac4da84c4c, 0x75e31ca58040a50, 0x6409cc6288cc340, 0x760010a5ec4ca5a, 0x940a523348ce034, 0xa54634762028a56, 0x2876601076401c, 0x768010a543288d0, 0x334a5201c9ce31c, 0xa5401ca5c94076a, 0x31ca5602876c328, 0xa5c6348d233476e, 0x7c008]) 24 (i - 3375)) else (unpack (packDigits [0x2638801e16a011, 0xa620322c0029a5a, 0x3347380412b8035, 0xa6e620a6a33677e, 0x1ca78941a72940, 0xa68940780334a64, 0x1ca66634782028, 0x786328a6601c784, 0x18a6c640780024, 0xa70640788328786, 0x1107e00878a31c, 0xa6802638a01e16c, 0x2ba029]) 24 (i - 3406)))))) else (if Nat.blt i 3683 then (if Nat.blt i 3560 then (if Nat.blt i 3498 then (if Nat.blt i 3467 then (unpack (packDigits [0x3282c2035a5c032, 0xa70620a6c32a78c, 0x634a76010a74c38, 0xa5c024794328792, 0x31c652034796334, 0xa6e6348dc3347a2, 0x3287a431ca7c94c, 0x38c040a706288de, 0xc4ca326287a631c, 0xa346287a831ca80, 0x89d06287aa31c, 0x2bc01d16e011088]) 24 (i - 3437)) else (unpack (packDigits [0x3e6e203538e02a, 0x7ac31c2ce041a5e, 0x634a3662a8e4334, 0xa80935a7c92ca72, 0x628a88010a86f44, 0xa749408e86407ae, 0x6348ea3347b031c, 0x656040a5e030a76, 0x6288ec3407b231c, 0x8e008a786409d2, 0x2a2be01d170011, 0x59e03549e034390, 0xa8e03e]) 24 (i - 3467))) else (if Nat.blt i 3529 then (unpack (packDigits [0x34073a04d2d0041, 0x9d4628a9e3427f2, 0x64ca60634a3862a, 0xabc935ab892caa4, 0x28ac0c4cabec42, 0x7f4340a96034a90, 0x64ca626349d6628, 0x7f6034a9cc4ca9a, 0x940a92340a64328, 0xa666347c0028a94, 0x31ca663347f8028, 0xa9201ca983409d8, 0xa98028]) 24 (i - 3498)) else (unpack (packDigits [0x28a689407be334, 0x9da6287fa334a94, 0x304a0028a68640, 0xa6a3289dc31c7f4, 0x1caa294caa034c, 0xa6c6407be0244a2, 0x3409de31c7fa024, 0x172011090008a6c, 0x294a402839201e, 0x2ca035a9a0325a0, 0x3367bc3342c4041, 0xaaa620aa6342aa0, 0xaac629]) 24 (i - 3529)))) else (if Nat.blt i 3621 then (if Nat.blt i 3590 then (unpack (packDigits [0x940ab2936aae642, 0xab6f44ab4942a72, 0x10aa83344a601c, 0x7c23284aa01c4a8, 0x334394028a70640, 0x7c63284ac01c7c4, 0x31cab0634aa8334, 0xab06347ca3287c8, 0x287d06404b0034, 0xa6e6287fc3344b2, 0x328aba94caaa64c, 0x396034a706407fe]) 24 (i - 3560)) else (unpack (packDigits [0x64ca3a628800340, 0xab264c9e0628aac, 0x1d174011094008, 0xa9c03239802a2c6, 0x425a20412d2035, 0xaa2336802334ac2, 0x640a3c62a9e2628, 0xaba92cac6642a72, 0x28accf44aca942, 0xac493c9e431c804, 0x31cac8634806328, 0xac863480a328808, 0x810640]) 24 (i - 3590))) else (if Nat.blt i 3652 then (unpack (packDigits [0x1109a0089e6934, 0x39a02a2c801d176, 0x405a40354b8034, 0x2d404d6ea04167e, 0x34e8fc3407b431c, 0xaa4640a3e62aad0, 0x941ad6935ad492c, 0xa84c4cadc94eada, 0x28ae3250ae0c4e, 0xaa63346800344ba, 0x284bc01cad2640, 0x4be028aa8328682, 0x684034]) 24 (i - 3621)) else (unpack (packDigits [0x6348fe3347d431c, 0x39c034a7c94caaa, 0x3407d631c686040, 0xaac640a40628900, 0x347d831cad8940, 0x7da31c39e0404c0, 0xc4cad8934a42628, 0x6880344c2028a80, 0x3409043347dc31c, 0xade940aae634ad2, 0x3287de31c68a028, 0x68e034ab0628906, 0x7e031c]) 24 (i - 3652))))) else (if Nat.blt i 3806 then (if Nat.blt i 3744 then (if Nat.blt i 3713 then (unpack (packDigits [0x940ab4634908334, 0x69604c4c8040ade, 0x94c90c64c7e2628, 0x17801109c008ab6, 0x294ca02825001d, 0x6ec0356980345a6, 0x31e73c04dae603e, 0x9a062090e33481c, 0x64dab8635a7a629, 0x4d0028aea94cad4, 0x94c91033469e034, 0x9e008912328ae8]) 24 (i - 3683)) else (unpack (packDigits [0x2925201d17a011, 0x5a8041ae80326ee, 0x32881e31eaec042, 0xaba6299a2620914, 0x1caeef44a7c641, 0x3a202891a634916, 0x3406a00404d4034, 0xaf2934a0462891e, 0x28af8c58af4940, 0x9203346a20343a4, 0x94c3a60344d6028, 0x9223343a8028af6, 0xa06628]) 24 (i - 3713))) else (if Nat.blt i 3775 then (unpack (packDigits [0x110a0008af6934, 0x3aa02a25401d17c, 0x363ea0353ba034, 0x6f00416a4040afc, 0x34082031e73e04d, 0xa086289a4620924, 0x641a1062aa44629, 0xaf292cad664dabc, 0xc41b06941b02940, 0xa0a31c926040b08, 0xc40b00940afe640, 0xa2008a0c31c6a6, 0x182011]) 24 (i - 3744)) else (unpack (packDigits [0x36afe02a25601d, 0x82231e740041b04, 0x28ad86419a6620, 0x3ae0403b20343ac, 0x40b00034a12628, 0xa4008a0e6286a6, 0x2a25801d184011, 0x5aa0354de0343b0, 0x423ec0413c4040, 0x82431e74204db0c, 0x629a146289a8620, 0xa7e635a2462aa46, 0xada64d]) 24 (i - 3775)))) else (if Nat.blt i 3867 then (if Nat.blt i 3836 then (unpack (packDigits [0x935b02934af492c, 0xb14c4cb12c42b06, 0x934b04628a1631c, 0xb1094c4e2940b0e, 0x34a1a31ca1831c, 0xa1c6284e2040b0e, 0x1d1860110a6008, 0x3ee0353b402a25a, 0x425ac041b10036, 0x9aa62082631eb16, 0x62aa48629a1e628, 0xaf692ca80641a26]) 24 (i - 3806)) else (unpack (packDigits [0x934a2031cb18f44, 0x1880110a8008a22, 0x2a2d601f25c01d, 0x6f40353f002b3ce, 0x43b1c0425b2041, 0x95633482831eb22, 0x62a9e86299ac620, 0xac0635a4a62ba28, 0x92cb24643a84641, 0xb14935af892daea, 0xf44b36943b28942, 0x82a012b3cf45b38, 0x958028]) 24 (i - 3836))) else (if Nat.blt i 3898 then (unpack (packDigits [0x31e9ea31d9ae314, 0xaec620ac2329a2a, 0x641b1e636b16629, 0x95a01cb20c383d2, 0x31c96033495e334, 0xac663496233482c, 0x32882e31cb26940, 0xaa008ac8628964, 0x2925e01d18a011, 0xb2a042b1e0366f6, 0x62096632883031e, 0xb26635aca6299b0, 0xb2cc38]) 24 (i - 3867)) else (unpack (packDigits [0x33496801cb30f44, 0xb3231c972634b2e, 0x328974634b34334, 0x3d0028976328976, 0x89783343d204c, 0x26002918c01d0ac, 0x3417000413d4036, 0x99264083262ab3a, 0x9369ec9359b292c, 0xaeec38acc941a2c, 0x340b2004cb18c41, 0xb2cc4c994640b3e, 0xb2e940]) 24 (i - 3898))))))))) 5 13 6
def m33554431root := rootAt 33554431 9604194 m33554431stock 9 1440 m33554431bounds m33554431forest m33554431links
def m33554431node := nodeAt 33554431 9604194 m33554431stock 9 1440 m33554431bounds m33554431forest m33554431links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_0 : treeBlock 0 256 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_256 : treeBlock 256 256 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_512 : treeBlock 512 256 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_768 : treeBlock 768 256 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots : treeBlock 0 1024 m33554431root = true := (@treeBlock_merge 0 512 512 m33554431root (@treeBlock_merge 0 256 256 m33554431root m33554431roots_0 m33554431roots_256) (@treeBlock_merge 512 256 256 m33554431root m33554431roots_512 m33554431roots_768))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_0 : treeBlock 0 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_11 : treeBlock 11 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_22 : treeBlock 22 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_33 : treeBlock 33 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_45 : treeBlock 45 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_56 : treeBlock 56 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_67 : treeBlock 67 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_78 : treeBlock 78 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_90 : treeBlock 90 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_101 : treeBlock 101 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_112 : treeBlock 112 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_123 : treeBlock 123 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_135 : treeBlock 135 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_146 : treeBlock 146 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_157 : treeBlock 157 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_168 : treeBlock 168 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_180 : treeBlock 180 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_191 : treeBlock 191 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_202 : treeBlock 202 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_213 : treeBlock 213 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_225 : treeBlock 225 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_236 : treeBlock 236 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_247 : treeBlock 247 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_258 : treeBlock 258 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_270 : treeBlock 270 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_281 : treeBlock 281 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_292 : treeBlock 292 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_303 : treeBlock 303 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_315 : treeBlock 315 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_326 : treeBlock 326 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_337 : treeBlock 337 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_348 : treeBlock 348 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_360 : treeBlock 360 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_371 : treeBlock 371 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_382 : treeBlock 382 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_393 : treeBlock 393 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_405 : treeBlock 405 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_416 : treeBlock 416 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_427 : treeBlock 427 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_438 : treeBlock 438 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_450 : treeBlock 450 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_461 : treeBlock 461 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_472 : treeBlock 472 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_483 : treeBlock 483 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_495 : treeBlock 495 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_506 : treeBlock 506 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_517 : treeBlock 517 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_528 : treeBlock 528 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_540 : treeBlock 540 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_551 : treeBlock 551 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_562 : treeBlock 562 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_573 : treeBlock 573 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_585 : treeBlock 585 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_596 : treeBlock 596 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_607 : treeBlock 607 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_618 : treeBlock 618 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_630 : treeBlock 630 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_641 : treeBlock 641 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_652 : treeBlock 652 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_663 : treeBlock 663 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_675 : treeBlock 675 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_686 : treeBlock 686 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_697 : treeBlock 697 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_708 : treeBlock 708 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_720 : treeBlock 720 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_731 : treeBlock 731 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_742 : treeBlock 742 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_753 : treeBlock 753 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_765 : treeBlock 765 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_776 : treeBlock 776 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_787 : treeBlock 787 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_798 : treeBlock 798 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_810 : treeBlock 810 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_821 : treeBlock 821 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_832 : treeBlock 832 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_843 : treeBlock 843 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_855 : treeBlock 855 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_866 : treeBlock 866 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_877 : treeBlock 877 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_888 : treeBlock 888 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_900 : treeBlock 900 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_911 : treeBlock 911 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_922 : treeBlock 922 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_933 : treeBlock 933 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_945 : treeBlock 945 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_956 : treeBlock 956 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_967 : treeBlock 967 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_978 : treeBlock 978 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_990 : treeBlock 990 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1001 : treeBlock 1001 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1012 : treeBlock 1012 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1023 : treeBlock 1023 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1035 : treeBlock 1035 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1046 : treeBlock 1046 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1057 : treeBlock 1057 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1068 : treeBlock 1068 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1080 : treeBlock 1080 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1091 : treeBlock 1091 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1102 : treeBlock 1102 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1113 : treeBlock 1113 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1125 : treeBlock 1125 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1136 : treeBlock 1136 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1147 : treeBlock 1147 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1158 : treeBlock 1158 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1170 : treeBlock 1170 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1181 : treeBlock 1181 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1192 : treeBlock 1192 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1203 : treeBlock 1203 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1215 : treeBlock 1215 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1226 : treeBlock 1226 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1237 : treeBlock 1237 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1248 : treeBlock 1248 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1260 : treeBlock 1260 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1271 : treeBlock 1271 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1282 : treeBlock 1282 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1293 : treeBlock 1293 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1305 : treeBlock 1305 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1316 : treeBlock 1316 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1327 : treeBlock 1327 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1338 : treeBlock 1338 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1350 : treeBlock 1350 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1361 : treeBlock 1361 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1372 : treeBlock 1372 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1383 : treeBlock 1383 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1395 : treeBlock 1395 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1406 : treeBlock 1406 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1417 : treeBlock 1417 11 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1428 : treeBlock 1428 12 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes : treeBlock 0 1440 m33554431node = true := (@treeBlock_merge 0 720 720 m33554431node (@treeBlock_merge 0 360 360 m33554431node (@treeBlock_merge 0 180 180 m33554431node (@treeBlock_merge 0 90 90 m33554431node (@treeBlock_merge 0 45 45 m33554431node (@treeBlock_merge 0 22 23 m33554431node (@treeBlock_merge 0 11 11 m33554431node m33554431nodes_0 m33554431nodes_11) (@treeBlock_merge 22 11 12 m33554431node m33554431nodes_22 m33554431nodes_33)) (@treeBlock_merge 45 22 23 m33554431node (@treeBlock_merge 45 11 11 m33554431node m33554431nodes_45 m33554431nodes_56) (@treeBlock_merge 67 11 12 m33554431node m33554431nodes_67 m33554431nodes_78))) (@treeBlock_merge 90 45 45 m33554431node (@treeBlock_merge 90 22 23 m33554431node (@treeBlock_merge 90 11 11 m33554431node m33554431nodes_90 m33554431nodes_101) (@treeBlock_merge 112 11 12 m33554431node m33554431nodes_112 m33554431nodes_123)) (@treeBlock_merge 135 22 23 m33554431node (@treeBlock_merge 135 11 11 m33554431node m33554431nodes_135 m33554431nodes_146) (@treeBlock_merge 157 11 12 m33554431node m33554431nodes_157 m33554431nodes_168)))) (@treeBlock_merge 180 90 90 m33554431node (@treeBlock_merge 180 45 45 m33554431node (@treeBlock_merge 180 22 23 m33554431node (@treeBlock_merge 180 11 11 m33554431node m33554431nodes_180 m33554431nodes_191) (@treeBlock_merge 202 11 12 m33554431node m33554431nodes_202 m33554431nodes_213)) (@treeBlock_merge 225 22 23 m33554431node (@treeBlock_merge 225 11 11 m33554431node m33554431nodes_225 m33554431nodes_236) (@treeBlock_merge 247 11 12 m33554431node m33554431nodes_247 m33554431nodes_258))) (@treeBlock_merge 270 45 45 m33554431node (@treeBlock_merge 270 22 23 m33554431node (@treeBlock_merge 270 11 11 m33554431node m33554431nodes_270 m33554431nodes_281) (@treeBlock_merge 292 11 12 m33554431node m33554431nodes_292 m33554431nodes_303)) (@treeBlock_merge 315 22 23 m33554431node (@treeBlock_merge 315 11 11 m33554431node m33554431nodes_315 m33554431nodes_326) (@treeBlock_merge 337 11 12 m33554431node m33554431nodes_337 m33554431nodes_348))))) (@treeBlock_merge 360 180 180 m33554431node (@treeBlock_merge 360 90 90 m33554431node (@treeBlock_merge 360 45 45 m33554431node (@treeBlock_merge 360 22 23 m33554431node (@treeBlock_merge 360 11 11 m33554431node m33554431nodes_360 m33554431nodes_371) (@treeBlock_merge 382 11 12 m33554431node m33554431nodes_382 m33554431nodes_393)) (@treeBlock_merge 405 22 23 m33554431node (@treeBlock_merge 405 11 11 m33554431node m33554431nodes_405 m33554431nodes_416) (@treeBlock_merge 427 11 12 m33554431node m33554431nodes_427 m33554431nodes_438))) (@treeBlock_merge 450 45 45 m33554431node (@treeBlock_merge 450 22 23 m33554431node (@treeBlock_merge 450 11 11 m33554431node m33554431nodes_450 m33554431nodes_461) (@treeBlock_merge 472 11 12 m33554431node m33554431nodes_472 m33554431nodes_483)) (@treeBlock_merge 495 22 23 m33554431node (@treeBlock_merge 495 11 11 m33554431node m33554431nodes_495 m33554431nodes_506) (@treeBlock_merge 517 11 12 m33554431node m33554431nodes_517 m33554431nodes_528)))) (@treeBlock_merge 540 90 90 m33554431node (@treeBlock_merge 540 45 45 m33554431node (@treeBlock_merge 540 22 23 m33554431node (@treeBlock_merge 540 11 11 m33554431node m33554431nodes_540 m33554431nodes_551) (@treeBlock_merge 562 11 12 m33554431node m33554431nodes_562 m33554431nodes_573)) (@treeBlock_merge 585 22 23 m33554431node (@treeBlock_merge 585 11 11 m33554431node m33554431nodes_585 m33554431nodes_596) (@treeBlock_merge 607 11 12 m33554431node m33554431nodes_607 m33554431nodes_618))) (@treeBlock_merge 630 45 45 m33554431node (@treeBlock_merge 630 22 23 m33554431node (@treeBlock_merge 630 11 11 m33554431node m33554431nodes_630 m33554431nodes_641) (@treeBlock_merge 652 11 12 m33554431node m33554431nodes_652 m33554431nodes_663)) (@treeBlock_merge 675 22 23 m33554431node (@treeBlock_merge 675 11 11 m33554431node m33554431nodes_675 m33554431nodes_686) (@treeBlock_merge 697 11 12 m33554431node m33554431nodes_697 m33554431nodes_708)))))) (@treeBlock_merge 720 360 360 m33554431node (@treeBlock_merge 720 180 180 m33554431node (@treeBlock_merge 720 90 90 m33554431node (@treeBlock_merge 720 45 45 m33554431node (@treeBlock_merge 720 22 23 m33554431node (@treeBlock_merge 720 11 11 m33554431node m33554431nodes_720 m33554431nodes_731) (@treeBlock_merge 742 11 12 m33554431node m33554431nodes_742 m33554431nodes_753)) (@treeBlock_merge 765 22 23 m33554431node (@treeBlock_merge 765 11 11 m33554431node m33554431nodes_765 m33554431nodes_776) (@treeBlock_merge 787 11 12 m33554431node m33554431nodes_787 m33554431nodes_798))) (@treeBlock_merge 810 45 45 m33554431node (@treeBlock_merge 810 22 23 m33554431node (@treeBlock_merge 810 11 11 m33554431node m33554431nodes_810 m33554431nodes_821) (@treeBlock_merge 832 11 12 m33554431node m33554431nodes_832 m33554431nodes_843)) (@treeBlock_merge 855 22 23 m33554431node (@treeBlock_merge 855 11 11 m33554431node m33554431nodes_855 m33554431nodes_866) (@treeBlock_merge 877 11 12 m33554431node m33554431nodes_877 m33554431nodes_888)))) (@treeBlock_merge 900 90 90 m33554431node (@treeBlock_merge 900 45 45 m33554431node (@treeBlock_merge 900 22 23 m33554431node (@treeBlock_merge 900 11 11 m33554431node m33554431nodes_900 m33554431nodes_911) (@treeBlock_merge 922 11 12 m33554431node m33554431nodes_922 m33554431nodes_933)) (@treeBlock_merge 945 22 23 m33554431node (@treeBlock_merge 945 11 11 m33554431node m33554431nodes_945 m33554431nodes_956) (@treeBlock_merge 967 11 12 m33554431node m33554431nodes_967 m33554431nodes_978))) (@treeBlock_merge 990 45 45 m33554431node (@treeBlock_merge 990 22 23 m33554431node (@treeBlock_merge 990 11 11 m33554431node m33554431nodes_990 m33554431nodes_1001) (@treeBlock_merge 1012 11 12 m33554431node m33554431nodes_1012 m33554431nodes_1023)) (@treeBlock_merge 1035 22 23 m33554431node (@treeBlock_merge 1035 11 11 m33554431node m33554431nodes_1035 m33554431nodes_1046) (@treeBlock_merge 1057 11 12 m33554431node m33554431nodes_1057 m33554431nodes_1068))))) (@treeBlock_merge 1080 180 180 m33554431node (@treeBlock_merge 1080 90 90 m33554431node (@treeBlock_merge 1080 45 45 m33554431node (@treeBlock_merge 1080 22 23 m33554431node (@treeBlock_merge 1080 11 11 m33554431node m33554431nodes_1080 m33554431nodes_1091) (@treeBlock_merge 1102 11 12 m33554431node m33554431nodes_1102 m33554431nodes_1113)) (@treeBlock_merge 1125 22 23 m33554431node (@treeBlock_merge 1125 11 11 m33554431node m33554431nodes_1125 m33554431nodes_1136) (@treeBlock_merge 1147 11 12 m33554431node m33554431nodes_1147 m33554431nodes_1158))) (@treeBlock_merge 1170 45 45 m33554431node (@treeBlock_merge 1170 22 23 m33554431node (@treeBlock_merge 1170 11 11 m33554431node m33554431nodes_1170 m33554431nodes_1181) (@treeBlock_merge 1192 11 12 m33554431node m33554431nodes_1192 m33554431nodes_1203)) (@treeBlock_merge 1215 22 23 m33554431node (@treeBlock_merge 1215 11 11 m33554431node m33554431nodes_1215 m33554431nodes_1226) (@treeBlock_merge 1237 11 12 m33554431node m33554431nodes_1237 m33554431nodes_1248)))) (@treeBlock_merge 1260 90 90 m33554431node (@treeBlock_merge 1260 45 45 m33554431node (@treeBlock_merge 1260 22 23 m33554431node (@treeBlock_merge 1260 11 11 m33554431node m33554431nodes_1260 m33554431nodes_1271) (@treeBlock_merge 1282 11 12 m33554431node m33554431nodes_1282 m33554431nodes_1293)) (@treeBlock_merge 1305 22 23 m33554431node (@treeBlock_merge 1305 11 11 m33554431node m33554431nodes_1305 m33554431nodes_1316) (@treeBlock_merge 1327 11 12 m33554431node m33554431nodes_1327 m33554431nodes_1338))) (@treeBlock_merge 1350 45 45 m33554431node (@treeBlock_merge 1350 22 23 m33554431node (@treeBlock_merge 1350 11 11 m33554431node m33554431nodes_1350 m33554431nodes_1361) (@treeBlock_merge 1372 11 12 m33554431node m33554431nodes_1372 m33554431nodes_1383)) (@treeBlock_merge 1395 22 23 m33554431node (@treeBlock_merge 1395 11 11 m33554431node m33554431nodes_1395 m33554431nodes_1406) (@treeBlock_merge 1417 11 12 m33554431node m33554431nodes_1417 m33554431nodes_1428)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431lower : Lower 33554431 m33554431stock 9604194 10 :=
  checkedBound (bounds := m33554431bounds) (count := 1440) (fuel := 9) (forest := m33554431forest) (links := m33554431links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m28312443lower) m16220175lower) m15729135lower) m11895147lower) m7569639lower) m754423lower) m492015lower) m32472030lower) m1048575lower) m32538623lower) m33554400lower) m24895223lower) m29224827lower) m16236015lower) m33522687lower) m33553439lower) (by decide +kernel) m33554431roots m33554431nodes

end PEqualNP.Outside.V_meta_123593__k10

open PEqualNP.Outside.V_meta_123593__k10 in
theorem PEqualNP.Outside.V_meta_123593__k10 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9604194 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9604194 (5 * i.val + j.val)) C →
  10 ≤ C.size)) := by
  constructor
  ·
    refine ⟨{ gates := [
      ⟨.not, [0]⟩,
      ⟨.or, [3, 6]⟩,
      ⟨.or, [3, 4]⟩,
      ⟨.and, [5, 10]⟩,
      ⟨.and, [8, 4]⟩,
      ⟨.or, [13, 14]⟩,
      ⟨.not, [12]⟩,
      ⟨.or, [16, 7]⟩,
      ⟨.and, [11, 17]⟩,
      ⟨.or, [18, 15]⟩], output := 19 }, ?_, by decide, by decide, by decide +kernel⟩
    simp [PEqualNP.MetaComplexity.FanInTwo]
  ·
    intro C hfan _ hrep
    by_contra! hsmall
    let raw : List (BitVec 25) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000,
      0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
    let goal : BitVec 25 := 9604194
    have checked : Lower (fullMask 25) (raw.map BitVec.toNat) goal.toNat 10 := by
      apply promiseLowerStock (stock := m33554431stock) (by decide +kernel)
      exact m33554431lower
    exact promiseLower raw goal (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9604194 (5*i.val+j.val))
      (by decide +kernel) (by decide +kernel) checked (by decide : 9 < 10)
      ⟨C, hfan, (by omega), hrep⟩
