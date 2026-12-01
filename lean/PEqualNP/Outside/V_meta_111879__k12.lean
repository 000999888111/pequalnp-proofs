import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111879__k12_aux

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

def full : ℕ := 0xffffffffffffffffffffffffffffffffffff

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

def rowM : ℕ := 0x1001001001001001001001001001001001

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

theorem essentialWordsIn {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map witnessWord).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequired (List.all_eq_true.mp ok entry mem) sub live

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

def valueRetains (n fuel op : Nat) : Nat :=
  let cap := (fuel-1)+1
  if op == 2 then (if n > cap then 0 else if n == cap then 1 else 2)
  else (if n > cap then 1 else if n == cap then 3 else 4)

theorem valueRetainsOK {n fuel a b op keep : Nat}
    (hb : b < 64) (ho : op < 3) (hk : keep < 4) (hu : op = 2 → keep < 2)
    (h : dagTooWide n fuel (gateToken a b op keep) = false) :
    keep < valueRetains n fuel op := by
  obtain ⟨h1,h2,_,_⟩ := gateTokenFields (a := a) hb ho hk
  simp only [dagTooWide, h1, h2, decide_eq_false_iff_not] at h
  interval_cases op <;> interval_cases keep <;> simp [dagSizeFloor, valueRetains, show (0 : Nat).testBit 0 = false by decide, show (0 : Nat).testBit 1 = false by decide, show (1 : Nat).testBit 0 = true by decide, show (1 : Nat).testBit 1 = false by decide, show (2 : Nat).testBit 0 = false by decide, show (2 : Nat).testBit 1 = true by decide, show (3 : Nat).testBit 0 = true by decide, show (3 : Nat).testBit 1 = true by decide] at * <;> split_ifs <;> omega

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

theorem valueFresh {mask a b op keep x y out : Nat}
    {state child : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagDirectChild mask state a b op keep x y out = some child) :
    (out == 0 || out == mask || state.2.1.contains out) = false := by
  rcases state with ⟨f,ws,history⟩
  apply Bool.eq_false_iff.mpr
  intro bad
  change (out == 0 || out == mask || ws.contains out) = true at bad
  simp [dagDirectChild] at h
  simp [h.2.1.1.1,h.2.1.1.2,h.2.1.2] at bad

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
          let visit := fun a b op (_ : Nat) =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  if out == 0 || out == mask || state.2.1.contains out then true else
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 (valueRetains n state.1 op) (fun keep =>
                        let token := gateToken a b op keep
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
  · have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    simp only [valueFresh direct, Bool.false_eq_true, ite_false] at unary
    have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using valueRetainsOK (by omega) (by decide : 2 < 3) (by omega) (fun _ => hk) narrow)
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    simp only [valueFresh direct, Bool.false_eq_true, ite_false] at atOp
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using valueRetainsOK (by omega) (by omega) hk (by omega) narrow)
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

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

def valuePick {α : Type} : List α → Nat → List α
  | [], _ => []
  | h::t, b => if b % 2 == 1 then h :: valuePick t (b/2) else valuePick t (b/2)

theorem valuePickMem {α : Type} (xs : List α) (bits : Nat) {x : α} :
    x ∈ valuePick xs bits → x ∈ xs := by
  induction xs generalizing bits with
  | nil => simp [valuePick]
  | cons h t ih =>
    simp only [valuePick]
    split
    · intro hm
      rcases List.mem_cons.mp hm with he | ht
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons.mpr (Or.inr (ih _ ht))
    · intro hm
      exact List.mem_cons.mpr (Or.inr (ih _ hm))

theorem dagAllNodes {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : Nat → ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ i s, WordViable mask goal s → cut i s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (fun i => dagCheckNode mask goal chart (cut i) count
      (dagTrace mask stock fuel forest) moves links sample tags i) = true):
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
    change dagCheckNode mask goal chart (cut i) count states moves links sample tags i = true at checked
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
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound i _ cv))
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
    {choices : Nat → Nat} {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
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
    (nodeCheck : treeBlock 0 count (fun i => dagCheckNode mask goal chart (dagKnownCloses goal (valuePick bounds (choices i)))
      count (dagTrace mask stock fuel forest) moves links sample tags i) = true) :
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
  have pickOpen (i : Nat) (s : (Nat × List Nat × List (Nat × Nat × Nat)))
      (hv : WordViable mask goal s) : dagKnownCloses goal (valuePick bounds (choices i)) s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound (fun b hb => known b (valuePickMem _ _ hb))
      (fun b hb => submasks b (valuePickMem _ _ hb)) hv
  have finish := dagAllNodes maskBounds goalMask chartOK pickOpen autos nodeCheck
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

def dagValueLookup (ix entryAt : Nat → Nat) (sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := ix parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := entryAt mid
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

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xaa55aa55aa55aa55aa55aa55aa55aa55, 0), (0xaa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0x55005500550055005500550055005500, 7)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcccc3333cccc3333cccc3333cccc3333, 0), (0xcccc0000cccc0000cccc0000cccc, 14)], [(0x33330000333300003333000033330000, 14)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f, 0), (0xf0f0f0f0f0f0f0f0, 60)], [(0xf0f0f0f0f0f0f0f0000000000000000, 60)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffff0000000000000000ffffffff, 0), (0xffffffff00000000, 32)], [(0xffffffff0000000000000000, 32)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffff00000000ffffffff, 32)], [(0xffffffff00000000ffffffff00000000, 32)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffffffffffff, 64)], [(0xffffffffffffffff0000000000000000, 64)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5, 0), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0x50505050505050505050505050505050, 3)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcccccccc33333333cccccccc33333333, 0), (0xcccccccc00000000cccccccc, 30)], [(0x33333333000000003333333300000000, 30)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff00ff00ff0000ff00ff00ff00ff, 0), (0xff00ff00ff00ff00, 56)], [(0xff00ff00ff00ff0000000000000000, 56)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff00000000ffffffff00000000ffff, 0), (0xffff000000000000ffff0000, 16)], [(0xffff000000000000ffff00000000, 16)])
def moveStage10 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff00ff00ff00ff00ff00ff00ff, 8)], [(0xff00ff00ff00ff00ff00ff00ff00ff00, 8)])
def moveStage11 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff0000ffff0000ffff0000ffff, 16)], [(0xffff0000ffff0000ffff0000ffff0000, 16)])
def moveStage12 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff0000ffff0000ffff0000ffff0000ff, 0), (0xff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff0000, 8)])
def moveStage13 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff0000ffff00000000ffff0000ffff, 0), (0xffff0000ffff0000, 48)], [(0xffff0000ffff0000000000000000, 48)])
def moveStage14 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcccccccccccccccc3333333333333333, 0), (0xcccccccccccccccc, 62)], [(0x33333333333333330000000000000000, 62)])
def moveStage15 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0f, 0), (0xf0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f000000000f0f0f0f00000000, 28)])
def moveStage16 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff0000ff00ffff00ff0000ff00ff, 0), (0xff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff00000000, 24)])
def moveStage17 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x99999999999999999999999999999999, 0), (0x22222222222222222222222222222222, 1)], [(0x44444444444444444444444444444444, 1)])
def moveStage18 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcc33cc33cc33cc33cc33cc33cc33cc33, 0), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x33003300330033003300330033003300, 6)])
def moveStage19 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf00ff00ff00ff00ff00ff00ff00ff00f, 0), (0xf000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f00, 4)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6, moveStage7, moveStage8, moveStage9, moveStage10, moveStage11, moveStage12, moveStage13, moveStage14, moveStage15, moveStage16, moveStage17, moveStage18, moveStage19]
def sBase : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def sGoal : Nat := 0xfffffffffff8ffe8fffff0f0ff000000
def s0Mask : Nat := 0xff0000000000000000
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 2]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 4, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[67, 69, 70, 67, 67, 67, 67, 67, 67, 67, 67, 67, 65, 66, 68, 65, 65, 65, 65, 65, 65, 65, 65, 65], rfl⟩
def s0Sample : (Nat × Nat) := (0x2211884462211482452110c8243, 6)
def s0Witnesses := unpackWitnesses s0StockWords [35396, 298052, 560194]
def s0Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x1 0x7 2 1 3 1 1 1
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s0Tags := dagTraceTags s0Mask 6 (dagTagBases s0StockWords 0x3cccf 0x28485 6) 3 s0Data
def s0States := dagTrace s0Mask s0StockWords 3 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 128 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Choices : Nat → Nat := fun _ => 0

def s0Check := fun i => dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal (valuePick s0Cuts (s0Choices i))) 1 s0States s0Moves s0Links s0Sample s0Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 1 s0States s0Moves s0Links 0) s0StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Blocks : treeBlock 0 1 s0Check = true := by decide +kernel
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 4 := by
  apply lowerDag (choices := s0Choices) _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Blocks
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
def s1Mask : Nat := 0x101010100000000010101010
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [3, 4, 6]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 4, s1Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 4 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 1, 2, 3, 4, 5]) s0Stock (by decide +kernel)
def s2Mask : Nat := 0x22000000220000002200000022
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [2, 5, 6]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 4, s2Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 4 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 7, 2, 8, 9, 3, 10, 5]) s0Stock (by decide +kernel)
def s3Mask : Nat := 0x44000000440000004400000044
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [2, 5, 6]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 4, s3Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 4 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 7, 2, 8, 9, 3, 11, 5]) s0Stock (by decide +kernel)
def s4Mask : Nat := 0xff00000000000000ff
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 2, 6]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 5, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [35396, 298052, 822791, 560194]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 5 := by
  apply essentialLift (witnesses := s4Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s5Mask : Nat := 0xffff0000000000000000
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 2, 3]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 5, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [35396, 298052, 560194, 825412]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 5 := by
  apply essentialLift (witnesses := s5Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s6Mask : Nat := 0xff00ff0000000000000000
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 2, 4]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 5, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [42578, 304721, 568402, 829508]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 5 := by
  apply essentialLift (witnesses := s6Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s7Mask : Nat := 0x111111110000000011111111
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [2, 3, 4, 6]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 5, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [307280, 567364, 829460, 43088]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 5 := by
  apply essentialLift (witnesses := s7Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s8Mask : Nat := 0x303030300000000030303030
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 3, 4, 6]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 5, s8Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 1, 2, 12, 3, 4, 5]) s6Stock (by decide +kernel)
def s9Mask : Nat := 0x505050500000000050505050
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [1, 3, 4, 6]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 5, s9Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 1, 2, 3, 4, 5]) s6Stock (by decide +kernel)
def s10Mask : Nat := 0x2222000022220000222200002222
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [2, 3, 5, 6]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 5, s10Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 7, 2, 8, 13, 10, 5]) s6Stock (by decide +kernel)
def s11Mask : Nat := 0x4444000044440000444400004444
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [2, 3, 5, 6]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 5, s11Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 7, 2, 8, 13, 4, 5]) s6Stock (by decide +kernel)
def s12Mask : Nat := 0x110011001100110011001100110011
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [2, 4, 5, 6]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 6, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := []
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[36, 48, 96, 84, 36, 36, 36, 36, 36, 36, 36, 36, 20, 68, 80, 32, 20, 20, 20, 20, 20, 20, 20, 20], rfl⟩
def s12Sample : (Nat × Nat) := (0x281c040602815088540a1504030100900824, 8)
def s12Witnesses := unpackWitnesses s12StockWords [43088, 581712, 305220, 835616]
def s12Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x301 0x492c362023141008000f 6 3 12 3 1 3
def s12Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x4961620262840208078 i
def s12Tags := dagTraceTags s12Mask 8 (dagTagBases s12StockWords 0xf8c7bc3b 0xb046a819 8) 5 s12Data
def s12States := dagTrace s12Mask s12StockWords 5 s12Data
def s12MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s12Moves := dagMoves s12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Autos : DagMovesOK s12Mask s12Goal 128 s12Moves := dagMovesOfCheck (by decide +kernel)
def s12Choices : Nat → Nat := fun _ => 0

def s12Check := fun i => dagCheckNode s12Mask s12Goal s12Chart (dagKnownCloses s12Goal (valuePick s12Cuts (s12Choices i))) 5 s12States s12Moves s12Links s12Sample s12Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 5 s12States s12Moves s12Links 0) s12StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Blocks : treeBlock 0 5 s12Check = true := by decide +kernel
theorem s12Known : Known s12Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 6 := by
  apply lowerDag (choices := s12Choices) _ _ _ _ s12Autos _ _ _ s12Known _ s12Roots s12Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s12StockWords; decide +kernel
  · decide +kernel
  · simp only [s12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s13Mask : Nat := 0x220022002200220022002200220022
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [2, 4, 5, 6]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 5, s13Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 14, 15, 16, 3, 10, 5]) s6Stock (by decide +kernel)
def s14Mask : Nat := 0x440044004400440044004400440044
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [2, 4, 5, 6]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 5, s14Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 14, 15, 16, 3, 4, 5]) s6Stock (by decide +kernel)
def s15Mask : Nat := 0xf0f0f0f000000000f0f0f0f0
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 1, 3, 4, 6]
def s15Witnesses := unpackWitnesses s15StockWords [563268, 829508, 35396, 1093143, 298052]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 6 := by
  apply essentialLift (witnesses := s15Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact s9Stock
  · decide +kernel
def s16Mask : Nat := 0xff000000ff000000ff000000ff
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 1, 2, 5, 6]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 8, s16Goal)
def s16Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s0Fact, s3Fact]
def s16Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[36, 96, 67, 69, 70, 36, 36, 36, 36, 36, 36, 36, 7, 35, 65, 66, 68, 7, 7, 7, 7, 7, 7, 7], rfl⟩
def s16Sample : (Nat × Nat) := (0x2219046632118882612218040600391c8846211180c462211482450291484432090c0e430190c46270389c4024, 20)
def s16Witnesses := unpackWitnesses s16StockWords [560194, 837700, 35396, 298052, 1099299]
def s16Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x74da3000000000000128001110010100000000d307001 0x2e4b2462010c50a92c8d88033142f0e0a92ca18ca662a89880833218ca82314218806314130e0392c098810c383e4b0e633358acc62125882733294caa13141c0c8502a04020001f 10 4 12 5 1 4
def s16Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x1870192c0b19858ac2c421c385496298802c408032098a180a83870292c131008020203e0 i
def s16Tags := dagTraceTags s16Mask 20 (dagTagBases s16StockWords 0xffff8fc00783f8763c7e523fe 0xb9b60440058b69262c5e521be 20) 7 s16Data
def s16States := dagTrace s16Mask s16StockWords 7 s16Data
def s16Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 3, 4, 5, 6] 0 i.val)
def s16Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 3, 4, 5, 6] 0 i.val)
def s16MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [17]), s16Move0Map, s16Move0Inverse)]
def s16Moves := dagMoves s16MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Autos : DagMovesOK s16Mask s16Goal 128 s16Moves := dagMovesOfCheck (by decide +kernel)
def s16Choices : Nat → Nat := fun _ => 7

def s16Check := fun i => dagCheckNode s16Mask s16Goal s16Chart (dagKnownCloses s16Goal (valuePick s16Cuts (s16Choices i))) 17 s16States s16Moves s16Links s16Sample s16Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Roots : dagCheckRoots s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) s16Witnesses (dagRef 17 s16States s16Moves s16Links 0) s16StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Blocks : treeBlock 0 17 s16Check = true := by decide +kernel
theorem s16Known : Known s16Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s0Stock) s2Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 8 := by
  apply lowerDag (choices := s16Choices) _ _ _ _ s16Autos _ _ _ s16Known _ s16Roots s16Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s16StockWords; decide +kernel
  · decide +kernel
  · simp only [s16Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s17Mask : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [1, 2, 3, 5, 6]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 6, s17Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 6 := dagShiftLower (width := 128) (moveSchedule moveStages [17, 18, 19, 9]) s15Stock (by decide +kernel)
def s18Mask : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [1, 2, 4, 5, 6]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 6, s18Goal)
def s18Witnesses := unpackWitnesses s18StockWords [305745, 844369, 550435, 42577, 1099299]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 6 := by
  apply essentialLift (witnesses := s18Witnesses) (cut := s13Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s13StockWords) (by decide +kernel)
  · exact s13Stock
  · decide +kernel
def s19Mask : Nat := 0x22222222222222222222222222222222
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [2, 3, 4, 5, 6]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 6, s19Goal)
def s19Witnesses := unpackWitnesses s19StockWords [307793, 553513, 43601, 844369, 1102377]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 6 := by
  apply essentialLift (witnesses := s19Witnesses) (cut := s13Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s13StockWords) (by decide +kernel)
  · exact s13Stock
  · decide +kernel
def s20Mask : Nat := 0xffffffff00000000ffffffff
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 1, 2, 3, 4, 6]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 9, s20Goal)
def s20Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s7Fact, s4Fact, s8Fact, s5Fact, s9Fact]
def s20Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[24, 72, 67, 69, 70, 84, 24, 24, 24, 24, 24, 24, 15, 23, 81, 82, 68, 15, 15, 15, 15, 15, 15, 15], rfl⟩
def s20Sample : (Nat × Nat) := (0xa45a28964a2580b95ca4560b95888542914ca2530b94c1e4f221308249079241048221188446031188845209140a452910c06430b87c1e1f048601018, 27)
def s20Witnesses := unpackWitnesses s20StockWords [832594, 1091652, 42578, 304721, 1355287, 568402]
def s20Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x150e71c8300000211800000000000006cc00000000000001818000000000000000091818801 0x1292c9d8807314464b2662018c51092c958805314558824314100212f44470e1092ca58a8932a3c0a8a92c24c5230081fd106c38164b0463e0cca8203e67d118c385e4b1663f518f9362a39882d33eb0cdeb32ba0caa1314340f8c0372c0ac802a04020003f 11 5 12 5 1 5
def s20Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x3d103870192c0b1f85882ac7c162a0fa23f0e1f258f02a7b10040f8206e102b0c9624c5120541f44161c0a4b04c7c232a101f08020207e0 i
def s20Tags := dagTraceTags s20Mask 27 (dagTagBases s20StockWords 0x3fffff87fe000fe03e01e3c63f3277871e28f61fc 0x3ae66d07ee0028002600e2cead3275931e3a760de 27) 8 s20Data
def s20States := dagTrace s20Mask s20StockWords 8 s20Data
def s20Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 3, 4, 5, 6] 0 i.val)
def s20Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 3, 4, 5, 6] 0 i.val)
def s20MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [17]), s20Move0Map, s20Move0Inverse)]
def s20Moves := dagMoves s20MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Autos : DagMovesOK s20Mask s20Goal 128 s20Moves := dagMovesOfCheck (by decide +kernel)
def s20Choices : Nat → Nat := fun _ => 63

def s20Check := fun i => dagCheckNode s20Mask s20Goal s20Chart (dagKnownCloses s20Goal (valuePick s20Cuts (s20Choices i))) 26 s20States s20Moves s20Links s20Sample s20Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Roots : dagCheckRoots s20Mask s20Goal s20Chart (dagKnownCloses s20Goal s20Cuts) s20Witnesses (dagRef 26 s20States s20Moves s20Links 0) s20StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Blocks : treeBlock 0 26 s20Check = true := by decide +kernel
theorem s20Known : Known s20Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s9Stock) s5Stock) s8Stock) s4Stock) s7Stock) s6Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 9 := by
  apply lowerDag (choices := s20Choices) _ _ _ _ s20Autos _ _ _ s20Known _ s20Roots s20Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s20StockWords; decide +kernel
  · decide +kernel
  · simp only [s20Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s21Mask : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 1, 2, 4, 5, 6]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 10, s21Goal)
def s21Cuts : List (Nat × List Nat × Nat × Nat) := [s16Fact, s12Fact, s6Fact, s13Fact, s14Fact, s4Fact]
def s21Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[36, 48, 96, 67, 69, 70, 84, 36, 36, 36, 36, 36, 23, 35, 81, 82, 68, 23, 23, 23, 23, 23, 23, 23], rfl⟩
def s21Sample : (Nat × Nat) := (0xa476291c8a271289c046672219046631118c84621198844622098446612218040602915c2e57291582e5628954a2542215028542914ca2530b94c2653291188846211180c46221140a452910c46430b8dc2e35118cc2e33098cc4432288c446270389c4626220948824100900824, 49)
def s21Witnesses := unpackWitnesses s21StockWords [568402, 1107026, 829508, 42578, 304721, 1361443]
def s21Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xb106b290000000ab0e8b10000000a10e7a59d0c00000026e39b065c800024a9910c000908628d881000000000008708000813000080080007f8400079b0000780dda37605c88000000000000000000000000000070100006f8400067c00006590000621c000618400000000005f917a200000005b1c00000016a1000000059880004ed800000013624d0532100000004b8800000000004991241000122146910a80000000420400000010610000fa63d0c0000000f02000000039940003790d83000000035080000000d02000000000000000000000309cc0100000002f08b8200000000000b23253c00000000000000000248488521840001f900001f0400000007821d8400000006e40000000000000000006a20000000000062400000000000000161400000000000000000139432e00e0001 0xf26204ba524f092cb0192244620300d20443145780ab5c01c570040ee92c9098800e3144e3d11229434324b4ec92ca9190e946429498ae40620290d0c94342148cac403145600af5601fd50075560135500454e6208f8c503e0085419254c6483a18823c3140f0020e66208e8c503a0085130e2383140e0020e43145224d1466355098d0e0620d00cd2363145000d03600846a504de92ca79906826408d18809e341208d00343144f0098dcc388ca4b03262036a4b138f444b24fd0a92d3624b2be63e9418ae2e6202f8cf85032b0b8c5136027cd00653400d4a98f5086208b0c502c0089f8cd07e0344bc9412cf444aa5350692c4a190926620af0d2a7c3428a8c50bc04a1f01082a008ae8d20ba0484780d123250483d291cf4446b0e116631411882b834a9d0cda283142e0128740360a002102620898c502600840188224314090020fe31445a504fc92c45193112634c40c72223144400702200840a53100934bf98a0fe3283e80d10d25042bd110894e41a529049423f24fab664a9c990a4c629881880b634a1c8d084c329080c50f804a3d810ab49482d1922f20283c8070dcf449c250a1e92c1c19081e620bb80a4ee01d3a8120e6934b918d0e43343880d26a9401a9900dcf44aca4fa1c92c2c98f81c620b68094da0193500d2ce028338070f0f453b3d10e8c433830fcdec393630e2c4643ac18fa986379a18da1a620310d0cb033e260cdc68336068c50d60433480fcd00373300ceca01f32804cc6649311880b492c2ca4b0baf482b00d0b4f442cb0e2666362a8cda64334988ca0aec382b0ca4aa3149800a0c0f442fb0e0bc63f2e18dcb66212c18825e3362a00d8a29402718d0a5250283d289ec382698f498620970cd886f441c1882183142498d0903352330e08a636200cf46e31485802086f440c30e06c620168cd830c381a988214314203d207e3341e8ca0780101c3d106ec3e1b30e06a92c198cf85832a848c50623281924b062008198c506002896b0e05a92c16002094f4423b0fc88c3e2130e08292c1f0cfc763331d0cac723151a0c505e03e1700ac5602a92004e100081298f053250143d104e94a13188048342038d2032f4407a4b0186421080743e6480ea4d03863405190032f440724b00c33e0c00342664c0918d01ef440730e012636028cf818f4405b0f81492c048c500803e03bd100cc38029880083360180d844f45103d103cc430db0fc34c390bb0e02c6430a98fc286370898cc20621069880103360100f95af4554bd114ac434fb0fd3ac394cb0e1306434918fd186374398ccf4621321882c2343a98cfa96337950cda4631f808c50c20432980f8960371500d84601f0080200003f 14 5 13 8 1 5
def s21Data : (Nat → Nat × Nat) := fun i => decodeNode 8 21 0x15570042b9e8a0202baa009d50046a9e8802649a63105399229988602934a031ad030e288c6940034a061f80809a7987202f449a013cd003669870026430192849bd124d29b26642933104998fc064a11af4a8d01a47bd12358711a637014a0c4193220c691001c8831980c941ede88f694e7b4a53da509ed298fe9347f1943fa4f9ec068fa04a7b0213d988404038f2f456500ebbbd1194090eac436549a388cd1c4068e2c3f6561cb2bd11b4032dac3865021b280d1a807eca0376500e3380cd94026ca62001324b118818808602f445461c2a18fd51e90ba63754310aa3d1165870b26205461c2a8ca554628aa0365401f00c94131280a2f4a4c61c2618d138c7a986204c01b80bd10acc68903354861f95b0e114c6c8ac3e2b7a221b0e0ad25856f483f19a1f8cfcac650780103c199958cacac62a56f443561f1ab0e0d52586a3142b18a1824b0c4010620283001f1580acad258580082c0151580d8064a048f44244a512188090c784a3422400f80bd140803a42f44023240fb10c09268386341c61f8130e409e883000d1861c01190c08c7e04637023260918d048c6604621027a20730e038c4004f440961f04a4b02462812336027a201b0e00cc40063360301b0180f8080100203f00 i
def s21Tags := dagTraceTags s21Mask 49 (dagTagBases s21StockWords 0x3ffffffff8001fffc00003ffff001ffe01fc04600ff0fcc1ff2f8787f9dee0563323c3fee8 0x3d2557675011816d400004952f001fbf05b4002025325cd0b72fa785d9fee074b171c17ef0 49) 9 s21Data
def s21States := dagTrace s21Mask s21StockWords 9 s21Data
def s21Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 3, 4, 5, 6] 0 i.val)
def s21Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 3, 4, 5, 6] 0 i.val)
def s21MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [17]), s21Move0Map, s21Move0Inverse)]
def s21Moves := dagMoves s21MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Autos : DagMovesOK s21Mask s21Goal 128 s21Moves := dagMovesOfCheck (by decide +kernel)
def s21Choices : Nat → Nat := fun i => unpack 0x4d7c10051c40051e400014d7401c50071c700000501f04400005f00590d74000200100000000001f0000010030000000800010c00000000030021c71c40010000030000071c00040805002c500000000500b1c000000000100000000100000d34000014d0820820003d200300900040a0000c80010004000000c00000110000000090c3 6 i

def s21Check := fun i => dagCheckNode s21Mask s21Goal s21Chart (dagKnownCloses s21Goal (valuePick s21Cuts (s21Choices i))) 176 s21States s21Moves s21Links s21Sample s21Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Roots : dagCheckRoots s21Mask s21Goal s21Chart (dagKnownCloses s21Goal s21Cuts) s21Witnesses (dagRef 176 s21States s21Moves s21Links 0) s21StockWords 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Block0 : treeBlock 0 64 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Block64 : treeBlock 64 64 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Block128 : treeBlock 128 48 s21Check = true := by decide +kernel
theorem s21Verified : treeBlock 0 176 s21Check = true := (@treeBlock_merge 0 64 112 s21Check s21Block0 (@treeBlock_merge 64 64 48 s21Check s21Block64 s21Block128))
theorem s21Blocks : treeBlock 0 176 s21Check = true := s21Verified
theorem s21Known : Known s21Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s14Stock) s13Stock) s6Stock) s12Stock) s16Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 10 := by
  apply lowerDag (choices := s21Choices) _ _ _ _ s21Autos _ _ _ s21Known _ s21Roots s21Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s21StockWords; decide +kernel
  · decide +kernel
  · simp only [s21Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s22Mask : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [1, 2, 3, 4, 5, 6]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 8, s22Goal)
def s22Cuts : List (Nat × List Nat × Nat × Nat) := [s17Fact, s18Fact, s19Fact]
def s22Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[25, 37, 49, 67, 69, 73, 97, 25, 25, 25, 25, 25, 15, 23, 43, 81, 15, 15, 15, 15, 15, 15, 15, 15], rfl⟩
def s22Sample : (Nat × Nat) := (0x289c4566b159a42e57289542e552894c2e531592c8249029148243158ec2e37118cc2e33158bc1e2f078b456270b87c1e1f088641219, 24)
def s22Witnesses := unpackWitnesses s22StockWords [569937, 816683, 305745, 1106513, 42577, 1365547]
def s22Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xd20000b20000920000001801 0x22500cc6889352b151a508ac84bf445621a70e0f2844636198a080d82024003f 8 4 12 4 1 4
def s22Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0xf441c431c3819358942194256425636131410361012103f0 i
def s22Tags := dagTraceTags s22Mask 24 (dagTagBases s22StockWords 0xfff000e00ff09f0f0f60c8ef1c24fc539fdc 0x8a5000608a909f050a6088f515256c758ffc 24) 7 s22Data
def s22States := dagTrace s22Mask s22StockWords 7 s22Data
def s22MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s22Moves := dagMoves s22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Autos : DagMovesOK s22Mask s22Goal 128 s22Moves := dagMovesOfCheck (by decide +kernel)
def s22Choices : Nat → Nat := fun _ => 7

def s22Check := fun i => dagCheckNode s22Mask s22Goal s22Chart (dagKnownCloses s22Goal (valuePick s22Cuts (s22Choices i))) 12 s22States s22Moves s22Links s22Sample s22Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Roots : dagCheckRoots s22Mask s22Goal s22Chart (dagKnownCloses s22Goal s22Cuts) s22Witnesses (dagRef 12 s22States s22Moves s22Links 0) s22StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Blocks : treeBlock 0 12 s22Check = true := by decide +kernel
theorem s22Known : Known s22Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s19Stock) s18Stock) s17Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 8 := by
  apply lowerDag (choices := s22Choices) _ _ _ _ s22Autos _ _ _ s22Known _ s22Roots s22Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s22StockWords; decide +kernel
  · decide +kernel
  · simp only [s22Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s23Mask : Nat := 0xcccccccccccccccccccccccccccccccc
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 2, 3, 4, 5, 6]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 8, s23Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [17]) s22Stock (by decide +kernel)
def s24Mask : Nat := 0xffffffffffffffffffffffffffffffff
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 1, 2, 3, 4, 5, 6]
def s24Cuts : List (Nat × List Nat × Nat × Nat) := [s21Fact, s20Fact, s16Fact, s22Fact, s23Fact, s12Fact, s11Fact, s10Fact, s0Fact, s1Fact]
def s24Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[24, 36, 48, 72, 96, 67, 69, 70, 84, 24, 24, 24, 15, 23, 43, 81, 82, 68, 15, 15, 15, 15, 15, 15], rfl⟩
def s24Sample : (Nat × Nat) := (0x159ec2e77099cca472289c4a470281c0566f159b8566d159ac546b149ac566a151a8526a159a45269159a05468149a050682119888652219056631198ca46221188566211188a26120984886020980566029178a45b29168a25929160a2582915c2e570995ca456211582e56289542e5529150a2542815088540b15028542914ca2530b94c26530793c1e4e22130564b29128844a159281e4a07128a249209245649079241a4905924a248221201e48041202e470791ca446221188446159182e460b1181e46031188845209142a4502914a4432890c88432110c82431590c2e430990c563f158ec563a150e85639148e45638140e02e37098dc2e350b8d0a233118cc2e33098cca432158c82e32288c45631158bc2e2f078bc1c2f068bc562e150b81e2e070b8562d148b41a2d220b0182c1189c2e27220904024020902e1f0787c1e1e070781a1d1586c1e1b0586c561a288642a18098602018068601018, 156)
def s24Witnesses := unpackWitnesses s24StockWords [832594, 1091652, 568402, 1369170, 42578, 304721, 1627691]
def s24Offsets (i : Nat) : Nat :=
  let page := i >>> 7
  unpack (if Nat.blt page 8 then (if Nat.blt page 4 then (if Nat.blt page 2 then (if Nat.blt page 1 then 0xfe10000003f4100000000001f4183c490000000000000000000000000ec14000000000074860e7081c620388107004000001b820000006d82000000000035c40000000000000003581000000000019e3800000000000000196202fcc000000bd08000002d4805a020b208000002b45000000ac040000000000530c0a5041480800000518200000144082841000000962c0000000000000000000000000000000000000012a08234800000000000000022c20000000000114082106000000000000000000000000000000fe28000000000000000fc08000000000078180ee081d8100000000000000000000378e000000dc08000003682000000d8081986028aa050040000013430000004a0c000001241000000000008c18000000000000000000010c301e0e0255c003200001 else 0xee821d4240000074c100000000003a4080000000001d1040000074010e7040000000000710a000001c208000000000000000000037e1800000000000000370386896000000000033c200000000000000033a0800000000019b080000000000c61e000000000000000c408000000000000000c2080000000000000000000000002fc3000000bd8600000000005cc80b902000002de1800000b70200000000005988000000000000000000000000000002be3800000000014e4400000000000000000000000052060a3820000028230500109f040000027618000009d0200000000004d4509a0213304000004c810000013104000004a4800000000000000049830928212404000000000000001201023820440c0000010e0821810000000000107140000041030000010208000000000) else (if Nat.blt page 3 then 0x307080000000001818800000000000000181020000000000000017e0c0000000000000017d04000005f208bb8b000000000000000bb4117488000005a6b0b481000000000000000b441000002c92000000b0c61572a2ad0455610aa03153822a60454a08a78714e8229b0853408a6021449e0000050c18000000000281144ec58000013a82000004e808000000000000000000098d113102261044be10000012f0225d044b808944b12784000000000091c81230224408000008fc51181e000004582000000000022324000008881110820000043c188702000000000043608000010894000004200800001078220e0441810000000000000000000080c900000202040000080410f7a400000000007ac40000000000000007a8100000000000000000000ef1800000000000000 else 0x2068640c048121901c2202844040480608ff851fe823fc047f608fe421fc023f7047ec08fbc71f7023ed047d808fa431ef163dd047b61000001ed023cb3c79210f1441e2023be1876e38ed031d9823b20475638ea811d4823a80474c10e8c31d1023a10400000e8011c99a3920472010e3c11c7023871c00000e181000000000070a0800001c202000006fa3800001be02000006ea38dd011b886000006de10db031b5820000000000d946000000000000000d90100000000000000000001ae8e000006b80800000000035a0869c6000000000034c0869608d2811a48234804000000000000000000000000d10419e1000000000000000000000000000000cd8619a823340466608cc8100000000000000000000000032e1064e38c513000000000061c30c3411858400000612100000)) else (if Nat.blt page 6 then (if Nat.blt page 5 then 0x4fa089f0113dc100000000009e428000000000000009e20800000000000000000013a870000000000000013a020000000000000000000272084d92c9b008000026b8200000000000000000004d40c99e292f52000004bb08000012e81000004ad349561129c4253024a21094011270424d8249a049244124412480248f0491a1122c2245020000091208000023f9447d088f8091ec123b0a000008ea091d012398246f108dc091b4123602467140000000002328400000000000000230880000000000000000000460040000117c10000000000000011589000000000089e391381226040000089410000022482000000000110c600000000000000110810000000000000010f060000000000000010e820000000000870100000000000000086a190a4c20c2241704824290402 else 0x5ca40000000000000005c8080000171c10000000000b862000002db9800000000016d810000000000000016d41000005b404000016b47000005ac0400000000000000000000000000002d096000000000168010000059f04b3c0800002ce82000000000167012ca100000000000000000000590100000000000000058f040000000002c70200000b0e395d520000057404ade2800002b70256524ac80958822af0855d04ab22000002aa0a55208aa20954012a39254604a8a0800002a2025410ca7e114f8129e8200000a78094cc90000000000a640800000000053008000014b8200000000000000000000000052c08a3689468128c8251804000014504000005130400000000028884510040000143c10000050e04000000000286045071400001418100000500189fe093f03) else (if Nat.blt page 7 then 0xd6c41acc30000000000d60180000357046a32c000000000350846a004d3e09a78134e8200000000000000000000000000001a4ca0000000000d0c69a1413420200000d060800000000000000d02119f050000000000000019ec133c060000000000000033b8200000ce62000003380600000000019ac500000669080000199c200000000000000000003310a0000000001958c000000000000000000032908650080000193c10000064e04c961991463220264304c82118fc20000063d08c78098ec131c0663704c6a118c8300000630080000000003178200000000018b420000000000000018ac2311906220400001884130f8461e04c28500000309825fd58bf22000002f8905f004bda1800002f212000000000178c12ee0e000000000176c10000000000bb4080000 else 0x3e08400000f7e11ef813de820000000001edc63db027b50400001ed01000007b304f621000003d8027a820f4c100000000007a408f4411e84100000000000000000003ce8879910f1869e2c13c50200000f1209e20100000000000000000003c18a77c1cef609de813bb867750800001dd0100000770100000000000000076e0800000000000000768180000000003b30475b2ce80d8000039e0800000e6a39cd01000000000000001cc8239708000000000000003940c00000e4c100000000000000000001c8840000000000e4010000038f8200000e3c09c70238d82000000000000000000071908e2a21c1ce382846fc24df4100000000006f70cdce81b981000000000000001b902370086dc10db41000000000000000db011b38a000006cc080000000003638a6be24000000000))) else (if Nat.blt page 12 then (if Nat.blt page 10 then (if Nat.blt page 9 then 0x11961a3185459a6000000000000000000000001162100000457060000000002271244d8289a051320a2544000000000000002248300000000000000000004470800001118100000000008822910208000043f84000010fc08000000000876210ea0a1d0100000000010e60a1c4200000870050d0400000000008554c0000000004298485204000021441427840000000000000042684845210841a10414200283f04000020f8141b8e8301d0523a09c2411888210903e12064640b068130c000000000407880000000002030300000000000000202433fe980000000001fe83000000000000001fdc33fa847f3080000000000000000000fde21fac40000000000fd211f70d0000000000fb609f6810000000000fae180000000007d604f9a4800000000000000f8849f0c1 else 0xa3225462080000518020000000000000000000a2e080000289c750b22a150542612814e50184a000d3fe0a7e854fb869f40c0000000004f6109ea093d01279c14f2849e3093c40a77c34ee84000013b80a740c4e7049cd040000271c6000000000138a1270c24e1020000000000000000000000013763a6d4600000000013680a6cc100000000013621000004d412000000000267c94cf0299c080000266824cc82000000000264c6000000000000002648100000000000000000004c58e000000000000004c48497c3400000000000000000012ee2a59134b18295c1c0000000004ab8a000012aa1254c249e2e93b052740a4d454970e92a1124050000048c109121921e1a430347f1c8f8191e4300000000008ee111d03238c546f0a8dc091b4123488468828cf0919c080000) else (if Nat.blt page 11 then 0xb691569ae000005a40a0000167c50000059e820000000002ce0559b040000000002cd41595160000165208000000000b280400000000000000b17440000000005898800000000000000000000000000002c1cc000000000000002bf4a00000000015f6100000000000000000002be42000000000000002bb8b00000ad36c00002b44200000acf0959a100000000000000159612ae1355b8200000000000000000000000156a12abc655702aad05558080000000000000000000000055192000015440aa6c7000000000000000000054d020000000002a602000000000152e0aa20f000000000150c100000000000000000002a04552fc4a5b114ae229503528080000000000000000000000000000000005211ca4104000029001000000000147c10000051e82a3c04000028ec1 else 0x66204cc30598018000000000cae4995a0b2b0100000cab04000032a42654020000194a1b290100000c983192c13250200000000019241323840000000000000000000646820000191418000000000c7b3c00000000000000c771000000000063a84000018e80b1c43638020000000000000000000c6e098d4231a41634020000000000000000000000018c23b1744000000000000000000062e02000000000316c1000000000189a730b21000000000000000000061486c231800003025a60384000000000000005ff90000017fc08000000000bfc097b902f6c15ec84bd5117a80800005e904bd10400002f3c25df22000017742000005da8aba73800002e9815d204ba30400000000000000ba20571aaae3015c582000017140ae2415bf16000016f42000005b9100000000002db84)) else (if Nat.blt page 14 then (if Nat.blt page 13 then 0x1c020800007000200000000037f826f79e000000000000000000000001bdc0800006f6820000000000000000000ddb480000376426ea8800001ba80800006e98200001ba40800006e882dcc15b398000006cb8a0000000003634a000000000000000000000000d83280000000006c00600001afe0800000000000001aee40000000000d6254000035706000000000000003534f6a602d4b05a901800006a2860000000000000000000d4404000034e0c0000000001a6c10000069a04d3305a640b4b8469682d2c040000000006950400001a520800000000000001a4630000069102d1a200000000000000000001a3010000068b040000000003448400000d053400000000068184cec5c0000000006719200000000033842000000000199aa33301665040000198c200000 else 0xf710c0000000007b802f6821ecc13d84500000f6005ebc10000000000f5c0800003d6c17ac84000000000000007a59cf480de8e0bd1037a182f420400003d00279c1000001e5e4bcb030000000001e5410000079404f2705e4c0bc80678f8200001e3c0800000000000001e342000000000000001e320bc4c67851200001e0c2000007818600001e04080000000000000000003bfc3773b000001dcc0baf2a00000eb715d6c0bad027570c00001d561800007550200001d5208000000000ea121d10c800007420800000000039d4f00000e720c000039a0a00000e6411cbe28000000000e5235ca20b940100000e4d0dc980b92827248200001c8c1b8d1200000e3209c5e1800007168400001c541b89c371206e2305c40180000000000000000000000070f82e1235c04800000) else (if Nat.blt page 15 then 0x8d38319f223362466818cb09195062f0ec5dc18bb0316b2c000045a81000011670e29ec453818a683149122900c500889e8712b4a21af442c28801600000000043f43870b800000000043783000010d71e1a6243481868050c8200000431c1000010c6061765c2e03000010b70400000000085a850b404000042c43000010b00615434235d845070851610418000083e8b078160ec141d028368e000000000000000000105b4a0b01c15438298400000000000000000000000209250000082402000000000000008228702a6c000040a41000000000204c1800008128302015fef4bfc857f68a00001fd80800007f582fdb41fb01bf5040000000001fa21bf30500000fc715f8623f00300000fbd0c00003e7607cd06f970c0000000007ca06f8f15eecc800007ba0400000000000000 else 0x13d00e79a1800009e40b3c60a7861cf0039df820000277c0cee459d7173a1366e18cda479b2880000000004d511000013520a6983000009a11400002682080000000000000267c1cca55000013280664a1cc0e2000012fe165ec44bcc3978072e8225ce0cb981972832d63e5a424b441968032cf0659c0cb188962832c30a5840cb041960032bf065742ca916951832a10a5400ca7c194d8929a0653014a4869488328d124cf34994292d9400000000049603921ab2286e44a1c87c690b912111a4124481c2000000000240c0800008fd18000023ee1800008fb02000023ea0800008f70f1ed04000047b018f28f1bda236e346d818da831b112356346a03)))) 19 (i &&& 127)

def s24Arcs (i : Nat) : Nat :=
  let page := i >>> 7
  unpack (if Nat.blt page 20 then (if Nat.blt page 10 then (if Nat.blt page 5 then (if Nat.blt page 2 then (if Nat.blt page 1 then 0x2918a00a8cd009a4a004af440244a1011988005068404404a01e4a000e24d0079e8803ac3801c31000c8c5005c07c03603601500400c98d005cc6802a63402092800fa4b0068c6803031401602500a00201564a20a72500517a7827bd1013989e09ac4304a61c020a508100c9e07e64b03e32181e98dc0f0c4206e6200361a78178d280b868605034202718f8108c5004c08401d25400a61c003188004002201d2500094960028c50031ea80152500097a5002188001a4a000af4a004496008c94403e4a001af4a00b4a780424b001c6960063141649288ad4940539e9e290f4413f62789bb10c4b98701c69420e032786b192c348c8619c6370c831085898802ac69e11634a0891a183b8d081c466e0dc31f05718a0090128008084fb92517c79283d23d3de75e88f0ac4f778621bb430e1aed284d5864f65c325b22990d834c6eb6e6215163106790d3f28c69778034ab9b1a1d888d0ab0c66f4b631fa0218dcb58c560046289e404f4a30259e00128e6c0866220422c301b92d807c8080363d40131870078b5802400401000007f else 0x793100150d281f06800f52500794960148d282224a210b2500837a5040bd1020129e0fa92c07b1a583c0c500a00940ed55c07592803a31681cd29c0e4620070aae037a55809c0ac04c6548261aa034c940195e880c4c4e05a496030250017d2800d66540699280323d10094c9504a34a05e4a0032c940191e880bac42059496030192018a4a00c2f4405f62702f24d417525804834a82402502d494016587004664a8231a5036c9441b24a00d4f4f0687a2033b13c1998860c6c3805c4a102d992c160c4004234a82102501a99501580380a125004c7a2024b1380ed25805a64e0263100100d3815003a08e9400464a002919501424a0096f4403a49601a1928094c4008a94004c928025bd1011188407292c02a32100f8d0807868003a34004732400e0cd006c0500932500487a2023313811526a08892c0383100198d2810c68404831404202100d00d006466807725003a7a201cb0e00e128406464a029321011988006068406233401701a01898d00d64a0068f440334a101918800c068402c04202d9280163d280ade8805492c) else (if Nat.blt page 3 then 0xca02d06481082552a80766540c7014060c9402f5e88174c4e07a4a702d24b0018c9c18a0290c400e85c25003064a0178f4403a32505ba5002f64a0178f440b662104a25281e52840b292c03932500219082ea4a0172f440b862705ba4d42d925816a6420381a5063494430e4a0184f4f0c07a205fb13c2f9886176c380b44a1056193c24cc940f064207231b82c18800dc6940063420b302785900dc2c24a015ef440ae4a105699542b0c4006c04a0351aa052c940285e8813cc4e09549604919382a403a13894009b4a005399502964a0140f440341a504d25002864a0140f4409962104a24b0244c8412064008f32004e1920238c6813d25009d7a204db13826926a13292c0981a10468cd00cc09412b25009461c0190d2824128011c9340907a2047b0e0238c4006203e092928048a4b0234c6806004a0aa9288544940299e9e148f440a3627851310c27d87012e942096325849988023068405e04a08aaae01701582124a805a35408292803fb0e01e8c4010e04d08600884249401f925805804a0829280158d281fe4a00fcf4a else (if Nat.blt page 4 then 0x11c7a208d30f446587020e94d10c4a087f24b0460c9422e64911332405c188044469413633e0f219b02f8c5043c09408c03e0e801b086bd5041d8b0218c4c10449a08419204264a020ef4e1067a2082b0e041129c20663d0b731004d0d283c466c0bc31404502507380d83fd2902032501007a207f31382d925813264a0f032102e98801106941cc3420fc18e07aa5303d06781e8c3c0f561e0798d203e64a01f0f4a0f77a207b30e03c929c1e26290f031005a8c5010c0941ca0360ea4a6075a5003ad8901d4c3c0e91a407749403b5e941d8c380e84a707398a4398c401ca03612c928894c94049de9e248f4b1237a288f3d1043989c21694f10a4a188124d43f52581b864b0fb31f85a18802b869e12e34a0fa1a18778d081cc6560b8314041025072010838a4a01c2c380db3250200128368c801b494007c1a006fd57037a4a01baf440dc62706da56833d28419692c0d932706c190835cc4012c35607b1a702d8c500fc0ac00e04e0d5aae06a495834d87007c0560d1aae0683d5833ccac07a0560cdaae0663d1032d2ac078356 else 0x1499280a1bd3c4bde881bc94b0c0496057993c290c940ea6430683100278d2851c068218940146aae0a2c9404f1eb2288f4d1437a209cb10842d2842846550bf3100a08d5828c69410034207419a8338c505000ac09c04a00b021084b13042128020e94013d32a0833130411268206c4c13eaae09e49684ee4ac27525013962d08125004e0c9217c6200a21ab0330c501340ac14295404c32a0984940405e9c17ac3807f4a7032a4b0028c9c26a02913400e87fb1003f988026495413092805e30e02812940c892c04b32509b49444ce4a0262f4f12f7a207eb10838529e1ba94b0d34a186624b42ed25813e64a07d321031988012869401034211c7ac04f19501246a825a01c122928084b10440587017492c0f932703118803b869c25601d12a008894195046d298234c581264a00928d003d8c981d834c1210200914940465e9c20ac4110061c05ca4b0274c940c26200481a5090006447c01a22c94811b49a08aa5204486902200481167a208ab0e03fd25822862009c19f0798cd818062808e03e0e901b0891920440c9023b250))) else (if Nat.blt page 7 then (if Nat.blt page 6 then 0x1767ad0bab1045d18702e664e170aae0b7bd105b6ab830d55d184aae0c1496c6024a02fef5b17d7a78bd3d105c989c2e295716e4960b619381506a829af4412d4a106398801580942b125914c9280a2bd644d9e88258c4e0e24ac86fa5543192581606590aa32b0541950220c9c0da6200551ab0298d5004469c2d404e1690210b4009859c03a2cc01c16500884399605800502972501357a2095b13831525810e64e8263100080d385700222952501347a2095313831125810c64e15c00e8a4c9404f9e9e266f4412962706aa53c34528619a92d0c3496045193c214c9c0ec643070315836188003c69c2c604f1620218b080ac57c04e2bc01f15d00e8ad8044475898238c4c1554aa08c25005486a82a005411762608b31304512802ab25013261c089a500550c4014e34a06b18a029012844928022294015232a088250043d2802a0654159aae0ac49404f18b2288c4d13161c087250055ccac2ac65515332a06118805446ac14c34a06a18a0a7815814409414a95405032a0a680a04c24a0182c380694960a580a452803a299251 else 0x1c53100d0013863803c3860101bd9280dcbd106d989c35692c19f1a70c68ca87040223689401b34a00df995067808037b2501b87a20d9250867408431801e1b14a00dcc9406e1e88360c421aa4960ce0d0862c6543686481b69280dabd106cd89c36494f1b149a8d824b06bc08435a01c1ab9280d530e070a4a23812501be7a78de3d106ed89e374c431b761c0d725086b0c9635262019b0210c4807869ccaa34c62019f18e0cf004067402033831c19f9280cf313867529e33892c1a4aae0d1bd686898b632ec4d1a161c4d00cd868006c336010199aae0cc494065de9c32cc5a1954a70ca188063463831801018b18e0c500406364a0318c4f18b61c0c5192864aab8322f5b1907a20c7a55a63868431c0421890080f45574796ab83c725b1e19280f03d6c77de9e3b8f441d26270e8255c73525939664e9c43210e58d3871068435031c1a502d0cd013864c08431002a181aae0be49405e5eb42e0c3816d4ad0c280a45dd8982ecc4c1834b00c0d5705ee4a02fd55c1756260be55705ee4a02e8f4e16f61c0bba5505e6ab82f1250) else (if Nat.blt page 8 then 0x1ec61c0db8c606d863036a3181b40060fa25506cc01836400c1b10060d80c607daab83eb2501f37ad0f9316c7c58823e0c381ae0060d600306acc483546241edaae0f63d106a463040355d200aae0ff496c7f24a03f6f5b1fa7a78fbbd107bd89c3dc9571eb4960d4003070c6383846281e90080e098a078aab83bd2501db7ad0e7b0e27312b539494e1cc32d0e51938700c5034835a1991a70c90cda79c0523ce01d1e60088ecb1306fc6383b0c4c1e44b00df0c7068c09837a9341e2aae0eec94272529c39264e1bc3140cc0d3875d89d3906401c81a00dd8c7068809c32c0401910150eb31306e863832e0581b949a0dc24d077aab83bb2501d57a70e730e06dcc5034234e19019b0db18a06d4c5036831c1d94aa0d98c7271cc6838e3341b218e0d88c706c0c5035e0101dbaae0ed4940761eb43aec5b1d66208eab0e2750c9d38c6361d41a70e30cd86b86383a604e19501b0d680406b06383a20281ab49a0d524d073eab839cf449c54a10e299086a4c5034c35a1941a10e6557071d28438e95a1caaae0e4c9407218b438c94e else (if Nat.blt page 9 then 0x20f00e11a019083803841a63420c31a12055708fde8846635a2261a11058ca08f6ab841431c20918e11dd5708e987044a0362080081038c7081863840a010238aae11bbd108d92ac44804220400811a19248ccc4046355c2307ad115b1348bd8704509402284a0116d5708b24a0456f4e22a62d114b13889d29c44c62022502711200788764a0432f44216627106a4b082869c40e32a22100890a250084d28043e65421d92810c3d108492804332502187a2108b10883125841234220619510a192085a4a042af4421362710924d484525842004220d92810630e082a4a041292c20792810330e0814c9444525122092810f3d3c871e88436c4f21a62190bb0e083d28441c64b20b310104010881003c4b355d255aae129c96c9464a04a0f5b24f7a79263d1090989c48295723e49611e19388e469c46a32a23202d117013888c08440601c1c218c0fed5707e64a03ecf5a1ed61c0e00c607d189837e00c1f36260ffa5806f801837a6241fdaae0fc49406f06303e4c4e1bb0060f8b1306e80183726241b83120fcd5707e24a03e0f4e else 0x2754a013a2500a00ca84d234027e92813cbd109cd2844d03422724a013d49409e5e884e2c4226c49613399089d4c904ef2502767a213a31389cd29e4e49352714961380d089b64a04d8c3826a928134b1389a129e4ce92c283928940c9409fde9e4faf4427c62793db10c9e18704de94226e32593598809986844c034c25e020130494097d8704bc64a264aae131bd109892ac4c204225d0201605574af6ab857525b2b892815b3d6cad5e9e564f442a762714c2558a5ccae5266202911ad9470d58a1469c4ca32486e18a12e01588d403444432825a0081108ca094aab849d25024b7ad12030e08f52b447665a23831b1188d688b469c44032825801492b8074958022492c4c21f00e12431309512c046004c21e00e10e98d094aab849b25022c1a710e0ca08a808043601c24762611581608a408043401c21931a10c18d093aab849b2502467a711fb0e08e8c9c46e63622f1a710b8ca085865042a32821400e124a55084c03845003421200e1088ca084002049755c24a9281243d6891d88248cc382453271220d3890c09c44e036)))) else (if Nat.blt page 15 then (if Nat.blt page 12 then (if Nat.blt page 11 then 0x2f132d977995cbb8c9e5ce63d2e531096f1880b486ac59a34e87118a162015871001c5843242a66301481980a0cc604c83602c100e15f98c0ae6ab85692502b17ad14b24b0a34cb450263087031011c0c98af803a55ec4c2ae6261400c90ab58985789602bb33013f8c909f927857355c2b3928152b1589f4c60558c4e2b74b01522550a3069c4f83242ab62613d8c909e92784f293c2b4aae159c940aa9e9c546c5629549614599389e0c604c635623719313b98c09d8c604ea3242af4aa15719509d06485449542731921390c909c4c605526482b1aae1584940ab5eb4558c5b2ab62095530e0a852ac55034e26f1921513138a898b25409402a04a01450d00a6c6985343342a6aae152c940a91eb2546f442a162714fa538a7928453a92c29c31294a1880a3c6ac51234e2991934378c509880ac4c402623600d1370cc09b52604d8930296aae14abd10a512ac4d66242924b01485570a3d2ac5109542874a41451900a224a050ec3828daae146316ca2d87051265628632414200709fa4a04f4f44277627136a4b09a8c9c50401d else 0xa3c007cb600261dc0106132603047b216e9980b306c061755c2fc62d176a524b912585a265a8763100e50c68c3c03a5f494c30362c17ca530c34cc061755c30892b1813d68bb12925c692c2dc32b43a9880b2c6ac39231a2f84a0184d570c224a060ef4e30062d17ba538b88c405b63562f54a016d0d20c16ab86092503037a69813d10c058ac600c4a2f44a117598c4b84c405fe3562d91a51678d0a1d06285fc0562ca0250e40038bd52985f46542f862017b3d50bd58985d46251c700717e5570bee4a05f2f5a2f762b17a2568ba4c625c06202d81ab1798d3a1cc6285920561c60071781900ba98845d4c5a2edaae1764940badeb45d2c4e2e64961741938b586ac5cc9482e4aae171c940b89eac5c2c5a2e04a716a9958b38c9d0e46202c81ab0e28c68b7c01a5b4c582da62416a0d00b5c6385a86402ddaae16e4940b6deac5b2c5a2d84a716b18f4b54c405a634e2d1aae1684958b3d2b459c3142c70201639900b32ab85972502ca62d164a538b20c4058c04e2c500f1885574c3aab861925b30a9281833d58bf58b45e494e) else (if Nat.blt page 13 then 0x36261c1b01958d7c66c6b80103581a01ad5570d658ac6ae3563533201aad570d518706a465635101b1a54950cb0ca869e01c3489281a2b0e21e8c4069a04d34c00e9a54940d1125869125034361c1a2c940d11e94686f4432b32543c9880d3a4a26972503497a51a3bd10d1929e68492c33b1a79950d2ab386570f03143410279a000accf9ea867af4433c1aa99d8c50ce069866c34033892819b4940ce6ab866e04033501a198c940cb0c406523413271a018c8cd6218628648034323326198c940c8868065662031f19a1970d00c7808063a64031c31a1964940cad25863633431819a194c940c5c05064cf4432361c18e8c50c99e8864092c3237a219030e0c7062863af4431c310193bd10c9587064893e32249619098dcc7cc4063c03f31b00418c0d00c61e8863325031701a4434940cce4a0664f4a3307a2197a4b0cb469665431432801a98d00d0c5805262a008313aae1ccc944e524a071cf4b3877a51c0bd10df129e6ea92c3721a79b20d2cd6c67e6ac32b35018a99f8c50ce809e66804b31402518900feb3405750a013 else (if Nat.blt page 14 then 0x3391aa9998d5222062873401034d3104438c50e124a069862082d18a1c14940ded8706c664b35a31b9aa9884d2cc4062634bad119bd468c7e8f46372da31588518a1cc0134e5c03e72c0133950089c8b130e464a0720f44393aae1c92504e3d2806f492c3839281c53138d28c411083143839281bcb0e0e2a4a0712f4438d9281c63d10e2d2867109423784961b80d2cd2462866404aad0015c418020cc4ca870c01c3777a21a424b2208c4070801d3830089c2c944e0a4a06fec4f37661c1b7992cd1cc4067a34f3301a54408c50e01ea86fef4437e1aa9a30c50df40a959e029a8c009c400020dde4a068a92c87f3101bcbd10d10c410fc3143779281a1a4b0dee4a06f4f4b3787a51bb3d10db8c966c463f3543109a11880cbc69551631f87d18a1ba3d50dcc0a86d864c36a1a01b49930da0c806d925036b7a21b53128da58706d092c3611991ac0ca8d4c62865c04a87c0041b8d570dc24ac6df25036e61c1b01928d5cc6c6a462036d1a09b38d00d9866c6ca31432d02b43d8020d786386ba31c3613201af4940d752586c755c else 0x2624ab1ee1958f6c0847ac0403cb4a01e52500f252807a86543d302a0a54940f39e887909401349281e73d10f1d88478692c3cb3241e501204aa4a0798f443c96271e424d4f1d25878c3420c49281e1b0e05964a22b72503d27a79e8bd10f4189e79ec433cd61c1e2a508f10c96784620b151a1250c94526a4a092cf4f4947a2249313d24588691cc3847a4a123c993d1bcc968d664346731ba311885124c4088c34f43d1a55d18d0ec506855a4337a8e18fc458c510d408681e04240401b9f000d4f5403e7820083bbab01d31980e886c077e01c3b47a21d7a554ea925911462023b1930e60c68ef403a772f583b99281dc3d10eeeab8774c4d3b76261d9b0e0ed2ab87672563ae4a49d4a4b0e846ac4743263ad4aa1d89930ebeab875cf443ad4ab1d61908eaaab8752c383a53261d2c940e9aab874834039f1a01cfc940e7925874555c3a161c1d000d8e7406877d55d3bcaae1db4958ed58b6764c383b032b9d59924ea0c4074e35b3a31ab4448c50e700ac47201a1cb0071c33d10d3c62872725538d92a1c2c940dc4caa69c620))) else (if Nat.blt page 17 then (if Nat.blt page 16 then 0x42301b56a007e2340108429404201a058f010107a4a083af4a41c49620c2502c74c8082c934b1c31a20c3d1105d87082c62041519b20d4941065258828634b1b19a20918d10440688692504327a2218a50d0bd25884463441f1a5a0d8cd504c62882004aba401ad8d00d2b4c05711800840a4a0204a501029880812940406020203190103aab881b25040c7a71fdb16902d89c81094e4073102028138f6c03c7fb2503f97a21fb3138fad25963264e3e81a71ed0ca900803a8020113f44a01f9a500ffcca87fb2503f87a21ec8078fc92807f32503f87a21f8b108fa92587ce3423d81951f30d00f946807e86483e419a1f780d0f8c0507de0343f69281fabd10fcd89c7e49353f14961f80d08fb80847c40343d701412f0070fae4a07d4c383e64a058c0d00f912687ccf443e561c1f21880f8c06c7d12503e74961f118d2c5c0688072514009281ff3d3cff1e887f6c4f3fa6219fbb0e0fb52847d864b3e931058b0d08f840847ac01e3da1a61ec8100f5c0807b2c5a3da9281ecb13cf618704bc64a3d71a51efd570f79eb67baf44 else 0x4567a2228a50115e4a08acf4445062121fa52acad28512892c4193211e19881060c8082e64041631a2270cd105465089c334454928229bd1114989c8a29354504962279909134684828334460928a2ec941171e9e8b4f44459627a2c310d155870898942447327a1f192aca8c855aa6378933102098d0901c66e7d23353c218a225813d12806e89065544731022024b10fd25982433441201a22049410fd87088b2504447a2221b0e110928488264b43e3106080d09040084874c4cb293261f40d010e18807cc3343e519a1f180710ea4a0872f4440a49aa1c24b10dc68480c02a3e201421e557103189a876c384364a05940d0101406c7c20344339282172501078c82834620ba51a0d938d02248628858c4cb26326219c9410c1870854940b251a021498d2c84068850c40b203202183d1109d26883863541931058f8cd2244628858c384183104480c510ad87082e62088f18a2163d110ad87085092c42419b21424b1058c4111c31442561c212188105401085cf4442d61c21524b10a4c5684e62042119fa0a0c5104807c84c037) else (if Nat.blt page 18 then 0x3dd1959e68c5115125913c62043a1a0a170d00fd866a25431445349644e98810e468285a3403f519a9e60c51228c411383143f40149e5802122cc9291264845231044d8c50fcc05279200845131044d0c510280828120293c800422824b2264c4087033542719a1e38c511fc08084c03447e1a02128cd1211e8889e31448201aa3e00d10dc0528460283f000e9e30020fbc0389043403ee01423e8d011f98708fa92c44e0042403d111346288fe03547c01a44c00212364a0918f44488627243a4d52192588e864b44c3102210d29214686906342ad8195c4b8c512040868f604243601aa1100d10200567da0293c500423999010840808e6940b2e1a021001011e2ab88ef2504767aca3abd111d189c8d094246449623919391c4c848e06204411ab5968d3a25862883e04e3ec0209ee00a498803a78800841e1a620e81010706808dd55c46d92b23630e106c0808d555c4697ab234195919aab88caf444644ab23181091012a88c202845b92822bbd1115189d65894e89549620d1938facc8218862045f014a2f00751492808b7250 else (if Nat.blt page 19 then 0x4aa31059a8d08e740844ba01e4a8aae253bd6d299e8894a6562c5021278d5753beab89db25b4eb9282753d6d3a5e9e9ccf444db62726d255d35d25966864e4d41ad1ce0d38b106844b832a4cb02726101092a408094802a46131023c255518125888a6548aa3102018d0459462894401c45f49641a98810086822b831449d0092008d312740508bc92c8a931024ac941241e8891ac4e46e4a7a35250d19925a8ba92cba6327d99993ab74c8752062b8a831021e0d3d0d069c81c3434001a09ef8cac56c62894002b49f00fa4f007527002693601148b62624525012252809306208a718a1ff80d4f5001091094049932aa4b9951170c4114c3143fe01a9e9002116d87114a92c3fd3268a518812564a091ef444774a5a2d24b1110c955b86438a43102068d0cff06827a231449332aa3b1925164c415b23358a318a1fd80d4f7803e7a00084874a022c188228862881804d40b01a9e7802115d87114292c13431022b30e228125879c620490928247bd112198848ea94b46c4a1a32a4b515525888664ab2f32144f98810ec68685e342 else 0x4bc32c276557139e4a059664e4c91a725d8d30b286806020404a7015270b1313200b098e0404e8aae273c941381e9c9b0c383a132713198d934869c94c3364d11a625b0d0134069896a3404b401a271a5512cc06898c04c4c501a2678d0137408099c0344b001426680d12bc0509ba3404e5aae2724941389eb49c2c414e061c26f993937869c5923364dc027266010131006c95c0344ad02625280d12b0c989b355c4d87a226a9968b20c849863424aa1a026b1955354c409a2c4cb38326267b1013464a09a0f444c649aa67a4b133868499a0422c7015269d57132189a9a4c384cc4a059b8d00b1806c98c9404c54a0263310131528099555c4c99282643d38c058b498ec4e4c44a72619880e8009c4c201e4bc92825cbd112d989c95892cb363271cf8d3898065498001d401008a5a25012cd28097c6544bc92825c3d112c92809732504b87a2258b1092ad25873c34225f19525a19212da4a096af444b362725924d52c52589603424af02125649412ad8709832514bf92825ebd3d2ede88602c4f4ba621a5bb0e12b928495a64b))))) else (if Nat.blt page 30 then (if Nat.blt page 25 then (if Nat.blt page 22 then (if Nat.blt page 21 then 0x5a49282cd3d3d655e88b18c4f586621abe30e15252859fa64fcd7325e24992aea0c8767e642ade31bcb718862c4c409fa34f4d71a5a248d28ea068667e3422de19b8f58c7c7346362dc3150b118a29f813d4dc096a5604351f01be8e007f45c036a38013517007a88a5554052589f86548b031028825554012589f66548af310287a5553fd2589f465450e32aa7f18813e46a915c314511aae288494143de88a1cc4e5054a1281a4b0a70caca1a64e50c32128598831206ad67834e8ad18a26b01593e06c0a112605067b0282998140d2c09ee9544f64aa280c941401e889fec384fe4a127a995311cc956766428ac31026a8d293dd2589ec92c4f792827b30e13f24a09f6f444fa61c27ca5093e0c969ea6204f41a128ac941451e88a26c385124a12851955424c96a0e64350431ba8118853f4c409e6354c461a55d38d0ece868552231f8ab18a26a012930469898034c49d00e27655713a24a09caf5a4d961c59ca568e88cb459864e26431b2698d6932869c97e34c4a819b27800a527003a9c6c4c4be02027131313b92c097a040 else 0x54d32105b18814c066aaa094c5514a02a8b121541878aab2505547a52a9bd11549870a9e94e54e314aa6988313c694a983368b518a29780a55ea4a2af12505777a7ab9bd2d5c9e8aadcf445656272b1253d585286ab693555749667f193f130c95aac643d4b32157018ae2d0c409fc34f44c1a52ab0d0d52c6845c032b0b418a2a2013d528086a5c035523015ea12551508ca9a8295454132a298b1614b4068a8525054161c2a4557151e4a0a6af595467a22943165515870a88942d4332b6a0195312cc956826428b33102a18d595006a889634a3411a10598c514f0094a5804253a1a629d49414e5870a7d55c53d7a229e0d69488684a76042538020299b1314c5280a60c405339282993d114c589ca4893553049669799094bc684a5a04e52101529698d14daab8a6b25a526626a9a30e14b9280a5805a52001b2922501491880a4204052132029555714a64a0a50f5a5277ab2933d394958b4a4694ec4a32b5a0193a2c8c408943563401a70590c514880aca4004e51eaae28ebd1146eab8a34f442df32128c8169460084b5f251) else (if Nat.blt page 23 then 0xbe18a293013715d8a88ae954d8501a2c280a15fa4a0ab4f4eb4562745eb0e0d1529c17a92cd8301aac180a5561881b0295458132a2c00d515fa4a18acc4a8bc61c22b25282f1258b092515829282bfbd3d5f5e88aaec42cff4a7e6c252f155295752943b424a14b7a4b62ed2589fe64f4d8325a2a9928ea4c866846421ec3158e7189c5bcc421766205451a7a9e8d2d4d0687a3a32bd1a193a8e8c7d468636ad6f58c544aa22a19535ec050af601c5719282b03105569871aaa94e8ba4962aa99382e8c40a66341d79014abc80755a9298ad2c585764a06ba99015d4680ae8040d524a62a919315c0080ae32505687a72aeb1055658718a694a8b949622999282e4c40a64341d6f012ab780655b4020ad493456c9282b5bd115a587aad0c3855f4a6ab1a505561259ace64ac5231f6a798da2e0c40ace34a45219f2a78cd82e0628a6204d5660252b23d5157d8b0ac6c4c55c49a2b0494157de9cabcf4455d61c2ae253b144c95a9c6368b73102288d2953866c16e314524020aad4941565e88ab0c4ec504a56a6a50a2d92588a064a else (if Nat.blt page 24 then 0x5ab014ad480d3698068b4c0285969282c5bd3d609e88af0c4ebaa4a7da5a53ab912872e092d8c34961d5193cd2cc9c5c86431ed3158e7989c5c0c421866205361a7a950d0f478657a3632751e18fa8d8c6d6b809eb5a043dac015ed500a76a004eb5801f5aa00ead4006d69c026b4a00f56d4a02b6313168c020ad6c4cd9f4aa2cf99516706a8ace94059f9282c0b0e1599280b3925058061c2d155716864a0b14c59591626abfb0e1595281b40656d9e32a62e192a308c40b4035659e1aa22e0d28308628a6a05959d02b2cd815316d8a88b6954d9901a2cc80a15fa4a1182c380c14966cb80d565c052b312515969282c83d3d5f5e89a0094fc5a4a5571a50e301258a0064f45a325171990c300c40a8c34f5291a1aca00d36392a8b1c6545634a02c7494164eab8b2525058a7acac8bd35641e88b0ec425624a16c7995b634ca98b264ab4632157098d62fcc40b1e35658d1aa22c8d28d186845c23350bf18a294016549406aac0c4c55f4a02af3131571268b1755c58a92d2c4c9596224a0b0ec5a55b4a062c195a2f8c408b0356 else 0x4641ab1a90d3832c628b740425de014aee557176e4acbb4c385b901b2ec557175deacbaa96029c32ac650c50328010b9e34c5cf9282e730e174aab8ba2f445d00212e68101725898b8ec405c99282e43d116f126ab8e92c5c631f6e28d09714084b9755c5be626ae530e1711280b789405bc6202e0d5717024a0b7ef565be7a72deb1696ed29cb746565b93276318d5ad4469d19231446302b1a88138324010c1555d604aae301496d8024a0bfcf5b5fc7a7afcbd117b589cbce95a5e64abaeea55976529cbac942d0232de31195ad40c9d5ca643a93314d1f1896320c40a0435b4621ab1a80d38b9468652632923e1928640c517500b6ba605a5cc02b2e18139708086b70042c5f4aa2da19516cc050b32f4458561c2bda50b184c9569e6428c73102d0c9656624a0b24f595847a22bd313b4052b38c0956cd94aae2ea552d3929d18c92c50132ca301959364caa8ba65434e327063188151c6b2a7c3555b60272da810b6c8053b620285b200ead880716c002569a95834d32c2cbc94160de88af2c4eb4c4a7462a4b0d34c9c076620))) else (if Nat.blt page 27 then (if Nat.blt page 26 then 0x63a92831cbd698e1eaec66f566307a73173d118ad89cc3a94e61c32bb089959838c9cbac620d041ade338d5ad5869d19c31450402da338158d5809c19c0085ec6322f2b1831992c08cc6605d21b02a400c3830050c1801c60b00870400d1820050c0355c5fb9282fc3d697718b4bb0c4eb554ad54b24d690126319a92c35532d14b18d4900c6219a6205cb1ad2e08d3982406ac0e031e06014b030075814022becc4c5f5626301a581806ab8bf52505e462b2e00d397fd2c0b7a0405f46262f9b1317f52a8b7c0585fbaae2fd49417c9e9cbd6c5a5e362b2ed313b1952ad6a894ea9549ad1fa4c63312588ca65635432714a98d48fcc621986205d11ab2e50d39724698b9034c5f64aa2fa25216f0098b8e340df13142f88ca1718080b8a0345f8aae2fbc9417d5eb4be6c415f261c2f125597c1295bde64e5ef1a72f70139710080b76036dea4aa2f519537a52a8bd26545ea9282f4b0e17b24a0bd6c38de832a2f40d51785280bc2940b533201a98d01796ab8bc92505e37a22f1313978129cbbe9425b0496632195ad48c9d196620 else 0x64d930325d57192a4acc932505da496636195a34cc408d83560d318a32d557595eab8cad25a65592bb28c95993a4a0c98c5b630626b2430e191ccb4c8c65760e31b2ec988341c6b78d6356aee19bc690c5141c0b68d60562ee01b86900218de4c0c36960c6a3302350d83910038c8801063baae31949698be4a0c5af5a62a62d30825697612596b465a8d13101ad0d68344628c8404d641014f200075900022c5094c6274a631f3d81899298c7a66063baae31b49598692acc4a940637aae31b49418d5e9cc68f446244a72eb98831a46ad6b234e8d018a2348158d6409c1a0008632aae318c9598beab8c3295662362631131318b6ab8c592506204a030c195988d898c42c4c62862a3139951895880c472506227a2310b0e185cc95c3e33661f01b30f98d18aaab8c532506267ad3123159881280c2c656e1e1a730f013985d280c2a6406174a030a1901855280c28640b581a01ac010186eab8c352506197a230c313985929cc2664e6123106340d5ad5c69d19e31446802b1ab813833c010c2155c60f92b321d5758feab8c7925b) else (if Nat.blt page 28 then 0x67962033c25019faab8cfb25067c7a733dbd119e989ccee94e5df3106388d5ad9869d5e03358d818a2388158d9809c5e00350d800433881519bc0a8c0b55c674928339bd119c989cce095a66e4acb0925096c12598e0656b6532746b98811c06ac6ca34e0d718a33681559b009ccd604266a012b340cc1998030cca04c66302033080d197c020cca01c66300e330807197c038ccc32866402c3310131980080cbc01c6aaaaeb53d571a964b6d472506a17adb503d3da75e88d26c4e6914adb482569a392b2c8c94f61c4a1b08a50979925abba92c68c327b4019399fcc86cec642675310b3498834246b79b4357c6f1ab5d80d3ed9069d5de343a97195d208c9f99c63fcba31b97118ac6b0c514240b69b405746f02b1d8013cd9009c5de043297015920809d99c03ecba01b1ee0098e8003c5c40121ac008654ab063719811b86c1cb601c65b00832855718c9eb2c96f446104a12ee24b2354c401aa31465902cf2c0075960022ca955c6539283293135929870c1e6365db3106368d5a3506288da0560d40043285571925e88c9e042 else (if Nat.blt page 29 then 0x5e561c345a5699f929cc0a92cb7132d46f9880dc46b41be3146a9014f540075aa0022d34c4cea61b03530181a92ab8d3d25061a6272f230e19f529cce892cc7732b46f18811dc6ac1bc314ea21b063b0d51a880c08ec05469962630c25019f0cb0d1264c67a32034fd571a7a4a0d30f4e68f62caf1b0e1a2129cce692cc7532b5b7193a374c408ea35636e1a706e8c51a1d298d0c94c61749a33c99319e0c68d08940e951a034a8101a0c668d2d2546951a03410cd1a72ab8d3725069a7ad34cb105a61870c2c9365e249634b9939a34c82d0264067731b33918831d06add2834e8dc18a23a0159a5009c1b8008e921b034901819c0c411b63140db004347bd119b8c40d1ac4cb6d1a61b68131a1d8996d864c36c1a6342b132dacc986d634c61531a3423102da0c806d03406837a4343c941a19e88d0ac3867949ab4224b1850c54bc2620c731a57410d0a3686288e604a68202106d0021a2eab8d1525067c626b44b105a21870d0294061331b2f018831c86ad762341b671a046c8c511c80ac76204136702006c80219e5280cf0940 else 0x54c004374c941b9de96dc4f4a6e07a236fb0e1b2929cd906296c631034a0d2db1067ed8633761e18faf78c5552c6299be04bc8302536100fdb0406ed7e036af300fd54004e91401f2e60098ef00435e8071d9a4a2ec525075d7a7bacbd2dd51e8ae8ef4472062738ca53dc61286e1693570449635a193da4cc96df26436f731fb0e98ad7b4c42a92620d121a7e6d8d2f1e8695dd4343ebe1a175e0cfebc865754e31fa4218dcb90c5638c628a2404f4db025a3d0129ba8086d7c0426bc01f97900aca9c03e48401b1ef0098e9003c5c80121c60085ec4967591952388c40d643540e218a35aa503ac4ca8d6235468f4a4af5a4b3ac0ca91c26206b01aa0708c51ad5899d5e3546af02a2f524b17a5258d652506b17a235830e1abd284d2464b5e83105b98d09ab8084d7555c6b992832b3d65ae1e9ad6ef4463962cb5b30e1ad1284d2264b690325347192591cc84bce620eb31ab7568d531e46956e4342af119bc700c51acc0acd5a0544790251b90108bc406e1c0008c7833023c0d83aac038d560106a4aae34fc941a71eb4c36c4e)))) else (if Nat.blt page 35 then (if Nat.blt page 32 then (if Nat.blt page 31 then 0x4e01a5a430d29bb0686d8c3422aa1959230c9c7c063e3aa31b17418a87e8c51bfd8b0e00c4c7007aa37fbd21bf8ca8df6048703aae3814959c05e88dfac5a6fc49ab7d24b3b0c684d860425f118a47e00217c1259df031c8fb18a37c00703ec010de494c6f162c37aa531bc9280de06486f07a4378bd21bbcca8ded55c6f492b379bd11bb98b4dda9356ec4963759925558c4190a356ec11a147d0c513780ac48801a1d4007370c941554c411f23146db32636d2561b79280dd06406d962637218d1b60c98dc86346e67a236ba531b95284db89406e332134b0d255506291f00086e192808fbd11b5989cd929356c74962a99883210694d803428f718a08fbd11548c411ec3146dd61c2a88c51b6cc68da63486d231e3688cf1b65870db06366d519eb680cf15406291ea0086cf32436abd21b49870da26366cd18a47a0021b35878da6c3d6d061e367b0e1b38652d983148f300436f3125b71890db4c3d6d761e36b30e1b50692d9634854f18a4790021b25870c3e31d54e18a4788021b1de88a9a6208f018a3628043b01e88d80c38 else 0x6ee01bb6500d8be405655a01f24800d8f9804c76001e2ec00910e0042b21882bd865321a3142f6014886802158cc415ea32990c18a17a80a4430010e3a64071b01a38fbd51c4d8b0e3cc4c70f49a38e1955588c41e34354af4194d560c7e42c628e340542f4014956007c7c80263ae00f10b0042b0988242862821400862349aab024b2424c402123147153104840c50420010e2c6497143242af988241c62820e00862249aaaf24b2418c4020c314712013310a4d557525920a62010518a2ae18824106282080085f44964818c5040c010e2f2507137a7388bd11c41870e1e94e699325b87190dc34c7adf8637620314af9988556cc419c234bc871a57860d0fbb466fd90336aab18fd238c6e5d462b2043144e1025a438129c30086dda0376c801b155807c91c0363e20131d60078ba8024408010ab4c38901496080988156587120092c100310383a4b23fcc401fe3147084a4b8325215612591fc6200fe18a3854941c25e88e0ac4e6984a5b7d250d7c925aaae92cce0325e43192bbb0c87d8c642aaa315d23189e5d0c431fa620) else (if Nat.blt page 33 then 0x56931048d0c50468010e789497374a42b424b2464c40232314f261aa3930153c94c90e4a34873f3107940d27c90691230314728024b920120460010e7b25073c7a238430e1bf9284c4e9365f649639d98d9ce8c4191634aed41a15570ca692464b22e31448b02536a0108ab8052492025117004399a4b2458c4022c31473249648a9880454629d9c3346ce01a399bd11cc9870e0e92cc8a31f76618da450c4091433e6cc19b08a0c51cc407ae5e32472d02039600d1cac038e70f4473761c38324b1cd8c6ee6a62b734310b98188338c67f91233eeef19bf658cdabe8657e5c31ff2a18dcbb8c5644c6289c603f48901f37780ddb2c06c5f402b72e00fb95006c7d00263b200f1770048898021ca12a8e4a62091218a3918021c8cc90e4c6497243242b39882444628e440087469283a2bd11d0987ae82c387134a6b8f2505c15258e8064b73e32539c9925ca4c90d6a64169a31fb7e98dd898c56bea6215653107938d2fc846959c433fc8819f7770cdfb2866d5f232baad18fd240c6e5d862b21c314727025b90812938807e91003e else (if Nat.blt page 34 then 0x5794964959880124628ea7250717620b8530e1c0d29ec549375f8496abc24b3bd8c9fdd264eafc31bd5898ae92cc4f2f262192931037b0d3dba469c5f83372b11959258c9c7d863e3b631b17918a8948c51d94057ec801ff6300ebb2004dd8c022ec062092818a0940021d84caaebe6545773107af0d5249c628ebc0541270043a225315d8c4124c3141260043a1a5315d462924a00874262c3ae2501d6cc80ae6620f5a1a04920c51d680802480087580203ab00d1c0529aae492cef3326f6f993248cc40de634d6df1a60918c51d5c04deaa0187550062b8b0e24892582446207520263a80131d3c080e9403474c61c2b81882484628e9404056f4964901881d34082e9604074901a8760021d4e4a0e82f4e710620b84b0e1a6d296c529375f7496ab724b3390c9791864aafb31bd5818ae928c4f2f062191e3102720d2d2306945f63372b01959250c9c7d463e3b431b17818a88f0c51d4404fe9c01bf4800cba7003dd2001aad892c91d31008e8c51cf5292e7094856b49648e1880470628ad462091b18a08d8021d11268e86634 else 0x49102b3bc813cad403e49e01b1fa0098ef803c5f401226e0085ce0182c2a4b1a7d8aab08c38ce84aae4825524d92589d065549032a09b1881ddc06deec02877600e3ba0cf160d87126a92c04c3103b54941c29e9cc96c4f5fb61cac130e2ed129f6f694eab449bd2724ce5f125b26692c3b43279bd9938ad0c6e49c6331f93158ef189c5f0c4226662077301bfb900afdc4052ee401f77100eb843d31c1d880e0cc4076e49649918804c8628b0292c7056203b7a555db52a8afe92cf6c32a4989881db06a826231457e7a249830e04c1258ed525069e625afd30e55f58719ce94bc8f4a5559a4de9352672f692d92f496273992d23cc9456663724d3198fc18ac774c4e2f662112f3103bac945dc24a0ed6f4f7697a23823109ad929ed3a94b6484a1afca4b55f1259a2664fce6325e47192aec8c876ea642ab2315d26189e5e8c4325c6205131a7a730d2d2386947643433751a11590cac93064e3ee31f1dc18d8bd0c544b8628af662092d18a3a2bd61a712aaaf492cce532ae4699524b0c409ca35548d1aa0960c53d9c038ece010))) else (if Nat.blt page 37 then (if Nat.blt page 36 then 0xc931ab5bf0d3a50862892605637e0270a10020bf86806020407910153c68079e34080f1e65558f31057f8cd6504628f1c03578c00fbc58021639258e366347899283c43d11c69284d4464b58d3105be8d09e1c084f3755c79a9283c03d65e65e9af30f4477c62138ca5098e4cb2f2e65779232ab50992d930c86bfc62158c3107c80d5fe286adf0c354cea1a5e490d2aed46876f8342afd19ad5b0c7e9406372fe31593f18a3c8015de280acf0c0544ea025a490128ed40866f80422fd01a95b007c9400363f60131e00078bf80244fc010e2ec4c6324acb16a50562d25927c62013e18a38b3131c55280e2894078231049e8c504f4010e2694078332abc09951628c4127831413c0042c498824ec628276008712626388b1318b1282b1092c97e310c9d18805f862a27431477e013387a4d161cc412723141390043872501c35898bfa92c93818a09c0021c31280f0955c78092d3bfc959df64a0ef8c5a70b4a0350195ddecc9ec6064d77a324b1598d57f0c42b0c620ce91abe488d5bde469f56a31fa4f18dcbe8c564dc6289d2057 else 0x63c31bb011885668c41f5a357fa71ab7d28d533b469792c34ab0c19bd5d0c7e94c63730431594e18a3d6815de9c0acf4a0544ed025a4b0128c3006e57401f25300d8ff004c78c01e30400914e0042cca4b2534c40d48c5559861c67625572552a929892c4ec32aa4a9950530c41f460287a300e2cbb0e252d2580a062076a92831db13d805872b2cc38b0b4a7d5ca4de94926730292d949496185993cae4c6e4a46331fd3158f1189c604c422926207a101bfd000afe7c052f4001f79f00ebd14945e7a4a0f30f4f7697a235ba53da8d296c74943600496acaa4b3450c9f9d664bc94325585190eae0c574a2627980310ca4188145069e9d634b4941a51850d0cae06564a23271fc18f8f08c6c60062a2903145943104a38c5051c010b2692cb05320ca31880c1468228c31479c01a3cb2555649259f12654b04320ca29881e246a860834114518a38f2501644c4160633594418a18180d4510010f2a9555904967c41952c08c832866207881aa1810d0450c629f1e36078f03038ea501e5aab8f2b25071c6272ffa4b1e50c9cf26620) else (if Nat.blt page 38 then 0x15918a3e300a1d15898f809557bc4aa2d0a4b3e98ca92b06207a61aa0ac0c51d01899f583607ac03039fa503eacca8f5635473e4a03e11883eb86abf5435495718a3d70155ea80a82ae00873d7ac39da531ce9898f8155c76f7a239cb1318f5284c0692c7bf3213df18832646ad576329a54192cab0c512640ac5760292540128ab0021ce1898f7292c9553100aa8c51cd5298e68c4c733626398b131ee64a0edcc387304a064c192a550c4093034a15418a3dc0125cbd280e5cc4c7b6192396a501cb1280e5a94072b4a03953131ed0098f660407b201a3d88071ef24a0edac387294a03dd98ddee8c42f6e620cee1a5e4b8d2ac3466ff6a31ffb018dcc18c5654c6289dc04b49702518680dded403ef6001b1ff0098f2003c60c0122a6008728626393b131eb92c0e4cc4c7254a03922501eacc412a43147a9004391a501c89280f526547214a03d61955ea8ca8b4062095118a3d4002167d258f4d25076c61c353192d678c40f8b55c7c49283c03165e6589aed6c387204a032b1965f0ccaef826567bd32abd79951ae0c9ad4a64b else (if Nat.blt page 39 then 0x2591939008c7c7a063630c31516418a3f48139fa0084fcc02b7e50153f2009bf8c03ffbc01dfdd00e3f1804df78022fba0106594acad724b2e60cb12c66203981ac0b18c51f60054c8494d5ad4964b11880588628f4355c7739283b2bd699658b4c84c4e7d9624ae930e190529cc1292cb9732d4b09880e5c6b42c23147d802d3eb009bf3803af9c0116084964b0188181d8712be92c15f3103eb0cdbf54050faa01c7a0aae3b94941d91eb4b58c38b964ad4af24b1f4cc644ae3321e71937e680a5f44650b5692c85431002a0c51e7e4a0ee2f4476362732c253d901286c0c92d5aa4965de993ee54c9d61e643abe315d2c189e614c432ba6203981a73e80c9df3c6360a63147ce015be6807df3003ab5292c5a861c3e500d9f24050f3d2507847a7bb83d11d8989ccae94f63f4a1b0224b569125977864fb94327587190eaf4c574aa627984310cad1880ef069e72834e30e1a195e8cac95464e40031f1e518d8c20c54568628fb604f7da021beb80adf5004ffa401ffcb00efe4006df48026f960117c8007ba331316892592b2620 else 0x2db18825a86282d40085b53104b48c505a4010fcec60ca03302500d83f84038fc20107777a214e25595212592d062016818a64fa5812706c1fc00285b449664e8d516ccc4193a34985618a24e8124158010d509555b24966781957278ca92ce62049c1aabf10d50154628fc202a7e000f3ef8071e8de88eecc387674a1355992d96cc86c8863760c310ad8988328869577e343b9a1a15608c7e598628f892597a29283cd3d65dd5e88eccc4e6b94acb55255da9d2aacb494f6434a1b0524b56bd259a2a659cf132be50995b3bccab934654bbe327dcc993ac40c8758062ba59313cc31886590c40a2a3594f11aba508d593bc6aa9343543be1a79cc8d38c4068658032b)))))) 25 (i &&& 127)

def s24Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagValueLookup s24Offsets s24Arcs 6 13 11 1 6
def s24Parent (i : Nat) : Nat :=
  let page := i >>> 7
  unpack (if Nat.blt page 8 then (if Nat.blt page 4 then (if Nat.blt page 2 then (if Nat.blt page 1 then 0x92807e7a507e4960781a007c1a587892807949607918a0781a1002aae07292807262d0724a707231007219b802aae06f4ab06f18f80292885892805832a06b7a78589280697a20586278586218589280647a206461c05892805d7a205d32406062705d49a85d49605d4a105832585892805961c05931005818a00200e05692881300e85492801332a0527a78139280507a201362781362181392804b7a204b61c0139280427a204232404762704249a8424960421a10420210424a101332781332581332181331b8133108139280387a203861c0384a10383100131a78139280307a20304a103031003031a0311a10301a50131a18139280297a50297a202949602918a0291a101318f8139280227a20224a102231002202502218a0139280144960147a201b61c01b31001b01b01b31a01431a01918a01431a01702501431a01500401402101302500292880300881092800392800e7a50037aa00c4a78039280097a50094960031a58039280047a500449600418a00302100200400103f800 else 0x4a40ff6270fe4960e418e0fc31f8e41a18e49280f07a50f07a20f061c0f061e0f361e0f41a40f34a70f03148f03100f01a10e49280e57a50e561c0e56240e961e0e91a40e94a70e53148e53100e501b0e50210e44a10029280e161c0e1327802aae0d79280d77a20d76270d74ad0d74a00da3270d73210d73100d7325802aae0d392b0d361c0d3321802aae0cf7ab0cf32b0cf31b802aae0c97a20c94ab0c902d0c90210c93108020140c79288b20148c400e8c49280b27a78b29280c17a20b26278b26218b29280bc7a20bc61c0b29280b57a20b56270b549a8b54960b53210b54a10b20278b201b8b23100029280ac7a20ac4a10ac32a8ac3100ac1a780292888c00e8a992808c32a0a77a788c9280a57a208c62788c62188c9280a07a20a061c08c9280987a209832409c62709849a8984960981a10984a108c32588c92809461c09431008c92808d49608d7a208e61c08e31008e31a08d1a108c1a5002aae08a1a18029288780268860088869280789280847a50789280827a20784a7878) else (if Nat.blt page 3 then 0x7ad96caae17e7a796caae17b92817b7a216caae1739281734aa1777ad17362097361c17332717362716c4ab96caae16f7a216f49616caae16d32716c00480102716502116501316500e96500e16500896592880202795b02195b01595b01416001395b00f95b00e95b00e95c00895b928002aae14f92814f32b14f32a94f92815431015432a14f32a1521ab14f32a15002b14f7a780201414d92894901494a00e94a9281497a200201a147aae1409281407a69407a214032a9401ab14002b140627802aae13832a13d92d13892b13892813862d13832493862180292892f01493400e93492812f4aa1327a792f9281307a212f61c00200e12d9288e400e92a00892a9280e432a1287a78e44a01251a01257a58e47a28e492811f02012100c91f00691f7a20e492810f7a210f49a11b61e90f61c10f32510f32490f7a211461c11431011432410f3241121a510f32411002510f6270e47aa10c62610c4a78e44a18e49281033241087a71037a210361c1034a710331e90349a8e49280fe7a20fe else 0x4b01ff92d9ebaae1fd9281eb7ad9eb7a79ebaae1f89281f87a21ebaae1f09281f04aa1f47ad1f062d9f06209f061c1f06271eb4ab9ebaae1ec7a21ec4961eb0098010081e9aae98800e9e60089e6aae1884b01e492d988aae1e29281887ad9887a7988aae1dd9281dd7a2188aae1d39281d34aa1d97ad1d362d9d36209d361c1d31a71d30271d36271880141d14ab988aae1ce7a21ce496188aae1cc1a7188aae1c59281c562d1c54ad1c74a71c53101c51a11880081c39289a90089c19281a932a1bf7a79a99281bd7a21a96279a96219a99281b87a21b861c1a99281af7a21af3241b46271af4a79af49a9af4961af0211af4a11a900e1ad3259a99281aa61c1aa3101a918e18832a9a63101a602d188aae19b7ad19b62d99b61c19b01b19b92819c62719c4a799c49619c00819b027188aae1949281947a719462d1944a7194310194021188aae1897ad9897a21894ab18902118992818a62798a61c18a32518a008189015188007801aae96c014985aae16c4b018392d96caae18192816c)) else (if Nat.blt page 6 then (if Nat.blt page 5 then 0x7a7a6692827e7a2266627a66621a669282797a227961c2669282707a22703242756272704a7a7049aa704962701a12704a1266325a6692826c61c26c3102669282676272674a7a674962671a126619225caae25d7a225d4ab25d02125d92825e61c25e32525e02025d02b25c00f80100825aaaea03014a5600ea56008a56aae2034b025492da03aae2529282037ada037a7a03aae24d92824d7a2203aae2439282434aa2497ad243620a4361c2433272431a72430272436272034aba03aae23f7a223f496203aae23d327203aae23a61c23a1a7203aae2367a22364ab236195203324a3331023302d203aae22f7ad22f61c22f027203aae2249282247a722462d2246272244a02284a722431022402722400f224021203928a04008a2192820432a21f7a7a0492821d7a2204627a04621a049282187a221861c2049282107a221032421462721049aa104962100212104a1204325a0492820c61c20c31020492820949620902120492820561c20532520500f20400e20300d801aae9ebaae1eb else 0x1ab2fe02b2fe62d2c4aae2f39282f332a2fa7ad2f36202f862b2f37aa2f56262f54ad2f31a72f34a72c432dac43202f032bac4327ac4aae2e89282e87ad2e862d2ea6272e83272e831eac44a42e6310ac4aae2df9282df7ab2df62d2df4a72df006adf3102c4aae2d39282d37ab2d36242da62d2d34a72d318e2d731ead33102d33202d41a72d31ab2c4aae2ce92b2ce4ad2ce18a2ce1a72c4aae2c59282c562d2c54a72c53102c53202c70272c500f2c502b2c401b8011922c200e2c1aaea5c3182bf00eabeaae25c4b02bb3302bb92da5caae2b992825c4b02b77ada5c7a7a5caae2b39282b37a225caae2a89282a84aa2ae32a2ae7ad2a862daa8620aa861c2a83242a91a72a862725caae2999282997aca997a229962caa26272994a02a04a72994a1299496299312a991a629a19a29a1932994ab25c32ba5caae2947a22944ab29431025c4b02921ada5caae28f4ab28f1ab25caae28662da8661c28632028a32b28692828761c2873242861a725c00e284928a6600ea8292826632a280) else (if Nat.blt page 7 then 0x7a237d1aab7d02a37d4a7b129283767a5b767a23797a53769283777a23764963127aa37302a3731a7b12aae36592b36592836561c3651a0b659283687a236862536861c3684963681a036519b36518a3651a5b12aae35c61c35c32036132b35c19b35c92835d49635d00835c19fb12aae35762b3571a03581ab357195b12aae35161c35132035332b35101b35118ab1200e34f928b40026b4c00eb4c92834092834a7a53409283487a23404a7b409283437a53437a2343496340027b40015b4018a3127aa33b7a233b1aab3b18a33b027b12aae33592833802033592833601a335025b129283157a53159283317a23154963151a032e1a5b1592832b49632b18a31592832901ab157a231b7a232661c31b49f31b7a232349631b31bb1b61c32031031b01fb1b7a231c31031c00431b01a3159283177a231801a317014b15004315025312aae31301fb12021001aaeac400eb0faae2c433030d92dac4aae30b9282c4aae3079283077a73077ab2c4aae2fe9282fe7a6afe7a22fe62b2fe6252fe else 0x32a3ff7a7be19283fd7a23e1627be1621be19283f87a23f861c3e19283ee7a23ee3243f46273ee49abee4963ee1a13ee01a3ef0213ee4a13e1325be19283ea61c3ea3103e19283e24963e27a23e361c3e33103e301b3e331a3e20213e101abc1aae3d67adbd67a23d632b3d60213d69283d7627bd761c3d71a53d70203d600fbc132a3d302a3d37a7bc27a23c2627bc2621bc27a23ce61c3c27a23c63243ca0243ca6273c649abc64963c61a13c64a13c2325bc261c3c33103c20043c102500100e3bfaaeb9c00ebbdaae39caae3b7626bb79283b87a23b86263b792b39c62db9caae3b392b3b361c39c3263b132bb9caae3ac7a23ac4ab3ac3213ac324b9caae3a961c3a931039c1adb9caae3a49283a51a03a41ab39caae39d61c39d01b39d92839e49639e01a39d02b39c02180100839a928b12026b9500fb95009b95008b95928312aae38f4a0b8f9283907a23904a038f7a5b129283887a23884a1b889283897a23894a13887a531200e386928b8200eb83008b839283827a23127aa37d))) else (if Nat.blt page 12 then (if Nat.blt page 10 then (if Nat.blt page 9 then 0x1ac7c61c47d49647d01a47c02147b4a13c1327bc1aae4709284707acc707a24706274704a0473327470321470310470325bc1aae46c92b46c61c46c321bc1aae4687ab46832b46831bbc1aae4637a24634ab463021463310bc1014461928c4a014c5e00ec5e92844a7a7c4a92845b7a244a627c4a621c4a9284567a245661c44a92844d7a244d62744d49ac4d49644d32144d19a44e1a144d4a144a027c4a01bc4a3103c132ac473104471a7bc192843e7a243e61c43e4a143e325c3e92843f61c43f31043e1a53c1aae43661c4369284377a24374964371a14374a0436021bc19284109284337a24104a1c107a24304964107a242361c4237a242b61c42b496423315c2349642831042301bc2361c42431042401b42331a4104a04201a04201a5c1092841c7a541c49641c19ac109284144964147a241561c41531041519b41531a41418a41031a41101a4110254100213c1aae4059284057a74056274056204094a04094a740531040532040602740501bbc1928be100ec01008c019283e1 else 0x61c4fe4a14fe3104f39284f47a24f461c4f44a14f4325cf49284f661c4f63104f41a14f41aa4f3027801aaeca4014cf0aae4a44b04ee92dca4aae4ec9284a47adca47a7ca4aae4e79284e77a24a4aae4dc9284dc4aa4e37ad4dc620cdc61c4dc3274dc1a74dc1a04dd0274dc6274a44abca4aae4d87a24d84964a432acd53104d51ad4a4aae4cc61c4cc9284cd7a24cd4964cd1a14cd0214cd4a04cc0274a4aae4c39284c37a74c36274c36204c54a04c54a74c33104c30214a4928caa00ecc09284aa32a4be7a7caa9284bc7a24aa621caa9284b87a24b861c4aa9284af7a24af3244b46274af49acaf4964af1a14af0214af4a14aa325caa9284ab61c4ab3104aa0204a4aae4a57adca57a24a532b4a50154a402580100e4a2928bc1015c9b00fc9b00ec9b01449d009c9b008c9b9283c132ac9731049832a4977a7bc19284957a23c132ac93627bc1621bc192848f7a248f61c3c192847b7a247b324c8931048a32448962747b49ac7b49647b1a1c7b7a24841a147b1a0482021c7b7a247c) else (if Nat.blt page 11 then 0x7a7d7d92857e7a257d61c51700e57b928d4a00ed7992854a7a7d4a4a05741a05740205747a5d4a7a2d4a92856f02057000cd6f7a254a00856d9285667a256649a56a61ed6661c5661a556602556662754a7aa5636265634a7d4a4a1d4a92855c7a755c7a255c61c55c4a755c49ad4a9285587a255862755849654a1a1d4a92854c7a554c7a254c61c54c62455061e5504a754c314d4c31054c19b54c1a154a021d4a4a1517aae5409285407a254061c5404a15401ab54092854161c5411aa540027d17aae5387a25381ad53802153892853961c539020538025d17aae52c92d52c61c52c92852f7a252f62752f49652f1a152f4a052c31a52d02d52c021d17aae5209285207ad5207ab5207a752062d5206205244a752002b52032052102752001bd17aae51d7a251d009d17aae5187a251802d518021518007d173100019284f37a24f361c4f34a14f3aae50b92850b7a250b62750b32750b32150b31050b32acf3325cf3930508321cf37b050533050531bcf34b0503310cf39284fe7a24fe else 0x4b05ff7addb84aa5fd7a7db8aae5fa9285fa7a25b8aae5ee9285ee4aa5f67ad5ee4a45f4620dee61c5ee1945f14a55ee1a75ee0275ee6275b89285e861c5e89285e961c5e91aa5e84ad5b84abdb8aae5de9285de7a25de6275de4a05e14a75de4a15de014dde4ab5b8aae5da92b5da61c5da4a75b8aae5d77ab5d74a15b84b05d502ddb802d5b8aae5cd7a25cd0215cd9285ce61c5ce0205cd02b5b8aae5c461c5c49285c57a25c54965c531f5c50215c54a05c40275b8021db8aae5b99285b97ab5b97a75b962d5b96205bc4a75b932b5b93275b90215b83108010275b00215b032a5b30145b300edb000e5b00095b0928d17027da5021da500fda5014dab00eda501a5a900dda5009da50145a6007da59285170085a3aae59b92859b1ab59b92859f1aa59b02b59b92859c02a59b7a7d17014599928d96014d979285967a251701a594aae58d92858d7a6d8d7a258d1ab58d92858e1aa58d627d17aae58792d58792b58792858762d587621d17014585928d7d014d8392857d32a5801aa580)) else (if Nat.blt page 14 then (if Nat.blt page 13 then 0x321e5daae6779286777a76777a26776276776206784a06784a767732165d310e5d92866a7a266a62766a02a6714ad66a02a66f4ace6a02ae6a02766a02166a012e6a31065d19866800fe5d19465e00e66502c65e00e66302665e00e66102065e00e65f00e65e00de5d32580100865baaee4602ce58008e58aae64692d64692be46aae652928652626e5292b646aae64f02164f92864693064d62de46aae64992b64992864961c64632d64632be46321801008644aaee0e026e40014e40008e40aae60e7b063d33063d92de0eaae63b92860e7ad60e7abe0eaae6349286347a76347a26347ab60eaae63192b6317a760eaae62f7a260eaae62c92862c62760eaae61e92861e62a62732a6277ad61e62062562b61e9286217a262161c6214a061e31a61f02761e4a760e32be0eaae6129286127a26126276124a06174a76124a061432061432761231061232b60eaae60f92b60f32760e31b80100e60b00860baaedb801ae05014608018e0500ee05008e05aae5b84b060392ddb8aae6019285b8 else 0x7a46fe32a6fe62d6fa49aefa0246fb4966fa321ebc00e6f831febcaae6eb4a66f592b6eb7a26eb4a06f27a46ef7a46f032a6ef62d6eb49aeeb4966eb324eeb021ebc9286bf3206e87a5ebf7a26e34a16e331a6e43216e37a56bf9286e17a26bf61c6bf624ecb61c6dd6246cb31a6db61eecb61c6d831b6d861e6cb61c6cb7a46d51a4ecb61eecc61c6d131b6d161e6cc61c6cc194ecc61e6cd18a6cc1a46cb4a76bf61c6c9314ebf7a26c73106bf0086c519febf19bebf01febf01bebf61c6c001b6bf0216bc00e6bd01febc4a1001aae6ad9286ad7a6ead7a26ad61c6ad6266b54a16ad02b6ad9286ae7a26ae61c6ae4a16ae0216ae02a6ad3278010086abaaee5d014ea8008ea8aae65d0306a692de5daae6a492865d0306a27ade5d7a7e5daae69e92869e7a265daae6949286947ad694620e9461c69432769492a6951a069502769462765d0306924ade5d4ad65d7a268f4ace5d62668d327e5daae681928681620e8161c6819286827a268261c6824966827a46830216824a068132765d) else (if Nat.blt page 15 then 0x92b77901377e92877962d779327f79324f79027f7962180101b77600e776928f6919e77401bf7100ff7100ef719287694aaf6c49676e4aa76c1aa76c7a7f6992876a7a276961c001008767928ebc015f63009f63008f639286bc32af5e31076032a75e02a75e7a7ebc4a075a32075a02075a7a5ebc02075801375501a7560067557a2ebc928748026752013f4802674f02074f007f48020f4961c74c02074902074a01af49006f487a26bc9287217a272149a74331a74361ef2161c721325f2131073f32572192873a7a273a31b73a31073a324f217a272a61c72a31bf2a315f2a310f2a7a273161c73101ef3131072a19272f00ff2a02072b01a72b00e72b00df2a3247214aa728025f21324f223107253247223247230047220257216276bc7aa71a62671a32071d32af1a01a71b02a71a4a7ebc4a1ebc92870c324f143107153247147a770c0137127a270c61c70c4a770c321f0c31ef0c021f0c49aebc9287057a27054a4f064967074a47066277054966bcaae6fa92b6fa7a26fa7aa6fe else 0x277dd0217dd6307e7015fdd0157dd0137dd009fdd1aa7df0157df00f7df00e7df008fdd0087dd928801027fc8021fc8624fd802d7d8015fc819b7d500e7d5013fc83197d3009fc81947d1193fcc18dfcc015fcc00ffcc00efcc008fc801b7c90147c9007fc89280010147c6aae7a59287a532bfa53107c232b7a5aae7be3217be3107be32afa59287b031bfb0310fb09287b8024fb83107b01927b600ffb00267b10207b101a7b100e7b100dfb032a7a54b07ae02bfa532afa83107ab32a7a832a7a90047a802b7a59287a602a7a57a780100e7a3928f9e01bf9f00ff9f00ef9f92879e7a200101a79caae7869287867a6f867a278632bf86aae79392879332779331079332af8601579102bf8632af8b01af8b02078d00ff8b00478b02b7869287877a278702178702a786627801aae77932af8131078232a78192d779)))) 24 (i &&& 127)

def s24Data : (Nat → Nat × Nat) := fun i =>
  let e := s24Parent i
  (e &&& 2047, e >>> 11)
def s24Tags := dagTraceTags s24Mask 156 (dagTagBases s24StockWords 0xfffffffffffffffffffffffff80000000000000fffffffff00000000000000007fffffffff8000fe0000000ffffff00000000007ffffc00007fff81fffc000fc0000ffffe000007f8003fff07fff41c00380083fff0e0001fff80407803fffffc00f1bf027e0e3f00fdf801ff87ff867f3fe0c7bc0e978c1618538c0f907e1807ffe6778fe1cc67a0 0x1e000399efe6bcc2c6187067c0004480022002081fffc66100000012100080027f8226198902407e0000110ffdfbf0841146161807dd90004403c81fffc441000000d39e6890027f8026ffd03fc3400001804011472e18cda7d91005911e676fd12f5f6b27e1ebf62bdf9a5df84bfd7bf7df0c7bc8e9ede865b159d07d37f58d3a7f77fbfb5cc77fa 156) 11 s24Data
def s24States := dagTrace s24Mask s24StockWords 11 s24Data
def s24Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 3, 4, 5, 6] 0 i.val)
def s24Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 3, 4, 5, 6] 0 i.val)
def s24MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [17]), s24Move0Map, s24Move0Inverse)]
def s24Moves := dagMoves s24MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Autos : DagMovesOK s24Mask s24Goal 128 s24Moves := dagMovesOfCheck (by decide +kernel)
def s24Choices : Nat → Nat := fun i => unpack 0xc631800100815184812101000401006a53f46118000024f4004211806129000000200400100424004812001f00c6320402004020001000c6f00002020000000c0000000000000000240c0048002001000002848120c893f42318010004010301d00c61214092141000000020013c0012000020000000a12048300c03244f9180000040120c68004811a4031a4013e00180460000000040104008004012048100418064231a4000240102008004030049100c0108c640100b00c012040001008000000000000400000010041900c0100c030040100001008000201000c0b004010000202000000000100000000000000240800000020010000000401014050000802c0300483184000000100410004010040100c0800411004000200100401064030040100401004030000002c1908c640000028080000000000020010004412a400000000000800001000802a480000012000000000004000000002000000010000002000004010000100081000000240008000204010ac030001b1848302c0120c0b02c8120c8120c0300c833f0030001000ce40040800c6c0041100000004f00200902400024000200802c68008010000201008020080001002008020000200802c0b1b010000010000002400000021cc00000000200000000000000000000c6c2000020080000800008000080000003f00300010004ef208000200000c6c000030100a04000020013ec0a008fc00c0000010004f1000020000204c8a04000004000087000002040030400800c0c020090000100400000080000b0200802c18000000000002008020000200800c1002002048f8000030001000000000013f80300003050030406a00000004f80200a00c0002800020000100802c180000000002208170000000000000000000020c740000000c140000204002004840001000000008060100000000000000000300c0604000008000080000000000031c8fc1800000000000a40087c000000000001000000000000007000180020000022800008061f000000000381c000600100a01080008121c002200080000a1e0000000001000000000000c060000200002810000000000601000000000300000000000000000000804010020000000004000000001000000000080000000080000000000000000000080081818002000020008000002208740001000000000020180400080000000000000002000000280400000208000080000000000000287000002090000008000880074a128601280000000002008000013900000800000020000208002000020083520c8120c00000000088300ca1af5a0000a0000a008c04280a00c011640200000000000040000000100c002802004880000812000842000000000000300c0c04010200080000004012641a000080000800088020000001800000000000000000000200020000022098020000200032889140ce00400100000004212900800401204230300120c410840164421000080040100c01000002040001004200000000100c0302c800000000000020080200000c4400008008140000000810000000000305000080000002600002010800000000010000000000000000000020008000814000012048320483000000000220c800011000000040060380d000020900000501004000000200000004000000000407010000000000008008040000000000000020080700c0300c0c0000000008000000000000102641a00000020000200022008000000001800000000000000000000000800000000088000100000000000200806600800008000180200002000260c800000020824a0000001a00000000000000000082000002288b027001080012b02820000008060b8a00040083082080481202000c4c000020982000002a0a0400010040000080609abd10c6108010004010b020040000080609422090000000201c0c00820000000ba2f0020400c030940004001000008361b00c03000000000000000000000000000c0c0000b9300000000080000000201c04000000000204000000000000305000080000000c00804008260100000000038000083f00020008031004000e0400a07814430000281600000000000201002814000080700002810000060000000008070900000a0681a47830238903c480012c000680002e0a0200826c000200002008000080040a400000000000008000000280012e1a02012048050140501005018570141200000020080000020c0000008000080000000400000020a2000000800012c00000040000000040180681b80000108000004a520002000020d0802c42000000830080240000000084000200002c282808008080080a100480200400008020082690800000020834200c020082a000000000208000000209834000a0000a000080008a02802000000280000000000020000000082020000008a00008000002098b02008020090200802098224abc385a010000180800848000c0520080000016000000001000000004000063000a000002010435100000c04200802088000081280482004b1300000000200080000000000205903800030000200022008000000000c0000000000000000008400800000880000020108020082208d2240e03800028002090a028000000e00000000000080000086038000008a23c48138021000800048000c052012000001e00000000000000000000840300080200000088008e24080202802008020c9080280002800020002280a008000000a0000000000008000000020808020000008a22c00020480020800000808000200000082703000000002000000f8020000200804808000080208a224890680002800028002280a0000a000000680000000000000000020c0a00000228002498b84000040180611a23f080000100008000004000802f90028000020000000c00200002026b000200000000e0f000400a0020a000204818f0000002800800008428784000000004002000000cc60020000000008000b000002200a00000000080030000000200000000080000000008000000000201004000a00000000004000000000a04000000000000800800000002008000000000002000000008000000000000000000000000200838282022d000000000200002008000024b00002002050000000204000000008000205000200000000608002010a00000000004000000000000002000a0008340802008000081a83000020000080020102400000002800000000000000000080000000008800000000000008020189000904400000000c0080400906090000010c00000000020192c0000020000003040820268080200001800201064000000038000000000000000200000000022089000080000a4000800002c200000000081000000000000000000000282000000000000000000000024000000000000000002040000000000000000b0200000000000002040000000000000010000000000000000040c8b1800008800488000800000022000000000008a260bc07 10 i

def s24Check := fun i => dagCheckNode s24Mask s24Goal s24Chart (dagKnownCloses s24Goal (valuePick s24Cuts (s24Choices i))) 2026 s24States s24Moves s24Links s24Sample s24Tags i
def s24RootAt (token : Nat) : Bool :=
  let s := rootState s24StockWords 11 token
  !dagAllowedRoot s24Witnesses s.2.1 || dagLocal s24Mask s24Goal s24Chart (dagKnownCloses s24Goal s24Cuts) s ||
  dagRef 2026 s24States s24Moves s24Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootBlock0 : treeBlock 0 64 s24RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootBlock64 : treeBlock 64 64 s24RootAt = true := by decide +kernel
theorem s24RootVerified : treeBlock 0 128 s24RootAt = true := (@treeBlock_merge 0 64 64 s24RootAt s24RootBlock0 s24RootBlock64)
theorem s24Roots : dagCheckRoots s24Mask s24Goal s24Chart (dagKnownCloses s24Goal s24Cuts) s24Witnesses (dagRef 2026 s24States s24Moves s24Links 0) s24StockWords 11 = true := s24RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block0 : treeBlock 0 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block64 : treeBlock 64 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block128 : treeBlock 128 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block192 : treeBlock 192 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block256 : treeBlock 256 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block320 : treeBlock 320 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block384 : treeBlock 384 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block448 : treeBlock 448 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block512 : treeBlock 512 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block576 : treeBlock 576 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block640 : treeBlock 640 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block704 : treeBlock 704 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block768 : treeBlock 768 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block832 : treeBlock 832 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block896 : treeBlock 896 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block960 : treeBlock 960 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1024 : treeBlock 1024 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1088 : treeBlock 1088 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1152 : treeBlock 1152 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1216 : treeBlock 1216 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1280 : treeBlock 1280 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1344 : treeBlock 1344 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1408 : treeBlock 1408 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1472 : treeBlock 1472 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1536 : treeBlock 1536 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1600 : treeBlock 1600 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1664 : treeBlock 1664 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1728 : treeBlock 1728 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1792 : treeBlock 1792 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1856 : treeBlock 1856 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1920 : treeBlock 1920 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1984 : treeBlock 1984 42 s24Check = true := by decide +kernel
theorem s24Verified : treeBlock 0 2026 s24Check = true := (@treeBlock_merge 0 1024 1002 s24Check (@treeBlock_merge 0 512 512 s24Check (@treeBlock_merge 0 256 256 s24Check (@treeBlock_merge 0 128 128 s24Check (@treeBlock_merge 0 64 64 s24Check s24Block0 s24Block64) (@treeBlock_merge 128 64 64 s24Check s24Block128 s24Block192)) (@treeBlock_merge 256 128 128 s24Check (@treeBlock_merge 256 64 64 s24Check s24Block256 s24Block320) (@treeBlock_merge 384 64 64 s24Check s24Block384 s24Block448))) (@treeBlock_merge 512 256 256 s24Check (@treeBlock_merge 512 128 128 s24Check (@treeBlock_merge 512 64 64 s24Check s24Block512 s24Block576) (@treeBlock_merge 640 64 64 s24Check s24Block640 s24Block704)) (@treeBlock_merge 768 128 128 s24Check (@treeBlock_merge 768 64 64 s24Check s24Block768 s24Block832) (@treeBlock_merge 896 64 64 s24Check s24Block896 s24Block960)))) (@treeBlock_merge 1024 512 490 s24Check (@treeBlock_merge 1024 256 256 s24Check (@treeBlock_merge 1024 128 128 s24Check (@treeBlock_merge 1024 64 64 s24Check s24Block1024 s24Block1088) (@treeBlock_merge 1152 64 64 s24Check s24Block1152 s24Block1216)) (@treeBlock_merge 1280 128 128 s24Check (@treeBlock_merge 1280 64 64 s24Check s24Block1280 s24Block1344) (@treeBlock_merge 1408 64 64 s24Check s24Block1408 s24Block1472))) (@treeBlock_merge 1536 256 234 s24Check (@treeBlock_merge 1536 128 128 s24Check (@treeBlock_merge 1536 64 64 s24Check s24Block1536 s24Block1600) (@treeBlock_merge 1664 64 64 s24Check s24Block1664 s24Block1728)) (@treeBlock_merge 1792 128 106 s24Check (@treeBlock_merge 1792 64 64 s24Check s24Block1792 s24Block1856) (@treeBlock_merge 1920 64 42 s24Check s24Block1920 s24Block1984)))))
theorem s24Blocks : treeBlock 0 2026 s24Check = true := s24Verified
theorem s24Known : Known s24Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s0Stock) s10Stock) s11Stock) s12Stock) s23Stock) s22Stock) s16Stock) s20Stock) s21Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 12 := by
  apply lowerDag (choices := s24Choices) _ _ _ _ s24Autos _ _ _ s24Known _ s24Roots s24Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s24StockWords; decide +kernel
  · decide +kernel
  · simp only [s24Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (0xfffffffffff8ffe8fffff0f0ff000000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 128) := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
  let goal : BitVec 128 := 0xfffffffffff8ffe8fffff0f0ff000000
  have root : Lower (fullMask 128) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s24Stock
  exact hcsLower (n := 7) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [4, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [9, 17]⟩], 18⟩
end PEqualNP.Outside.V_meta_111879__k12_aux

open PEqualNP.Outside.V_meta_111879__k12_aux in
theorem PEqualNP.Outside.V_meta_111879__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920930000558362174775109877760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920930000558362174775109877760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
