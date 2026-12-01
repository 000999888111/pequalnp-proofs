import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_103973__k12_aux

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


def childCap (cap op : Nat) : Nat :=
  if op == 2 then (cap / 2 - 1) * 2 + 1 else cap - 2

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (cap, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 16)
  let b := (token / (4 * 3)) % 16
  if cap < 2 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (childCap cap op, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 3 + op) * 4 + keep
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


def replayRecipesB (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : (List Nat × Nat) :=
  List.rec (motive := fun _ => List Nat → (List Nat × Nat)) (fun _ => ([], 0))
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      let am := a &&& mask
      let bm := b &&& mask
      if needed.contains v && !availableB mask bank v && availableB mask bank am then
        if v == mask ^^^ am then
          let r := next (v :: bank)
          (v :: r.1, r.2)
        else if availableB mask bank bm && (v == am &&& bm || v == am ||| bm) then
          let r := next (v :: bank)
          (v :: r.1, r.2 + 1)
        else next bank
      else next bank) recipes bank

def boundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, boundCap, goal) := bound
  let (cap, ws, history) := state
  let fuel := cap / 2
  let bfuel := boundCap / 2
  decide (fuel ≤ bfuel + ws.length) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let flats := flatCount mask ws
     let sstrict := cap % 2 == 0
     let bstrict := boundCap % 2 == 0
     if sstrict && flats ≥ fuel then true
     else
       let remaining := fuel - flats
       if remaining ≤ bfuel && (!bstrict || sstrict || remaining < bfuel) then
         let start := recipeStart mask stock ws
         if start.length + remaining ≤ bfuel then
           let needed := recipeClosure mask stock history start
           if needed.length + remaining ≤ bfuel then
             let rep := replayRecipesB mask needed history.reverse stock
             (rep.1.length + remaining ≤ bfuel) &&
               (!bstrict || sstrict || rep.2 + remaining < bfuel) &&
               ws.all (fun w => availableB mask (rep.1 ++ stock) (w &&& mask))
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

theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp
def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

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


def Masked (mask word : Nat) : Prop := word &&& mask = word

def CapLower (mask : Nat) (roots : List Nat) (target : Nat) (boundCap : Nat) : Prop :=
  (∀ w ∈ roots, Masked mask w) ∧ properWord mask target ∧ Masked mask target ∧
    ∀ k t S, LiveWord mask target k t S → (∀ w ∈ S, w ∈ roots) →
      k ≤ boundCap / 2 → (boundCap % 2 = 0 → k - t < boundCap / 2) → False

def Known (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, CapLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem extendKnown {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : Known bounds)
    (new : CapLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def unaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a ∈ bank, properWord mask a ∧ out = mask ^^^ a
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
  · have ma := maskedAvailable all ha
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


theorem pullWordOp {mask target : Nat} {w : List Nat} {z : Nat} {k t : Nat} {S : Finset Nat} {isNot : Bool}
    (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ (if isNot then unaryWitness mask w z else binaryWitness mask w z))
    (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ k' - t' ≤ k - t + (if isNot then 0 else 1) ∧
      LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | hwit
      · exact False.elim ((hr.resolve_left hw) hp)
      · cases isNot with
        | true =>
          obtain ⟨a, ha, hp', eq⟩ := hwit
          subst z
          let U := S.erase (mask ^^^ a)
          have ht : LiveWord mask target k t (insert (mask ^^^ a) U) := by
            simpa [U, Finset.insert_erase hm] using h
          have hu : ∀ v ∈ U, v ∈ w := by
            intro v hv
            obtain ⟨hne, hm'⟩ := Finset.mem_erase.mp hv
            simpa [hne] using sub v hm'
          have hf : (mask ^^^ a) ∉ insert a U := by
            intro hh
            rcases Finset.mem_insert.mp hh with eq | u
            · exact hw (eq.symm ▸ ha)
            · exact hw (hu _ u)
          exact ⟨k + 1, t + 1, insert a U, Nat.le_refl _, by omega,
            LiveWord.unary hp' hf ht, by simpa using And.intro ha hu⟩
        | false =>
          obtain ⟨d, a, b, ha, hb, pa, pb, hab, eq⟩ := hwit
          subst z
          let U := S.erase (binWord d a b)
          have ht : LiveWord mask target k t (insert (binWord d a b) U) := by
            simpa [U, Finset.insert_erase hm] using h
          have hu : ∀ v ∈ U, v ∈ w := by
            intro v hv
            obtain ⟨hne, hm'⟩ := Finset.mem_erase.mp hv
            simpa [hne] using sub v hm'
          have hf : binWord d a b ∉ insert a (insert b U) := by
            intro hh
            rcases Finset.mem_insert.mp hh with eq | u
            · exact hw (eq.symm ▸ ha)
            rcases Finset.mem_insert.mp u with eq | u
            · exact hw (eq.symm ▸ hb)
            · exact hw (hu _ u)
          exact ⟨k + 1, t, insert a (insert b U), Nat.le_refl _, by simp; omega,
            LiveWord.binary pa pb hab hf ht, by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

theorem classifyUnary {bank : List Nat} {a : Nat}
    (ha : AvailableWord mask bank a) :
    wordRep mask bank (mask ^^^ a) ∨ unaryWitness mask bank (mask ^^^ a) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  by_cases hz : a = 0
  · exact Or.inl (by rw [hz]; simpa using cm)
  by_cases hm : a = mask
  · exact Or.inl (by rw [hm]; simpa using c0)
  exact Or.inr ⟨a, (ha.resolve_left hz).resolve_left hm, ⟨hz, hm⟩, rfl⟩
theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_left_comm]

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
  simp [nd.mem_erase_iff]


theorem gateTokenFields {a b op keep : Nat} (hb : b < 16) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 16) = a ∧
    gateToken a b op keep / (4 * 3) % 16 = b := by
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
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb]


theorem unaryChild {mask cap a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha16 : a < 16) (hf : 2 ≤ cap) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (cap, ws, history) =
      some (childCap cap 2, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha16 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [Nat.not_lt_of_ge hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask cap a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb16 : b < 16)
    (hf : 2 ≤ cap) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (cap, ws, history) =
      some (childCap cap (if d then 1 else 0), insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb16 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_lt_of_ge hf, Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 / 2 ∧ (state.1 % 2 = 0 → k - t < state.1 / 2) ∧
    LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask cap k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 16) (hk : k + 1 ≤ cap / 2)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (cap, ws, history) child ∧ WordViable mask target child := by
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
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (childCap cap 2, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (cap := cap) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ childCap cap 2 / 2; simp [childCap]; omega,
      by intro hev; change childCap cap 2 % 2 = 0 at hev; simp [childCap] at hev, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask cap k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 16) (hk : k + 1 ≤ cap / 2)
    (hstrict : cap % 2 = 0 → k + 1 - t < cap / 2)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (cap, ws, history) child ∧ WordViable mask target child := by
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
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (childCap cap (if d then 1 else 0), insertWord v rest, (v, x, y) :: history)
  have hcc : childCap cap (if d then 1 else 0) = cap - 2 := by cases d <;> rfl
  have htk : t ≤ k := (liveWordSize tail).1
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (cap := cap) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t,
      by change k ≤ childCap cap (if d then 1 else 0) / 2; rw [hcc]; omega,
      by intro hev; change childCap cap (if d then 1 else 0) % 2 = 0 at hev; change k - t < childCap cap (if d then 1 else 0) / 2; rw [hcc] at hev ⊢; have := hstrict (by omega); omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 16) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨cap, ws, history⟩ := state
  obtain ⟨nd, k, t, hk, hstrict, live⟩ := h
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
    · exact unaryProgress nd width hk eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width hk hstrict eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width hk hstrict eq' xy.symm (by omega) fresh' tail'
theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons_cons _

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
    simp [binWord, *]

def projectedStock (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (visibleWords m s))


def buildableB (m g : Nat) : Nat → Nat → Finset Nat → Prop
  | 0, _, s => g ∈ s
  | n + 1, b, s => buildableB m g n b s ∨
    (∃ a ∈ s, buildableB m g n b (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ a2 ∈ s, ∃ d, 1 ≤ b ∧ buildableB m g n (b - 1) (insert (binWord d a a2) s))

theorem supplyPoolB {m g : Nat} {n b : Nat} {s q : Finset Nat}
    (sub : s ⊆ q) (h : buildableB m g n b s) : buildableB m g n b q := by
  induction n generalizing b s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, a2, ha2, d, hb1, h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a, sub ha, ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a, sub ha, a2, sub ha2, d, hb1, ih (Finset.insert_subset_insert _ sub) h⟩)

theorem maskedBuildStrict {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat)
    (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n b, n + (flatSet m s).card ≤ k ∧ b + (flatSet m s).card ≤ k - t ∧
      buildableB m (goal &&& m) n b (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock, visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n, b, capN, capB, built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at capN capB
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock, prIns]
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f, ff, ite_true] at capN capB card
      refine ⟨n, b, by omega, by omega, supplyPoolB ?_ built⟩
      intro w hw
      simp only [projectedStock, prIns, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f, nf, ite_false] at capN capB card
      refine ⟨n + 1, b, by omega, by omega, Or.inr (Or.inl ⟨_, old, supplyPoolB ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock, prIns, Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b0 d pa pb ab fresh tail ih =>
    let v := binWord d a b0
    obtain ⟨n, nb, capN, capB, built⟩ := ih
    have htk : t ≤ k := (liveWordSize tail).1
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n + (flatSet m (insert v u)).card ≤ k at capN
    change nb + (flatSet m (insert v u)).card ≤ k - t at capB
    rw [flIns nn] at capN capB
    have ca := flLe m a (insert b0 u)
    have cb := flLe m b0 u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b0
    · have budgetN : n + (flatSet m (insert a (insert b0 u))).card ≤ k + 1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b0 <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | (have vf : maskedFlat m v := flBoth fa fb; simp only [vf, ite_true] at capN; omega) | omega
      have budgetB : nb + (flatSet m (insert a (insert b0 u))).card ≤ (k + 1) - t := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b0 <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | (have vf : maskedFlat m v := flBoth fa fb; simp only [vf, ite_true] at capB; omega) | omega
      refine ⟨n, nb, budgetN, budgetB, supplyPoolB ?_ built⟩
      intro w hw
      simp only [projectedStock, prIns, Finset.mem_insert] at hw ⊢
      rcases hw with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬ maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬ maskedFlat m b0 := fun h => simple (Or.inr h)
      simp only [fa, fb, ite_false] at ca cb
      have hsub : projectedStock m (insert (binWord d a b0) u) ⊆
          insert (binWord d (a &&& m) (b0 &&& m)) (projectedStock m (insert a (insert b0 u))) := by
        intro w hw
        simp only [projectedStock, prIns, Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto
      refine ⟨n + 1, nb + 1, by omega, by omega,
        Or.inr (Or.inr ⟨a &&& m, ?_, b0 &&& m, ?_, d, by omega, by simpa using supplyPoolB hsub built⟩)⟩
      · simp [projectedStock, prIns]
      · simp [projectedStock, prIns]

theorem liveOfBuildableB {m goal n b : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : buildableB m goal n b pool)
    (allM : ∀ w ∈ bank, Masked m w)
    (supply : ∀ w ∈ pool, AvailableWord m bank w)
    (hp : properWord m goal) :
    ∃ k t S, k ≤ n ∧ k - t ≤ b ∧ LiveWord m goal k t S ∧ ∀ w ∈ S, w ∈ bank := by
  induction n generalizing b pool bank with
  | zero =>
    have hm := ((supply goal h).resolve_left hp.1).resolve_left hp.2
    exact ⟨0, 0, {goal}, Nat.zero_le _, Nat.zero_le _, LiveWord.stop hp, by simpa using hm⟩
  | succ n ih =>
    rcases h with h | ⟨a, ha, h'⟩ | ⟨a, ha, a2, ha2, d, hb1, h'⟩
    · obtain ⟨k, t, S, hk, hb, live, sub⟩ := ih h allM supply
      exact ⟨k, t, S, by omega, hb, live, sub⟩
    · let z := m ^^^ a
      have mz : Masked m z := maskedGate allM (Or.inl ⟨a, supply a ha, rfl⟩)
      have allM' : ∀ w ∈ z :: bank, Masked m w := fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact mz
        · exact allM w hw
      have sup' : ∀ w ∈ insert z pool, AvailableWord m (z :: bank) w := fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inr (Or.inr List.mem_cons_self)
        · rcases supply w hw with rfl | rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hm))
      obtain ⟨k, t, S, hk, hb, live, sub⟩ := ih h' allM' sup'
      have sub' : ∀ w ∈ S, w ∈ bank ++ [z] := fun w hw => by simpa [or_comm] using sub w hw
      obtain ⟨k', t', S', hk', hb', live', sub''⟩ :=
        pullWordOp (isNot := true) live (classifyUnary (supply a ha)) sub'
      exact ⟨k', t', S', by omega, by simp at hb'; omega, live', sub''⟩
    · let z := binWord d a a2
      have mz : Masked m z := maskedGate allM (Or.inr ⟨a, a2, supply a ha, supply a2 ha2, by cases d <;> simp [z, binWord]⟩)
      have allM' : ∀ w ∈ z :: bank, Masked m w := fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact mz
        · exact allM w hw
      have sup' : ∀ w ∈ insert z pool, AvailableWord m (z :: bank) w := fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inr (Or.inr List.mem_cons_self)
        · rcases supply w hw with rfl | rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hm))
      obtain ⟨k, t, S, hk, hb, live, sub⟩ := ih h' allM' sup'
      have sub' : ∀ w ∈ S, w ∈ bank ++ [z] := fun w hw => by simpa [or_comm] using sub w hw
      obtain ⟨k', t', S', hk', hb', live', sub''⟩ :=
        pullWordOp (isNot := false) live (classifyBinary allM d (supply a ha) (supply a2 ha2)) sub'
      exact ⟨k', t', S', by omega, by simp at hb'; omega, live', sub''⟩

theorem buildableBMap {m n : Nat} (f : Nat → Nat)
    (_zero : f 0 = 0) (_ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {goal k b : Nat} {pool : Finset Nat}
    (h : buildableB m goal k b pool) :
    buildableB n (f goal) k b (pool.image f) := by
  induction k generalizing b pool with
  | zero => exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rcases h with h | ⟨a, ha, h'⟩ | ⟨a, ha, a2, ha2, d, hb1, h'⟩
    · exact Or.inl (ih h)
    · refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, ?_⟩)
      have hi := ih h'
      rw [Finset.image_insert, invert] at hi
      exact hi
    · refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f a2, Finset.mem_image_of_mem f ha2, d, hb1, ?_⟩)
      have hi := ih h'
      have hbin : f (binWord d a a2) = binWord d (f a) (f a2) := by
        cases d
        · exact meet a a2
        · exact join a a2
      rw [Finset.image_insert, hbin] at hi
      exact hi

theorem availableB_spec {mask : Nat} {bank : List Nat} {v : Nat} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem replayMasked (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) (allM : ∀ w ∈ bank, Masked mask w) :
    ∀ w ∈ (replayRecipesB mask needed recipes bank).1, Masked mask w := by
  induction recipes generalizing bank with
  | nil => intro w hw; simp [replayRecipesB] at hw
  | cons rec recipes ih =>
    obtain ⟨w, a, b⟩ := rec
    change ∀ x ∈ (let v := w &&& mask; let am := a &&& mask; let bm := b &&& mask;
      if needed.contains v && !availableB mask bank v && availableB mask bank am then
        if v == mask ^^^ am then let r := replayRecipesB mask needed recipes (v :: bank); (v :: r.1, r.2)
        else if availableB mask bank bm && (v == am &&& bm || v == am ||| bm) then
          let r := replayRecipesB mask needed recipes (v :: bank); (v :: r.1, r.2 + 1)
        else replayRecipesB mask needed recipes bank
      else replayRecipesB mask needed recipes bank).1, Masked mask x
    dsimp only
    have mv : Masked mask (w &&& mask) := restrictWord mask w
    have allM' : ∀ x ∈ (w &&& mask) :: bank, Masked mask x := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact mv
      · exact allM x hx
    split
    · split
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact mv
        · exact ih _ allM' x hx
      · split
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact mv
          · exact ih _ allM' x hx
        · exact ih bank allM
    · exact ih bank allM

theorem replayBinLeLen (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : (replayRecipesB mask needed recipes bank).2 ≤ (replayRecipesB mask needed recipes bank).1.length := by
  induction recipes generalizing bank with
  | nil => simp [replayRecipesB]
  | cons rec recipes ih =>
    obtain ⟨w, a, b⟩ := rec
    let step : List Nat × Nat :=
      let v := w &&& mask; let am := a &&& mask; let bm := b &&& mask
      if needed.contains v && !availableB mask bank v && availableB mask bank am then
        if v == mask ^^^ am then let r := replayRecipesB mask needed recipes (v :: bank); (v :: r.1, r.2)
        else if availableB mask bank bm && (v == am &&& bm || v == am ||| bm) then
          let r := replayRecipesB mask needed recipes (v :: bank); (v :: r.1, r.2 + 1)
        else replayRecipesB mask needed recipes bank
      else replayRecipesB mask needed recipes bank
    change step.2 ≤ step.1.length
    dsimp only [step]
    split
    · split
      · have h := ih ((w &&& mask) :: bank); simp only [List.length_cons]; omega
      · split
        · have h := ih ((w &&& mask) :: bank); simp only [List.length_cons]; omega
        · exact ih bank
    · exact ih bank

theorem pullReplayB {m goal : Nat} (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) (allM : ∀ w ∈ bank, Masked m w)
    {k t : Nat} {S : Finset Nat}
    (live : LiveWord m goal k t S)
    (sub : ∀ w ∈ S, w ∈ (replayRecipesB m needed recipes bank).1 ++ bank) :
    ∃ k' t' S', k' ≤ k + (replayRecipesB m needed recipes bank).1.length ∧
      k' - t' ≤ k - t + (replayRecipesB m needed recipes bank).2 ∧
      LiveWord m goal k' t' S' ∧ ∀ w ∈ S', w ∈ bank := by
  induction recipes generalizing bank with
  | nil => exact ⟨k, t, S, by simp [replayRecipesB], by simp [replayRecipesB], live, by simpa [replayRecipesB] using sub⟩
  | cons rec recipes ih =>
    obtain ⟨w, a, b⟩ := rec
    let v := w &&& m
    let am := a &&& m
    let bm := b &&& m
    have mv : Masked m v := restrictWord m w
    have allM' : ∀ x ∈ v :: bank, Masked m x := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact mv
      · exact allM x hx
    let step : List Nat × Nat :=
      if needed.contains v && !availableB m bank v && availableB m bank am then
        if v == m ^^^ am then let r := replayRecipesB m needed recipes (v :: bank); (v :: r.1, r.2)
        else if availableB m bank bm && (v == am &&& bm || v == am ||| bm) then
          let r := replayRecipesB m needed recipes (v :: bank); (v :: r.1, r.2 + 1)
        else replayRecipesB m needed recipes bank
      else replayRecipesB m needed recipes bank
    change ∀ x ∈ S, x ∈ step.1 ++ bank at sub
    change ∃ k' t' S', k' ≤ k + step.1.length ∧ k' - t' ≤ k - t + step.2 ∧
      LiveWord m goal k' t' S' ∧ ∀ w ∈ S', w ∈ bank
    dsimp only [step] at sub ⊢
    split at sub
    · rename_i hcond
      have ham : AvailableWord m bank am := availableB_spec.mp (Bool.and_eq_true_iff.mp hcond).2
      split at sub
      · rename_i hun
        have hv : v = m ^^^ am := beq_iff_eq.mp hun
        simp only [hcond, ite_true, hun, List.length_cons]
        have sub1 : ∀ x ∈ S, x ∈ (replayRecipesB m needed recipes (v :: bank)).1 ++ (v :: bank) := fun x hx => by
          have := sub x hx
          simp only [List.mem_append, List.mem_cons] at this ⊢; tauto
        obtain ⟨k1, t1, S1, hk1, hb1, live1, s1⟩ := ih (v :: bank) allM' sub1
        have s1' : ∀ x ∈ S1, x ∈ bank ++ [v] := fun x hx => by simpa [or_comm] using s1 x hx
        obtain ⟨k2, t2, S2, hk2, hb2, live2, s2⟩ :=
          pullWordOp (isNot := true) live1 (hv ▸ classifyUnary ham) s1'
        exact ⟨k2, t2, S2, by omega, by simp at hb2; omega, live2, s2⟩
      · rename_i hnotun
        split at sub
        · rename_i hbin
          simp only [hcond, ite_true, hnotun, Bool.false_eq_true, ite_false, hbin, List.length_cons]
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at hbin
          obtain ⟨hbm, hgate⟩ := hbin
          have sub1 : ∀ x ∈ S, x ∈ (replayRecipesB m needed recipes (v :: bank)).1 ++ (v :: bank) := fun x hx => by
            have := sub x hx
            simp only [List.mem_append, List.mem_cons] at this ⊢; tauto
          obtain ⟨k1, t1, S1, hk1, hb1, live1, s1⟩ := ih (v :: bank) allM' sub1
          have s1' : ∀ x ∈ S1, x ∈ bank ++ [v] := fun x hx => by simpa [or_comm] using s1 x hx
          have hcls : wordRep m bank v ∨ binaryWitness m bank v := by
            rcases hgate with h1 | h2
            · rw [h1]; exact classifyBinary allM false ham hbm
            · rw [h2]; exact classifyBinary allM true ham hbm
          obtain ⟨k2, t2, S2, hk2, hb2, live2, s2⟩ := pullWordOp (isNot := false) live1 hcls s1'
          exact ⟨k2, t2, S2, by omega, by simp at hb2; omega, live2, s2⟩
        · rename_i hnotbin
          simp only [hcond, ite_true, hnotun, hnotbin, Bool.false_eq_true, ite_false]
          exact ih bank allM sub
    · rename_i hnotcond
      simp only [hnotcond, Bool.false_eq_true, ite_false]
      exact ih bank allM sub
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


theorem boundClosesSound {state : (Nat × List Nat × List (Nat × Nat × Nat))} {bound : (Nat × List Nat × Nat × Nat)}
    (known : CapLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨cap, ws, history⟩ := state
  obtain ⟨cut, stock, boundCap, goal⟩ := bound
  dsimp only at known submask
  obtain ⟨nd, k, t, steps, hstrict, live⟩ := viable
  change k ≤ cap / 2 at steps
  change cap % 2 = 0 → k - t < cap / 2 at hstrict
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let fuel := cap / 2
  let flats := flatCount cut ws
  let sstrict : Bool := cap % 2 == 0
  let bfuel := boundCap / 2
  let bstrict : Bool := boundCap % 2 == 0
  let rep := replayRecipesB cut (recipeNeeded cut stock ws history) history.reverse stock
  change (decide (fuel ≤ bfuel + ws.length) && (target &&& cut) == goal && goal != 0 && goal != cut &&
    (if sstrict && flats ≥ fuel then true
     else
       if fuel - flats ≤ bfuel && (!bstrict || sstrict || fuel - flats < bfuel) then
         if (recipeStart cut stock ws).length + (fuel - flats) ≤ bfuel then
           if (recipeNeeded cut stock ws history).length + (fuel - flats) ≤ bfuel then
             (rep.1.length + (fuel - flats) ≤ bfuel) &&
               (!bstrict || sstrict || rep.2 + (fuel - flats) < bfuel) &&
               ws.all (fun w => availableB cut (rep.1 ++ stock) (w &&& cut))
           else false
         else false
       else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨⟨_, goalEq⟩, nonzero⟩, nonflat⟩, scan⟩ := hc
  have pn : ¬ maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, b, hn, hb, build⟩ := maskedBuildStrict live cut submask pn
  rw [← flatCountCard cut nd] at hn hb
  change n + flats ≤ k at hn
  change b + flats ≤ k - t at hb
  split at scan
  · rename_i hsf
    simp only [beq_iff_eq, decide_eq_true_eq, sstrict] at hsf
    have hlt := hstrict hsf.1
    omega
  · split at scan <;> try contradiction
    split at scan <;> try contradiction
    split at scan <;> try contradiction
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at scan
    obtain ⟨⟨hLen, hBin⟩, sources⟩ := scan
    have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (rep.1 ++ stock) w := by
      intro w hw
      simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
        List.mem_toFinset] at hw
      rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
    have allMRep : ∀ w ∈ rep.1 ++ stock, Masked cut w := fun w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · exact replayMasked cut _ history.reverse stock known.1 w h1
      · exact known.1 w h2
    rw [goalEq] at build
    obtain ⟨k1, t1, S1, hk1, hb1, live1, sub1⟩ := liveOfBuildableB build allMRep supply known.2.1
    obtain ⟨k2, t2, S2, hk2, hb2, live2, sub2⟩ := pullReplayB _ history.reverse stock known.1 live1 sub1
    have hble := replayBinLeLen cut (recipeNeeded cut stock ws history) history.reverse stock
    dsimp only [rep, fuel, flats, bfuel] at hLen hBin hn hb
    apply known.2.2.2 k2 t2 S2 live2 sub2 (by omega)
    intro hbev
    have hbr : bstrict = true := by simp [bstrict, hbev]
    rcases hBin with (hbf | hs) | hbinlt
    · rw [hbr] at hbf; exact Bool.noConfusion hbf
    · have hs0 : cap % 2 = 0 := by simpa [sstrict] using hs
      have hlt := hstrict hs0
      omega
    · omega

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
  simp [relabel, all, pointWord, bits]; rfl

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


theorem essentialLower {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {boundCap : Nat}
    (proper : properWord mask target)
    (goalMask : Masked mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (bound : boundCap ≤ 2 * ((witnesses.map witnessWord).toFinset.card - 2) + 1)
    (hcard : 2 ≤ (witnesses.map witnessWord).toFinset.card) :
    CapLower mask stock target boundCap := by
  refine ⟨masked, proper, goalMask, fun k t S live sub hk hstrict => ?_⟩
  have card := Finset.card_le_card (essentialWordsIn ok sub live)
  have size := (liveWordSize live).2
  by_cases he : boundCap % 2 = 0
  · have := hstrict he; omega
  · omega

theorem essentialLift {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {boundCap cut priorCap : Nat}
    (proper : properWord mask target)
    (goalMask : Masked mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (submask : mask &&& cut = cut)
    (supplies : ∀ w ∈ stock, AvailableWord cut cutStock (w &&& cut))
    (known : CapLower cut cutStock (target &&& cut) priorCap)
    (bound : boundCap ≤ priorCap + 2 * (flatSet cut (witnesses.map witnessWord).toFinset).card) :
    CapLower mask stock target boundCap := by
  refine ⟨masked, proper, goalMask, fun k t S live sub hk hstrict => ?_⟩
  have subW := essentialWordsIn ok sub live
  have subFlat : flatSet cut (witnesses.map witnessWord).toFinset ⊆ flatSet cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬ maskedFlat cut target := by simpa [maskedFlat, properWord] using known.2.1
  obtain ⟨n, b, hn, hb, built⟩ := maskedBuildStrict live cut submask pf
  have starts : ∀ w ∈ projectedStock cut S, AvailableWord cut cutStock w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨k', t', S', hk', hb', live', sub'⟩ := liveOfBuildableB built known.1 starts known.2.1
  apply known.2.2.2 k' t' S' live' sub' (by omega)
  intro hpe
  by_cases hbe : boundCap % 2 = 0
  · have := hstrict hbe; omega
  · omega

theorem antiEssentialLower {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {boundCap p n : Nat}
    (proper : properWord mask target)
    (goalMask : Masked mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (hp : target.testBit p = true) (hn : target.testBit n = false)
    (hanti : stock.all (fun w => !(w.testBit p) || w.testBit n) = true)
    (bound : boundCap ≤ 2 * ((witnesses.map witnessWord).toFinset.card - 1) + 1)
    (hcard : 1 ≤ (witnesses.map witnessWord).toFinset.card) :
    CapLower mask stock target boundCap := by
  refine ⟨masked, proper, goalMask, fun k t S live sub hk _ => ?_⟩
  have card := Finset.card_le_card (essentialWordsIn ok sub live)
  have size := (liveWordSize live).2
  have ht : t ≠ 0 := by
    intro h0
    subst h0
    obtain ⟨w, hw, wp, wn⟩ := liveDirected live hp hn
    have hall := List.all_eq_true.mp hanti w (sub w hw)
    simp [wp, wn] at hall
  omega

theorem antiCapEvenToOdd {mask target : Nat} {stock : List Nat} {fuel p n : Nat}
    (hp : target.testBit p = true) (hn : target.testBit n = false)
    (hanti : stock.all (fun w => !(w.testBit p) || w.testBit n) = true)
    (heven : CapLower mask stock target (2 * fuel)) :
    CapLower mask stock target (2 * fuel + 1) := by
  refine ⟨heven.1, heven.2.1, heven.2.2.1, fun k t S live sub hk _ => ?_⟩
  have htk : t ≤ k := (liveWordSize live).1
  have ht : t ≠ 0 := by
    intro h0
    subst h0
    obtain ⟨w, hw, wp, wn⟩ := liveDirected live hp hn
    have hall := List.all_eq_true.mp hanti w (sub w hw)
    simp [wp, wn] at hall
  exact heven.2.2.2 k t S live sub (by omega) (fun _ => by omega)

def unpackWitnesses (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 14) 0, (code >>> 7) &&& 127, code &&& 127) :: rest) codes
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


theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {cap : Nat}
    (ok : ChartOK goal chart) (tight : ws.length * 2 = cap + 1)
    (viable : WordViable mask goal (cap, ws, [])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd, k, t, hcap, _, live⟩ := viable
  change k ≤ cap / 2 at hcap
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
  let (mask, stock, boundCap, goal) := bound
  let (cap, ws, history) := state
  let fuel := cap / 2
  let bfuel := boundCap / 2
  Nat.ble fuel (bfuel + ws.length) && Nat.beq (target &&& mask) goal && !Nat.beq goal 0 && !Nat.beq goal mask &&
    (let sstrict := Nat.beq (cap % 2) 0
     let bstrict := Nat.beq (boundCap % 2) 0
     dagForceWord (flatCount mask ws) (fun flats =>
       if sstrict && Nat.ble fuel flats then true
       else
         dagForceWord (fuel - flats) (fun remaining =>
           if Nat.ble remaining bfuel && (!bstrict || sstrict || Nat.blt remaining bfuel) then
             dagForceWords (recipeStart mask stock ws) (fun start =>
               if Nat.ble (start.length + remaining) bfuel then
                 dagForceWords (recipeClosure mask stock history start) (fun needed =>
                   if Nat.ble (needed.length + remaining) bfuel then
                     let rep := replayRecipesB mask needed history.reverse stock
                     dagForceWords rep.1 (fun repW =>
                       dagForceWord rep.2 (fun repB =>
                         Nat.ble (repW.length + remaining) bfuel &&
                           (!bstrict || sstrict || Nat.blt (repB + remaining) bfuel) &&
                           ws.all (fun w => availableB mask (repW ++ stock) (w &&& mask))))
                   else false)
               else false)
           else false)))

theorem dagBoundClosesEq (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨cap, ws, history⟩ := state
  obtain ⟨mask, stock, boundCap, goal⟩ := bound
  have hbeq : ∀ a b : Nat, Nat.beq a b = (a == b) := fun a b => by
    apply Bool.eq_iff_iff.mpr; simp [Nat.beq_eq]
  have hble : ∀ a b : Nat, Nat.ble a b = decide (a ≤ b) := fun a b => by
    apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq]
  have hblt : ∀ a b : Nat, Nat.blt a b = decide (a < b) := fun a b => by
    apply Bool.eq_iff_iff.mpr; simp [Nat.blt_eq]
  simp only [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, hbeq, hble, hblt, bne, decide_eq_true_eq]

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

def dagTrace (mask : Nat) (stock : List Nat) (cap : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock cap token) else none
      else (previous (parent - 1)).bind (childState mask token)) (cap / 2 + 1)) i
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
    if Nat.beq missing 0 then [] else [unpack sample.1 14 (dagHighest missing)])

def dagPairReject (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 127
    let n := code >>> 7
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 7) = false := by simpa using hn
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
  let (cap, ws, _) := state
  cap == 0 || ws.length * 2 > cap + 1 ||
    (!ws.contains goal &&
      (cap == 1 ||
        (if ws.length * 2 == cap + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        (if ws.length * 2 == cap + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal)) ||
        cut state))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n cap token : Nat) : Bool :=
  cap < 2 || dagSizeFloor n (token / 4 % 3) (token % 4) * 2 > childCap cap (token / 4 % 3) + 1

def dagKept (ws : List Nat) (op keep x y : Nat) : List Nat :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (cap, ws, history) := state
  if cap < 2 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (childCap cap op, insertWord out (dagKept ws op keep x y), (out, x, y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 16) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨cap,ws,history⟩ := state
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
  let x := bank.getD (token / (4*3*16)) (0,0,0)
  let y := bank.getD (token / (4*3) % 16) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Nat) (root : List (Nat × (Nat × Nat))) (cap : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (cap / 2 + 1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 128) ||| (tail <<< 128)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 128)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (128*a)) ||| (if right then 0 else 1 <<< (128*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 127) (fun p =>
        dagForceWord (code >>> 7) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 128 && Nat.blt n 128 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 128) :
    (dagPackWords ws).testBit (128*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 128) ||| (dagPackWords ws <<< 128)).testBit (128*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, fullMask, Nat.testBit_two_pow_sub_one]
    cases i with
    | zero => simp [width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 128 ≤ 128*i.succ+row := by omega
      have offset : 128*i.succ+row-128 = 128*i+row := by omega
      have past : ¬ 128*i.succ+row < 128 := by omega
      simp [crossed, offset, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (128*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 128)).testBit (128*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 128 ≤ 128*i.succ := by omega
      have offset : 128*i.succ-128 = 128*i := by omega
      simp [crossed, offset, ih hi]

def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 16) && !state.2.1.contains goal &&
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
                          let directed := dagSizeFloor n op keep * 2 == childCap state.1 op + 1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (cap, ws, history) => dagForceWords ws (fun forced =>
                            let child := (cap, forced, history)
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
  | some (cap, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (cap, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (cap : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock cap token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨cap, ws, history⟩ := state
  have ⟨nd, k, t, hcap, hstrict, live⟩ := viable
  change k ≤ cap / 2 at hcap
  change cap % 2 = 0 → k - t < cap / 2 at hstrict
  have hsz := liveWordSize live
  have htk : t ≤ k := hsz.1
  have card := hsz.2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have hnz : cap ≠ 0 := by
    intro h0
    have := hstrict (by omega)
    omega
  have fit : ¬ ws.length * 2 > cap + 1 := by
    by_cases he : cap % 2 = 0
    · have := hstrict he; omega
    · omega
  by_cases h1 : cap = 1
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_, eq, _⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, hnz, fit, hm]
  by_cases tight : ws.length * 2 = cap + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (cap, ws, []) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, hnz, h1, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, hnz, fit, h1, tight, sep, noCut]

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
    child.2.1.length * 2 > child.1 + 1 := by
  obtain ⟨cap, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 16)
  let j := token / (4 * 3) % 16
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := cap < 2 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (childCap cap op, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have h2 : ¬ cap < 2 := by
    intro hlt
    simp [bad, hlt] at hb
  have eq : (childCap cap op, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length * 2 > childCap cap op + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2' := dagKeepLength b y (keepWord a x ws)
  simp only [dagTooWide, decide_eq_true_eq, Bool.or_eq_true] at wide
  have hw : dagSizeFloor ws.length op keep * 2 > childCap cap op + 1 := wide.resolve_left h2
  unfold dagSizeFloor at hw
  dsimp only [rest, a, b, op, keep] at *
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
  have omitted : (dagOmitted a b left right).testBit (128*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (128*j)).testBit (128*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, show 128*j ≠ 128*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 127
  let n := code >>> 7
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (128*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 128) :
      ((signal >>> j) &&& marks).testBit (128*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (128*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (128*i)) = false at h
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
      (dagSizeFloor state.2.1.length op keep * 2 == childCap state.1 op + 1) pairs = false := by
  obtain ⟨cap,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := cap < 2 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (childCap cap op, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (childCap cap op, insertWord out bank, (out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,hcap,_,live⟩ := viable
  change k ≤ childCap cap op / 2 at hcap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Nat).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep * 2 == childCap cap op + 1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep * 2 == childCap cap op + 1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep * 2 = childCap cap op + 1 at exactBudget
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
    rcases child with ⟨cap,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨cap,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem childStateData {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨cap,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 16)
  let b := token / (4 * 3) % 16
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := cap < 2 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (childCap cap op, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (childCap cap op, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have h2 : 2 ≤ cap := by
    by_contra! h
    simp [bad, h] at hb
  refine ⟨by change childCap cap op < cap; unfold childCap; split <;> omega, ?_⟩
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


theorem dagAllNodes {mask goal : Nat} {width rootCap count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      (dagTrace mask stock rootCap forest) moves links sample tags) = true) :
    ∀ cap i saved, i < count → dagTrace mask stock rootCap forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap / 2 → (cap % 2 = 0 → k - t < cap / 2) →
        ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sCap k t kBound strictBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := dagTrace mask stock rootCap forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart cut count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd, k, t, sCap ▸ kBound, sCap ▸ strictBound, live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simp [hit] at absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sCap ▸ less
    obtain ⟨_,k',t',fits,strict',clive⟩ := cv
    obtain ⟨j,dest,bound,restore,capEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore capEq k' t' fits strict' tail

theorem dagCapLower {mask goal : Nat} {width rootCap count : Nat}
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
      (dagRef count (dagTrace mask stock rootCap forest) moves links 0)
      stock rootCap = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock rootCap forest) moves links sample tags) = true) :
    CapLower mask stock goal rootCap := by
  refine ⟨stockMasked, proper, goalMask, fun k t S live sub hk hstrict => ?_⟩
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock rootCap token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := ⟨(rootWordSublist stock token).nodup stockNd, k, t, hk, hstrict, by rwa [eq']⟩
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
    dagRef count (dagTrace mask stock rootCap forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,capEq,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish rootCap i s hi restore capEq k t hk hstrict plan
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
    · cases h : mask.testBit i <;> simp [same]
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
    · simp [active] at ok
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
    stock.all (fun w => availableB oldMask old (dagShift mask move w)) &&
    stock.all (fun w => w &&& mask == w) && (goal &&& mask == goal) && goal != 0 && goal != mask

theorem dagShiftLower {width mask goal oldMask oldGoal : Nat} {stock old : List Nat} {boundCap : Nat}
    (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (origin : CapLower oldMask old oldGoal boundCap)
    (ok : dagShiftCheck width mask goal oldMask oldGoal stock old move = true) :
    CapLower mask stock goal boundCap := by
  simp only [dagShiftCheck, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨bounded, unique⟩, masks⟩, goals⟩, supply⟩, stM⟩, gm⟩, gnz⟩, gnm⟩ := ok
  obtain ⟨andG, orG, xorG⟩ := dagShiftGates bounded unique
  have zero : dagShift mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [dagShiftLinear]
    simp
  have hst : ∀ w ∈ stock, Masked mask w := stockMaskedOfCheck (by simpa using stM)
  have hsup : ∀ w ∈ stock, AvailableWord oldMask old (dagShift mask move w) := suppliesOfCheck supply
  refine ⟨hst, ⟨gnz, gnm⟩, gm, fun k t S live sub hk hstrict => ?_⟩
  have pf : ¬ maskedFlat mask goal := by simpa [maskedFlat, gm] using And.intro gnz gnm
  obtain ⟨n, b, hn, hb, built⟩ := maskedBuildStrict live mask (by simp) pf
  have hmap := buildableBMap (dagShift mask move) zero masks (fun a => by rw [xorG, masks]) andG orG built
  rw [gm, goals] at hmap
  have startSup : ∀ w ∈ (projectedStock mask S).image (dagShift mask move), AvailableWord oldMask old w := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hv
    rcases hv with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl zero
    · exact Or.inr (Or.inl masks)
    · rw [hst x (sub x hx)]
      exact hsup x (sub x hx)
  obtain ⟨k', t', S', hk', hb', live', sub'⟩ := liveOfBuildableB hmap origin.1 startSup origin.2.1
  exact origin.2.2.2 k' t' S' live' sub' (by omega) (fun he => by have := hstrict he; omega)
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


def isNotOp : PEqualNP.CircuitLowerBounds.GateOp → Bool
  | PEqualNP.CircuitLowerBounds.GateOp.not => true
  | _ => false

theorem hcsGateClassify {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    wordRep (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat ∨
      (if isNotOp g.op
       then unaryWitness (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat
       else binaryWitness (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat) := by
  have allM : ∀ w ∈ bank.map BitVec.toNat, Masked (fullMask rows) w := by
    intro w hw
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    exact toNatMasked v
  have c0 : wordRep (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) := Or.inr fun h => h.2 rfl
  have avRep {w : Nat} (hw : AvailableWord (fullMask rows) (bank.map BitVec.toNat) w) :
      wordRep (fullMask rows) (bank.map BitVec.toNat) w := by
    rcases hw with rfl | rfl | hm
    · exact c0
    · exact cm
    · exact Or.inl hm
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil =>
      exact Or.inl (by
        have h : (hcsGateVal bank ⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩).toNat = fullMask rows := by
          simp [hcsGateVal, fullMask]
        rw [h]; exact cm)
    | cons a t =>
      cases t with
      | nil => exact Or.inl (by simpa [hcsGateVal] using avRep (toNatAvailable bank a))
      | cons b t =>
        cases t with
        | nil =>
          have h := classifyBinary allM false (toNatAvailable bank a) (toNatAvailable bank b)
          simpa [hcsGateVal, binWord, BitVec.toNat_and, isNotOp] using h
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl (by simpa [hcsGateVal] using c0)
    | cons a t =>
      cases t with
      | nil => exact Or.inl (by simpa [hcsGateVal] using avRep (toNatAvailable bank a))
      | cons b t =>
        cases t with
        | nil =>
          have h := classifyBinary allM true (toNatAvailable bank a) (toNatAvailable bank b)
          simpa [hcsGateVal, binWord, BitVec.toNat_or, isNotOp] using h
        | cons c t => simp at hlen
  · cases ins with
    | nil =>
      exact Or.inl (by
        have h : (hcsGateVal bank ⟨PEqualNP.CircuitLowerBounds.GateOp.not, []⟩).toNat = fullMask rows := by
          simp [hcsGateVal, fullMask]
        rw [h]; exact cm)
    | cons a t =>
      have hav := toNatAvailable bank a
      have hn : (hcsGateVal bank ⟨PEqualNP.CircuitLowerBounds.GateOp.not, a :: t⟩).toNat =
          fullMask rows ^^^ (bank.getD a 0).toNat := by
        simpa [hcsGateVal] using notNat (bank.getD a 0)
      change wordRep (fullMask rows) (bank.map BitVec.toNat) _ ∨
        unaryWitness (fullMask rows) (bank.map BitVec.toNat) _
      rw [hn]
      exact classifyUnary hav

theorem hcsExtractLive {rows : Nat} (bank : List (BitVec rows)) (target : Nat)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2)
    (hit : AvailableWord (fullMask rows) ((gs.foldl hcsStep bank).map BitVec.toNat) target)
    (hp : properWord (fullMask rows) target) :
    ∃ k t S, k ≤ gs.length ∧ k - t ≤ gs.countP (fun g => !isNotOp g.op) ∧
      LiveWord (fullMask rows) target k t S ∧ ∀ w ∈ S, w ∈ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil =>
    have hm := (hit.resolve_left hp.1).resolve_left hp.2
    exact ⟨0, 0, {target}, Nat.zero_le _, Nat.zero_le _, LiveWord.stop hp, by simpa using hm⟩
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    obtain ⟨k, t, S, hk, hbin, live, sub⟩ :=
      ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) hit
    have sub' : ∀ w ∈ S, w ∈ bank.map BitVec.toNat ++ [(hcsGateVal bank g).toNat] := by
      simpa [hcsStep] using sub
    obtain ⟨k', t', S', hk', hbin', live', sub''⟩ :=
      pullWordOp live (hcsGateClassify bank g hg.1 hg.2) sub'
    refine ⟨k', t', S', by simp only [List.length_cons]; omega, ?_, live', sub''⟩
    simp only [List.countP_cons]
    cases hnot : isNotOp g.op
    · simp only [hnot, Bool.false_eq_true, ite_false, Bool.not_false, ite_true] at hbin' ⊢
      omega
    · simp only [hnot, ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at hbin' ⊢
      omega

theorem capLowerEq {m1 m2 g1 g2 c : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : CapLower m1 b1 g1 c) : CapLower m2 b2 g2 c := by
  subst hm; subst hb; subst hg; exact h

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min boundCap : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (hCap : 2 * (min - 1) + 1 ≤ boundCap) (hmin : 1 ≤ min)
    (claim : CapLower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat boundCap)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  by_contra hlt
  obtain ⟨C, hfan, hsz, hev⟩ := h
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := hcsEvalWord raw goal f hRaw hGoal C hfan hev
  have av : AvailableWord (fullMask (2 ^ n)) (eb.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases hget : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? hget)))
  obtain ⟨k, u, S, hk, _, live, sub⟩ := hcsExtractLive raw goal.toNat C.gates hfan av claim.2.1
  have hlen : C.gates.length ≤ t := hsz
  have hku : u ≤ k := (liveWordSize live).1
  exact claim.2.2.2 k u S live sub (by omega) (fun _ => by omega)


theorem hcsUpper {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n))
    (f : (Fin n → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (hEval : (C.gates.foldl hcsStep raw).getD C.output 0 = goal) :
    ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  intro x
  let r := (encodePoint x).toNat
  have hr : r < 2 ^ n := BitVec.isLt _
  have hrx : (fun j : Fin n => r.testBit j.val) = x := by
    funext j
    change (encodePoint x).getLsbD j.val = x j
    exact encodeBit x j
  have hbank : raw.map (fun v => v.getLsbD r) = List.ofFn x := by
    rw [← hrx]
    exact beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le r) (Nat.zero_add _ ▸ hr))
  have hfg : goal.getLsbD r = f x := by
    rw [← hrx]
    exact beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le r) (Nat.zero_add _ ▸ hr))
  have hbits := hcsFoldBits raw ⟨r, hr⟩ C.gates hfan
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn x)).getD C.output false = f x
  rw [← hbank, ← hbits, ← hcsGetDBit, hEval, hfg]

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf00ff00ff00ff00ff00ff00ff00ff00f, 0), (0xf000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f00, 4)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f00f0ff0f00f0ff0f00f0ff0f00f0f, 0), (0xf0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f0000, 12)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0f, 0), (0xf0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f000000000f0f0f0f00000000, 28)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f, 0), (0xf0f0f0f0f0f0f0f0, 60)], [(0xf0f0f0f0f0f0f0f0000000000000000, 60)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff0000ffff0000ffff0000ffff0000ff, 0), (0xff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff0000, 8)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff0000ff00ffff00ff0000ff00ff, 0), (0xff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff00000000, 24)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff00ff00ff0000ff00ff00ff00ff, 0), (0xff00ff00ff00ff00, 56)], [(0xff00ff00ff00ff0000000000000000, 56)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffff0000000000000000ffffffff, 0), (0xffffffff00000000, 32)], [(0xffffffff0000000000000000, 32)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x55555555555555555555555555555555, 1)], [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 1)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x33333333333333333333333333333333, 2)], [(0xcccccccccccccccccccccccccccccccc, 2)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6, moveStage7, moveStage8, moveStage9]
def sBase : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def sGoal : Nat := 0xfffcfff8fccc0000f000000000000000
def s0Mask : Nat := 0x11110000111100000000000000000000
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [2, 3, 5]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 8, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[92, 116, 120, 124, 92, 92, 92, 92, 92, 92, 92, 92, 84, 88, 112, 80, 84, 84, 84, 84, 84, 84, 84, 84], rfl⟩
def s0Sample : (Nat × Nat) := (0xa9d2c78a973878b173874, 6)
def s0Witnesses := unpackWitnesses s0StockWords [11864, 28244, 47700]
def s0Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x40e1 0xba06d4208007 5 2 9 1 2 2
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x22e i
def s0Tags := dagTraceTags s0Mask 6 (dagTagBases s0StockWords 0x357ab 0x54a8 6) 8 s0Data
def s0States := dagTrace s0Mask s0StockWords 8 s0Data
def s0Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s0Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s0Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 5, 3, 4, 2, 6] 0 i.val)
def s0Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 5, 3, 4, 2, 6] 0 i.val)
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0]), s0Move0Map, s0Move0Inverse), ((moveSchedule moveStages [2]), s0Move1Map, s0Move1Inverse)]
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 128 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 2 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 8 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 2 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 8 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 2 s0States s0Moves s0Links 0) s0StockWords 8 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 2 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 2 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : CapLower s0Mask s0StockWords s0Goal 8 := by
  apply dagCapLower _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp only [s0Cuts, List.not_mem_nil]
    intro b h
    exact False.elim h
def s1Mask : Nat := 0x11110000000000001111000000000000
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [2, 3, 6]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 8, s1Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : CapLower s1Mask s1StockWords s1Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [7]) s0Stock (by decide +kernel)
def s2Mask : Nat := 0x22220000000000002222000000000000
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [2, 3, 6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : CapLower s2Mask s2StockWords s2Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [7, 8]) s0Stock (by decide +kernel)
def s3Mask : Nat := 0x11000000110000001100000011000000
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [2, 5, 6]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 8, s3Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : CapLower s3Mask s3StockWords s3Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [4, 6, 5]) s0Stock (by decide +kernel)
def s4Mask : Nat := 0x10100000101000001010000010100000
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [3, 5, 6]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 8, s4Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : CapLower s4Mask s4StockWords s4Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 0, 6, 5]) s0Stock (by decide +kernel)
def s5Mask : Nat := 0x10001000100010001000100010001000
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [4, 5, 6]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 8, s5Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : CapLower s5Mask s5StockWords s5Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 5]) s0Stock (by decide +kernel)
def s6Mask : Nat := 0x20002000200020002000200020002000
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [4, 5, 6]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 8, s6Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : CapLower s6Mask s6StockWords s6Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 5, 8]) s0Stock (by decide +kernel)
def s7Mask : Nat := 0x40004000400040004000400040004000
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [4, 5, 6]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 8, s7Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : CapLower s7Mask s7StockWords s7Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 5, 9]) s0Stock (by decide +kernel)
def s8Mask : Nat := 0x80008000800080008000800080008000
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [4, 5, 6]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 8, s8Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : CapLower s8Mask s8StockWords s8Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 5, 8, 9]) s0Stock (by decide +kernel)
def s9Mask : Nat := 0x11110000111100001111000011110000
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [2, 3, 5, 6]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 14, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s3Fact, s1Fact, s0Fact]
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[60, 92, 116, 120, 124, 60, 60, 60, 60, 60, 60, 60, 28, 52, 56, 84, 88, 112, 20, 24, 48, 80, 16, 28], rfl⟩
def s9Sample : (Nat × Nat) := (0xb171a3c38f1c3c71e3878a9d1a74a972c783973874, 12)
def s9Witnesses := unpackWitnesses s9StockWords [7736, 24116, 40476, 60956]
def s9Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9c2709866098260982429019b58cf707801 0x31a47b9b02da096ce11a6c8a6c8e9a637681e8f20a3981cd4790c82426080209cf2173981cda259b099a715681d8e70636c14d4040214a6d519b18da74268505a05339d0cdb32354c4d42309c4c1b0303c080901020000f 10 4 10 4 4 4
def s9Data : (Nat → Nat × Nat) := fun i => decodeNode 4 13 0x1a4bd0339904c80846d1b6c9a8408207882441020f0 i
def s9Tags := dagTraceTags s9Mask 12 (dagTagBases s9StockWords 0x8ff7f5fcef3b 0x86d5d1b8663a 12) 14 s9Data
def s9States := dagTrace s9Mask s9StockWords 14 s9Data
def s9Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 5, 4, 3, 6] 0 i.val)
def s9Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 5, 4, 3, 6] 0 i.val)
def s9Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 6, 4, 5, 3] 0 i.val)
def s9Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 6, 4, 5, 3] 0 i.val)
def s9Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s9Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s9Move3Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 5, 3, 4, 2, 6] 0 i.val)
def s9Move3Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 5, 3, 4, 2, 6] 0 i.val)
def s9Move4Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 6, 3, 4, 5, 2] 0 i.val)
def s9Move4Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 6, 3, 4, 5, 2] 0 i.val)
def s9Move5Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 5, 6, 4, 2, 3] 0 i.val)
def s9Move5Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 5, 6, 4, 2, 3] 0 i.val)
def s9Move6Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 4, 6, 5] 0 i.val)
def s9Move6Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 4, 6, 5] 0 i.val)
def s9Move7Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 6, 5] 0 i.val)
def s9Move7Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 6, 5] 0 i.val)
def s9Move8Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 6, 3, 4, 2, 5] 0 i.val)
def s9Move8Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 5, 3, 4, 6, 2] 0 i.val)
def s9MoveCert0 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [5]), s9Move0Map, s9Move0Inverse), ((moveSchedule moveStages [6]), s9Move1Map, s9Move1Inverse), ((moveSchedule moveStages [0]), s9Move2Map, s9Move2Inverse), ((moveSchedule moveStages [2]), s9Move3Map, s9Move3Inverse), ((moveSchedule moveStages [3]), s9Move4Map, s9Move4Inverse), ((moveSchedule moveStages [2, 6]), s9Move5Map, s9Move5Inverse), ((moveSchedule moveStages [7]), s9Move6Map, s9Move6Inverse), ((moveSchedule moveStages [0, 7]), s9Move7Map, s9Move7Inverse)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Autos0 : s9MoveCert0.all (dagMoveRecordOK s9Mask s9Goal) = true := by decide +kernel
def s9MoveCert1 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [2, 3]), s9Move8Map, s9Move8Inverse)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Autos1 : s9MoveCert1.all (dagMoveRecordOK s9Mask s9Goal) = true := by decide +kernel
def s9MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := s9MoveCert0 ++ s9MoveCert1
def s9Moves := dagMoves s9MoveCert
theorem s9Autos : DagMovesOK s9Mask s9Goal 128 s9Moves := dagMovesOfCheck (by simp only [s9MoveCert, List.all_append, s9Autos0, s9Autos1, Bool.and_self])
def s9Check := dagCheckNode s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) 13 s9States s9Moves s9Links s9Sample s9Tags
def s9RootAt (token : Nat) : Bool :=
  let s := rootState s9StockWords 14 token
  !dagAllowedRoot s9Witnesses s.2.1 || dagLocal s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s ||
  dagRef 13 s9States s9Moves s9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootBlock0 : treeBlock 0 16 s9RootAt = true := by decide +kernel
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 13 s9States s9Moves s9Links 0) s9StockWords 14 = true := s9RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 13 s9Check = true := by decide +kernel
theorem s9Blocks : treeBlock 0 13 s9Check = true := s9Block0
theorem s9Known : Known s9Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock) s1Stock) s3Stock) s4Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : CapLower s9Mask s9StockWords s9Goal 14 := by
  apply dagCapLower _ _ _ _ s9Autos _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9StockWords; decide +kernel
  · decide +kernel
  · simp only [s9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s10Mask : Nat := 0x11001100110011001100110011001100
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [2, 4, 5, 6]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 10, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [7736, 24108, 40476, 60956]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : CapLower s10Mask s10StockWords s10Goal 10 := by
  apply essentialLift (witnesses := s10Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s3Stock
  · decide +kernel
def s11Mask : Nat := 0x11111111111111110000000000000000
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [2, 3, 4, 5]
def s11Witnesses := unpackWitnesses s11StockWords [11864, 28244, 44620, 62020]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : CapLower s11Mask s11StockWords s11Goal 10 := by
  apply essentialLift (witnesses := s11Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s12Mask : Nat := 0x22222222222222220000000000000000
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [2, 3, 4, 5]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 10, s12Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : CapLower s12Mask s12StockWords s12Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [8]) s11Stock (by decide +kernel)
def s13Mask : Nat := 0x44004400440044004400440044004400
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [2, 4, 5, 6]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 10, s13Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : CapLower s13Mask s13StockWords s13Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 5, 9]) s11Stock (by decide +kernel)
def s14Mask : Nat := 0x88008800880088008800880088008800
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [2, 4, 5, 6]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 10, s14Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : CapLower s14Mask s14StockWords s14Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 5, 8, 9]) s11Stock (by decide +kernel)
def s15Mask : Nat := 0x40404040404040404040404040404040
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [3, 4, 5, 6]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 10, s15Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : CapLower s15Mask s15StockWords s15Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [3, 4, 0, 5, 9]) s11Stock (by decide +kernel)
def s16Mask : Nat := 0x80808080808080808080808080808080
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [3, 4, 5, 6]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 10, s16Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : CapLower s16Mask s16StockWords s16Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [3, 4, 0, 5, 8, 9]) s11Stock (by decide +kernel)
def s17Mask : Nat := 0x44444444000000004444444400000000
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [2, 3, 4, 6]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 12, s17Goal)
def s17Cuts : List (Nat × List Nat × Nat × Nat) := []
def s17Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[62, 102, 106, 114, 110, 118, 122, 126, 62, 62, 62, 62, 98, 46, 54, 58, 38, 42, 50, 34, 98, 98, 98, 98], rfl⟩
def s17Sample : (Nat × Nat) := (0x176a74fb1665db99726cfb16a5cfb172, 9)
def s17Witnesses := unpackWitnesses s17StockWords [7994, 24374, 40750, 62246]
def s17Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x8c1182304608c1182303e4744d89a0b21640a901a001 0xee6cada02cd4240879b038f07428341c300c30dc2e6c69a028d42408226d1e6cd9abd5a7c9a1c5a098eb94e7d0dfccdb88d584d4182b1427501f4c1b10130c0f08090408000f 11 5 10 4 2 5
def s17Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0x1e1c1cc6e49b11a880853699b0856427209903c8124082078 i
def s17Tags := dagTraceTags s17Mask 9 (dagTagBases s17StockWords 0xbaa6f5cea 0x22a63452a 9) 12 s17Data
def s17States := dagTrace s17Mask s17StockWords 12 s17Data
def s17Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 4, 3, 5, 6] 0 i.val)
def s17Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 4, 3, 5, 6] 0 i.val)
def s17Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s17Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s17Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 3, 2, 5, 6] 0 i.val)
def s17Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 3, 2, 5, 6] 0 i.val)
def s17MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [4]), s17Move0Map, s17Move0Inverse), ((moveSchedule moveStages [0]), s17Move1Map, s17Move1Inverse), ((moveSchedule moveStages [1]), s17Move2Map, s17Move2Inverse)]
def s17Moves := dagMoves s17MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Autos : DagMovesOK s17Mask s17Goal 128 s17Moves := dagMovesOfCheck (by decide +kernel)
def s17Check := dagCheckNode s17Mask s17Goal s17Chart (dagKnownCloses s17Goal s17Cuts) 15 s17States s17Moves s17Links s17Sample s17Tags
def s17RootAt (token : Nat) : Bool :=
  let s := rootState s17StockWords 12 token
  !dagAllowedRoot s17Witnesses s.2.1 || dagLocal s17Mask s17Goal s17Chart (dagKnownCloses s17Goal s17Cuts) s ||
  dagRef 15 s17States s17Moves s17Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17RootBlock0 : treeBlock 0 16 s17RootAt = true := by decide +kernel
theorem s17Roots : dagCheckRoots s17Mask s17Goal s17Chart (dagKnownCloses s17Goal s17Cuts) s17Witnesses (dagRef 15 s17States s17Moves s17Links 0) s17StockWords 12 = true := s17RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Block0 : treeBlock 0 15 s17Check = true := by decide +kernel
theorem s17Blocks : treeBlock 0 15 s17Check = true := s17Block0
theorem s17Known : Known s17Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : CapLower s17Mask s17StockWords s17Goal 12 := by
  apply dagCapLower _ _ _ _ s17Autos _ _ _ s17Known _ s17Roots s17Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s17StockWords; decide +kernel
  · decide +kernel
  · simp only [s17Cuts, List.not_mem_nil]
    intro b h
    exact False.elim h
def s18Mask : Nat := 0xaa00aa00aa00aa0000000000000000
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [1, 2, 4, 5]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 8, s18Goal)
def s18Cuts : List (Nat × List Nat × Nat × Nat) := []
def s18Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[83, 101, 87, 99, 117, 103, 115, 119, 83, 83, 83, 83, 71, 113, 67, 85, 97, 69, 81, 65, 71, 71, 71, 71], rfl⟩
def s18Sample : (Nat × Nat) := (0x21e3c3970e3ab4e3d7abd78f3, 7)
def s18Witnesses := unpackWitnesses s18StockWords [10705, 29409, 43459, 61891]
def s18Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0xf 2 1 4 1 1 1
def s18Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s18Tags := dagTraceTags s18Mask 7 (dagTagBases s18StockWords 0xe63d35d 0x622c744 7) 8 s18Data
def s18States := dagTrace s18Mask s18StockWords 8 s18Data
def s18MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s18Moves := dagMoves s18MoveCert
theorem s18Autos : DagMovesOK s18Mask s18Goal 128 s18Moves := dagMovesOfCheck (by decide +kernel)
def s18Check := dagCheckNode s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) 1 s18States s18Moves s18Links s18Sample s18Tags
def s18RootAt (token : Nat) : Bool :=
  let s := rootState s18StockWords 8 token
  !dagAllowedRoot s18Witnesses s.2.1 || dagLocal s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s ||
  dagRef 1 s18States s18Moves s18Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootBlock0 : treeBlock 0 16 s18RootAt = true := by decide +kernel
theorem s18Roots : dagCheckRoots s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s18Witnesses (dagRef 1 s18States s18Moves s18Links 0) s18StockWords 8 = true := s18RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block0 : treeBlock 0 1 s18Check = true := by decide +kernel
theorem s18Blocks : treeBlock 0 1 s18Check = true := s18Block0
theorem s18Known : Known s18Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : CapLower s18Mask s18StockWords s18Goal 8 := by
  apply dagCapLower _ _ _ _ s18Autos _ _ _ s18Known _ s18Roots s18Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s18StockWords; decide +kernel
  · decide +kernel
  · simp only [s18Cuts, List.not_mem_nil]
    intro b h
    exact False.elim h
def s19Mask : Nat := 0xa0a0a0a0a0a0a0a0000000000000000
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [1, 3, 4, 5]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 8, s19Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : CapLower s19Mask s19StockWords s19Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [0]) s18Stock (by decide +kernel)
def s20Mask : Nat := 0x55550000000000005555000000000000
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [1, 2, 3, 6]
def s20Witnesses := unpackWitnesses s20StockWords [14704, 24120, 40500, 63794]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : CapLower s20Mask s20StockWords s20Goal 10 := by
  apply essentialLift (witnesses := s20Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s1Stock
  · decide +kernel
def s21Mask : Nat := 0xaaaa000000000000aaaa000000000000
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [1, 2, 3, 6]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 10, s21Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : CapLower s21Mask s21StockWords s21Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [8]) s20Stock (by decide +kernel)
def s22Mask : Nat := 0x55000000550000005500000055000000
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [1, 2, 5, 6]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 10, s22Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : CapLower s22Mask s22StockWords s22Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [4, 5]) s20Stock (by decide +kernel)
def s23Mask : Nat := 0xaa000000aa000000aa000000aa000000
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [1, 2, 5, 6]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 10, s23Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : CapLower s23Mask s23StockWords s23Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [4, 5, 8]) s20Stock (by decide +kernel)
def s24Mask : Nat := 0xa0a00000a0a00000a0a00000a0a00000
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [1, 3, 5, 6]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 10, s24Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : CapLower s24Mask s24StockWords s24Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 0, 5, 8]) s20Stock (by decide +kernel)
def s25Mask : Nat := 0x55550000555500000000000000000000
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [1, 2, 3, 5]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 10, s25Goal)
def s25Witnesses := unpackWitnesses s25StockWords [10576, 28248, 44628, 64084]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : CapLower s25Mask s25StockWords s25Goal 10 := by
  apply essentialLift (witnesses := s25Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s26Mask : Nat := 0xaaaa0000aaaa00000000000000000000
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [1, 2, 3, 5]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 10, s26Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : CapLower s26Mask s26StockWords s26Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [8]) s25Stock (by decide +kernel)
def s27Mask : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [1, 2, 4, 5, 6]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 10, s27Goal)
def s27Witnesses := unpackWitnesses s27StockWords [10705, 29409, 43459, 61891, 76179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : CapLower s27Mask s27StockWords s27Goal 10 := by
  apply essentialLift (witnesses := s27Witnesses) (cut := s18Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s18StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s18Stock
  · decide +kernel
def s28Mask : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [1, 3, 4, 5, 6]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 10, s28Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : CapLower s28Mask s28StockWords s28Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [0]) s27Stock (by decide +kernel)
def s29Mask : Nat := 0x11111111111111111111111111111111
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [2, 3, 4, 5, 6]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 16, s29Goal)
def s29Witnesses := unpackWitnesses s29StockWords [7736, 24116, 40492, 56860, 77340]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : CapLower s29Mask s29StockWords s29Goal 16 := by
  apply essentialLift (witnesses := s29Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s9Stock
  · decide +kernel
def s30Mask : Nat := 0x22222222222222222222222222222222
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [2, 3, 4, 5, 6]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 16, s30Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : CapLower s30Mask s30StockWords s30Goal 16 := dagShiftLower (width := 128) (moveSchedule moveStages [8]) s29Stock (by decide +kernel)
def s31Mask : Nat := 0x44444444444444444444444444444444
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [2, 3, 4, 5, 6]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 16, s31Goal)
def s31Cuts : List (Nat × List Nat × Nat × Nat) := [s17Fact, s15Fact, s13Fact, s7Fact]
def s31Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[62, 102, 106, 82, 86, 90, 110, 94, 114, 118, 122, 126, 98, 78, 54, 58, 70, 74, 30, 46, 66, 22, 26, 50], rfl⟩
def s31Sample : (Nat × Nat) := (0x3d5a75675f953e254977e4d9a75a3d6b17275e9b668d5973e95a8b5655aa55ac598f3e6cf9d3e8d9b16a, 24)
def s31Witnesses := unpackWitnesses s31StockWords [7994, 24374, 40750, 57118, 76050]
def s31Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xb405a02d01661b305982cc1660b305982cc1660b305982cc1660b305982cc1660b305982cc1660b305982cc1660b305982cc1660b305982cc1603ae152a68c5422a104d9a6c1341971cb064c7260930480e40120090048024011c28e047023811c08e047023431818c046023011808b0c40e20110088044022010e1870430610506183041060430208104082002eab6b532995608ee3c59928a523ea1b2082c05e001 0x621c8c2cf370de2e0fcde1f8bc0f1859c3026c58364ac6c54cd06f8e6cc1a8be09930046d9bc5b1f8bc9f1747e2e3385b4d8ae6c948d0658d45a010b20a1613e6b8fc57078accf154186a01854018a69f348de290fcc94d8926813812288184e020a09f13c7e2703c4d1c8929b1313e258fc4a03892ce12008238e43f502709f4b136539bd963404e3f4586a2302a4504d8806910071926d2b4d94469e54d0110e7151a8860ad0813e081b4101e789dcdd39d31b3a134e4c3cc8473a04043f6707c9f8f53e1e26c363646a6c4c4d05d8feba1fb723f2506a1d83e3a07a720f050041c404376706ca08d5409826c3434140396cc6f4e0d9931a840094cc0f0e0191301065010c5411827e9f34b246807c72890d42f0845c0fab40d1680e2c67256ce294d9c89a0251e622350a81b94833a80365003c9e0213338254d92068078730d0d424054380988c041140421670409f87d36479a01e1fc3235074210e03e1b010343f864730c042170542cce4559c0a1b7133662468444d0080f30f1b61c350341b8601f0b67214ce02536041b7073660c68414d0420f3831b704356046a02033030360402404040001f 13 5 11 7 1 5
def s31Data : (Nat → Nat × Nat) := fun i => decodeNode 7 18 0x7260670f9363e04cf93e3c1f8f19c3a4d8e8043a050e13e37078dd9e36060d406354f8c87e32030913e1e1f8781e1e1c8613e151f8540e146704808111c834150c04c30070c0562c138b01e2e0209670253f094f825360907c241e8907826020867021410850220d00803c2202075041d3f070841c1f0701c1d9c86670181b86066180786808159c054d8141505010160204670113f044d8107f04084101f04010107f031cc0c21030540d9c8267008db8236608d0823400879821b6086a0206e080f82672059c014d804db8136604d081340041981036040481010040f80 i
def s31Tags := dagTraceTags s31Mask 24 (dagTagBases s31StockWords 0xeffbe33676bffded5c35a6ddf61d3e 0x414a633674ada8b11cf5a6d4c79d1a 24) 16 s31Data
def s31States := dagTrace s31Mask s31StockWords 16 s31Data
def s31Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s31Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s31MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0]), s31Move0Map, s31Move0Inverse)]
def s31Moves := dagMoves s31MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Autos : DagMovesOK s31Mask s31Goal 128 s31Moves := dagMovesOfCheck (by decide +kernel)
def s31Check := dagCheckNode s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) 99 s31States s31Moves s31Links s31Sample s31Tags
def s31RootAt (token : Nat) : Bool :=
  let s := rootState s31StockWords 16 token
  !dagAllowedRoot s31Witnesses s.2.1 || dagLocal s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) s ||
  dagRef 99 s31States s31Moves s31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RootBlock0 : treeBlock 0 32 s31RootAt = true := by decide +kernel
theorem s31Roots : dagCheckRoots s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) s31Witnesses (dagRef 99 s31States s31Moves s31Links 0) s31StockWords 16 = true := s31RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block0 : treeBlock 0 16 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block16 : treeBlock 16 16 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block32 : treeBlock 32 16 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block48 : treeBlock 48 16 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block64 : treeBlock 64 16 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block80 : treeBlock 80 16 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block96 : treeBlock 96 3 s31Check = true := by decide +kernel
theorem s31Blocks : treeBlock 0 99 s31Check = true := (@treeBlock_merge 0 48 51 s31Check (@treeBlock_merge 0 16 32 s31Check s31Block0 (@treeBlock_merge 16 16 16 s31Check s31Block16 s31Block32)) (@treeBlock_merge 48 32 19 s31Check (@treeBlock_merge 48 16 16 s31Check s31Block48 s31Block64) (@treeBlock_merge 80 16 3 s31Check s31Block80 s31Block96)))
theorem s31Known : Known s31Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s13Stock) s15Stock) s17Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : CapLower s31Mask s31StockWords s31Goal 16 := by
  apply dagCapLower _ _ _ _ s31Autos _ _ _ s31Known _ s31Roots s31Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s31StockWords; decide +kernel
  · decide +kernel
  · simp only [s31Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s32Mask : Nat := 0x88888888888888888888888888888888
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [2, 3, 4, 5, 6]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 12, s32Goal)
def s32Witnesses := unpackWitnesses s32StockWords [8123, 24503, 40879, 57247, 76179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : CapLower s32Mask s32StockWords s32Goal 12 := by
  apply essentialLift (witnesses := s32Witnesses) (cut := s8Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s8StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s8Stock
  · decide +kernel
def s33Mask : Nat := 0x55005500550055005500550055005500
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [1, 2, 4, 5, 6]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 14, s33Goal)
def s33Cuts : List (Nat × List Nat × Nat × Nat) := [s22Fact, s13Fact, s10Fact, s5Fact]
def s33Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[60, 62, 90, 92, 104, 94, 106, 108, 110, 120, 122, 124, 88, 58, 78, 44, 56, 74, 76, 30, 46, 28, 72, 40], rfl⟩
def s33Sample : (Nat × Nat) := (0xf3c59b1d5a74fac5c55a8e3c397256ab16963c9569c3c, 13)
def s33Witnesses := unpackWitnesses s33StockWords [11608, 24120, 40492, 56860, 77082]
def s33Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xe0e0e0e0d1b2b0b0a1a0a0a01901 0x159c31bc59f8ace139ca3383cee69ccb36926c1b402350204001f 8 4 10 4 1 4
def s33Data : (Nat → Nat × Nat) := fun i => decodeNode 4 14 0x1bc83f23385ce473819dc67319b466c16804d4102041f0 i
def s33Tags := dagTraceTags s33Mask 13 (dagTagBases s33StockWords 0xdbad6addbf6ca69a 0x11a742dda70c9692 13) 14 s33Data
def s33States := dagTrace s33Mask s33StockWords 14 s33Data
def s33MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s33Moves := dagMoves s33MoveCert
theorem s33Autos : DagMovesOK s33Mask s33Goal 128 s33Moves := dagMovesOfCheck (by decide +kernel)
def s33Check := dagCheckNode s33Mask s33Goal s33Chart (dagKnownCloses s33Goal s33Cuts) 13 s33States s33Moves s33Links s33Sample s33Tags
def s33RootAt (token : Nat) : Bool :=
  let s := rootState s33StockWords 14 token
  !dagAllowedRoot s33Witnesses s.2.1 || dagLocal s33Mask s33Goal s33Chart (dagKnownCloses s33Goal s33Cuts) s ||
  dagRef 13 s33States s33Moves s33Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootBlock0 : treeBlock 0 32 s33RootAt = true := by decide +kernel
theorem s33Roots : dagCheckRoots s33Mask s33Goal s33Chart (dagKnownCloses s33Goal s33Cuts) s33Witnesses (dagRef 13 s33States s33Moves s33Links 0) s33StockWords 14 = true := s33RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Block0 : treeBlock 0 13 s33Check = true := by decide +kernel
theorem s33Blocks : treeBlock 0 13 s33Check = true := s33Block0
theorem s33Known : Known s33Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s10Stock) s13Stock) s22Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : CapLower s33Mask s33StockWords s33Goal 14 := by
  apply dagCapLower _ _ _ _ s33Autos _ _ _ s33Known _ s33Roots s33Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s33StockWords; decide +kernel
  · decide +kernel
  · simp only [s33Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s34Mask : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [1, 2, 4, 5, 6]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 14, s34Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : CapLower s34Mask s34StockWords s34Goal 14 := dagShiftLower (width := 128) (moveSchedule moveStages [8]) s33Stock (by decide +kernel)
def s35Mask : Nat := 0x50505050505050505050505050505050
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [1, 3, 4, 5, 6]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 14, s35Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : CapLower s35Mask s35StockWords s35Goal 14 := dagShiftLower (width := 128) (moveSchedule moveStages [0]) s33Stock (by decide +kernel)
def s36Mask : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [1, 3, 4, 5, 6]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 14, s36Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : CapLower s36Mask s36StockWords s36Goal 14 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 8]) s33Stock (by decide +kernel)
def s37Mask : Nat := 0x55555555000000005555555500000000
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [1, 2, 3, 4, 6]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 14, s37Goal)
def s37Witnesses := unpackWitnesses s37StockWords [14704, 24120, 40500, 56876, 78372]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : CapLower s37Mask s37StockWords s37Goal 14 := by
  apply essentialLift (witnesses := s37Witnesses) (cut := s17Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s17StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s17Stock
  · decide +kernel
def s38Mask : Nat := 0x55550000555500005555000055550000
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [1, 2, 3, 5, 6]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 16, s38Goal)
def s38Witnesses := unpackWitnesses s38StockWords [10576, 24120, 40500, 56860, 76050]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : CapLower s38Mask s38StockWords s38Goal 16 := by
  apply essentialLift (witnesses := s38Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s9Stock
  · decide +kernel
def s39Mask : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [1, 2, 3, 5, 6]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 16, s39Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : CapLower s39Mask s39StockWords s39Goal 16 := dagShiftLower (width := 128) (moveSchedule moveStages [8]) s38Stock (by decide +kernel)
def s40Mask : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [1, 2, 3, 4, 6]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 12, s40Goal)
def s40Witnesses := unpackWitnesses s40StockWords [12769, 24249, 40629, 57005, 78243]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : CapLower s40Mask s40StockWords s40Goal 12 := by
  apply essentialLift (witnesses := s40Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s2Stock
  · decide +kernel
def s41Mask : Nat := 0xcccccccc00000000cccccccc00000000
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [0, 2, 3, 4, 6]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 14, s41Goal)
def s41Witnesses := unpackWitnesses s41StockWords [12770, 24378, 40758, 57134, 78243]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : CapLower s41Mask s41StockWords s41Goal 14 := by
  apply essentialLift (witnesses := s41Witnesses) (cut := s17Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s17StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s17Stock
  · decide +kernel
def s42Mask : Nat := 0x55555555555555550000000000000000
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [1, 2, 3, 4, 5]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 12, s42Goal)
def s42Witnesses := unpackWitnesses s42StockWords [10576, 28248, 44628, 59714, 78404]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : CapLower s42Mask s42StockWords s42Goal 12 := by
  apply essentialLift (witnesses := s42Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s43Mask : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [1, 2, 3, 4, 5]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 14, s43Goal)
def s43Cuts : List (Nat × List Nat × Nat × Nat) := [s26Fact, s12Fact, s19Fact, s18Fact]
def s43Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[93, 83, 101, 105, 87, 91, 99, 117, 121, 95, 103, 107, 97, 85, 89, 113, 71, 75, 67, 79, 81, 69, 73, 77], rfl⟩
def s43Sample : (Nat × Nat) := (0x9fae1e3abd70e3b376ad7c3a6cf9874e7efc3966ddab76cdb, 14)
def s43Witnesses := unpackWitnesses s43StockWords [10705, 28377, 44757, 59843, 78275]
def s43Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x4c26130984c242f370b81c0e0613003601 0xd0c353629a06062b0d959c25a046727ce0d3655b79b432680a7b90df19aa2350204001f 9 4 10 4 1 4
def s43Data : (Nat → Nat × Nat) := fun i => decodeNode 4 14 0xc243180d9f383680f391ce066c13dc4df13544d4102041f0 i
def s43Tags := dagTraceTags s43Mask 14 (dagTagBases s43StockWords 0x3cd82d9e2d72c7b531 0x4882d0e255a45b030 14) 14 s43Data
def s43States := dagTrace s43Mask s43StockWords 14 s43Data
def s43Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s43Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s43MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0]), s43Move0Map, s43Move0Inverse)]
def s43Moves := dagMoves s43MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Autos : DagMovesOK s43Mask s43Goal 128 s43Moves := dagMovesOfCheck (by decide +kernel)
def s43Check := dagCheckNode s43Mask s43Goal s43Chart (dagKnownCloses s43Goal s43Cuts) 14 s43States s43Moves s43Links s43Sample s43Tags
def s43RootAt (token : Nat) : Bool :=
  let s := rootState s43StockWords 14 token
  !dagAllowedRoot s43Witnesses s.2.1 || dagLocal s43Mask s43Goal s43Chart (dagKnownCloses s43Goal s43Cuts) s ||
  dagRef 14 s43States s43Moves s43Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43RootBlock0 : treeBlock 0 32 s43RootAt = true := by decide +kernel
theorem s43Roots : dagCheckRoots s43Mask s43Goal s43Chart (dagKnownCloses s43Goal s43Cuts) s43Witnesses (dagRef 14 s43States s43Moves s43Links 0) s43StockWords 14 = true := s43RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Block0 : treeBlock 0 14 s43Check = true := by decide +kernel
theorem s43Blocks : treeBlock 0 14 s43Check = true := s43Block0
theorem s43Known : Known s43Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s18Stock) s19Stock) s12Stock) s26Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : CapLower s43Mask s43StockWords s43Goal 14 := by
  apply dagCapLower _ _ _ _ s43Autos _ _ _ s43Known _ s43Roots s43Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s43StockWords; decide +kernel
  · decide +kernel
  · simp only [s43Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s44Mask : Nat := 0x55555555555555555555555555555555
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [1, 2, 3, 4, 5, 6]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 20, s44Goal)
def s44Cuts : List (Nat × List Nat × Nat × Nat) := [s38Fact, s31Fact, s37Fact, s35Fact, s33Fact, s29Fact, s42Fact, s7Fact]
def s44Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[60, 62, 92, 82, 100, 104, 86, 90, 102, 106, 114, 116, 98, 84, 96, 112, 88, 70, 74, 52, 28, 54, 80, 66], rfl⟩
def s44Sample : (Nat × Nat) := (0x7569a7468f1c3c75c8e3cb1e266cc5cb8745daa3669da9b566dda766c5aa75e397387251a2a5cc598f3ea959b3e74f966ca9d2c5c95a8952e1e215258f2c5a, 36)
def s44Witnesses := unpackWitnesses s44StockWords [10576, 24120, 40500, 56876, 73244, 92434]
def s44Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x948129025204a21944128825104a20944128825104a209441280650049e193c127824f049e093c127824f049e093c127824f049e093c127824f049e0938326864d04981930125864b049609283248647148e091832286440c880908521024204840908120863f147c18f431e823d047a08f411e823c0c7618ec11d06390c7208e411c8239047208e031b8637046a28d41198a33046608cc11982320c6408c81188631046208c411882300c6008c0118022f0c5e08bc117822e0c5c08b0515862a0c5408a43138a1b6434186430c06180430086010c0218042e185450a8215042a085410a8215042a085410a82140c26184830886100c20084010802100420084010802100420083c307060c14180830106020c0416182c105820b0416082c105820b04141828105020a041218241040608041008201038607040e081c1030606040c081430206040408080c2fe99fb13ea67d40f989f01bd847a46f389e323c03768cec85d42b9c67288e485c90390170cade1db4435c6685ace919733207605eb8c16c2ad4257d6af8157429e85192a1113c326a74c4895991d721ee409a7bacf321de43ac871a0e111ba436486b0cd2219e3324c6290bf317262d485988af21564294c4f9890790e91ce8361c6440bc612a81b5026803e705d008980180001 0x7f1b07f27c7f0287e8307ea887a1a6798e6f40307d28879270f41b07e0247e0267e03e7da7d789a6780d877a7c7d81c7727c76a7c749b07d0487cb487cc087c01c761b07b8307b02475a7c7a83c7ab48751b07a1d4798287903077b487882877348f627c76b3cf627c781a877c057740476b38f627ef5a6df526c761be759a1751a0748fe738d4700087627c75b487527c74a7cf40307402473a7c731b1729be7304c72834721bd71a7e7241471a9470b387101c70c0470c04701b07027c529a7e7a7f6fa89e6289dc27db7a6c661c95c1bd379a06f2896e826e5a7db726c659bd371a0ee0266e01adba7d5b9bded9c96d909520dbec349b63386c2893626cb5b3851a7335a6ced2896d1c9e527ddb271651bd5b1b162a8a51272481b26c4d0b53386228a50a725c1ca479b2619c861288502725b9c8471b26c81c6c4d0b4b384fa72469b2699a06b81d60a7e4f2725b1be461b24e9b06b1a05fa8a4e2726b1b26a84a6a03269c046927fb426c5f1be4d9a66883e68026664d46434962a96622944d2725c1d4678326701c63b49b33384ca72441b2559a06681d664d065c0465338daa7db2a6c619ca4c1a63c9a05e90d438e6590d5550d42d0086128a4ba725b9ca431b26540a6333d60a8a4b2725b1ca429b2e0348daa884a9b0459a4c20f0648e8418e4644d163cd063404e034abc338daa8ad8a6dd4a6c601ca4a1b03c1a05a90a588d5548d42c80862cd1624d061c0a6140460b386027dbe26db226c459a65f9a15f1a05d10d420e6580d5540d42c0085ec085e3545da945d1c85c9085c9d8579a05c4d05bc045b3385aa7db1a6c499a63b9a05a0e9418e6598d42b808594d658b495829649272579d65705a568565603255cd05540a54a7db126c541ca489a65384a53026d1356d0b54cd34a5129650a944d28a481d6479d45284a51cd0ccb4a4ca8a441cacc288c9a7c4c1c8499bc43908418fcd0356cbb48502964ba88471d6431c85205a51cd0cfb4a4fa8a469cacf34acb33e4f28a4b27e461ca429be514d150cd0504054fc044f3384ea8acaa7ebb26c499be4e1a14d9a0420fe408d42b0084d4d14ccd04c40a4bc044b3384aa8a4a27cbaa6c499ca491a1489a04590a400d42a808484d147cd04740546c0446338c5a7eba26c459be3a1a0418fe450d5448d42a008444d043c0a4340442b38c228ab9a6c421ca399a04190a410d429808c0a8ac027e409ca401be3ea893c9c83b9bc3f8403e34a3b1b03a1a43f0283ecd63e3563c1c83a9b0399a43805a3d82a3d0283b9be3a1a63cc0a3c27d3b9ca399a63b28a3aa7e3a1ca399be39349389c9381b337c0936404352893026c35c043327f2fa6c37cd037338329bd319b12f1a0368353640535c0434a7f2ea6c354d034c043227e319be341a03381d334d032c0a3228a319ca311a03081d304052fc042f33f2eb382e3492d9c9ad1bdab9b12d0fd2b8f12c1be2b1a62b8fe2a0e62d40a2ca7d2c1ca2a9a62b90a298e6ab28aaaa7e2b1ca2a9be2a10a298fe2740b26c0923c04a1a8ba12899c27f8c26c219cb211c91c1bf151a70c1a02903ea88262881a234049ba7f8ba6c1b9bf149a70b9a02803fa78272781b274d126cd024c042633925b382226ca09cb9b1bda51b3971b18f9a18b1a02090b1b0fd250f3170f1140db0f8d50b0d40800824c0aa028b9aa7d201cb1a9bd139a72404e23c05234049fa7f8aa6c1f9bf131a70a9a0228432233f9f27f9a2731f1bf1a1b3129a721cd1214d020c0b204051fc041f3381ea8b99a7f8f26d8a26c189be121a60e1a01e0ff170fe1d8e7110e61d0d51c8d4078081c4d11bcd01b40a1ac041a33819a8b1927d8ea6d89a6c189ca119a60d9a01810f1790b1710a168e7108e6160d5158d407008154d114cd01440b13c051340412b389228a91a7e8d26c121ca119be0d1a01110a108fe100d4068080fc0b0f28b0ea7f0e1ca0d9be0d1a60c84e0c4050bc040b33f0ab380a1bf099b3091a0088430833f879bf871b3078ff070f3068db0640505c040533f04b390433803a6c831bf829b3819a1811a0030ff028f3020db018d5010d4008080003f 15 5 11 8 1 5
def s44Data : (Nat → Nat × Nat) := fun i => decodeNode 8 19 0xa3c1446f03ed10399212302045e81cb706168092d1a4569d4a5051420c274144d9a89680b2b012559c4aa7c94691269f2493e460248b4f902131f81a3ec1471528e207192022f27c565129ea2534132681a4c21292725180e20cd04003a806c8ec251d8323b808749fce81f1d0263a06472070e40e9c4d0378086f028d4741a4d1339a067010ce68994d03281465010c99c1927d3234264680ca0418b543152862720c4ec184d02f8085ece0bd3e978e92f1a85f358b5a496a962d3ac5a168b42b168322d9a059028b13e961ca2c09458098b0251585a289a04f344966812c05258084ace09545129a1253404b34492681240a2480848ce091451227c243944868490d0124d1239a0470148e0211b382337c463548c6a11cd02281445010899c111ca222144435088e5109be21080400a07e6b0f3561e0543c0a07a050e27d1c39438a286d3f0d9ca1b37c36d2468e48d1b31a9a02ece05c1a8bc05168082d34056020a9a01503a2b34052050a28a1439428680500e8a4051380826cfc4d9c09b4912392250283d3e879ca0f2141e72838df0710a0e1fc1c0f8340d0683f0c036193442e6805b390b670163cc2e050504e0a80a13010242184b3f089a20f3401e0583c05078080ece01d45838ff071ce0e3541c6a03cd1069a00d0281a0203338065160c9f418e50310f062160c4281873830d5061a80d344166802c0b0580a0b010159c029ca0537c0a428147f028d40581608a2c113f821ca0437c086981027024050380806cfc0d9c019bf03366066800c2181b3f021fe043cc086d814050180802cfc059c80b38014d8023fc0479808db011aa0235004040083f00 i
def s44Tags := dagTraceTags s44Mask 36 (dagTagBases s44StockWords 0xcbfffe9fd7ffb9b7aafec675edfb728ed76b755767fc288bfd3e35 0x3d9d68edf8e69a70afe4635ed99f2969363653f65d8288bfc3634 36) 20 s44Data
def s44States := dagTrace s44Mask s44StockWords 20 s44Data
def s44Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s44Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s44MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0]), s44Move0Map, s44Move0Inverse)]
def s44Moves := dagMoves s44MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Autos : DagMovesOK s44Mask s44Goal 128 s44Moves := dagMovesOfCheck (by decide +kernel)
def s44Check := dagCheckNode s44Mask s44Goal s44Chart (dagKnownCloses s44Goal s44Cuts) 255 s44States s44Moves s44Links s44Sample s44Tags
def s44RootAt (token : Nat) : Bool :=
  let s := rootState s44StockWords 20 token
  !dagAllowedRoot s44Witnesses s.2.1 || dagLocal s44Mask s44Goal s44Chart (dagKnownCloses s44Goal s44Cuts) s ||
  dagRef 255 s44States s44Moves s44Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44RootBlock0 : treeBlock 0 32 s44RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44RootBlock32 : treeBlock 32 32 s44RootAt = true := by decide +kernel
theorem s44Roots : dagCheckRoots s44Mask s44Goal s44Chart (dagKnownCloses s44Goal s44Cuts) s44Witnesses (dagRef 255 s44States s44Moves s44Links 0) s44StockWords 20 = true := (@treeBlock_merge 0 32 32 s44RootAt s44RootBlock0 s44RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block0 : treeBlock 0 16 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block16 : treeBlock 16 16 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block32 : treeBlock 32 16 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block48 : treeBlock 48 16 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block64 : treeBlock 64 16 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block80 : treeBlock 80 16 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block96 : treeBlock 96 16 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block112 : treeBlock 112 16 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block128 : treeBlock 128 16 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block144 : treeBlock 144 16 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block160 : treeBlock 160 16 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block176 : treeBlock 176 16 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block192 : treeBlock 192 16 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block208 : treeBlock 208 16 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block224 : treeBlock 224 16 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block240 : treeBlock 240 15 s44Check = true := by decide +kernel
theorem s44Blocks : treeBlock 0 255 s44Check = true := (@treeBlock_merge 0 128 127 s44Check (@treeBlock_merge 0 64 64 s44Check (@treeBlock_merge 0 32 32 s44Check (@treeBlock_merge 0 16 16 s44Check s44Block0 s44Block16) (@treeBlock_merge 32 16 16 s44Check s44Block32 s44Block48)) (@treeBlock_merge 64 32 32 s44Check (@treeBlock_merge 64 16 16 s44Check s44Block64 s44Block80) (@treeBlock_merge 96 16 16 s44Check s44Block96 s44Block112))) (@treeBlock_merge 128 64 63 s44Check (@treeBlock_merge 128 32 32 s44Check (@treeBlock_merge 128 16 16 s44Check s44Block128 s44Block144) (@treeBlock_merge 160 16 16 s44Check s44Block160 s44Block176)) (@treeBlock_merge 192 32 31 s44Check (@treeBlock_merge 192 16 16 s44Check s44Block192 s44Block208) (@treeBlock_merge 224 16 15 s44Check s44Block224 s44Block240))))
theorem s44Known : Known s44Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s42Stock) s29Stock) s33Stock) s35Stock) s37Stock) s31Stock) s38Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : CapLower s44Mask s44StockWords s44Goal 20 := by
  apply dagCapLower _ _ _ _ s44Autos _ _ _ s44Known _ s44Roots s44Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s44StockWords; decide +kernel
  · decide +kernel
  · simp only [s44Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s45Mask : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [1, 2, 3, 4, 5, 6]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45StockWords, 20, s45Goal)
def s45Cuts : List (Nat × List Nat × Nat × Nat) := [s39Fact, s30Fact, s43Fact, s36Fact, s34Fact, s40Fact, s32Fact, s28Fact, s14Fact, s6Fact, s19Fact, s16Fact, s18Fact, s8Fact, s27Fact, s12Fact]
def s45Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[61, 63, 93, 83, 101, 105, 87, 91, 99, 117, 121, 95, 85, 89, 97, 113, 31, 67, 53, 57, 29, 81, 71, 75], rfl⟩
def s45Sample : (Nat × Nat) := (0x9f8e3e3776e5e3abd78f92f5f8f55f9cebd5fadcbd5fbe7eb6f5e6ed73e66dd478ceddb3e6cdbab76cddc394fbf76fd2e5c3a6ad7878cddb5af5bbfc38e1d3, 36)
def s45Witnesses := unpackWitnesses s45StockWords [10705, 24249, 40629, 57005, 73373, 92563]
def s45Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x21c0438087010e021c0438087010e021c0438087010e021c0438087010e021c0438087010e021c0438087010e021c0438087010e021c0438087010e021c0434286810d021a0434086810d021a0434086810d021a0434086810d021a0434086810d021a0434086430c82190432086410c82190432086410c82180c2c285810b0216042c085810b0216042c085810b02150c28185010a02121422182cd05820a0c12182410482090412082030386060c0a18103020204040808101020204040808101020204040427fc6ff05fc13f427dc6f81dee13ce779c0f381e703ce079c0f381e60bcc07942f281e503c6278c0f181e303c417880f101e203c217840f081e103c207840f081e103c017800f001df0bbe07782ef01de03ba17740ee81dd03ba07740ee81dd03ba07740ee81dd03b057584e911d0139847246e0a1c00b7846f00db19b4136616c06d801b0035466988d18d9e2b3446642cc0592331676054c005793af015bd2b41d670acc157ceac1d570aa07524e9fa93a2a6a54d0298112b2a487474e8a250d3a0c740887b30f221de33b067508e529c0537466c90d2399c432c66314bd497242d865910ae21506288c500898411e91ee8363c6348ba613601c5427884070610089c0180001 0xee26c6e1a0789a87a01c7983079024781c878c0478c04779be771be7840477b387726ced1a0768d46f80876010759a8728dc720dc718dc71010700dc751c87604275c04f2a7e728fe74908f227c720fc75c04741bef1a72739be718f27540474b3d7433873a6cee9a0730d46e808f09b2708f272c047233871a6c711b2ef1a0708d4700086f8fe6f0dc6f1b26e8fe6e0306cb386d81c6d1be6cc046cc04ec1bde31b16c0fd630f1500dbe21b3620f3eba89e1a7d6b9c9619bde0a7f609bfe0289db27d601c95b1bd6b030ea8266a81adfa7db9a6c5f9bd399a06a03169830e90266901a68810df349b8b385f28938a6cdaa7db826c5a9bd381a0e80266801adea7d5e9bd6840ab7b384fa7337a6cde27dda2715e1bd5a1b167836670345d28a4f2725b1ca4a9b25ca885a9c86681cb73384ea724a1b2649a06601d5c27e4e2725a1be499b265a886504a64c04b6a6c5b9be4d9a66403e63826604d45d2945b1d4540dc6304c6281c620105f4d0b5b384d272489b2591a0568de538dc6184d6101d6081153010604d05fc045e338b526c3f9a0588d42d808528dc5f4d0b4b385ca8a4ca725a9ca481b2560de520dc5e84a5e40a5c28a4c2725a1ca479b2558de518dc5d8e84b9b05d4d05cc045c338b426c5b9a0580d42d0085b4d05ac045a338b3a6c3f1a0598d42c808548dc594d058c0ab326c581ca4b1a65784a5702656cd05640455b38b2a6c551a03e8d4548085440553c045333f52b395233851a6cb21a0510fe508d43e008cf3544f2944a9d4458dc5004e4fcd0cd34a4d28a489ca450dc44810ccb484ca88481c8440dc4fcd0ceb4a4ea8a4a1ca438dcce34acc33e4e28a4c27e499ca479be430dc4f4d04ec044e338bda6c4d9a0468d42c0084d4d04cc044c3384ba7ebd26c4b1a0460d4418102b8084acd04a40449b38bca6c3c9a0490d42b00848cd04840447b38bc26c3c1a0470d42a808c6a8ac627e469ca461be45c054540444b3f4433943b384326cc19b2bb9a0428fe420d4418323b8083f9c83f1bc3a84c410403d9b03c9a4408283d1b03c1a4400283f1be3c9a63fc0a3f1ca3c1a63e8de3e0dc3da8a3d27e3c9ca3c1be3b8dc3b40a3ab4a3a1bd38c0537c0435a7f3126c3840439b38351bd339b1309a02e8413903538cd03840a34a7d3026c37c043727f2fa6c374043427e339be369a03601d35cd03540a34c043428a339ca331a0328de320dc3181d3140430b3f303392fb382f40a2eb4a2e1bdad9bdac9b12d8fd2c8f12d1be2c1a62c8fe2b0e62dc0a2d1ca2b9a62c90a2a8e62a04aac28aaba7e2c1ca2b9be2b10a2a8feaa1b32a0f327c09a12899da7f211c91d9bf161a7298422901025c05234049d27f8ca6c1d1bf159a70c9a0288432801127cd02540524c042733926b3821a6c9c9bf9c1bda61b3989b1901a18c1a01c8ff1c0fd260f3188f1150db100d50c0d40880825cd02540b24c0aa0a8b9ba7f9b27d8ba6c209cb1b9bf1b1bd149a70b9a02404aa38262381a23404a027f8b26c201bf141a70b1a02283fa20272201b21b3f9fa7f9aa731f9bf1a9b3139a7214d020c05204041fb389a27f8fa6d8aa6c191be131a60e9a01f103188fe120e61e8d51e0d4080081dcd11d4d01cc0b1c40a1bc051b4041ab381a28b19a7f8f26d8a26c191ca129a60e1a01890a118e6180d5178d4170121681007808164d115cd01540b14c051440413b389328a92a7e8da6c131ca129be0d9a01210a118fe110d410810070081040b0fa8b0f27f0e9ca0e1be0d9a60d0420cc040c33f0bb390b3380a9bf0a1b3099a00903708b3f881bf879b3080ff078f3070db0683e0640505c040533f04b390433803a6c831bf829b3819a1811a0030ff028f3020db018d5010d4008080003f 15 5 11 8 1 5
def s45Data : (Nat → Nat × Nat) := fun i => decodeNode 8 19 0x1cb506168092d20252c04a3671469b28c6a518428c80911012199ec3338864d90c3521a0242338844d9086ca106a42008841fcfa6c9e07f3c03074038d06f99602300fd54392a40c13c0d278314e0609c069380826c0a4806c880d1100e2101d415107e128fa021e83e3d04c7a130f00e1e0103c09a76074ec089dcd03980873340dc251bc0a361d06b340ce0219b383334067340ca0219338321a865340c205181ca3009460098c26817c042f6705e680bc0417c052e8085ccfcb99c973382e4d85c3f8b86a1704e2d9a0533409e0213b38273404f3409a0213338264fc4c6809a6812c04256704a350966812404246704835090e5119be2380a45010899f9133922670449b0887f110d422064441008414100281f8143a728746f0e8dc1d514389f870e50e1be1c1b8390286da50d9bd1b670320d466680c40a188082f01058d00b01d169a02b02856020aa8a153942a680546f0a8dc1503a2b010519f8a33914670290284da5099bd13814207284085081ca0f37c1e4283c7f078f30e0841a0403421860110c9a016ce42d9c058f30b9a01502c2a050504a0a03415010241f8481b0967e113401e0283c04076700e40c1c6a838d4079a20d3401a058340a0680a0d010199c0328b064fe0c7281885030d5061a80c0481808034d1059a00b02c160282c04056700a72814df0290a051fc0a350140802c0b04516089fc10e5021be0434c08108120201b3f0367206ce00cdf819b303340060dc0d9f810ff021e60436c081f014050180802cfc059c80b38014d8023fc0479808db011aa0235004040083f00 i
def s45Tags := dagTraceTags s45Mask 36 (dagTagBases s45StockWords 0xffafff9f3ddfda8fae2f52df65d247ddf69c0bdb53f4cf2ae24677 0xdd054f8e325baa0b8e2f529f654b0fddd618caef5254cf2ae20635 36) 20 s45Data
def s45States := dagTrace s45Mask s45StockWords 20 s45Data
def s45Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s45Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s45MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0]), s45Move0Map, s45Move0Inverse)]
def s45Moves := dagMoves s45MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Autos : DagMovesOK s45Mask s45Goal 128 s45Moves := dagMovesOfCheck (by decide +kernel)
def s45Check := dagCheckNode s45Mask s45Goal s45Chart (dagKnownCloses s45Goal s45Cuts) 245 s45States s45Moves s45Links s45Sample s45Tags
def s45RootAt (token : Nat) : Bool :=
  let s := rootState s45StockWords 20 token
  !dagAllowedRoot s45Witnesses s.2.1 || dagLocal s45Mask s45Goal s45Chart (dagKnownCloses s45Goal s45Cuts) s ||
  dagRef 245 s45States s45Moves s45Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45RootBlock0 : treeBlock 0 32 s45RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45RootBlock32 : treeBlock 32 32 s45RootAt = true := by decide +kernel
theorem s45Roots : dagCheckRoots s45Mask s45Goal s45Chart (dagKnownCloses s45Goal s45Cuts) s45Witnesses (dagRef 245 s45States s45Moves s45Links 0) s45StockWords 20 = true := (@treeBlock_merge 0 32 32 s45RootAt s45RootBlock0 s45RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block0 : treeBlock 0 16 s45Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block16 : treeBlock 16 16 s45Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block32 : treeBlock 32 16 s45Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block48 : treeBlock 48 16 s45Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block64 : treeBlock 64 16 s45Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block80 : treeBlock 80 16 s45Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block96 : treeBlock 96 16 s45Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block112 : treeBlock 112 16 s45Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block128 : treeBlock 128 16 s45Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block144 : treeBlock 144 16 s45Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block160 : treeBlock 160 16 s45Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block176 : treeBlock 176 16 s45Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block192 : treeBlock 192 16 s45Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block208 : treeBlock 208 16 s45Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block224 : treeBlock 224 16 s45Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block240 : treeBlock 240 5 s45Check = true := by decide +kernel
theorem s45Blocks : treeBlock 0 245 s45Check = true := (@treeBlock_merge 0 128 117 s45Check (@treeBlock_merge 0 64 64 s45Check (@treeBlock_merge 0 32 32 s45Check (@treeBlock_merge 0 16 16 s45Check s45Block0 s45Block16) (@treeBlock_merge 32 16 16 s45Check s45Block32 s45Block48)) (@treeBlock_merge 64 32 32 s45Check (@treeBlock_merge 64 16 16 s45Check s45Block64 s45Block80) (@treeBlock_merge 96 16 16 s45Check s45Block96 s45Block112))) (@treeBlock_merge 128 64 53 s45Check (@treeBlock_merge 128 32 32 s45Check (@treeBlock_merge 128 16 16 s45Check s45Block128 s45Block144) (@treeBlock_merge 160 16 16 s45Check s45Block160 s45Block176)) (@treeBlock_merge 192 32 21 s45Check (@treeBlock_merge 192 16 16 s45Check s45Block192 s45Block208) (@treeBlock_merge 224 16 5 s45Check s45Block224 s45Block240))))
theorem s45Known : Known s45Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s12Stock) s27Stock) s8Stock) s18Stock) s16Stock) s19Stock) s6Stock) s14Stock) s28Stock) s32Stock) s40Stock) s34Stock) s36Stock) s43Stock) s30Stock) s39Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : CapLower s45Mask s45StockWords s45Goal 20 := by
  apply dagCapLower _ _ _ _ s45Autos _ _ _ s45Known _ s45Roots s45Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s45StockWords; decide +kernel
  · decide +kernel
  · simp only [s45Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s46Mask : Nat := 0xcccccccccccccccccccccccccccccccc
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [0, 2, 3, 4, 5, 6]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46StockWords, 18, s46Goal)
def s46Witnesses := unpackWitnesses s46StockWords [12770, 24378, 40758, 57134, 73502, 92434]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : CapLower s46Mask s46StockWords s46Goal 18 := by
  apply essentialLift (witnesses := s46Witnesses) (cut := s31Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s31StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s31Stock
  · decide +kernel
def s47Mask : Nat := 0xffffffff00000000ffffffff00000000
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [0, 1, 2, 3, 4, 6]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 16, s47Goal)
def s47Witnesses := unpackWitnesses s47StockWords [12770, 29153, 40504, 56884, 73260, 94627]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : CapLower s47Mask s47StockWords s47Goal 16 := by
  apply essentialLift (witnesses := s47Witnesses) (cut := s17Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s17StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s17Stock
  · decide +kernel
def s48Mask : Nat := 0xffffffffffffffff0000000000000000
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [0, 1, 2, 3, 4, 5]
def s48Fact : (Nat × List Nat × Nat × Nat) := (s48Mask, s48StockWords, 16, s48Goal)
def s48Witnesses := unpackWitnesses s48StockWords [12770, 26960, 44632, 61012, 76098, 94659]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : CapLower s48Mask s48StockWords s48Goal 16 := by
  apply essentialLift (witnesses := s48Witnesses) (cut := s43Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s43StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s43Stock
  · decide +kernel
def s49Mask : Nat := 0xffffffffffffffffffffffffffffffff
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [0, 1, 2, 3, 4, 5, 6]
def s49Cuts : List (Nat × List Nat × Nat × Nat) := [s45Fact, s44Fact, s46Fact, s47Fact, s48Fact, s38Fact, s29Fact, s35Fact, s34Fact, s9Fact, s8Fact, s24Fact, s25Fact, s6Fact, s21Fact, s41Fact, s13Fact, s23Fact, s10Fact]
def s49Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[60, 61, 62, 63, 92, 93, 99, 82, 83, 100, 104, 101, 28, 29, 97, 96, 67, 44, 98, 84, 85, 88, 30, 31], rfl⟩
def s49Sample : (Nat × Nat) := (0x6fcf8e55ba65e3974eadd70f276aa9d1d7a3f4db66b1731524f8cfbfc3954689dbb8729d69bd79fadaf59970bd359b23d7c5ab8f58f9cfdea972c78c5c8952b376ad753a5bbf38f31664f9ec5a3b756bd76fe1e3c38f8f9874f163, 52)
def s49Witnesses := unpackWitnesses s49StockWords [12770, 26960, 40504, 56884, 73260, 89628, 108818]
def s49Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x8580858085808580856185418540854085408540852184e284c184c084c084a184a084a084a084a084a084a084a084a084a084a084a084a084a084a0848184618460846084418440844084408440844084408440844084408440844084218420840183e183a2836283608360834183408340834083218320830182e182c182a1828182618260826082608260826082418221820181e181c181c081a1818181808161816081418140810280e180a2806280607fe47fa27f817ec67ea17e817e617e417e217de27d837d807d617d607d607d607d607d607d607d607d607d417d217d207d017d007d007d007d007cc27c827c617c227c207c207c017c007c007ba37ba07ba07b817b617b607b607a687a2279e279a2796278e478a278817861786078607860786078227820782078207820782078207820782078207820780177e177e077e077e077e077e077e077e077c177c077c077c077c077c077c077c077c077a177a077a07781778077807742774077407740774077217701770076e176c176c076a17662764176407640764076407621762076017600760075a375a07524752075207520752075207520752074e27483746173e473e073e073e073e073e073c173a173a073a073817361736073607322730172e172e072e072e072e072c172a172a072a072a0728172617241722171a471627122710170466fc46fa16f626f416ee36ec16e256e206e206e206da46d436d026c656c416c406c216c206c016bc26bc06ba16b816b806b806b616b606b416ae36ae06ae06ae06a83694a68e368c167e7664d66406621662066206601660066006600660065c265636522652065016446644064216420640163c263826380638062c662c062a16281624262026184616161606160616061606141610260a36043604060405fe35f835f425f025e845de55d835d425ca55c815c615ba65b245aa45a0559845980580c56ab55c753d053c053a1538152c65225522051e251e0514550e3506450034f844f044ea34d2c4ce24ca24c434ba54b624b604b224b0149ca490648a3484347c44744460a446d43a643a04324428541c641a1406a3fa63f433e293e013dc23d823c693be43a4d394838a5386237e43783378036c636c035c835c0354435403486348033e532aa31c7316330492e8e2e232d852ce52a932a0429c229a128892861270b2700258c2542246724222347230221ab206a1eae1dc71d631c491ba51a89194a1677141311f110c90e160d080a1807b3064b0377024900310001 0x724d43926f1ca350e5288724de394701c9350e429470cd4386721c7390e3a88714e0388721c6378e3288714d4388a21c2348e08d86f8d237a691bc348dd9a46e86c3866a1c3390df1bc6cc8a364451bd364de1bc709aa3766c9c1514dd0f26d074380d51bf350df274700e637cd51bd510dda7c6fce037d025bc4fcdda7e6f605378d29bb514dc9a96e875370379b9510dc27e6dcda36e751b6390da9ca6d07936f025b6510daa7e6d13f366691b2348d88d86cd4a360371b3812d78dc6c941b623a9ae1b8d80e86c19fb5e6f9ae364d69a46b53a34ad55a33acd11ca684e43566f9aa378b21166b075356a51a8350d528858c8b3526d1a71b8d49c06986e348d55a8384cc9b25888b34e401a61e8d2aa0690da7249c592362d1a946554472c9f5a2528d0a8864d4432472188348c3a7c584902c0451a0828d04d46746e3383719f1b8cf900678d53344619b1d0ceb546714a3367519a390cca7465ce6330a5194390cb9bc65550326a518d4ecc91d45ccd932d08196b40cac206566ab270519439cc9cd45c8de325051929a8c31a4614d230869183348c8b60e354431a72181348c01a4570902fe6915b240bf1a46460af189f98c37cbe9a45688b31e3d991b41c5a8862ce42f86917b348c84205e8d22f26938a4fcc51be5e0d22ee6918f9acc7356e24df3123f9761b0c6c20631aa314d2171348c6cd562da52e06918a694b79a46326b3170598a6acb71a46247b30c9d1844e8c11a86053a2e672157240ab11461daa3109d1879acb91be5548b30cd5185528c21d4605aab00a597e514bea8860d3f2f09f182384b89b25508b2d4379819aabe28a5c0de2f6a2980816bfa835e13f2de6c953214a91085a46f2fd02d7d814be34b5ed9faf4a3d79516bc28a5dd39aea6cd6e364a890a5d8752d037950240b30e85d5a52ca3a173840b8a745d0e62e7355704e8b934a5c605ae0d296f514b727e5b4e1ad83796d4e8b61b45ad502d46d16b9aab39b45aa05ad2a29684fcb39ca5987f2ca3c966368b29b45914a2c66f163518b11b45854b2c0a51574e4a81b25593e2c2a8160528af8dc5553e6bc3d15e1b8b0cd55826a2ba3715f814af27f574852b8d815a6a8aa1a45726aaa66915b69ea91a456a6b2a2691591ecac0f4d5db02aea81544e8a81e05386e2af355566a8a68dc555a529837154816a9a8a549442a29f94b1b8a84d553c6e29d02f4d515a627e534852983f94b1d17ba7dbd1389ee6f4f4363a5273528d99ac6acbf34e7aa7e3513b17c9c8f437c5e9b2bd939a926cd48356a39a74f5b0a8cd553a692a2a955114a632a252c3c48d1ca45ce42866f942378461224f210e30d554351ca128c3cd3f1789c941382a01b54fcda1164893e1bc9cc14cad50de29f6dd4e2959e13c4de9ba6c53882c9bc14c554be28a573d51f9e28bbc13ee769cd153ae8a1d54f4e7a7872cf037a9d9b3348d597469d3bb429c4204e60b26f0533a51f6da714e8e79b66c5399ac9c4d54de6a5b49c4da3636c271360d8a64d253067b89a89c413edde9cd3667e9aa7fbb939a630293069576a7dbad38a68cff124fe99a734ca70263081306c097aa0c45a55d8cfb1051575a7e4bd9fa5c9fd2d4e695c214314b216a512c51c7327e2e13920675903394869c8374df14c6c88a24095da1395441b29f0d83785ba7c2e4d81124812a6a8852883913f2527208824494a984a0e016c9c12736093a80491aba46d552669690b494814ba4aa2d1e5137527321c8b10c45124b4491da048a0a242d511d52974a7d48a0b242d5ae74e2905a247daa23ca511f6ad7433e4794b5ce9f91d6968e28b46d3990a429158428735543151234a38e34fc5a27240cf12067290d390421224520aa32d3d1869685a9645d471c49f8b34e4849d9458e79b66f8a2364419163f86f22b68514b4070a883713e1b4720d837889ce044a10222a81103c05927c295385426f10f368501b043ad15c1028e051458a7c2d4d81044890d348864d742e6b214a34dc4fc52a72418ec9b26f8a1364409163f06f2133510884083b604194a20a750fb1b882aa4410e01f43a1039ae6fa7e2c139204704d837c809b5280d9100459001bc7c8e82bd381fe6c0ff5007c0e83fa6b1faa58fc3ac6f1be2b8d91f6468fa22c7c8fe3e0791ef080f66c07aaa03d0f01e3088f0840732a238d4b1c4a50f35146fa8830d3b1ba788db3a8791ce360e413a6c8f19ae784d53a5a79caa58e151461276368e51386c8ef9c2774e03b6101d8a80eb3c14d9bc260d81d5688e98447429439cea1c0a5a9a3784b1b039a6b9cb058e451e6fa8a364e51366c8e39ae714d63860b1c0d2cdf52c6e1d6268d91bc3a8dd9ae6e28a360e51306c8db9ac6d4163654b1b0758963646b8de35a101aad82d45406a1e02b4d21a5084d16c467b56339aa1a6d28c969161a7e30cdf1586907d244695a1335ab18cd20c567961288308e4156690cc6ac6233c2a8d21a335cd069e64b4a3159f5829f8c137c549a41f08b0f6450cf9ae674d63360b99902ccb6b665357325ab190cfcc467d6027e300df1506907a22c638f631a0b18ad58c469461cd730a0b182d58c06944c9a42fe1057cd80be54056a742f4f0175086b86c55a356acdaa578d2ab06905c2a22d14b166a50bc514582882b13a14c788a23a85d9ce280e413a6f8792444a0de2ead09569d09c3904c1bc2a93a12c6f0b93485c4d72ddab564d28b05145b275284e51366f87822c490de2d4d216935cb39ac593562c5a5160a58af4ea529d6268df0ee458ae1d4488de2b60795902cab6965533f2a5451509f8a7396519bf278d99326c876214480de29da011e3a0a69af52b4a295451407289837c3a9162906f146d008e1d0514d6a85ab142a58a03ac4b1be1d08b13e3789e680468e82766b93905a9b6ad4d34a26d4b134a28994e84c1d625ce792c728951bc4a4d7a49ab522d289352c491d6244e51206d08f22c4710a2347f514a568451741a89a3141d169fe804fa451d5210e59067248c386459bf200de8fa6ac7934e454d5225aa902a28784e4441cf200e50ea6c8879ac434d42154410935c839ac4134b2054b0ee9c8803ac3a1b21fc6f0fc3707d9ae3e3561edaa0f4d28763483ccd79e1ab4eed287852c3ba8a1d93a0ea75874394398dc1c9aa8e2d527052b37a948ed398e07546f3a81d9b30acd584669c6b6ae3535519da58ccd246e67e31b3d9694bc96a2e4a51336a839b13fc809f63a4e62d1d712ce58947246d386361bf100de8746cc2a356111a70488b0d735c6a9aa32c0a1a5a58c6d2a5952f2828f92545c729f6684e717a71164eb8a073c493961c9bd1a0d985e6c429356109a719e6b8cd3586582c3235718dab4baa6e5852f2428b98939c5a9c45d3b62c1d7120e58c46cc2d362141ab080d38c3054608282fb55179aa0bacfc5c52a2da9491d3fc709cc5a9ae2cc17162058aed5e4e69f2334b8dd9f888a2c435141a27f0cd3f03e9cc1e4e42b1cf154e58807285437e179be14cdb8a46cc18364089161466b0a0d5c4f6922729713544898a22364e60811612e6b8953584982e2440b11dad88cd5c456971ab3f1114b886a58324fe18a7e075398389c8423b6209d7100eb07e6fc2d37c1f1b70f4d982c6c80f22c1e0de0ee6d87535c3982c1c35b0ddab86cd3c356961a2970cd4b064a2c315141227606d3986075c2f3ac171cb0b4e50586cc1436415cdb0aa6b85305c2881613b56099a504acfa244fc121be068d201c458239b6114d70860b84102e1f6af0f356875a5c38d2a1b67e0fa970794b03aa2c1c5140da7f0693a03275c183ac0b9cb058e502a6fc1437c0691604c6f02502e115170828383d3f82272c10386079bf038d581a69c0c81e05c0b029a5812cfe0851f03a8b81941c0a9fe044e6041cf01ce580c70c0537e021b300cd580469c012140007f 16 5 11 9 1 5
def s49Data : (Nat → Nat × Nat) := fun i => decodeNode 9 20 0x381bf351bc529ad5119b511983519851195391836a97b515773997438172813718156f6956f5156f1d56f5116e4fd6d81368511684fd684fd6681354507531d55267f4c37d4c3654c4e9481d545529445114338141385402013f1e93f5413e3693d5292d5291b511189a90920101354fe6a8fc528fc3a8fc390fc4e8f4528f3378f3b40ea9aae639ce39a8e29a8dbb40ce840cc9acc86acc89aac39acc182cc16acc11ecc14e8b39acb26a8ae528ae3a8ae4fcad384ad9aaac816aa506aa816a9814a9696a967ea951ea9516a9514a94e6a91d4a96949f3989e9aa9d6949b8169a6949a5149a4fc9a4e898368969aa9481691514914fc91394913688f3688e5288d5188c3688c9aa829a8828147f4fe7f2147f9aa7d69e7c9ac7b1ec7b1e87b9aa796a879694788167751477510774fc779aa761b87581674214741fc741d07436672366703567034e706aa6e52a6e5286e51c6d5186d3826d36a6d3686d1bc6d39e6b3966bb426939e679ac669aa669a86667e614fe6167e5f4e65f9c05e8405e6c05e67e5c4fe5c4e65c51c5bb425a6a8575305638056500536965251652b4451b405182c506ac50b444f6ac4e52c4e6964d5164d4e64d51c4c69e4b6964b51c4b39e4bb424ab404a9c04884048540483c04836847b4446348459ae449ac4451a449a843840436c0435284354842380429ae413824136a411bc415003e9ac3d52c3d3ac3d2343d22c3d1fc3d1e43d8403c6c03c5403c3c03c5143b39c3b9ae3a9aa3a9c2399c03984039540393c039b443784437528373a8379ae3482c3451e349ae329ac3282c326963252c321d4329ae30514309ac2e82c2e52c2e3ac2e1bc2e8402c6c02c3c02c6942bb422a9ae2869e289ae279ac2782e27816276b6276ae276ac2767e271ec2782c266ac26694269ae2582c256ac256942584024540243c0245142339c23b4222348209ae1f6ac1f4ea1f3481e9ae1d9ac1d6ac1d6941d52c1d4ea1d1d41d81e1b8161b6961b67e1b5141b4fc1b6801a9ae19514191bc19680189ac1752c173ac171bc17680169ae1582c1552c15514154e8153ac1539e15394151bc159ae1452c143ac14394143681422c14214141fc143861337e139aa126aa1239e129ac119a811510119ae109ac106961052c103ac101bc101b8109ae0f6ac0f6a80f6940f9ae0e52c0e5140e4e80e3ac0e3940e1b80e6aa0d6a80d3aa0d3a80d67e0c3860c37e0c9ae0b9aa0b6960b3660b9ae0a9ac0a82c0a6ae0a6ac0a3660a82a09828096aa096a80967e0952a09528099ae0882e08816086ae0839e083960837e0836e08366089ac076ae076920752e0751207510079ae069ac0682e06816066b6066ae066960652e0652c063b6063ae063ac0637e0636e06366061bc069b6059ae0582c056b6056ae0569e056960552e0552c0551605514053ae053ac053960539405366059b6049ae0482e04816046ac046940467c0437c049b6039ae0382e038160352e0352c0351603514034fe034e8033ae033ac03396033940337e0337c031bc0381602396023860237e023560234e0281e01816016960167e0139e01396013860137e01366013560134e01214010fe00 i
def s49Tags := dagTraceTags s49Mask 52 (dagTagBases s49StockWords 0xfdfefffffe79ff3d3f32e63e7d8eed1dd5fd9e627496aa9cb9e44699a5b78dee099773e5b3573bfc2387560f2ff 0x5d8cba9eec51fe256d52c2366dc6f91545dd9a43b696aa14a9e0a5b32ff385ac099772e5b31633fc2387570f2fe 52) 23 s49Data
def s49States := dagTrace s49Mask s49StockWords 23 s49Data
def s49Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s49Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s49MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0]), s49Move0Map, s49Move0Inverse)]
def s49Moves := dagMoves s49MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Autos : DagMovesOK s49Mask s49Goal 128 s49Moves := dagMovesOfCheck (by decide +kernel)
def s49Check := dagCheckNode s49Mask s49Goal s49Chart (dagKnownCloses s49Goal s49Cuts) 459 s49States s49Moves s49Links s49Sample s49Tags
def s49RootAt (token : Nat) : Bool :=
  let s := rootState s49StockWords 23 token
  !dagAllowedRoot s49Witnesses s.2.1 || dagLocal s49Mask s49Goal s49Chart (dagKnownCloses s49Goal s49Cuts) s ||
  dagRef 459 s49States s49Moves s49Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49RootBlock0 : treeBlock 0 16 s49RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49RootBlock16 : treeBlock 16 16 s49RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49RootBlock32 : treeBlock 32 16 s49RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49RootBlock48 : treeBlock 48 16 s49RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49RootBlock64 : treeBlock 64 16 s49RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49RootBlock80 : treeBlock 80 16 s49RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49RootBlock96 : treeBlock 96 16 s49RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49RootBlock112 : treeBlock 112 16 s49RootAt = true := by decide +kernel
theorem s49Roots : dagCheckRoots s49Mask s49Goal s49Chart (dagKnownCloses s49Goal s49Cuts) s49Witnesses (dagRef 459 s49States s49Moves s49Links 0) s49StockWords 23 = true := (@treeBlock_merge 0 64 64 s49RootAt (@treeBlock_merge 0 32 32 s49RootAt (@treeBlock_merge 0 16 16 s49RootAt s49RootBlock0 s49RootBlock16) (@treeBlock_merge 32 16 16 s49RootAt s49RootBlock32 s49RootBlock48)) (@treeBlock_merge 64 32 32 s49RootAt (@treeBlock_merge 64 16 16 s49RootAt s49RootBlock64 s49RootBlock80) (@treeBlock_merge 96 16 16 s49RootAt s49RootBlock96 s49RootBlock112)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block0 : treeBlock 0 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block8 : treeBlock 8 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block16 : treeBlock 16 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block24 : treeBlock 24 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block32 : treeBlock 32 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block40 : treeBlock 40 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block48 : treeBlock 48 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block56 : treeBlock 56 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block64 : treeBlock 64 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block72 : treeBlock 72 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block80 : treeBlock 80 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block88 : treeBlock 88 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block96 : treeBlock 96 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block104 : treeBlock 104 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block112 : treeBlock 112 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block120 : treeBlock 120 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block128 : treeBlock 128 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block136 : treeBlock 136 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block144 : treeBlock 144 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block152 : treeBlock 152 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block160 : treeBlock 160 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block168 : treeBlock 168 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block176 : treeBlock 176 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block184 : treeBlock 184 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block192 : treeBlock 192 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block200 : treeBlock 200 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block208 : treeBlock 208 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block216 : treeBlock 216 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block224 : treeBlock 224 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block232 : treeBlock 232 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block240 : treeBlock 240 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block248 : treeBlock 248 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block256 : treeBlock 256 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block264 : treeBlock 264 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block272 : treeBlock 272 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block280 : treeBlock 280 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block288 : treeBlock 288 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block296 : treeBlock 296 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block304 : treeBlock 304 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block312 : treeBlock 312 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block320 : treeBlock 320 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block328 : treeBlock 328 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block336 : treeBlock 336 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block344 : treeBlock 344 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block352 : treeBlock 352 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block360 : treeBlock 360 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block368 : treeBlock 368 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block376 : treeBlock 376 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block384 : treeBlock 384 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block392 : treeBlock 392 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block400 : treeBlock 400 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block408 : treeBlock 408 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block416 : treeBlock 416 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block424 : treeBlock 424 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block432 : treeBlock 432 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block440 : treeBlock 440 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block448 : treeBlock 448 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block456 : treeBlock 456 3 s49Check = true := by decide +kernel
theorem s49Blocks : treeBlock 0 459 s49Check = true := (@treeBlock_merge 0 232 227 s49Check (@treeBlock_merge 0 112 120 s49Check (@treeBlock_merge 0 56 56 s49Check (@treeBlock_merge 0 24 32 s49Check (@treeBlock_merge 0 8 16 s49Check s49Block0 (@treeBlock_merge 8 8 8 s49Check s49Block8 s49Block16)) (@treeBlock_merge 24 16 16 s49Check (@treeBlock_merge 24 8 8 s49Check s49Block24 s49Block32) (@treeBlock_merge 40 8 8 s49Check s49Block40 s49Block48))) (@treeBlock_merge 56 24 32 s49Check (@treeBlock_merge 56 8 16 s49Check s49Block56 (@treeBlock_merge 64 8 8 s49Check s49Block64 s49Block72)) (@treeBlock_merge 80 16 16 s49Check (@treeBlock_merge 80 8 8 s49Check s49Block80 s49Block88) (@treeBlock_merge 96 8 8 s49Check s49Block96 s49Block104)))) (@treeBlock_merge 112 56 64 s49Check (@treeBlock_merge 112 24 32 s49Check (@treeBlock_merge 112 8 16 s49Check s49Block112 (@treeBlock_merge 120 8 8 s49Check s49Block120 s49Block128)) (@treeBlock_merge 136 16 16 s49Check (@treeBlock_merge 136 8 8 s49Check s49Block136 s49Block144) (@treeBlock_merge 152 8 8 s49Check s49Block152 s49Block160))) (@treeBlock_merge 168 32 32 s49Check (@treeBlock_merge 168 16 16 s49Check (@treeBlock_merge 168 8 8 s49Check s49Block168 s49Block176) (@treeBlock_merge 184 8 8 s49Check s49Block184 s49Block192)) (@treeBlock_merge 200 16 16 s49Check (@treeBlock_merge 200 8 8 s49Check s49Block200 s49Block208) (@treeBlock_merge 216 8 8 s49Check s49Block216 s49Block224))))) (@treeBlock_merge 232 112 115 s49Check (@treeBlock_merge 232 56 56 s49Check (@treeBlock_merge 232 24 32 s49Check (@treeBlock_merge 232 8 16 s49Check s49Block232 (@treeBlock_merge 240 8 8 s49Check s49Block240 s49Block248)) (@treeBlock_merge 256 16 16 s49Check (@treeBlock_merge 256 8 8 s49Check s49Block256 s49Block264) (@treeBlock_merge 272 8 8 s49Check s49Block272 s49Block280))) (@treeBlock_merge 288 24 32 s49Check (@treeBlock_merge 288 8 16 s49Check s49Block288 (@treeBlock_merge 296 8 8 s49Check s49Block296 s49Block304)) (@treeBlock_merge 312 16 16 s49Check (@treeBlock_merge 312 8 8 s49Check s49Block312 s49Block320) (@treeBlock_merge 328 8 8 s49Check s49Block328 s49Block336)))) (@treeBlock_merge 344 56 59 s49Check (@treeBlock_merge 344 24 32 s49Check (@treeBlock_merge 344 8 16 s49Check s49Block344 (@treeBlock_merge 352 8 8 s49Check s49Block352 s49Block360)) (@treeBlock_merge 368 16 16 s49Check (@treeBlock_merge 368 8 8 s49Check s49Block368 s49Block376) (@treeBlock_merge 384 8 8 s49Check s49Block384 s49Block392))) (@treeBlock_merge 400 32 27 s49Check (@treeBlock_merge 400 16 16 s49Check (@treeBlock_merge 400 8 8 s49Check s49Block400 s49Block408) (@treeBlock_merge 416 8 8 s49Check s49Block416 s49Block424)) (@treeBlock_merge 432 16 11 s49Check (@treeBlock_merge 432 8 8 s49Check s49Block432 s49Block440) (@treeBlock_merge 448 8 3 s49Check s49Block448 s49Block456))))))
theorem s49Known : Known s49Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s10Stock) s23Stock) s13Stock) s41Stock) s21Stock) s6Stock) s25Stock) s24Stock) s8Stock) s9Stock) s34Stock) s35Stock) s29Stock) s38Stock) s48Stock) s47Stock) s46Stock) s44Stock) s45Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : CapLower s49Mask s49StockWords s49Goal 23 := by
  apply dagCapLower _ _ _ _ s49Autos _ _ _ s49Known _ s49Roots s49Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s49StockWords; decide +kernel
  · decide +kernel
  · simp only [s49Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [1, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [14, 4]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [16, 10]⟩, ⟨.or, [15, 17]⟩], 18⟩
def rawVec : List (BitVec 128) := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def goalVec : BitVec 128 := 0xfffcfff8fccc0000f000000000000000
def targetFn (x : Fin 7 → Bool) : Bool := (340266789474774402225848479433816539136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hRaw : hcsCheckPow (fun r => (rawVec.map fun v => v.getLsbD r) == List.ofFn fun j : Fin 7 => r.testBit j.val) 7 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hGoal : hcsCheckPow (fun r => goalVec.getLsbD r == targetFn (fun j : Fin 7 => r.testBit j.val)) 7 0 = true := by decide +kernel

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 targetFn 12 := by
  have hFan : PEqualNP.MetaComplexity.FanInTwo witness := by simp [witness, PEqualNP.MetaComplexity.FanInTwo]
  exact ⟨witness, hFan, by decide, hcsUpper (n := 7) rawVec goalVec targetFn witness hFan hRaw hGoal (by decide +kernel)⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 targetFn t → 12 ≤ t := by
  intro t h
  have root : CapLower (fullMask 128) (rawVec.map BitVec.toNat) goalVec.toNat 23 :=
    capLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s49Stock
  exact hcsLower (n := 7) rawVec goalVec 12 23 targetFn hRaw hGoal (by decide) (by decide) root t h
end PEqualNP.Outside.V_meta_103973__k12_aux

open PEqualNP.Outside.V_meta_103973__k12_aux in
theorem PEqualNP.Outside.V_meta_103973__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789474774402225848479433816539136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789474774402225848479433816539136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨upper, lower⟩
