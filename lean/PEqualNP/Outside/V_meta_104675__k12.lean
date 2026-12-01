import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104675__k12_aux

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

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x99999999999999999999999999999999, 0), (0x22222222222222222222222222222222, 1)], [(0x44444444444444444444444444444444, 1)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5, 0), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0x50505050505050505050505050505050, 3)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xaa55aa55aa55aa55aa55aa55aa55aa55, 0), (0xaa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0x55005500550055005500550055005500, 7)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xaaaa5555aaaa5555aaaa5555aaaa5555, 0), (0xaaaa0000aaaa0000aaaa0000aaaa, 15)], [(0x55550000555500005555000055550000, 15)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x30303030303030303030303030303030, 2)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcc33cc33cc33cc33cc33cc33cc33cc33, 0), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x33003300330033003300330033003300, 6)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcccc3333cccc3333cccc3333cccc3333, 0), (0xcccc0000cccc0000cccc0000cccc, 14)], [(0x33330000333300003333000033330000, 14)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcccccccc33333333cccccccc33333333, 0), (0xcccccccc00000000cccccccc, 30)], [(0x33333333000000003333333300000000, 30)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcccccccccccccccc3333333333333333, 0), (0xcccccccccccccccc, 62)], [(0x33333333333333330000000000000000, 62)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf00ff00ff00ff00ff00ff00ff00ff00f, 0), (0xf000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f00, 4)])
def moveStage10 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f00f0ff0f00f0ff0f00f0ff0f00f0f, 0), (0xf0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f0000, 12)])
def moveStage11 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0f, 0), (0xf0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f000000000f0f0f0f00000000, 28)])
def moveStage12 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f, 0), (0xf0f0f0f0f0f0f0f0, 60)], [(0xf0f0f0f0f0f0f0f0000000000000000, 60)])
def moveStage13 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff0000ffff0000ffff0000ffff0000ff, 0), (0xff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff0000, 8)])
def moveStage14 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffff0000000000000000ffffffff, 0), (0xffffffff00000000, 32)], [(0xffffffff0000000000000000, 32)])
def moveStage15 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x55555555555555555555555555555555, 1)], [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 1)])
def moveStage16 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x33333333333333333333333333333333, 2)], [(0xcccccccccccccccccccccccccccccccc, 2)])
def moveStage17 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4)], [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 4)])
def moveStage18 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff00ff00ff00ff00ff00ff00ff, 8)], [(0xff00ff00ff00ff00ff00ff00ff00ff00, 8)])
def moveStage19 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff0000ffff0000ffff0000ffff, 16)], [(0xffff0000ffff0000ffff0000ffff0000, 16)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6, moveStage7, moveStage8, moveStage9, moveStage10, moveStage11, moveStage12, moveStage13, moveStage14, moveStage15, moveStage16, moveStage17, moveStage18, moveStage19]
def sBase : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def sGoal : Nat := 0xfffefcfcffc00000ff00000000000000
def s0Mask : Nat := 0x550000005500000000000000000000
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [1, 2, 5]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 8, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[86, 114, 116, 118, 86, 86, 86, 86, 86, 86, 86, 86, 82, 84, 112, 80, 82, 82, 82, 82, 82, 82, 82, 82], rfl⟩
def s0Sample : (Nat × Nat) := (0xa5caa74a55b874a95b872, 6)
def s0Witnesses := unpackWitnesses s0StockWords [11092, 27474, 47442]
def s0Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x40e1 0xba06d4208007 5 2 9 1 2 2
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x22e i
def s0Tags := dagTraceTags s0Mask 6 (dagTagBases s0StockWords 0x357ab 0x54a8 6) 8 s0Data
def s0States := dagTrace s0Mask s0StockWords 8 s0Data
def s0Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s0Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s0Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 5, 2, 3, 4, 1, 6] 0 i.val)
def s0Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 5, 2, 3, 4, 1, 6] 0 i.val)
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [4]), s0Move0Map, s0Move0Inverse), ((moveSchedule moveStages [7]), s0Move1Map, s0Move1Inverse)]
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
def s1Mask : Nat := 0x2020000020200000202000002020000
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [3, 5, 6]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 8, s1Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : CapLower s1Mask s1StockWords s1Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 10, 12, 11, 15, 19]) s0Stock (by decide +kernel)
def s2Mask : Nat := 0x4040000040400000404000004040000
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [3, 5, 6]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 8, s2Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : CapLower s2Mask s2StockWords s2Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 10, 12, 11, 18, 19]) s0Stock (by decide +kernel)
def s3Mask : Nat := 0x8080000080800000808000008080000
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [3, 5, 6]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 8, s3Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : CapLower s3Mask s3StockWords s3Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 10, 12, 11, 15, 18, 19]) s0Stock (by decide +kernel)
def s4Mask : Nat := 0x10100000101000001010000010100000
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [3, 5, 6]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 8, s4Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : CapLower s4Mask s4StockWords s4Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 10, 12, 11]) s0Stock (by decide +kernel)
def s5Mask : Nat := 0x20200000202000002020000020200000
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [3, 5, 6]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 8, s5Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : CapLower s5Mask s5StockWords s5Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 10, 12, 11, 15]) s0Stock (by decide +kernel)
def s6Mask : Nat := 0x4000400040004000400040004000400
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [4, 5, 6]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 8, s6Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : CapLower s6Mask s6StockWords s6Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 10, 8, 4, 11, 18, 19]) s0Stock (by decide +kernel)
def s7Mask : Nat := 0x8000800080008000800080008000800
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [4, 5, 6]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 8, s7Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : CapLower s7Mask s7StockWords s7Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 10, 8, 4, 11, 15, 18, 19]) s0Stock (by decide +kernel)
def s8Mask : Nat := 0x10001000100010001000100010001000
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [4, 5, 6]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 8, s8Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : CapLower s8Mask s8StockWords s8Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 10, 8, 4, 11]) s0Stock (by decide +kernel)
def s9Mask : Nat := 0x20002000200020002000200020002000
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [4, 5, 6]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 8, s9Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : CapLower s9Mask s9StockWords s9Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 10, 8, 4, 11, 15]) s0Stock (by decide +kernel)
def s10Mask : Nat := 0x40004000400040004000400040004000
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [4, 5, 6]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 8, s10Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : CapLower s10Mask s10StockWords s10Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 10, 8, 4, 11, 18]) s0Stock (by decide +kernel)
def s11Mask : Nat := 0x550000005500000055000000550000
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [1, 2, 5, 6]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 10, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [11092, 27474, 47442, 60182]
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
def s12Mask : Nat := 0x2020202020202020202020202020202
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [3, 4, 5, 6]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 10, s12Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : CapLower s12Mask s12StockWords s12Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 10, 12, 11, 15, 19]) s11Stock (by decide +kernel)
def s13Mask : Nat := 0x4040404040404040404040404040404
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [3, 4, 5, 6]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 10, s13Goal)
def s13Witnesses := unpackWitnesses s13StockWords [7474, 23850, 40218, 60698]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : CapLower s13Mask s13StockWords s13Goal 10 := by
  apply essentialLift (witnesses := s13Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s2Stock
  · decide +kernel
def s14Mask : Nat := 0x8080808080808080808080808080808
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [3, 4, 5, 6]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 10, s14Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : CapLower s14Mask s14StockWords s14Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [15]) s13Stock (by decide +kernel)
def s15Mask : Nat := 0x10101010101010101010101010101010
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [3, 4, 5, 6]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 10, s15Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : CapLower s15Mask s15StockWords s15Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [16, 17]) s13Stock (by decide +kernel)
def s16Mask : Nat := 0x20202020202020202020202020202020
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [3, 4, 5, 6]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 10, s16Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : CapLower s16Mask s16StockWords s16Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [15, 16, 17]) s13Stock (by decide +kernel)
def s17Mask : Nat := 0x550055005500550000000000000000
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [1, 2, 4, 5]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 10, s17Goal)
def s17Witnesses := unpackWitnesses s17StockWords [11092, 27474, 43846, 61762]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : CapLower s17Mask s17StockWords s17Goal 10 := by
  apply essentialLift (witnesses := s17Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s18Mask : Nat := 0x3030000030300000303000003030000
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 3, 5, 6]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 10, s18Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : CapLower s18Mask s18StockWords s18Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [3, 0, 9, 11, 8, 4]) s17Stock (by decide +kernel)
def s19Mask : Nat := 0x5050000050500000505000005050000
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [1, 3, 5, 6]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 10, s19Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : CapLower s19Mask s19StockWords s19Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 9, 11, 8, 4]) s17Stock (by decide +kernel)
def s20Mask : Nat := 0x11110000111100001111000011110000
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [2, 3, 5, 6]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 10, s20Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : CapLower s20Mask s20StockWords s20Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 10, 7, 12]) s17Stock (by decide +kernel)
def s21Mask : Nat := 0x5000500050005000500050005000500
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [1, 4, 5, 6]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 10, s21Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : CapLower s21Mask s21StockWords s21Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 9, 12, 7]) s17Stock (by decide +kernel)
def s22Mask : Nat := 0xa000a000a000a000a000a000a000a00
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [1, 4, 5, 6]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 10, s22Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : CapLower s22Mask s22StockWords s22Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 9, 12, 7, 15]) s17Stock (by decide +kernel)
def s23Mask : Nat := 0x11001100110011001100110011001100
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [2, 4, 5, 6]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 10, s23Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : CapLower s23Mask s23StockWords s23Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 10, 8, 11, 4]) s17Stock (by decide +kernel)
def s24Mask : Nat := 0x22002200220022002200220022002200
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [2, 4, 5, 6]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 10, s24Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : CapLower s24Mask s24StockWords s24Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 10, 8, 11, 4, 15]) s17Stock (by decide +kernel)
def s25Mask : Nat := 0x40404040404040404040404040404040
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [3, 4, 5, 6]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 10, s25Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : CapLower s25Mask s25StockWords s25Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 12, 6, 11, 18]) s17Stock (by decide +kernel)
def s26Mask : Nat := 0x80808080808080808080808080808080
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [3, 4, 5, 6]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 10, s26Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : CapLower s26Mask s26StockWords s26Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 12, 6, 11, 15, 18]) s17Stock (by decide +kernel)
def s27Mask : Nat := 0xaa00aa00aa00aa0000000000000000
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [1, 2, 4, 5]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 12, s27Goal)
def s27Cuts : List (Nat × List Nat × Nat × Nat) := []
def s27Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[87, 99, 101, 113, 103, 115, 117, 119, 87, 87, 87, 87, 97, 71, 83, 85, 67, 69, 81, 65, 97, 97, 97, 97], rfl⟩
def s27Sample : (Nat × Nat) := (0x23e5ab5f0e38f9e8f1a75f0e58f5f0f1, 9)
def s27Witnesses := unpackWitnesses s27StockWords [11221, 27603, 43975, 61891]
def s27Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x8c1182304608c1182303e4744d89a0b21640a901a001 0xee6cada02cd4240879b038f07428341c300c30dc2e6c69a028d42408226d1e6cd9abd5a7c9a1c5a098eb94e7d0dfccdb88d584d4182b1427501f4c1b10130c0f08090408000f 11 5 10 4 2 5
def s27Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0x1e1c1cc6e49b11a880853699b0856427209903c8124082078 i
def s27Tags := dagTraceTags s27Mask 9 (dagTagBases s27StockWords 0xbaa6f5cea 0x22a63452a 9) 12 s27Data
def s27States := dagTrace s27Mask s27StockWords 12 s27Data
def s27Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 3, 2, 5, 6] 0 i.val)
def s27Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 3, 2, 5, 6] 0 i.val)
def s27Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s27Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s27Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 4, 2, 3, 1, 5, 6] 0 i.val)
def s27Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 4, 2, 3, 1, 5, 6] 0 i.val)
def s27MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [10]), s27Move0Map, s27Move0Inverse), ((moveSchedule moveStages [4]), s27Move1Map, s27Move1Inverse), ((moveSchedule moveStages [6]), s27Move2Map, s27Move2Inverse)]
def s27Moves := dagMoves s27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Autos : DagMovesOK s27Mask s27Goal 128 s27Moves := dagMovesOfCheck (by decide +kernel)
def s27Check := dagCheckNode s27Mask s27Goal s27Chart (dagKnownCloses s27Goal s27Cuts) 15 s27States s27Moves s27Links s27Sample s27Tags
def s27RootAt (token : Nat) : Bool :=
  let s := rootState s27StockWords 12 token
  !dagAllowedRoot s27Witnesses s.2.1 || dagLocal s27Mask s27Goal s27Chart (dagKnownCloses s27Goal s27Cuts) s ||
  dagRef 15 s27States s27Moves s27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootBlock0 : treeBlock 0 16 s27RootAt = true := by decide +kernel
theorem s27Roots : dagCheckRoots s27Mask s27Goal s27Chart (dagKnownCloses s27Goal s27Cuts) s27Witnesses (dagRef 15 s27States s27Moves s27Links 0) s27StockWords 12 = true := s27RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block0 : treeBlock 0 15 s27Check = true := by decide +kernel
theorem s27Blocks : treeBlock 0 15 s27Check = true := s27Block0
theorem s27Known : Known s27Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : CapLower s27Mask s27StockWords s27Goal 12 := by
  apply dagCapLower _ _ _ _ s27Autos _ _ _ s27Known _ s27Roots s27Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s27StockWords; decide +kernel
  · decide +kernel
  · simp only [s27Cuts, List.not_mem_nil]
    intro b h
    exact False.elim h
def s28Mask : Nat := 0xa0a0a0a0a0a0a0a0000000000000000
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [1, 3, 4, 5]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 8, s28Goal)
def s28Cuts : List (Nat × List Nat × Nat × Nat) := []
def s28Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[89, 99, 91, 107, 113, 115, 121, 123, 89, 89, 89, 89, 83, 105, 75, 81, 97, 67, 73, 65, 83, 83, 83, 83], rfl⟩
def s28Sample : (Nat × Nat) := (0x97ae8f1976f0f1d3ae8d9, 6)
def s28Witnesses := unpackWitnesses s28StockWords [12769, 27857, 44233, 61891]
def s28Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0xf 2 1 4 1 1 1
def s28Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s28Tags := dagTraceTags s28Mask 6 (dagTagBases s28StockWords 0xd9daea 0x191aa8 6) 8 s28Data
def s28States := dagTrace s28Mask s28StockWords 8 s28Data
def s28MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s28Moves := dagMoves s28MoveCert
theorem s28Autos : DagMovesOK s28Mask s28Goal 128 s28Moves := dagMovesOfCheck (by decide +kernel)
def s28Check := dagCheckNode s28Mask s28Goal s28Chart (dagKnownCloses s28Goal s28Cuts) 1 s28States s28Moves s28Links s28Sample s28Tags
def s28RootAt (token : Nat) : Bool :=
  let s := rootState s28StockWords 8 token
  !dagAllowedRoot s28Witnesses s.2.1 || dagLocal s28Mask s28Goal s28Chart (dagKnownCloses s28Goal s28Cuts) s ||
  dagRef 1 s28States s28Moves s28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28RootBlock0 : treeBlock 0 16 s28RootAt = true := by decide +kernel
theorem s28Roots : dagCheckRoots s28Mask s28Goal s28Chart (dagKnownCloses s28Goal s28Cuts) s28Witnesses (dagRef 1 s28States s28Moves s28Links 0) s28StockWords 8 = true := s28RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block0 : treeBlock 0 1 s28Check = true := by decide +kernel
theorem s28Blocks : treeBlock 0 1 s28Check = true := s28Block0
theorem s28Known : Known s28Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : CapLower s28Mask s28StockWords s28Goal 8 := by
  apply dagCapLower _ _ _ _ s28Autos _ _ _ s28Known _ s28Roots s28Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s28StockWords; decide +kernel
  · decide +kernel
  · simp only [s28Cuts, List.not_mem_nil]
    intro b h
    exact False.elim h
def s29Mask : Nat := 0xa0a0a0a000000000a0a0a0a00000000
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [1, 3, 4, 6]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 8, s29Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : CapLower s29Mask s29StockWords s29Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [14]) s28Stock (by decide +kernel)
def s30Mask : Nat := 0x22222222000000002222222200000000
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [2, 3, 4, 6]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 8, s30Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : CapLower s30Mask s30StockWords s30Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [4, 14]) s28Stock (by decide +kernel)
def s31Mask : Nat := 0xff000000ff00000000000000000000
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 1, 2, 5]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 10, s31Goal)
def s31Witnesses := unpackWitnesses s31StockWords [14576, 27476, 43858, 63697]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : CapLower s31Mask s31StockWords s31Goal 10 := by
  apply essentialLift (witnesses := s31Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s32Mask : Nat := 0x50500000505000005050000050500000
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [1, 3, 5, 6]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 10, s32Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : CapLower s32Mask s32StockWords s32Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 0, 10, 12, 11]) s31Stock (by decide +kernel)
def s33Mask : Nat := 0xa0a00000a0a00000a0a00000a0a00000
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [1, 3, 5, 6]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 10, s33Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : CapLower s33Mask s33StockWords s33Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 0, 10, 12, 11, 18]) s31Stock (by decide +kernel)
def s34Mask : Nat := 0x44440000444400004444000044440000
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [2, 3, 5, 6]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 10, s34Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : CapLower s34Mask s34StockWords s34Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 6, 1, 4, 12, 11]) s31Stock (by decide +kernel)
def s35Mask : Nat := 0x88880000888800008888000088880000
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [2, 3, 5, 6]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 10, s35Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : CapLower s35Mask s35StockWords s35Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 6, 1, 4, 12, 11, 18]) s31Stock (by decide +kernel)
def s36Mask : Nat := 0x55550000555500000000000000000000
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [1, 2, 3, 5]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 10, s36Goal)
def s36Witnesses := unpackWitnesses s36StockWords [11092, 27474, 44112, 63826]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : CapLower s36Mask s36StockWords s36Goal 10 := by
  apply essentialLift (witnesses := s36Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s37Mask : Nat := 0x550055005500550055005500550055
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [1, 2, 4, 5, 6]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 12, s37Goal)
def s37Witnesses := unpackWitnesses s37StockWords [11092, 27474, 43846, 61762, 76566]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : CapLower s37Mask s37StockWords s37Goal 12 := by
  apply essentialLift (witnesses := s37Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s38Mask : Nat := 0x3030303030303030303030303030303
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [0, 3, 4, 5, 6]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 12, s38Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : CapLower s38Mask s38StockWords s38Goal 12 := dagShiftLower (width := 128) (moveSchedule moveStages [3, 0, 9, 11, 8, 4]) s37Stock (by decide +kernel)
def s39Mask : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [1, 2, 4, 5, 6]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 14, s39Goal)
def s39Witnesses := unpackWitnesses s39StockWords [11221, 27603, 43975, 61891, 76695]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : CapLower s39Mask s39StockWords s39Goal 14 := by
  apply essentialLift (witnesses := s39Witnesses) (cut := s27Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s27StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s27Stock
  · decide +kernel
def s40Mask : Nat := 0x5050505050505050505050505050505
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [1, 3, 4, 5, 6]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 12, s40Goal)
def s40Witnesses := unpackWitnesses s40StockWords [12640, 23600, 39976, 56344, 76824]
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
def s41Mask : Nat := 0x11111111111111111111111111111111
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [2, 3, 4, 5, 6]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 12, s41Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : CapLower s41Mask s41StockWords s41Goal 12 := dagShiftLower (width := 128) (moveSchedule moveStages [4]) s40Stock (by decide +kernel)
def s42Mask : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [1, 3, 4, 5, 6]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 14, s42Goal)
def s42Cuts : List (Nat × List Nat × Nat × Nat) := [s12Fact, s22Fact, s1Fact, s14Fact, s28Fact, s29Fact]
def s42Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[99, 57, 89, 59, 91, 107, 113, 115, 121, 123, 99, 99, 105, 51, 83, 25, 27, 43, 49, 75, 81, 97, 35, 41], rfl⟩
def s42Sample : (Nat × Nat) := (0xc38ccb993669db97af0f1478e8f156eccd9d3ad8b9, 12)
def s42Witnesses := unpackWitnesses s42StockWords [12769, 23729, 40105, 56473, 76953]
def s42Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xa0a0a0919090901801 0x7ce3739cce1a7359b526c36808d4102001f 8 4 10 3 1 4
def s42Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0xce2ce666d33616809a840820f8 i
def s42Tags := dagTraceTags s42Mask 12 (dagTagBases s42StockWords 0xbf6cfb75d78f9aa 0xbd286b51568e1a8 12) 14 s42Data
def s42States := dagTrace s42Mask s42StockWords 14 s42Data
def s42Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 4, 6, 5] 0 i.val)
def s42Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 4, 6, 5] 0 i.val)
def s42MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [14]), s42Move0Map, s42Move0Inverse)]
def s42Moves := dagMoves s42MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Autos : DagMovesOK s42Mask s42Goal 128 s42Moves := dagMovesOfCheck (by decide +kernel)
def s42Check := dagCheckNode s42Mask s42Goal s42Chart (dagKnownCloses s42Goal s42Cuts) 8 s42States s42Moves s42Links s42Sample s42Tags
def s42RootAt (token : Nat) : Bool :=
  let s := rootState s42StockWords 14 token
  !dagAllowedRoot s42Witnesses s.2.1 || dagLocal s42Mask s42Goal s42Chart (dagKnownCloses s42Goal s42Cuts) s ||
  dagRef 8 s42States s42Moves s42Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42RootBlock0 : treeBlock 0 32 s42RootAt = true := by decide +kernel
theorem s42Roots : dagCheckRoots s42Mask s42Goal s42Chart (dagKnownCloses s42Goal s42Cuts) s42Witnesses (dagRef 8 s42States s42Moves s42Links 0) s42StockWords 14 = true := s42RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block0 : treeBlock 0 8 s42Check = true := by decide +kernel
theorem s42Blocks : treeBlock 0 8 s42Check = true := s42Block0
theorem s42Known : Known s42Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s29Stock) s28Stock) s14Stock) s1Stock) s22Stock) s12Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : CapLower s42Mask s42StockWords s42Goal 14 := by
  apply dagCapLower _ _ _ _ s42Autos _ _ _ s42Known _ s42Roots s42Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s42StockWords; decide +kernel
  · decide +kernel
  · simp only [s42Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s43Mask : Nat := 0x22222222222222222222222222222222
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [2, 3, 4, 5, 6]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 14, s43Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : CapLower s43Mask s43StockWords s43Goal 14 := dagShiftLower (width := 128) (moveSchedule moveStages [4]) s42Stock (by decide +kernel)
def s44Mask : Nat := 0x50505050505050505050505050505050
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [1, 3, 4, 5, 6]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 14, s44Goal)
def s44Cuts : List (Nat × List Nat × Nat × Nat) := [s15Fact, s32Fact, s25Fact, s8Fact]
def s44Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[60, 62, 86, 92, 100, 94, 102, 108, 110, 116, 118, 124, 84, 54, 78, 44, 52, 70, 76, 30, 46, 28, 68, 36], rfl⟩
def s44Sample : (Nat × Nat) := (0xf3c59b1b566cfaa5c4d98e3c3972366a95963c8d59a3c, 13)
def s44Witnesses := unpackWitnesses s44StockWords [11092, 24116, 40492, 56860, 76566]
def s44Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xe0e0e0e0d1b2b0b0a1a0a0a01901 0x159c31bc59f8ace139ca3383cee69ccb36926c1b402350204001f 8 4 10 4 1 4
def s44Data : (Nat → Nat × Nat) := fun i => decodeNode 4 14 0x1bc83f23385ce473819dc67319b466c16804d4102041f0 i
def s44Tags := dagTraceTags s44Mask 13 (dagTagBases s44StockWords 0xdbad6addbf6ca69a 0x11a742dda70c9692 13) 14 s44Data
def s44States := dagTrace s44Mask s44StockWords 14 s44Data
def s44MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s44Moves := dagMoves s44MoveCert
theorem s44Autos : DagMovesOK s44Mask s44Goal 128 s44Moves := dagMovesOfCheck (by decide +kernel)
def s44Check := dagCheckNode s44Mask s44Goal s44Chart (dagKnownCloses s44Goal s44Cuts) 13 s44States s44Moves s44Links s44Sample s44Tags
def s44RootAt (token : Nat) : Bool :=
  let s := rootState s44StockWords 14 token
  !dagAllowedRoot s44Witnesses s.2.1 || dagLocal s44Mask s44Goal s44Chart (dagKnownCloses s44Goal s44Cuts) s ||
  dagRef 13 s44States s44Moves s44Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44RootBlock0 : treeBlock 0 32 s44RootAt = true := by decide +kernel
theorem s44Roots : dagCheckRoots s44Mask s44Goal s44Chart (dagKnownCloses s44Goal s44Cuts) s44Witnesses (dagRef 13 s44States s44Moves s44Links 0) s44StockWords 14 = true := s44RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block0 : treeBlock 0 13 s44Check = true := by decide +kernel
theorem s44Blocks : treeBlock 0 13 s44Check = true := s44Block0
theorem s44Known : Known s44Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s25Stock) s32Stock) s15Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : CapLower s44Mask s44StockWords s44Goal 14 := by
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
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s45Mask : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [1, 3, 4, 5, 6]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45StockWords, 14, s45Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : CapLower s45Mask s45StockWords s45Goal 14 := dagShiftLower (width := 128) (moveSchedule moveStages [15]) s44Stock (by decide +kernel)
def s46Mask : Nat := 0x44444444444444444444444444444444
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [2, 3, 4, 5, 6]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46StockWords, 14, s46Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : CapLower s46Mask s46StockWords s46Goal 14 := dagShiftLower (width := 128) (moveSchedule moveStages [4]) s44Stock (by decide +kernel)
def s47Mask : Nat := 0x88888888888888888888888888888888
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [2, 3, 4, 5, 6]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 14, s47Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : CapLower s47Mask s47StockWords s47Goal 14 := dagShiftLower (width := 128) (moveSchedule moveStages [4, 15]) s44Stock (by decide +kernel)
def s48Mask : Nat := 0xf0f00000f0f00000f0f00000f0f0000
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [0, 1, 3, 5, 6]
def s48Witnesses := unpackWitnesses s48StockWords [14576, 31088, 39984, 56344, 76824]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : CapLower s48Mask s48StockWords s48Goal 12 := by
  apply essentialLift (witnesses := s48Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s1Stock
  · decide +kernel
def s49Mask : Nat := 0x55005500550055005500550055005500
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [1, 2, 4, 5, 6]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49StockWords, 12, s49Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : CapLower s49Mask s49StockWords s49Goal 12 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 0, 13]) s48Stock (by decide +kernel)
def s50Mask : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50StockWords : List Nat := projectDAGStock s50Mask sBase [1, 2, 4, 5, 6]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50StockWords, 12, s50Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : CapLower s50Mask s50StockWords s50Goal 12 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 0, 13, 17]) s48Stock (by decide +kernel)
def s51Mask : Nat := 0xff00ff00ff00ff0000000000000000
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51StockWords : List Nat := projectDAGStock s51Mask sBase [0, 1, 2, 4, 5]
def s51Fact : (Nat × List Nat × Nat × Nat) := (s51Mask, s51StockWords, 14, s51Goal)
def s51Witnesses := unpackWitnesses s51StockWords [14576, 27476, 43858, 60230, 78146]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : CapLower s51Mask s51StockWords s51Goal 14 := by
  apply essentialLift (witnesses := s51Witnesses) (cut := s27Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s27StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s27Stock
  · decide +kernel
def s52Mask : Nat := 0xf0f0f0f0f0f0f0f0000000000000000
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52StockWords : List Nat := projectDAGStock s52Mask sBase [0, 1, 3, 4, 5]
def s52Witnesses := unpackWitnesses s52StockWords [14576, 29024, 44112, 60488, 78146]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : CapLower s52Mask s52StockWords s52Goal 10 := by
  apply essentialLift (witnesses := s52Witnesses) (cut := s28Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s28StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s28Stock
  · decide +kernel
def s53Mask : Nat := 0xf0f0f0f000000000f0f0f0f00000000
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53StockWords : List Nat := projectDAGStock s53Mask sBase [0, 1, 3, 4, 6]
def s53Fact : (Nat × List Nat × Nat × Nat) := (s53Mask, s53StockWords, 10, s53Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : CapLower s53Mask s53StockWords s53Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [14]) s52Stock (by decide +kernel)
def s54Mask : Nat := 0x33333333000000003333333300000000
abbrev s54Goal : Nat := sGoal &&& s54Mask
abbrev s54StockWords : List Nat := projectDAGStock s54Mask sBase [0, 2, 3, 4, 6]
def s54Fact : (Nat × List Nat × Nat × Nat) := (s54Mask, s54StockWords, 10, s54Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : CapLower s54Mask s54StockWords s54Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [4, 14]) s52Stock (by decide +kernel)
def s55Mask : Nat := 0x55550000555500005555000055550000
abbrev s55Goal : Nat := sGoal &&& s55Mask
abbrev s55StockWords : List Nat := projectDAGStock s55Mask sBase [1, 2, 3, 5, 6]
def s55Fact : (Nat × List Nat × Nat × Nat) := (s55Mask, s55StockWords, 16, s55Goal)
def s55Cuts : List (Nat × List Nat × Nat × Nat) := [s11Fact, s20Fact, s0Fact, s36Fact, s34Fact, s19Fact, s32Fact, s2Fact, s4Fact]
def s55Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[86, 114, 116, 56, 88, 58, 60, 62, 90, 92, 118, 94, 82, 84, 30, 54, 24, 26, 28, 112, 50, 52, 80, 48], rfl⟩
def s55Sample : (Nat × Nat) := (0x3df8b3e3d79b56e160e3ca972972e1e19722d59a3c69d295aa55b872a9d1b76a160d3a3161b3ea95b874, 24)
def s55Witnesses := unpackWitnesses s55StockWords [11092, 27474, 39984, 56344, 76566]
def s55Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xf20f20f20f20f20f20f20f20f20f20f20f20ee2ee0ee0ee0ee0ee0ee0ee0ee0ee0ee0ee0ee0ea2ea0ea0ea0ea0ea0ea0ea0ea0ea0ea0ea0ea0e81e80e80e42e40e21e20e20e20e20e20e20d66becb269ac82c7666a652c4663a63a022c030001 0x3f26c7c683ea6c7a681f3387cce1ea6c7a9b1c33dc46f110fc780dbd81c76041b33964ce17277509b2e9aab0680e8ea30351d037f2075c8111a021c4046ace1ba6c4e682b8d42e021b4046acf962754c9b309beb86aab1a0423f8e0ea2c351a03e660a993384a9b301b2b66aaa9a0403c8d8ea2a3518833600ad78091a02174045ace1626c56682a0d4280215a76b26a0c8e8540cb48185203143384e9cd326d4a9b2f9b2a6680f8f2263512027c6065180d1a0211338429b5026c3e68290d43c020eb38389b4da6c34680c8d4a2020c3382e9ccb26d2a9b0a1ab2668090f22237880d41e0c8701e1a020633916ce05273129b4426c0e6ac31a10a68220f28637a10d582350203206078100902020001f 12 5 11 6 1 5
def s55Data : (Nat → Nat × Nat) := fun i => decodeNode 5 16 0x67164d9406cd020d06ec022c808b4d8b808a67ca07ca054a6709066905690129808867084d884ec70647018767064e664da64d8604e601a667054da54d853405010567044da44d8434041a8467024e624da24d82356234021e421bc21a82064203c20102672167014e614da14d81356134213401064103c10121010103e0 i
def s55Tags := dagTraceTags s55Mask 24 (dagTagBases s55StockWords 0xbbefebc5d9d5ee943cf63ac7f16756 0xb87a318d945a40018f638c6f16654 24) 16 s55Data
def s55States := dagTrace s55Mask s55StockWords 16 s55Data
def s55Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s55Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s55MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [4]), s55Move0Map, s55Move0Inverse)]
def s55Moves := dagMoves s55MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Autos : DagMovesOK s55Mask s55Goal 128 s55Moves := dagMovesOfCheck (by decide +kernel)
def s55Check := dagCheckNode s55Mask s55Goal s55Chart (dagKnownCloses s55Goal s55Cuts) 63 s55States s55Moves s55Links s55Sample s55Tags
def s55RootAt (token : Nat) : Bool :=
  let s := rootState s55StockWords 16 token
  !dagAllowedRoot s55Witnesses s.2.1 || dagLocal s55Mask s55Goal s55Chart (dagKnownCloses s55Goal s55Cuts) s ||
  dagRef 63 s55States s55Moves s55Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock0 : treeBlock 0 32 s55RootAt = true := by decide +kernel
theorem s55Roots : dagCheckRoots s55Mask s55Goal s55Chart (dagKnownCloses s55Goal s55Cuts) s55Witnesses (dagRef 63 s55States s55Moves s55Links 0) s55StockWords 16 = true := s55RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block0 : treeBlock 0 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block16 : treeBlock 16 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block32 : treeBlock 32 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block48 : treeBlock 48 15 s55Check = true := by decide +kernel
theorem s55Blocks : treeBlock 0 63 s55Check = true := (@treeBlock_merge 0 32 31 s55Check (@treeBlock_merge 0 16 16 s55Check s55Block0 s55Block16) (@treeBlock_merge 32 16 15 s55Check s55Block32 s55Block48))
theorem s55Known : Known s55Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s2Stock) s32Stock) s19Stock) s34Stock) s36Stock) s0Stock) s20Stock) s11Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : CapLower s55Mask s55StockWords s55Goal 16 := by
  apply dagCapLower _ _ _ _ s55Autos _ _ _ s55Known _ s55Roots s55Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s55StockWords; decide +kernel
  · decide +kernel
  · simp only [s55Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s56Mask : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
abbrev s56Goal : Nat := sGoal &&& s56Mask
abbrev s56StockWords : List Nat := projectDAGStock s56Mask sBase [1, 2, 3, 5, 6]
def s56Fact : (Nat × List Nat × Nat × Nat) := (s56Mask, s56StockWords, 12, s56Goal)
def s56Witnesses := unpackWitnesses s56StockWords [11221, 27603, 40113, 56473, 76695]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Stock : CapLower s56Mask s56StockWords s56Goal 12 := by
  apply essentialLift (witnesses := s56Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s1Stock
  · decide +kernel
def s57Mask : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
abbrev s57Goal : Nat := sGoal &&& s57Mask
abbrev s57StockWords : List Nat := projectDAGStock s57Mask sBase [1, 2, 3, 4, 6]
def s57Fact : (Nat × List Nat × Nat × Nat) := (s57Mask, s57StockWords, 10, s57Goal)
def s57Witnesses := unpackWitnesses s57StockWords [12769, 29409, 40113, 56489, 78243]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Stock : CapLower s57Mask s57StockWords s57Goal 10 := by
  apply essentialLift (witnesses := s57Witnesses) (cut := s29Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s29StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s29Stock
  · decide +kernel
def s58Mask : Nat := 0x55555555555555550000000000000000
abbrev s58Goal : Nat := sGoal &&& s58Mask
abbrev s58StockWords : List Nat := projectDAGStock s58Mask sBase [1, 2, 3, 4, 5]
def s58Fact : (Nat × List Nat × Nat × Nat) := (s58Mask, s58StockWords, 12, s58Goal)
def s58Witnesses := unpackWitnesses s58StockWords [11092, 27474, 44112, 60230, 78146]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Stock : CapLower s58Mask s58StockWords s58Goal 12 := by
  apply essentialLift (witnesses := s58Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s59Mask : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
abbrev s59Goal : Nat := sGoal &&& s59Mask
abbrev s59StockWords : List Nat := projectDAGStock s59Mask sBase [1, 2, 3, 4, 5]
def s59Fact : (Nat × List Nat × Nat × Nat) := (s59Mask, s59StockWords, 14, s59Goal)
def s59Witnesses := unpackWitnesses s59StockWords [11221, 27603, 44241, 60359, 78275]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59Stock : CapLower s59Mask s59StockWords s59Goal 14 := by
  apply essentialLift (witnesses := s59Witnesses) (cut := s27Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s27StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s27Stock
  · decide +kernel
def s60Mask : Nat := 0xffff0000ffff00000000000000000000
abbrev s60Goal : Nat := sGoal &&& s60Mask
abbrev s60StockWords : List Nat := projectDAGStock s60Mask sBase [0, 1, 2, 3, 5]
def s60Fact : (Nat × List Nat × Nat × Nat) := (s60Mask, s60StockWords, 12, s60Goal)
def s60Witnesses := unpackWitnesses s60StockWords [14576, 27476, 43858, 60496, 80081]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Stock : CapLower s60Mask s60StockWords s60Goal 12 := by
  apply essentialLift (witnesses := s60Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s61Mask : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
abbrev s61Goal : Nat := sGoal &&& s61Mask
abbrev s61StockWords : List Nat := projectDAGStock s61Mask sBase [0, 1, 2, 4, 5, 6]
def s61Fact : (Nat × List Nat × Nat × Nat) := (s61Mask, s61StockWords, 16, s61Goal)
def s61Witnesses := unpackWitnesses s61StockWords [14576, 27476, 43858, 60230, 78146, 92950]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Stock : CapLower s61Mask s61StockWords s61Goal 16 := by
  apply essentialLift (witnesses := s61Witnesses) (cut := s27Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s27StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s27Stock
  · decide +kernel
def s62Mask : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
abbrev s62Goal : Nat := sGoal &&& s62Mask
abbrev s62StockWords : List Nat := projectDAGStock s62Mask sBase [0, 1, 3, 4, 5, 6]
def s62Fact : (Nat × List Nat × Nat × Nat) := (s62Mask, s62StockWords, 16, s62Goal)
def s62Witnesses := unpackWitnesses s62StockWords [14576, 29024, 39984, 56360, 72728, 93208]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Stock : CapLower s62Mask s62StockWords s62Goal 16 := by
  apply essentialLift (witnesses := s62Witnesses) (cut := s42Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s42StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s42Stock
  · decide +kernel
def s63Mask : Nat := 0x33333333333333333333333333333333
abbrev s63Goal : Nat := sGoal &&& s63Mask
abbrev s63StockWords : List Nat := projectDAGStock s63Mask sBase [0, 2, 3, 4, 5, 6]
def s63Fact : (Nat × List Nat × Nat × Nat) := (s63Mask, s63StockWords, 16, s63Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Stock : CapLower s63Mask s63StockWords s63Goal 16 := dagShiftLower (width := 128) (moveSchedule moveStages [4]) s62Stock (by decide +kernel)
def s64Mask : Nat := 0x55555555555555555555555555555555
abbrev s64Goal : Nat := sGoal &&& s64Mask
abbrev s64StockWords : List Nat := projectDAGStock s64Mask sBase [1, 2, 3, 4, 5, 6]
def s64Fact : (Nat × List Nat × Nat × Nat) := (s64Mask, s64StockWords, 20, s64Goal)
def s64Cuts : List (Nat × List Nat × Nat × Nat) := [s55Fact, s46Fact, s58Fact, s44Fact, s37Fact, s41Fact, s49Fact, s17Fact, s40Fact, s23Fact, s21Fact, s13Fact, s15Fact, s6Fact, s36Fact, s25Fact, s8Fact]
def s64Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[86, 56, 88, 98, 100, 58, 60, 62, 90, 92, 106, 108, 104, 24, 26, 28, 42, 44, 82, 84, 96, 74, 76, 30], rfl⟩
def s64Sample : (Nat × Nat) := (0xa9f266e956973e64e166430e0d5a68f266c5db236499938723df9b566cfa36634ea95ad1e1162e1e0b56d1b2a7469d235638f176ea55993a95ab46a316153aa972a56c19265c, 40)
def s64Witnesses := unpackWitnesses s64StockWords [11092, 27474, 39984, 56360, 72728, 92950]
def s64Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x46c0236011b008d8046c0236011b008d8046c0236011b008d8046c0236011b008d8046c0236011b008d8046c0236011b008d8046c0236011b008d8046c0236011b008d8046c0236011b008d8046c0236011b008d8046c0236011b008d8046c0236011b008d8046c0236011b008d8046c0236011b008d8046c0236011ac18d6046b0235811ac08d6046b0235811ac08d40c6222310118028c0046002300118008c00460022f8317c08be045f022e8516c28b6045b022d0316808b4045a022d0116808b4045a022d0116808b40459062c8116018ae0c57022b8115818ac0456022b0115808ac0455062a8114448a00c5002280114008a0045002280114008a0045002280114008a0045002280114008a0045002280114008a0045002280114008a0045002280113c189e044e062701138089c044e022701138089c044e022701138089c044e022683134089a044c0626011300898044c0226011300898044c022601130089414480a24011200890044706238111c088e0446062301118088c04460222051100888044402220111008880444022201110088804440222011100888044402220111008860c4302218110c0886044302218110c08840c42022101100287e0c3f021f810fc087e043f021f810fc087e043f021f810fc087e043f021f030f418741c3a021d010e808720c39021c810e0186e0c36061b010d8086034300217830bc085e042f0216850b4085a042b0a15810ac0856042a0615010a418520428061383098184a0c25020f8d07c083e041f020f8107c083e041f020f8107c083e041f020f03078083c041e020f01078083c041e020f01078083c041d060e03064382e1417020b81058182c0416020a050500828041306078903c081e040f02078103c081e040f02078103c081e040f020781038181c040e02068303408180c0c02060102c1816040b02058102c0816040b0205030202810040802038301c080e040702038101c080e040702038101c080e040702010afe0a7f003f801fb82fc857de1bee05f310f9417ca03e405ef0cf7417b41bd611e49aef4c76c3bb115d394e74a7341b9029c800e3c1712337f29bc8cdc876dc236621b108d7c36ba135521a984d40369e0b4f01a780d34268a433b299b0acb886522b260d9204c80463a1b1b098b0ac3c76103b03157f0abdc75e622ec1d7582ba035c822e3056e0eb6c15b40ad809688eb4015a002cf056684b2c25940ac9056384b18157e3abe055f00af0257802bc015b8aad425680ab4015886ac4055e12ae055604aa045423a9c154a10a34750e32840d4200a0435000a7f053f029f024f60a79093b069d024e4126829330498454b04a502122968f0946e2a370116948948432620e2d0586804a3fe11fd08fd067e413f201f708fb027d413da41ea0cf5007a803d401ea00f5007a413d201e804f30479803cc01e504f28079403ca01e308f18078c03c601e00cef0477413ba01dd00ed0676023ac11d018e48e70c637641b320d512698434619a108cf066780330319704c7126341318098324c0845fc22fa117b08ad425155266911a6479ce379519e78c2345b962acc140588c503baa1acc0b6804f3023900f0b060601b5400b40001 0x440cf51084043b0110fb384409b1089a0c0a3f6ff0d440a0f4ff00843ed210f04843b022fe9a03fa352fe1a03f83510eb484380c10c27e4389c2fda6c4370210dc0442ecf90d26c4320c50cb3c4309c10bb3c42c0a10a83c4241310a0404270290934a422cf508a88bf2ce0fca6c420421079c8bf09b0fd1a041ca210804241e123039a040e3510703d41a721061bc4166f1051bc41b011063384169b1051a0412351040084103f0fd40440e6f903b3840c35102c0840ad21020e84063a1010e84023a102404406ce10126c402681000d43fe020ff8dc3f7010fd4043fccf4feb383ee350fe3383ec350ff2883fad20fe2883f0a20fcb383ea9b0fd8293f4074fcc043f3010fc4043f1010fac043eea20fb1c83eb010fa4d4ab0750ac114be2070f8810391028f0c093a3010f0b4936cce0bc1a0ab442a840d42b4128840083e6108efc09aae720f91083e2108f801c3c4cfeac8fe21a0f8f7842389340ebc042ee9b2831a020c350f703ebd8074f60113dc438f684e3ad014ddc042ec9b2829a03d810cf581d3d4138ef409384108f48283d0d20f3288bc8720f21083d1010eeb3d3a8ce4e83383ce9b0ba9a0a4a3ce8a0d5a063509283322e03c8a009206020f34043a6ce4e7b383609b0f29a0a483ce898d5a043509203322c03c89809204020f24043a4ce4e733835e9b0ba1a0a02350f1808aac750ab114384102f101c3c4040e5cd03ab010b926ca00680800d43c2138f08423c0106ef81d3be044ef4d0399010edb383baa20d726c2e2682918fd9fe3509183d1fe020e1854bb8068ee00e3ab340edc0d379010b826caaa72a7f1a02aa4287f0d43a2128ed0493b20a0e5cd4aa8a50aa1d4388450db04c3b0040c634d2dece2912899fa9b0911c91fa680eb84dbac0a4eb01d3aa044e64083a8d50e9a94ba4750e91143a2150e834839ea22e71c89f8680e71081f8350e6849399360e1854b7a068de80e397340de4042dc9b2a99ca9f6680a990a1f6350e3049395052e49d4392450e2848390d26e390838e120e34d438a460e24d0387024b6a6caa472a7d1a02a44287d0d4384020e0b3c37c090e028a37e9c0cb9ca37c3d0dec0baa272ab2289a9ea227ca6c2c8724a79c81f2680dc109378048b63389f09b08a9a71f0680da8f7b6239cd88dbb760a4dd81d37404edc9c89ee680dc9081ee350db83d371340b5b38a9ca2a7b26c29c7287b1a036e434db00836b340da34a366cf0caa8a3640967aa6c1ea680d90f5363342a6a8a35ccf4d8288b5e720d790835d036a59ca296428d6842358100d5c09353020d1348b38720ce108357340d3404354ce0cf26c3086827a0d41e8020d4c04350ce4d3b3833a9b0c19a09e63507980834d050d0b54b36750cd91434a150d0348b34720cd108348124d1848345010d0b39340ce0cfa6c304682790d41e4020cf34933ad22cc9c8332420ce404336ce4cd3383329b0c09a09e2350cc008326a38c8a8c32e0d0cb0289e0680780d432a0d4ca029320a08c9cd0325010c8b383209b0c01a09de3507780831e0f8c74d4319010c4a7e31d340c6c04316ce0c526c2fe682770d41dc020c427e30e9f0c64d0317028c540a30c9c8c4b4e30ed32769a01da350c3342313340c440430ece0c326c30a682760d41d8020c2a82af4068bd00e308d24c1b48304a22c09c8302420c02822f60f8bfc0a2fcd26be9082fa122be0fc2f80f0bda8a2f502cbc8422e5026a5288294720bc0422df014b64049d69b0759a02ee10ebb0292ec074b8b3d2eaa22ba1c82e8420b98482e5340b8c0d2dd010b8338a9272a751a0292428750d42df340b740aa90a2a74a6c290728749a02da128b6404a8e9fa7426c28e6f8741a02d60fcb5349ad2720b4908ad06f0b40fc2ce0c8b39022cc10aa32942c9340b110e2c0130af90c2ca040b24d0a8aa28b1811a88a28af102a86a28ae9022c5340b0c042c0d28afb382bc9b0ae9a0a84428ae0fe9ce35088808a82728ad83e2ad024a31c9280720ad0422b2070aa40529f010a526ca426fe731a027440c820d42b010cab81d2ad340a9c042aace0a5a6c292682728d4270104970082a9340a9c0a2909b09f9caa406f6721a026e404968d42a4128a881a2a0048a7c0428e9b0a29bf27c6fa719a0258350a703f29a06ca6013296cfca21bf27a6fa8f9b326c3dca5404292cfca433928ece0a19bf2786fa8f1b39c46809a8f7256350a34d028b010a23382869b2891a0284408a08d4254020a040427ece49f33827a9b09e1a0a683de988d5a523509a03727604c988092520209d4d02730109c34a26ece09b26c26a6809a10a2663f8990fc9c2350980082627289810225e0f88240425ccfc96b39258ce0959a02543fc948fea3a3ce700d42500cc90a9424e040914d024c04491c0824ad5092294247360914d0240a288fa8a23ca2890cd02410108fb3823c9b08e9a02203508e01c2360208d9ca2341288c8182300608acd022ed508b29422b3408a354226a508910a2203f8858422247288890222072887b4921c420868482190288590a214a2884a7e2010247cc041cc7206e9a0210108838101fb0147c4041d69b06e1a020c10c8281d2080447fb3d1f8ce081a88204720809081b6350804d01ff0347dc041fcce0751a01ca4286d0d41a41287ecd01f90387dc0a1da9f474a6c1c87286c9a01f41287cc051f10107827f1d09b0719be1b06807b8431ec0fc7a8271e8d2479b481e4a20789081e1010779c21ae3507740a1d86c876c041d8a086b0d41d70107533f1d2ce4743381c46f86a9a01ce408734041cacfc723391c6ce0711a01c23dc700d41a20f8678371be0406f0101bb0146e4041b6d0c6d33f1b2ce46c3381ae6fc6b1b31aa6806a3491a64206933f1a23f86840a19e4286728a19a9f85ec0d17302c5c40916501451404130a3448289114a0c37a6c8c872e2d9ca8c67262d1c889c6fe149a00c842c2d90a0c64242d10809c3fc1f0db052350660431961086503e1920a86402698e0766301c98a0686381118c0406280e16301450c04112a0c4127f0f89b43726c89a6fe221a7850680268ff08839c1e8db050350620431860fc6102b18209e6001d97e06c6001117e03c5f4d017b0105bb3d160ce457b38178a204da6c176720369a0974422260f386a356138d41741202603307803c1a80904e0205ccd11713405bc0d15d01456c0416cce45ab381349b0431c31686dc3d9a10d86823110b8b242a258ff9663ce1a0d584c3503104b0b21282583f1660cc1d80f0680241300816534458cd016103c57c0e15d02c56c0a12aa3c47a8b10aa0c422811029fc4027d0f49b435a6c8c272e2c1ca8946fe249bd88669e129a00c242c2c10a0943fc248fd08639c1d0db04a3505604f1561385504b1521285402b14e0a85302714a09a5201b9460685200f146038514051430104a28311c9fc3ca6d0d49b2301bf8ae6fa211a7848680300ff0ae3f8210e707236c120d414010c4f83f13c0ac4e82793806c4e00f136d0c4d33f124a0c46a7f1069dc3fa738be6fe2b1be8906ce209a70be3fc2b0fe0903cc208e707036c4ccd01310104bb4912cd204ab39128ce049a881249b03c1a0922422118d41221201180812134047c0511d01046b380ee9b0461c2116682198d584435019809044020454d11133404440a10f0104334b10ace4423381069b03f1b20ec682108d4042020414d0103014404040fece03f2820ea9b03e9a0864356100d4064024100080f93403dc0b0f50143cc040f0a383ba8a0eca083aa7e8aa72a201a583e6802a90a0803940f8d40e81383984a0e41083883e8e00683800e0df014374040dad0c3633f0d6ce4353388bc6fe2a1be88e6ce0f1a00bc3fc2a0fe08e3cc1b8db03c350348430d00fc338370cc0ce3281b0ca03c324d10c73403140b0c3014304040bece02f26c8a672a0e9a00603502e8420b80202dc050b50102cb3f0b0ce42bb380ac9b02a9a10a8680298ff0a43fa230f38623560e0d40a20dc2800909e020274d109b3402640f09702c254050930102433808e9b0231ca836680178d408a020224d008701421404082ce02026c834680170d407e0201f4d107b3401e40f07702c1d4050730101c33806e9b2169a005a3501b00806b03c1a40b066a2c1927f0627281810a05e3f8170e605a3681604e0561081502a0530141440404ed0c1333f04ace41233804670c111bf0426dc101b303e6840f1a003a3fc0e0fe0363cc0d0db0323500c04302e0f80b03702a07c0a40502701009343022cfc0833901ece00726c01a70c061bf0166dc051b3012684041a080e3fe030fe80a3ce020db804356008d400e0fc0303e00a0cc0201b00603c010090020200003f 17 6 11 10 1 6
def s64Data : (Nat → Nat × Nat) := fun i => decodeNode 9 20 0x81df4d9de691dc091dc691cd4e1bf809b44d9b4679b34e1986799605189079860817b8157a6957a51172085410914007b3f80933671334d933341331a9331f9316712a1a92a691248091d6711d4d91d3411d1a91d1b91151100690fd510fd052f903af9808e9808e4510dc390dc808d99a8cd084c9210c8084c8038c8084c621cc409cc2086c103ac109cc0050bf808bd4d8bd808bc340bc808bb010bb020ba084b9082b9022b99a0b8510b801cb781ab6092b6050b4020b309ab203ab2022b26a8b1528b1228b10a8b1690b0510b0210b0092b09b0af9a0ae828ad228ad692ac090ac9a8ab230ab9a0aa812aa010aa678a9514a84e0a81e8a7816a4024a303aa2026a2210a19a0a021aa0010a09a09f6949f6789f1ea9e9a09d5109c2109c81a9b0849a0809a9a09867098808976729767097828960a89609295090958089467294670944d89469293690938089267292670924d89201092068900509006a8f0528f9a08d8088d6708d4d88d07c8c9a089808899a08581485814849a07f8087f6707f4d87f5047e692796907951079210795047881477692750907507873514728167108471084700866f03a6f5106e2106e0906e9a06d81a6d6706d9a06c8146c0946c8086b07e6b6926a2106a1f8682046708466020629a061022619a05e8085e6945e6705e4d85e3405e1fc5e07c5d0845c0385c0865b03a5b9a05a6705a9a059814590945903459024598085807e58036580265867e578085567e5567255670559a05480854670544d854204541a8548085367253670534d85334053026539a0528085269452670524d85234052214521fc521f852394512045107c5167e506725067050340501fe501fc50066500204f0224e6a84d5284d9b04c9a04a9a04780847670474d8473404703847394460944603046030406a83d5283d9a03a6a836528363943120431394306922d2102d0902d8142c2142c5142b4fc2b0842a0202a0862903a29022295102839028210289a02781a27670279a02681c26814260942680a25808250862507e2504e256922469024510242102480823384238142280821504218081f67e1f6721f6701f2041e8081d67e1d6721d6701d3401d1ee1d1a81d0201c0201b80a1a8081a6861a67e1a6721a6701a37e1a3661a3401a692192101967e181fc188141721417514164fc16086150841507c150541504c15022150201501c150861407e140561404e140221401e149a013808135101339013090139a2129a01281a12672126701236e12066129a2119a01181e1181c11816118141109e1109c110961109411056110541104e1104c1101e1101c1180a10808100861007e100561004e1001e106860f67e0f9a00e8080e6920e6900e6720e6700e5100e4d80e0900e9a00d80a0d8080d6700d3840d3400d9a20c9a00c8140c8080c6960c6720c6700c4d80c9a00b80a0b8080b6700b5040b3400b9a00a8160a80a0a8080a51c0a5140a5040a4fc0a09c0a0940a0840a07c0a01c0a80a09808096860967e0967209670090860907e0906e090660901e099a2089a0088160880a0880808670084d808084080100880a078080767e0767207670074d80734207340071fe071fc0706e0701207010079a2069a00681e068160680a0680806670064d80639406010069a00580a0580805670054d805010059a2049a00481e048160480a0480804670044d8040100481e0381603516034fe0339403214031fc031cc031b40309c03084030540380a02808026860267e0267202670023860237e0236e023660234202340021fe021fc021e6021b6021a8020860207c0206e0203e0280a01808016860167e0167201670014d8013860137e0136e0136601342013400107e0107c01066010360101e01012010100107e00 i
def s64Tags := dagTraceTags s64Mask 40 (dagTagBases s64StockWords 0xe57f5ff6efdefeeeedd2bb87bb7b3dfbe2ba8df9d4fbc1fe0f7107f517d4 0xe05c5ad2cf1ca58ea5528b87b36b2c776a288cf1d4fbc17c0d3933f51790 40) 20 s64Data
def s64States := dagTrace s64Mask s64StockWords 20 s64Data
def s64Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s64Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s64MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [4]), s64Move0Map, s64Move0Inverse)]
def s64Moves := dagMoves s64MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Autos : DagMovesOK s64Mask s64Goal 128 s64Moves := dagMovesOfCheck (by decide +kernel)
def s64Check := dagCheckNode s64Mask s64Goal s64Chart (dagKnownCloses s64Goal s64Cuts) 546 s64States s64Moves s64Links s64Sample s64Tags
def s64RootAt (token : Nat) : Bool :=
  let s := rootState s64StockWords 20 token
  !dagAllowedRoot s64Witnesses s.2.1 || dagLocal s64Mask s64Goal s64Chart (dagKnownCloses s64Goal s64Cuts) s ||
  dagRef 546 s64States s64Moves s64Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64RootBlock0 : treeBlock 0 32 s64RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64RootBlock32 : treeBlock 32 32 s64RootAt = true := by decide +kernel
theorem s64Roots : dagCheckRoots s64Mask s64Goal s64Chart (dagKnownCloses s64Goal s64Cuts) s64Witnesses (dagRef 546 s64States s64Moves s64Links 0) s64StockWords 20 = true := (@treeBlock_merge 0 32 32 s64RootAt s64RootBlock0 s64RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block0 : treeBlock 0 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block16 : treeBlock 16 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block32 : treeBlock 32 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block48 : treeBlock 48 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block64 : treeBlock 64 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block80 : treeBlock 80 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block96 : treeBlock 96 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block112 : treeBlock 112 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block128 : treeBlock 128 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block144 : treeBlock 144 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block160 : treeBlock 160 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block176 : treeBlock 176 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block192 : treeBlock 192 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block208 : treeBlock 208 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block224 : treeBlock 224 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block240 : treeBlock 240 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block256 : treeBlock 256 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block272 : treeBlock 272 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block288 : treeBlock 288 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block304 : treeBlock 304 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block320 : treeBlock 320 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block336 : treeBlock 336 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block352 : treeBlock 352 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block368 : treeBlock 368 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block384 : treeBlock 384 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block400 : treeBlock 400 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block416 : treeBlock 416 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block432 : treeBlock 432 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block448 : treeBlock 448 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block464 : treeBlock 464 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block480 : treeBlock 480 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block496 : treeBlock 496 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block512 : treeBlock 512 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block528 : treeBlock 528 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block544 : treeBlock 544 2 s64Check = true := by decide +kernel
theorem s64Blocks : treeBlock 0 546 s64Check = true := (@treeBlock_merge 0 272 274 s64Check (@treeBlock_merge 0 128 144 s64Check (@treeBlock_merge 0 64 64 s64Check (@treeBlock_merge 0 32 32 s64Check (@treeBlock_merge 0 16 16 s64Check s64Block0 s64Block16) (@treeBlock_merge 32 16 16 s64Check s64Block32 s64Block48)) (@treeBlock_merge 64 32 32 s64Check (@treeBlock_merge 64 16 16 s64Check s64Block64 s64Block80) (@treeBlock_merge 96 16 16 s64Check s64Block96 s64Block112))) (@treeBlock_merge 128 64 80 s64Check (@treeBlock_merge 128 32 32 s64Check (@treeBlock_merge 128 16 16 s64Check s64Block128 s64Block144) (@treeBlock_merge 160 16 16 s64Check s64Block160 s64Block176)) (@treeBlock_merge 192 32 48 s64Check (@treeBlock_merge 192 16 16 s64Check s64Block192 s64Block208) (@treeBlock_merge 224 16 32 s64Check s64Block224 (@treeBlock_merge 240 16 16 s64Check s64Block240 s64Block256))))) (@treeBlock_merge 272 144 130 s64Check (@treeBlock_merge 272 64 80 s64Check (@treeBlock_merge 272 32 32 s64Check (@treeBlock_merge 272 16 16 s64Check s64Block272 s64Block288) (@treeBlock_merge 304 16 16 s64Check s64Block304 s64Block320)) (@treeBlock_merge 336 32 48 s64Check (@treeBlock_merge 336 16 16 s64Check s64Block336 s64Block352) (@treeBlock_merge 368 16 32 s64Check s64Block368 (@treeBlock_merge 384 16 16 s64Check s64Block384 s64Block400)))) (@treeBlock_merge 416 64 66 s64Check (@treeBlock_merge 416 32 32 s64Check (@treeBlock_merge 416 16 16 s64Check s64Block416 s64Block432) (@treeBlock_merge 448 16 16 s64Check s64Block448 s64Block464)) (@treeBlock_merge 480 32 34 s64Check (@treeBlock_merge 480 16 16 s64Check s64Block480 s64Block496) (@treeBlock_merge 512 16 18 s64Check s64Block512 (@treeBlock_merge 528 16 2 s64Check s64Block528 s64Block544))))))
theorem s64Known : Known s64Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s25Stock) s36Stock) s6Stock) s15Stock) s13Stock) s21Stock) s23Stock) s40Stock) s17Stock) s49Stock) s41Stock) s37Stock) s44Stock) s58Stock) s46Stock) s55Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Stock : CapLower s64Mask s64StockWords s64Goal 20 := by
  apply dagCapLower _ _ _ _ s64Autos _ _ _ s64Known _ s64Roots s64Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s64StockWords; decide +kernel
  · decide +kernel
  · simp only [s64Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s65Mask : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
abbrev s65Goal : Nat := sGoal &&& s65Mask
abbrev s65StockWords : List Nat := projectDAGStock s65Mask sBase [1, 2, 3, 4, 5, 6]
def s65Fact : (Nat × List Nat × Nat × Nat) := (s65Mask, s65StockWords, 20, s65Goal)
def s65Cuts : List (Nat × List Nat × Nat × Nat) := [s39Fact, s59Fact, s43Fact, s42Fact, s45Fact, s56Fact, s47Fact, s27Fact, s50Fact, s1Fact, s35Fact, s24Fact, s33Fact, s22Fact, s57Fact, s7Fact, s26Fact, s30Fact, s9Fact, s29Fact, s16Fact, s5Fact, s14Fact, s12Fact, s3Fact]
def s65Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[87, 57, 89, 99, 101, 59, 61, 63, 91, 93, 107, 109, 105, 25, 27, 29, 43, 45, 83, 85, 97, 75, 77, 31], rfl⟩
def s65Sample : (Nat × Nat) := (0x3ffdbe73f5dbf362e70f99f5f4d99b965eb52e70e58fdf4b9c38cbd78b95bd75bb4fbfa78d5ebabd5af58f5f0f19364cb99fbe9db5efd3e7d3b6ad73365abda75f4eb, 38)
def s65Witnesses := unpackWitnesses s65StockWords [11221, 27603, 40113, 56489, 72857, 93079]
def s65Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x97a0978197809780978097619760974197219720972097209720972097209720972097209720972097209720972097209720972097209720972097209720972097209720972097209720972097209720972097209720972097209720972097209720972097209720972097209720972096e296a296a09681968095a795a095a09562956095609560956095609560956095609560956095609560956095609541954094e394e094e094e094e094e094e094e094e094e094e094e094c194a1948194809480948094809480948094239420942093e293a29381938093809342934093409340934093409340934093409340934093409321930192e192e092e092e092e092e092e092e091aa91a091a0918191809161908790619041902190209020902090209020902090209020902090018fe18fa28fa08fa08fa08fa08f818f808f808f808f618f608f608f608f418f408f408f218f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f018f008f008ee18ee08ee08ee08ee08ee08ee08ec18ec08ec08ea18ea08ea08e438e408e408e408e408e408e408e408e408e408e408e408e408e408e408e408e218e208e208de28de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08de08dc18dc08dc08dc08d638d418d408d408d218d208d018ce18ce08ce08ce08cc18cc08cc08cc08c828c808c808c808c618c608c418c408c408c218c208c208c208c208c018be18be08be08b268b018b008b008b008b008b008b008ae18ae08ae08ae08ae08ac18ac08ac08ac08ac08a828a808a808a618a608a608a608a608a418a408a218a208a0189e189e089e089e089e089e089e089e089e089c189c089c089828980898089808980898089808980898089808961896089418940894089408921892089018900890088e188e088e088e088e088e088c188c08844880287e187a28762874186868642856784c5846382ec818b80c680827f697f417e867e427de37da27c0d7c007be17b267a8579e5784d780277a37743758e74a773c773637268722272207147712170c36fa96e2c6dc36d636d036c656b2a693068c3672d66e264f064a2632c61ea6183604a5fa55d725d605bec5b645a8759c658e758c157c85782572354f254835423524f5202520051e151834fce4f064de94c6c4aec4aa2490d48c2488246ed46834661466046604622454745404521450144e144a2448143a743624341432142854204412740c340063fc23fa13fa03f813f423f403f213ec33e443d673c873be53b26393038a43805380037e1364d362135a43543342933c3332532e232c132c032c032c032c032c0322531092fca2ea92da82d432b502aa529892961294128a527e6276426492621260124ca22b120151cbb1a911833166e12fc0fba0d910c2b0b0909ab08e606d1058a04e502d100350001 0x11633c4589d1161b0458cf113a884569d112c084566c11527d455011143384489d90ba6c452683040d44100211427142a9b11140844ea2110a7c44a6d1131a844c701103484470110fb3e4269b10ea7c44a6d112c084486c10e33c4470110926c4450210ec08442a211140443ad09103384369b1109c24226830c0eac0e3510c02a40e0211040843ad210fc0443acf90e3384349b1081a0c0c3510300843c0d10ec084390210db484370210d4084320f10c2884310210ba7c42c7010b40442d0110aa6c42ad0302b3840a9b10a1c14290110a40441cce108b48427011093384209c909408422d2108c08421021071bcc08ce10226c41e0d10733841cce1068f44183d106c04418ce105a6c414681048d4c06021050f44123a1041b140b0110126c40ed210327240ed2103c0840d02102c0440b01102338408ce1023384063a101404405011008283f9024fe3494009f4de2713fecf8dda7e3729ccff349370cf4fec0a36ed28dab3f366d24ceb3d3eea08f8a803f8138fe0423eaa00f50543bad24d933d2bcce2769a01da350fd8493f40c8e1cd43b8a50d8a7c3f29c0f99b43f2d00f91c03f06a0fbcd03ed010f6b383ea9b0ed9c93e86f4d81b13e66a4f91a52ba682760d41d8020f8c043e0ce0f726d3d89b0f79b13846acda1a730c684ae1a09d635075808381034d7c092b50127526c1d4680f38fe3dca00f50543b4d24ce33d2b2ce0f6a823d8a02749a01d2350f58493cc0c8f5cd43d5024d733d2b0ce2741a01d0350eb8323bd020f40303d2d2858b3e3b2a28d6c083d0400f3cd03cd028dec04330cf8a6b382629c89026c9fc72a739a01fc428738d43ae1289f0083ca9c8c1c052ad0127326c1cc680f21033c43fcaac049ca9b0729a03c23f8ea03e3c9340f1c0a3acd288fa6c3c00c4f14d03050109833e23cce27ea8a9c89b07e9ca1c8680f090a3c0404b88d43a8128b78082a9010efb3e3bccf4a93382e20c8d540a3a4d38ceb4a3b5340eec04352d28d6349350d20ee342300ce0e9a8d386a08e6a6c3b67088e9a09c6350718083b5350d3c083a0d30ce3483b2100ec0343ae0c0bfc04398ce2711a01c4350eb0413aa0d4ea0313a7050d333c39e9f0e94d03a3010e83383569c4bf26c238682708d41c2020e7b4c39c6a0e6c09399010d2b3e9c0680700d4396108e503e393350e0404348cf88da6c393340e4404386d24dfb383469c8bea6c2346826f8d41be020e3c0538d010e1b3f382ce4df3383449c8be26c38a70c929a12326826f0d41bc020d0b3e27c108e2028387350d027c3846d0e0cd433ecf0b8848381340dfc0a37d0208c26c37a0f4d9cd4355050ceb549f87507e114378130dd8403740d2dc81c372040d7cd0349038bdc0432cce097a7e22c9b2c79b69ba680c78f61ba350dc04d36e104db035b6a074da811162020d4b54340d30da1c0367340d9404358d24d4348362d08bd33832a9b0d81c222a682c70ea9b8350c702a1b8020cfc0c3300f0d7cd034f028bcc04338d28c0b3825c9f88a26c9f672ac69b69b66807d90a31a3d86d8d435c128d683d162020d64d4356d30d54d0353024d440834f010d334134ace0ca26c226682c50ea9b4350c502a1b4020d24d0347028d1408343010d034a33ece0c9a6c2246826c8d41b2020cf1a8b123d0c483433b340ce4042f0ce0cda6c3346a8889a0b323aa6c0d43320a86c008b106d0c40f43300f2cb81832e030cb4d032b028c0c04328d28c9b422aece096a722209b27d1ca9ae6807d10a1ae350c904a2e20c8c8831b20064c800d162020c7cd031d028c6c04318d28c5b38314a28bba6c312728c41a021e350c381e9ac020c1cd02f7028b990e2cc3d0c03542f4d20bc33c30ca00b804c30a100b28282f30209533c2de430b20f429a0f0c2010307340bfc0a252cf0873382c63d0c103d302044b1028301024bfc042fcd08bc33e9a86806a0d42d80f8b48292fb028be4082589f09f0342c20a0bdcd02f5028bcc042f0d28abb3821a9b27b9caaee6da699a01ee428bb8f61a6350bb04a2dc108b70362da0d4b4029162020bb33e2ea108ba02827ed20942702ce0a0b9cd02e5028b8c042e0d28b7b382dc9f858a7d2dc9c8b6a6c256698861a09ec42a690d41ec128690082d8d28b58282d49f8b4b4a2d0cf8b38422cd010b2b3f2c8ce4b1b382c49fcb0a7324e9b0b01bf2be6cc911a09ea3fa688d41ea0f8688082b5014ab4049a09b0681a029e40ca30f52b3010af3382ba9d8ae27499e680678d4298104ad83528a0a4ad4d02b30289cb41216ce27a28a99c9b07a1ca19c680a59012883d4ac04a2ae048ab404214ce279a7e99a9b0799be19a680a40f72863d4aa83f2a80dca98132a4024a88422a00d0a7cd029d028a6c04298d28a5b382129b2791ca9986807910a198350a50322800a49f008294408a4834291010a3b3e28d010a2b3f288ce4a1b382849fca0a732029b2789be996680788fe196350a00371fe0209fb3e27c1087f82827ad249e33d272ce09ecd02790109d3382769b0921a099435065008274d209cb3826d0289ac082700f09b83d26d3409ac04268ce09926c246682648d4192020998421fe0a09933e25ecfc9733d254ce2641a019035098832252ce2639a018e3509803325f34097404258ce096a6c24c682630d418c0209633e2561087f828254ce494b3898a680628d42500dc9382924c9cc9102624b3509227d246cf8910302421088db4322ccfc838f223aa248aa7d2229c483026230d048a33d216ce26226c188680828f22400c887339214ce261a6c186680820f223e0dc8f03323b02489b3e238a0888a7e2060c88dcd02350288cc08230ce08927222e0f08b4d022b0288a404226d288934221ace088a8a2209b2781caa1e6aa611a01e0428878ea184350810321620208740421acf8808f021810885b39214ce260a6c1826808483721010883c0420ccfc82b39208ce081a7f2049cc80a6c9de6fa601a01de3f8600d42000dc7f8081f8cfc7db3d1e8ce25f9a01fc0c879b3897c6807e8331f93407dc041eece07d26c1e06825e8d41f20a87c0281dc0207bb3e1ec1087a8281e8ce479b38978680790371e20a4782731de098772731d5014734041bacfc6833817668074c041dace071a891b89f46c27119e9b0761b61d66d05d0d41d534074c0a1b6cf4673381909c86226c17e7285c9a01d0128738321cd0107133f19ace063a721869b05f1be1706807283f1c80cc71c091c50106d33e1a8ce070a821b09f87026c16e3506fc0a1bd0206ca721bb3406e40a1b70106d34a1b2d0869b381b0a286ba6c18c6c8611a017a4286b0ea16c3505904a1aa0a8588081a8d2869b3e18a9c0690421a20a06840419ecfc6733919ace060a6c1786f85a9a01980dc658291949f464b3e190ce463b3818c9cc62a6c16835062339186ce0612731829b0599a01800985fb3917cce05ea731789b05dc04174cfc5cb39170ce05ba7f16c9cc5aa6c168698599a01649cc58a7315502449349112d0c40b3f860720181081601085783695c070570101470144c404110d0c4033f0e4ce430b380aea0c27a770929c81e26c846680118d415a10c5603795607455811026020554d014501450c04152ce454338122a24422830fe9fc3f27d14e9dc532730ee9c438a6d0c09b0529b61486d01d9a0850356110d4050024110081473405140b1430284834b106d0c413410facfc3e33d0e0ce42fb380aaa0c2a28109c9dc242720749b2179ca8426801790a0423505004b13e1284f03713a0d84e0331360c84d02b1320a84c40411ecfc37b390bcce026a7708e9c81ca6c85c6fa101a005c3f8100d412e0fc4b03712a0cc4a02b1260240980812534048c0912101447c040f6cfc3d33e0dcce436b3811ca0c46a821189fc3ba7e1169b44526c070682138d583e3501380903e02044cd111134043c0a10d02042c04108d2c41b39104ce03ca720d89b0211a106e6820f0d403c02040cd11013403fc0b0fd0283ec050f90103db4b0f4d283cb420d6ce4353380f0a2c3ba8a0ec9b43aa6c0a470c231b20e86ac209a106c6821690a8e63aa130d583a3501684a0e60a81300903a020394d00e302c384050df0103734b0dad28363420d6cfc3533e0a2a0c2527508a9c82227006a9b2161ca8386801610a0383503484a0d010c338420cc0f83282b0c80a8318290c40a030c040c0cfc2fb390bcce0282770689b2159be836680158fe0363502e83f0b80dc2d8330b40ac2c8290b0024098080af3402b4040aace42a3380a69f4292730a29b42826c0806820d0d403402027cd009d01426c04098cf825b380949b01f9a08323500c8080930102433908ece02327308a9b42226c086682128d58303501280903002021343082cfc2028207e9d81f03e07a0c81e404076cfc1d339072ce01c27f06e9dc1b27306a9b41a26c8546fa0b9a00543f80b8d40660cc190270620980980806101017b3905cce016a730589b415a6c054682120d582c3501480805102c13b4b04ccfc12a7204872811c04044cfc10b39040ce00fa7f03c9dc0ea730389b40da6c0346dc0c9ab0306980b9a002c3f80a8d40280f80980802501408c04020cfc07b3901cce006a7f0189dc05a730149b404a6c0106dc039ab00c698029a1008682018fe804356008d40060f8010090020200003f 16 5 11 10 1 5
def s65Data : (Nat → Nat × Nat) := fun i => decodeNode 10 21 0xcf225360fa4047c0d03e09c5ed510ee1c073e043866c1c3808dfc046a4e1353021a6808d183468a04343021a0810cac086501e3290218b4f8c3c04591a02b5011448088d408466042290211306883b3840a021f2ce0f94d87c8f43e0741e26c4ec8106dc0836a0219cce0c21d05f4042e4141669f4b167c583492ba0515a108ab092548322a5a014e6a0a79a0534042993614c6f4a6352531a529a0214ace0a536252a8028d41144a00a29a850c09281a513c4009d9a04e40a27139135340978144bcd02588512c4049667c4ab3d25202124d0892384494d4244201220d091060488412401a9200c49082847cd023a0211cce08e698469a8236049170108b0844583e22e681110108880a43c0421ce190e0a0869a8429b42166a1093408381441c0820c1e906130820804103420808104134810824083520408902700809a03fc041fda10fe7087f9a03e84a1f41e8fb3507c6983e4d01ee048f70207b8083db411ed9c0f73407a8143d4081ea020f4d287a6703d1a81e6680f1010784d83c1aa1e0150f00f0770183bcd01da050ecd28766843b04a1d8188ec034769a03a40a1d2020e8d28746703a28a1d0e50e86807403c3a2801c8200e4040719a03803d1c0088e10246e808373421ba050db0206d9a035c0a1ae020d6d286b1ec35b3e1a8210d40a06a9a03440a1a2020d0d2868670342721a1360d0d286705033a7e195a50c8cf8640843240418d9f8c6ce46367031a7f18d398c66fc6336631b381853b0c29d06106a30cd0182050c0128600243040417c1f8be0dc5f0262f80917c210bc0d05e9a02ec0a176020bad285d6702e9021701a0b90105b67c2dc041699f8b4ce45a6702d27f169398b40dc5a67c2c842166680a9010544d82a3481499c0a20f04f07a274d01360209ace04d0842633e12c190920cc489a023c0411d3608ecf846084233391159c08a0dc4505222a731126a0869f44167c200301002107c0c83b06e1d0330ea04872a08399a01c40a0e204070ce0380781c4d00de0506f010376941bb420dd4506e9b0371d41bc040d99f06c108366721ab380d41b86a108338081933f0c99c864ce0324fe192730c9360640dc32010190320c01985f3402e8081726c0b81505c0a02e67c168420b41405ace42c670160370b0148589cc2b04c15a730a99c0466d82336811cd008a0504412822064114040841f8420cc2181210404081410409b0208140fc0807e6803d0281e8080f34a079a103ca281e4d80f0ea0781503cd281d67c0e8420741403b0101c67e0e3390719c0380dc1c0520e27d06d9f034ce4196700ca7306536032ce4186700c27306136030098186720bb3805d3982e9b0178080b33f0599c82cce0164fe0b2730593602c698163400b273055398281081306c0981004c218240dc12022094d00459c822ce0114ee08a73044db0226d0119a00840b0420502012c10094080370401b0200cc100640802b040150210100f07e0783703c1981e0ac0f01207cd003a0481d0140e808072830394101c9fc0e4da0726c03a6881b3400d81406c080360201ad2c0d67206b38036688193400c8160640a032028190100c6960634a031a1018a2c0c5140626d031360186ac0c054064d002e058170140b80805b4b02da5016d080b67e05b3e02c2501610c0b0840583e02c158160a80b0520582802e02014cfc0a672053380281f8140dc0a0660502b028148140240a9a004c040259c812ce0094fa04a73025368129b0099a00440502202010cf8086700426c0220200ece40767003a7301d3680e9b00734003b430199f80ca08064ec0303e0181900d0100567e02b390159c00a9fc054ee02a730153680a9b005066028270141300b0100467202338011398089b4044d8021a00100400902c0369601b3f00d39006728038080133f0099c804ce0024fe01277009398049b4024d8011b7008d580469802340010fe0086a0040f8020100140500602002cfc0167200b380053f8029dc014e600a6d005360026dc01356009a6004d08026800107c00809004040020fc00 i
def s65Tags := dagTraceTags s65Mask 38 (dagTagBases s65StockWords 0xf7dbefedef73fafd6e5bf2d53f67a3590d0fade299f38bdbc92d723d3 0x7de8aeccd74d9950e5f8015b147a8f90d0ea9f289f38b53c925723c2 38) 20 s65Data
def s65States := dagTrace s65Mask s65StockWords 20 s65Data
def s65Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s65Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s65MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [4]), s65Move0Map, s65Move0Inverse)]
def s65Moves := dagMoves s65MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Autos : DagMovesOK s65Mask s65Goal 128 s65Moves := dagMovesOfCheck (by decide +kernel)
def s65Check := dagCheckNode s65Mask s65Goal s65Chart (dagKnownCloses s65Goal s65Cuts) 557 s65States s65Moves s65Links s65Sample s65Tags
def s65RootAt (token : Nat) : Bool :=
  let s := rootState s65StockWords 20 token
  !dagAllowedRoot s65Witnesses s.2.1 || dagLocal s65Mask s65Goal s65Chart (dagKnownCloses s65Goal s65Cuts) s ||
  dagRef 557 s65States s65Moves s65Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65RootBlock0 : treeBlock 0 32 s65RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65RootBlock32 : treeBlock 32 32 s65RootAt = true := by decide +kernel
theorem s65Roots : dagCheckRoots s65Mask s65Goal s65Chart (dagKnownCloses s65Goal s65Cuts) s65Witnesses (dagRef 557 s65States s65Moves s65Links 0) s65StockWords 20 = true := (@treeBlock_merge 0 32 32 s65RootAt s65RootBlock0 s65RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block0 : treeBlock 0 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block16 : treeBlock 16 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block32 : treeBlock 32 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block48 : treeBlock 48 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block64 : treeBlock 64 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block80 : treeBlock 80 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block96 : treeBlock 96 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block112 : treeBlock 112 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block128 : treeBlock 128 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block144 : treeBlock 144 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block160 : treeBlock 160 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block176 : treeBlock 176 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block192 : treeBlock 192 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block208 : treeBlock 208 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block224 : treeBlock 224 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block240 : treeBlock 240 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block256 : treeBlock 256 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block272 : treeBlock 272 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block288 : treeBlock 288 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block304 : treeBlock 304 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block320 : treeBlock 320 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block336 : treeBlock 336 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block352 : treeBlock 352 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block368 : treeBlock 368 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block384 : treeBlock 384 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block400 : treeBlock 400 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block416 : treeBlock 416 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block432 : treeBlock 432 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block448 : treeBlock 448 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block464 : treeBlock 464 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block480 : treeBlock 480 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block496 : treeBlock 496 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block512 : treeBlock 512 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block528 : treeBlock 528 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block544 : treeBlock 544 13 s65Check = true := by decide +kernel
theorem s65Blocks : treeBlock 0 557 s65Check = true := (@treeBlock_merge 0 272 285 s65Check (@treeBlock_merge 0 128 144 s65Check (@treeBlock_merge 0 64 64 s65Check (@treeBlock_merge 0 32 32 s65Check (@treeBlock_merge 0 16 16 s65Check s65Block0 s65Block16) (@treeBlock_merge 32 16 16 s65Check s65Block32 s65Block48)) (@treeBlock_merge 64 32 32 s65Check (@treeBlock_merge 64 16 16 s65Check s65Block64 s65Block80) (@treeBlock_merge 96 16 16 s65Check s65Block96 s65Block112))) (@treeBlock_merge 128 64 80 s65Check (@treeBlock_merge 128 32 32 s65Check (@treeBlock_merge 128 16 16 s65Check s65Block128 s65Block144) (@treeBlock_merge 160 16 16 s65Check s65Block160 s65Block176)) (@treeBlock_merge 192 32 48 s65Check (@treeBlock_merge 192 16 16 s65Check s65Block192 s65Block208) (@treeBlock_merge 224 16 32 s65Check s65Block224 (@treeBlock_merge 240 16 16 s65Check s65Block240 s65Block256))))) (@treeBlock_merge 272 144 141 s65Check (@treeBlock_merge 272 64 80 s65Check (@treeBlock_merge 272 32 32 s65Check (@treeBlock_merge 272 16 16 s65Check s65Block272 s65Block288) (@treeBlock_merge 304 16 16 s65Check s65Block304 s65Block320)) (@treeBlock_merge 336 32 48 s65Check (@treeBlock_merge 336 16 16 s65Check s65Block336 s65Block352) (@treeBlock_merge 368 16 32 s65Check s65Block368 (@treeBlock_merge 384 16 16 s65Check s65Block384 s65Block400)))) (@treeBlock_merge 416 64 77 s65Check (@treeBlock_merge 416 32 32 s65Check (@treeBlock_merge 416 16 16 s65Check s65Block416 s65Block432) (@treeBlock_merge 448 16 16 s65Check s65Block448 s65Block464)) (@treeBlock_merge 480 32 45 s65Check (@treeBlock_merge 480 16 16 s65Check s65Block480 s65Block496) (@treeBlock_merge 512 16 29 s65Check s65Block512 (@treeBlock_merge 528 16 13 s65Check s65Block528 s65Block544))))))
theorem s65Known : Known s65Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s12Stock) s14Stock) s5Stock) s16Stock) s29Stock) s9Stock) s30Stock) s26Stock) s7Stock) s57Stock) s22Stock) s33Stock) s24Stock) s35Stock) s1Stock) s50Stock) s27Stock) s47Stock) s56Stock) s45Stock) s42Stock) s43Stock) s59Stock) s39Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Stock : CapLower s65Mask s65StockWords s65Goal 20 := by
  apply dagCapLower _ _ _ _ s65Autos _ _ _ s65Known _ s65Roots s65Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s65StockWords; decide +kernel
  · decide +kernel
  · simp only [s65Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s66Mask : Nat := 0xffff0000ffff0000ffff0000ffff0000
abbrev s66Goal : Nat := sGoal &&& s66Mask
abbrev s66StockWords : List Nat := projectDAGStock s66Mask sBase [0, 1, 2, 3, 5, 6]
def s66Fact : (Nat × List Nat × Nat × Nat) := (s66Mask, s66StockWords, 18, s66Goal)
def s66Witnesses := unpackWitnesses s66StockWords [14576, 27476, 43858, 56368, 72728, 92950]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Stock : CapLower s66Mask s66StockWords s66Goal 18 := by
  apply essentialLift (witnesses := s66Witnesses) (cut := s55Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s55StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s55Stock
  · decide +kernel
def s67Mask : Nat := 0xffffffff00000000ffffffff00000000
abbrev s67Goal : Nat := sGoal &&& s67Mask
abbrev s67StockWords : List Nat := projectDAGStock s67Mask sBase [0, 1, 2, 3, 4, 6]
def s67Fact : (Nat × List Nat × Nat × Nat) := (s67Mask, s67StockWords, 12, s67Goal)
def s67Witnesses := unpackWitnesses s67StockWords [14576, 29024, 45664, 56368, 72744, 94498]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Stock : CapLower s67Mask s67StockWords s67Goal 12 := by
  apply essentialLift (witnesses := s67Witnesses) (cut := s29Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s29StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s29Stock
  · decide +kernel
def s68Mask : Nat := 0xffffffffffffffff0000000000000000
abbrev s68Goal : Nat := sGoal &&& s68Mask
abbrev s68StockWords : List Nat := projectDAGStock s68Mask sBase [0, 1, 2, 3, 4, 5]
def s68Fact : (Nat × List Nat × Nat × Nat) := (s68Mask, s68StockWords, 16, s68Goal)
def s68Witnesses := unpackWitnesses s68StockWords [14576, 27476, 43858, 60496, 76614, 94530]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68Stock : CapLower s68Mask s68StockWords s68Goal 16 := by
  apply essentialLift (witnesses := s68Witnesses) (cut := s27Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s27StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s27Stock
  · decide +kernel
def s69Mask : Nat := 0xffffffffffffffffffffffffffffffff
abbrev s69Goal : Nat := sGoal &&& s69Mask
abbrev s69StockWords : List Nat := projectDAGStock s69Mask sBase [0, 1, 2, 3, 4, 5, 6]
def s69Cuts : List (Nat × List Nat × Nat × Nat) := [s64Fact, s65Fact, s66Fact, s63Fact, s61Fact, s51Fact, s68Fact, s62Fact, s46Fact, s44Fact, s38Fact, s18Fact, s49Fact, s21Fact, s25Fact, s23Fact, s60Fact, s67Fact, s53Fact, s6Fact, s15Fact, s13Fact, s8Fact, s2Fact, s34Fact, s10Fact, s4Fact, s54Fact, s31Fact, s32Fact]
def s69Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[86, 87, 113, 56, 88, 98, 100, 57, 89, 99, 101, 58, 97, 96, 24, 25, 81, 49, 112, 83, 85, 82, 84, 70], rfl⟩
def s69Sample : (Nat × Nat) := (0xa7c78626d5b0e566e4fbf9f5e9dbe15b858558aaf131624d9a9d276e5bb0ebd58f34eb68f27dd3f7e76630e2a568d90e5c678d6bda78d8f1e1ca972997173e5fba95a3ef5bbf65cb8786f5e66cd1ab0f1e1d1264a3c63562d5aaddab5cf3e33654b98f9e9d7c38d5eb8f5f87166ef4ed, 64)
def s69Witnesses := unpackWitnesses s69StockWords [14576, 27476, 43858, 56368, 72744, 89112, 109334]
def s69Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x8e404720239011c808e404720239011c808e404720239011c808e404720239011c808e404710638031c008de0c6e0636051b008d8046c0236011b008d8046c0236011b008d8046c0236011b008d8046c0236011b008d8046c0236011b008d60c6a0635011a808d4046906340319c18ce046702338119818ca0c6502328119408ca046502328119018c8046306318118818c4046202310118808c20c6102308118408c2046102308118018c0046002300118008be0c5e062e8317408ba045d022e8117408ba045c062d8316818b4045a022c8316018ac14540a298314c08a6045302290314418a00c4f0627031341896144a06238710c488214410220810fc287c0c3d061d070e808740439061c810dc286a14340618870c4086204300617050b8085c042d0615070a0284c1421161081080183e0c1f020f8107c083e041f020f8107c083e041f020f8107c083e041f020f8107c083e041f020f8107c083e041f020f8107c083e041f020f03078083a0c1d020e81074083a041d020e8107408380c1b060d8106c0836041a060c8305c282e0417020b8105c082e0416060a8305408280c1306098104c0826041302098104c0826041302088503c281a140c06050502418100c0706038101c080a14020dff08ff027f803fa09fc82fdc27ee03f701fb80fdc07ea13f501fa02fcc17e603f301f884fc017de0bed09f584fa427d203e901f402f9c17ce03e509f202f8827c013df05ef02f7807bc03de01ef00f7807b813da09eb86f5037a803d401e982f40379c13c915e402f1c178e03c701e302f18078a0bc501e202f0c178603c109e002efc177e03bf01df80ef427780bbb05dd02ee8077403ba01dd00ee8077013b705da84ed017660bae15d700eb807561ba711d188e84273e139f01ce84e6c27340b9905cc02e5c172e039509ca02e4437200b9001c800e38271c038d05c602e2c1716038909c384e1427080b8209c082df836ee3b7215b786db816d8136b05b388d9036bc335b0dad80d5c46a81b5011a48ed1c26881b42099f86cfc06742b38099b82cb89650331e298a92c50161e2b0f018780c381614230515800abb925d61aea057482b9835c22add116a12b20c5823ac0055f04af4157612b7115b02ad0256412b1055784ab815522aa8055382a94254a02a1115080a78353c0299154c80a60152e0a97014b80a5c05281a8a294500a20250c12840941049f844fa0a7a0d3c829e014ec127019370499c74c6225e152e0496c14b2125511269092c2492123f291d888e03464322b1d15028a0244e0a25090f0e86c3422520c150408810440021fb14fc847dc23e621ee14f58679463c029d52ce906734539809cb04e502718438619be14dd866dc436429ab1cd20e6882340119e08cc0c65c132c099504c70e60cb2fc297b0cbc065d822ea09720cb7865a852d4016808b30458842b6395518a888540129c114c08a38a4ecc26a312c248e9e401d1d2b8c788600e2d8a15658a1284a982111100207628341c168e09a6845201d940e03050801d2c00b80001 0x40d05102c1440d05102c1440c3d1028e84083a1018dc40905102414409351019b04069f1010dc4049f10133e402361009a840305100c14403350fb8f4400370ff8dc3fc37100289401350ffb483fed28ff1b03fc9f0fe8dc3f8370fd8dc3f4370fc8dc3faa50fe27c3f49c0fda7c3fb024fd2723f03f8fe34a3f6cf8fd28a3f26f8fca723ee3f8fc28a3ee6f8e01aa3df050f7b49bb6724ed9093ecd54fab553e4d24fa3553e2d24fb1e03e1380fa8f43e83a0f99243e7380f727c3df050f84e03e43d0f88e8bd6750f5914bb4754ed1153ded06f81cb3e042cdf0df36e36cf7c143df350f710e3da3a0f627c3d8d20f5c143d7050f5cd43d4750f540a3d5050f4a7c3d2d20f43543cea50f44d43c2720f3cd43c0720f2a7c3cd080ef9e03cd080f34d53c89f0f2b543c8d20f2cd43c8d20ef1c83c8d28f19aa3b8428ec8fe3c6d20f12883c2d50f02943bed54efcd53bc9f0ef34a3ba6a8ee27c3b8d20edcd43ae3a0eb0e83b7050ed4e03aa3a0ed4e03a83a0ed5a03a63a0e90e83a2370ec10238c3a8e80dc3b29f0e78dc3b2d20e70dc3b0370cf0dc3aed50eb2943aad54ea3493ab354e9c0a3a49f0ea4d63a7058e28ea3843d0e934a39c408e88ea39a408e08ea3a1028e7a7d39c698e690a33c3f0dc9aa3706a8e6295399680e5b60397354e4b48390cf0e433e394d20e4c20390d80e4cd538e428e44d538ed20e28dc388370e3c0a386370e10dc38c370e2b3f388a28e1a723846c8e090ab72720dc90836c360dea8ab806f8e00fe36a360de28ab706f8dc0fe368360dfa74366360df4e0364360df4e0362360df5a0360360dda8835e360d70d8358360dec20378d80d58d8376d60dd274354360d48d8373080dc36036c6a0da9a83686a0dbce03646a0dbce03626a0dbda03606a0d79a835c6a0d290e35a370db35536ad50da294364d54d8b4935e9c8d61d6356728d99be32e3a8d94d5361028d727c344438cb0ea363358d841632a3a8d51ca352728c90f43223d0d7c0b35cd28d010235a3a8d640b33e408c80ea35702cd528b3529fcce90231e3a8cf0dc350d54d3272346370d45a034f050d2a7c344370d3c163489f0d08dc34d358d2b56348d20d00dc347028d128b3429f4d01a633e428cf0fc33a3c8ce36032e370cdb48332cf0cb0dc334d20ca8dc339354ccb3e328370cdc16335028ccb56330a28c98dc330cf8c90dc322370cbc0b32cd2ccab3f328a28c9a723246f8c89b2320428c78fe31b354bb40a9f86f47e0fd1b437c628db319024bb33fa6e70e8e1bfb1c6cc9b9032383fcc70f31b237c620db2fecfe9b1c3a366fe7d9b326c40c8d8ff1f63cc6c0df18636cbf33f31ad54c63542fad268d1c9234424c5b4930ad84c5355312750c40fc309084be415310730c38f430c3a0bdc14aaa786a69e02aa484a69202f5058bcc14306d68af27ca6876e8c9d7b0a73ec21cbb026ce789ab26846c8c91730a43cc210b3023cc788eb1ac37c608db307054bc33e1aa37caea88305028c0da12b8d20c011a2fb350bb4202fea82bf1e02fc480beda42f50828c1d5230454bdc162f3050bbb59a9875abe1cb298458be10b1a837c600db2f7358bd4d52f3350bc40e2ead64bb341a9675a8b9cb2964588b90b1a637c5f8db2ef350bb4202eb050b93542e8a82b99e02e6480b9424a94758a51162e09c0b8c162c0a28b83402dea92b71a82dc3a0b68f02da700b60e82d2d24b3b3d2d6cfcb440a2ced28b533f2d3380b44202ced82b31e02cc480b333f2caa00b23491a437cb1b552c2d26a41d4290450b1da02c5050b0b542c5058b0b562bea2aa39d628e458b03402bed24af3541a237c5f0db2bd024aeb3fa5a70e8a1bfab86cc969032283fcae0f31a037c5e8db2b6d288990a2b49fe959032b2d24abb3d2b1028abb4a2b3380ac4202aed80ab1e02accfcaac211926a8a99182ab684aa10023e738a890e2a7058a93492a29caa31d62a0728640de29ed28a733e29ad54a6349294cf67c9b32864349090127637ca6cd5297028a534a28a750a64d6297058a5356288758a48f5291350a3b4928240e8f28e28c738a2b49288cfea01c328040c90cd6287058a13492829c8a01d627e7289f1c82743789eb4a278cf89dcd72744389c41926ad5498b49260a54972722547589c9ca2424589090a2203f89c4d426ed809b2a02527209a361266d54941d426b6809a4e126505098b5425a9f0939d426735c99416262d5897a7d2589f09011621e428931d4261680929d424875097c14246750974d625ad5896348244720959aa23e458870fe2553588f11621a3f894c0f25102c93b4b24ccfc92a8b2489fc91a732449c88e90a2183f890cd6240d248fa7223c7588e9c82353508e420236d80830e82356908cc21231054828e82336848bcd6228d20820e82316888bce21c46d8858f62063a08b0f42043a0841002023a06f9c020e4008a8f42003a08a41621c738899b62243d87f8e821a7386f1b62223a0884d621ed248727221a758861c81fa37085c0b214d5884b3e210a2883a7e20d03c82c0b208d2c81b3f204a2c80a7f2009cc7fa721fc7287e9021ba3a87e4201f6d80639aa1f2a88631aa1ee4687d10e1e83d87b11a1ea4687ccd71f13587bc171eca5c7aa7f1e935c79b561e4d2878c211e0d80773541d8d2075b3e1e3684753481d0cf076b561d2d2073b3c1c4458784d51ded387634a1d0cf87090a1dd35876c0b1d8d5873b3e1cc9f8729d61c845875cd71d505874c0a1d0d5873b4a1c64587010a1ccd286f90a1cad286f10a1c8d2871b3e1c502c70b561c0cf86fa7e1bc7586e8dc1b63a06e3491b6cfc6d4211b30806c36019aa2a639be18e3f85d8d81ad0846a4151a2cf867aa2198a586ba8a99278a631be192488630fe1743606b5a11a73586ac1a1a0d205c8d81a968869ce21703606935a196a585b8d8194a585b0d816a36068cd71a10585a0d819f35c6728e16636066cdb19935c65b57194d2c590d819335c6410e18f36c634d718b08462420186d805d9a81830846041517ccf85d1a81604686110e1563d860da117f3585eb481726a05791a1543d8605a217f3885c1a81523d85b9a816c6a05290016a6a05210017d35c5ec161686a05690e1783d85dc0f17502c5cb4b170cfc5ba8b16c9fc5aa731689c8599ca1646f8561021463a858cd616105c57b5715cd2456a7215837055cd715505c54c0b150d5853b4a14ccf852a8a1489f8518dc13d02451355142d504933f140a524f9d48b070e261bf8806cc4f9140b040c260ff0803cc160df03e36c4f4d9130d5c4bb55122d2c4834913acfc4633d0f8a3c4e283136a04392728d275e319d68ae73e259cb93470e4c9bf87e6ce1c9ab0d245c319160ae43c2590b13440c4c8ff07e3cc1c8eb05637c0f0db13135c4bcd511f0284b34e12ad2c4634a0f6a3c38a7c1289d6341d78c475a2b1cf89472e499b38706ac341170c44582b10f09442c498f30703ac150df03a36c494db12335c484d611f0584735b11ad5c46356104a6c402970f0a3c3ba8b1169dc452751129ce359db8ce75e309d68a873e249cb9106de439b386e6ae179a70d646c339170c24582a10f09242c440f710e3cc1b8eb05e39c148df03836c4341510b05042355106d504133f9027504091410102c3fa8e8a673e241cb87c6fc2990f09042c1f0ff05037c0d8db0fd35c3ecd60f905c3db570f4d2c3cb490f0cfc3b27e0ea9ca301d60c04583bc0b0ecd3a291cf88e72e1e9bf0a443c2390b07a3fc138df03436c3ab4e0e8a3a289cf88c72e199b58e66a02890f08c42c198f50e63a0130df03236c3940b0e2d28382838cc72e2f9ca8a070e229bf8de6ae371aa0cc42c2f90a0a040c228ff0de3ac370ea04a37c0c0db0db054363550d6cfc351d40d335c344170cf02c3333e8bca58269ce0626d8109aa0ca438320f60c702c3134b0c2cfc302830be9c82f1cb0ba72a279c38886fe1e1b38646ac2e1030b63ac2d0df0b33582c41b0af05c2b3570aad242a33f0a6a5c2927f0a29cc2827209e758271c809a458218fe09936c25cd709505c24c0b090d5c23b4b08ccfc22b3e088a58219ce0606d8210f60823a0204db07f35c1f35707ad2c1e2960406a81d90e0743d81ccd707105c1bc0b06cd581ab4a068cf819a7e0647581891606042817c0b05c438168e805936c15cd705505c14c0b050d5c13b4b04ccfc12b3e048a5811a8a0449fa109d68406f8109160403f80b8d803f36c0f4d703b05c0e40b036d5c0d34b032cfc0c33e02e6a00b10e02a3d80a40f02702c0934b022cfc0828f01ea2c0728301a9fc062730169ca051cf81272e041ca80e70e031bf80a6ce021ab80669c0510f01242c0410a00e40c030ff00a3cc020eb00639c010df00236c0007f 17 6 11 10 1 6
def s69Data : (Nat → Nat × Nat) := fun i => decodeNode 9 20 0x1e9f11d1f19a9d44f9cf67dc49a9b19a9a3695a24f9a1813956959467d94515944e5935159037d903c1861e9851d1859c1811e97d1d17d2177a9a97721d5d1d15b691529a94c82945691429a9389a9379ab339a92e6952d6912c5112c6a92a5292a9ab286952335523691208291bb41186910f1b90e6a907529079ab059ad0482d04695001d500814fe4fafe34cfe214feb40f79aaf4690f09aaeb9aae9814e11b8df67ede514de4e4de364de214de1fcda4e8d8b40d4840ce6c0ce6b0cc4e8cc840c86c0c8b40c06aabc6a8bc528bc37cbb9aaba9acb982cb9816b5694b51d4b5816b4816b3516b34feb3b40b082caf9acae6acae690ae814ad516ad4faad34cad214ad1f8ad1e4ad9aaa982ca7814a76aca767ca6816a4696a467ea4514a44e4a437ca4364a4214a41fca41e6a26aa9f6a89f6929c6aa9b3a89b3989a1e89a1d09a21e982169882a9781495b4294234945409324093b4892216919ac909aa909a89081c909a88f8408f8288f5408f2408f8488e82c8b6808a5488a1d08a380881d08867e8667e849c083840836c08367e825008169280b407c82c7a6ac7a68078692778127267e721e672694704fe6f9c06c8406c6c06c67e6bb42692006882c66692664e466394666946567c659aa639ac6282c626ac621ea629a8616926139c5f6925e67e5e82c5d6925d4e45d3ac5d3945d3905d6945c67c5c9ae5b21c5b3945a9a8596c05954059b40579c2579ae5682c566ac56b4054828529ac516ac5169051354519ac5081e4f8164f6964f67e4f5164f4fe4f4e64f4e44f9ac4e6924e4e44e3ac4e3904e8404d6c04db484cb424bb444a9c44a1e8491e84782c4636c461ec461d0459ac44692444e4443ac4439044816436ac4367c43514434fc4381e42816426964267e42516424fe424e6424e4423944220442840416c04121c409ae3d9ac3c82e3c52e3c4fe3c9ae3b6ac3b6943bb42399aa3769c379ac36816366ac369ae3582c35814356ac356943569434694336943267c32816316ac3167c314fc313ac311b8316922f67e2e8422d8402d6c02d5142cb422b8342bb442a9c42a6b4299ae2682c269ae2551c259b6249ae246ae24696249ae2221c229b6219ae2184220840206c02021c1fb421eb441d9c41d9ae1982c191ec1981e18816186961867e18516184fe184e6184e4183941837c189ac1782e176ae17692174e4171b8179ae1682e16816166ac166941667c16514164fc161b8166aa156a81552815228159b21467e145061450214206141fe149ae139aa1369c13696134ea131e6139b6129ae129ac1282c126b6126ae126ac124ee124ea124e6121ee121e61282a11828116aa116a81167e11228118161051c109ae0f9ac0f82e0f6ae0f6960f6920f67e0f8160e69c0e69c0d51c0d1d00d8160c6940c5060c1d60c1d40c82a0b6aa0b67e0b3a80b9ae0a82e0a8160a67c0a21c0a1ec0a816096960967e09506094e4093960939409206091d6091be099ac088360882e086ae086920867e0852e084fe084e6084e4083ac083900822c089b6079ae0782e07816076ae076960767e0767c0752c0739c071ec071d0079b6069ae066ae066960652c0621c061ec069ae0582e05816056ac056940567c054fc053ac0522c05214058160421c041d0049b6039ae0382e03816036ae036960367e0367c0352c03514034fc0322c031fc039b6029ae0282e02816026ae026960267e0267c023500221c021ec0281e01816016960167e0151e0151601506014fe014e6014e40121e012160121401206011fe011e6011d6011ce011be011b6010fe00 i
def s69Tags := dagTraceTags s69Mask 64 (dagTagBases s69StockWords 0xf3ff977becfffafddc33f9afdbdf85b7afde6ed5f7e6ff4e0d4dfe943f5817133683ef743b337cc967a1134adda86cfa9f14560f03249bff 0xd3d71562e45ed8ed78e0b80d99ef0137edda4adbc7e2be46062df7943a1807112613ef743b317c88af21072a5fa064da9f14d60f0b249bfb 64) 23 s69Data
def s69States := dagTrace s69Mask s69StockWords 23 s69Data
def s69Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s69Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s69MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [4]), s69Move0Map, s69Move0Inverse)]
def s69Moves := dagMoves s69MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Autos : DagMovesOK s69Mask s69Goal 128 s69Moves := dagMovesOfCheck (by decide +kernel)
def s69Check := dagCheckNode s69Mask s69Goal s69Chart (dagKnownCloses s69Goal s69Cuts) 519 s69States s69Moves s69Links s69Sample s69Tags
def s69RootAt (token : Nat) : Bool :=
  let s := rootState s69StockWords 23 token
  !dagAllowedRoot s69Witnesses s.2.1 || dagLocal s69Mask s69Goal s69Chart (dagKnownCloses s69Goal s69Cuts) s ||
  dagRef 519 s69States s69Moves s69Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69RootBlock0 : treeBlock 0 16 s69RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69RootBlock16 : treeBlock 16 16 s69RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69RootBlock32 : treeBlock 32 16 s69RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69RootBlock48 : treeBlock 48 16 s69RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69RootBlock64 : treeBlock 64 16 s69RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69RootBlock80 : treeBlock 80 16 s69RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69RootBlock96 : treeBlock 96 16 s69RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69RootBlock112 : treeBlock 112 16 s69RootAt = true := by decide +kernel
theorem s69Roots : dagCheckRoots s69Mask s69Goal s69Chart (dagKnownCloses s69Goal s69Cuts) s69Witnesses (dagRef 519 s69States s69Moves s69Links 0) s69StockWords 23 = true := (@treeBlock_merge 0 64 64 s69RootAt (@treeBlock_merge 0 32 32 s69RootAt (@treeBlock_merge 0 16 16 s69RootAt s69RootBlock0 s69RootBlock16) (@treeBlock_merge 32 16 16 s69RootAt s69RootBlock32 s69RootBlock48)) (@treeBlock_merge 64 32 32 s69RootAt (@treeBlock_merge 64 16 16 s69RootAt s69RootBlock64 s69RootBlock80) (@treeBlock_merge 96 16 16 s69RootAt s69RootBlock96 s69RootBlock112)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block0 : treeBlock 0 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block8 : treeBlock 8 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block16 : treeBlock 16 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block24 : treeBlock 24 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block32 : treeBlock 32 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block40 : treeBlock 40 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block48 : treeBlock 48 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block56 : treeBlock 56 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block64 : treeBlock 64 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block72 : treeBlock 72 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block80 : treeBlock 80 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block88 : treeBlock 88 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block96 : treeBlock 96 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block104 : treeBlock 104 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block112 : treeBlock 112 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block120 : treeBlock 120 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block128 : treeBlock 128 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block136 : treeBlock 136 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block144 : treeBlock 144 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block152 : treeBlock 152 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block160 : treeBlock 160 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block168 : treeBlock 168 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block176 : treeBlock 176 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block184 : treeBlock 184 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block192 : treeBlock 192 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block200 : treeBlock 200 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block208 : treeBlock 208 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block216 : treeBlock 216 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block224 : treeBlock 224 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block232 : treeBlock 232 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block240 : treeBlock 240 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block248 : treeBlock 248 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block256 : treeBlock 256 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block264 : treeBlock 264 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block272 : treeBlock 272 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block280 : treeBlock 280 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block288 : treeBlock 288 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block296 : treeBlock 296 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block304 : treeBlock 304 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block312 : treeBlock 312 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block320 : treeBlock 320 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block328 : treeBlock 328 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block336 : treeBlock 336 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block344 : treeBlock 344 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block352 : treeBlock 352 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block360 : treeBlock 360 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block368 : treeBlock 368 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block376 : treeBlock 376 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block384 : treeBlock 384 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block392 : treeBlock 392 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block400 : treeBlock 400 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block408 : treeBlock 408 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block416 : treeBlock 416 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block424 : treeBlock 424 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block432 : treeBlock 432 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block440 : treeBlock 440 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block448 : treeBlock 448 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block456 : treeBlock 456 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block464 : treeBlock 464 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block472 : treeBlock 472 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block480 : treeBlock 480 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block488 : treeBlock 488 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block496 : treeBlock 496 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block504 : treeBlock 504 8 s69Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block512 : treeBlock 512 7 s69Check = true := by decide +kernel
theorem s69Blocks : treeBlock 0 519 s69Check = true := (@treeBlock_merge 0 256 263 s69Check (@treeBlock_merge 0 128 128 s69Check (@treeBlock_merge 0 64 64 s69Check (@treeBlock_merge 0 32 32 s69Check (@treeBlock_merge 0 16 16 s69Check (@treeBlock_merge 0 8 8 s69Check s69Block0 s69Block8) (@treeBlock_merge 16 8 8 s69Check s69Block16 s69Block24)) (@treeBlock_merge 32 16 16 s69Check (@treeBlock_merge 32 8 8 s69Check s69Block32 s69Block40) (@treeBlock_merge 48 8 8 s69Check s69Block48 s69Block56))) (@treeBlock_merge 64 32 32 s69Check (@treeBlock_merge 64 16 16 s69Check (@treeBlock_merge 64 8 8 s69Check s69Block64 s69Block72) (@treeBlock_merge 80 8 8 s69Check s69Block80 s69Block88)) (@treeBlock_merge 96 16 16 s69Check (@treeBlock_merge 96 8 8 s69Check s69Block96 s69Block104) (@treeBlock_merge 112 8 8 s69Check s69Block112 s69Block120)))) (@treeBlock_merge 128 64 64 s69Check (@treeBlock_merge 128 32 32 s69Check (@treeBlock_merge 128 16 16 s69Check (@treeBlock_merge 128 8 8 s69Check s69Block128 s69Block136) (@treeBlock_merge 144 8 8 s69Check s69Block144 s69Block152)) (@treeBlock_merge 160 16 16 s69Check (@treeBlock_merge 160 8 8 s69Check s69Block160 s69Block168) (@treeBlock_merge 176 8 8 s69Check s69Block176 s69Block184))) (@treeBlock_merge 192 32 32 s69Check (@treeBlock_merge 192 16 16 s69Check (@treeBlock_merge 192 8 8 s69Check s69Block192 s69Block200) (@treeBlock_merge 208 8 8 s69Check s69Block208 s69Block216)) (@treeBlock_merge 224 16 16 s69Check (@treeBlock_merge 224 8 8 s69Check s69Block224 s69Block232) (@treeBlock_merge 240 8 8 s69Check s69Block240 s69Block248))))) (@treeBlock_merge 256 128 135 s69Check (@treeBlock_merge 256 64 64 s69Check (@treeBlock_merge 256 32 32 s69Check (@treeBlock_merge 256 16 16 s69Check (@treeBlock_merge 256 8 8 s69Check s69Block256 s69Block264) (@treeBlock_merge 272 8 8 s69Check s69Block272 s69Block280)) (@treeBlock_merge 288 16 16 s69Check (@treeBlock_merge 288 8 8 s69Check s69Block288 s69Block296) (@treeBlock_merge 304 8 8 s69Check s69Block304 s69Block312))) (@treeBlock_merge 320 32 32 s69Check (@treeBlock_merge 320 16 16 s69Check (@treeBlock_merge 320 8 8 s69Check s69Block320 s69Block328) (@treeBlock_merge 336 8 8 s69Check s69Block336 s69Block344)) (@treeBlock_merge 352 16 16 s69Check (@treeBlock_merge 352 8 8 s69Check s69Block352 s69Block360) (@treeBlock_merge 368 8 8 s69Check s69Block368 s69Block376)))) (@treeBlock_merge 384 64 71 s69Check (@treeBlock_merge 384 32 32 s69Check (@treeBlock_merge 384 16 16 s69Check (@treeBlock_merge 384 8 8 s69Check s69Block384 s69Block392) (@treeBlock_merge 400 8 8 s69Check s69Block400 s69Block408)) (@treeBlock_merge 416 16 16 s69Check (@treeBlock_merge 416 8 8 s69Check s69Block416 s69Block424) (@treeBlock_merge 432 8 8 s69Check s69Block432 s69Block440))) (@treeBlock_merge 448 32 39 s69Check (@treeBlock_merge 448 16 16 s69Check (@treeBlock_merge 448 8 8 s69Check s69Block448 s69Block456) (@treeBlock_merge 464 8 8 s69Check s69Block464 s69Block472)) (@treeBlock_merge 480 16 23 s69Check (@treeBlock_merge 480 8 8 s69Check s69Block480 s69Block488) (@treeBlock_merge 496 8 15 s69Check s69Block496 (@treeBlock_merge 504 8 7 s69Check s69Block504 s69Block512)))))))
theorem s69Known : Known s69Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s32Stock) s31Stock) s54Stock) s4Stock) s10Stock) s34Stock) s2Stock) s8Stock) s13Stock) s15Stock) s6Stock) s53Stock) s67Stock) s60Stock) s23Stock) s25Stock) s21Stock) s49Stock) s18Stock) s38Stock) s44Stock) s46Stock) s62Stock) s68Stock) s51Stock) s61Stock) s63Stock) s66Stock) s65Stock) s64Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Stock : CapLower s69Mask s69StockWords s69Goal 23 := by
  apply dagCapLower _ _ _ _ s69Autos _ _ _ s69Known _ s69Roots s69Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s69StockWords; decide +kernel
  · decide +kernel
  · simp only [s69Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [17, 14]⟩], 18⟩
def rawVec : List (BitVec 128) := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def goalVec : BitVec 128 := 0xfffefcfcffc00000ff00000000000000
def targetFn (x : Fin 7 → Bool) : Bool := (340277113539089258903861142525543710720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hRaw : hcsCheckPow (fun r => (rawVec.map fun v => v.getLsbD r) == List.ofFn fun j : Fin 7 => r.testBit j.val) 7 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hGoal : hcsCheckPow (fun r => goalVec.getLsbD r == targetFn (fun j : Fin 7 => r.testBit j.val)) 7 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 targetFn 12 := by
  have hFan : PEqualNP.MetaComplexity.FanInTwo witness := by simp [witness, PEqualNP.MetaComplexity.FanInTwo]
  exact ⟨witness, hFan, by decide, hcsUpper (n := 7) rawVec goalVec targetFn witness hFan hRaw hGoal (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 targetFn t → 12 ≤ t := by
  intro t h
  have root : CapLower (fullMask 128) (rawVec.map BitVec.toNat) goalVec.toNat 23 :=
    capLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s69Stock
  exact hcsLower (n := 7) rawVec goalVec 12 23 targetFn hRaw hGoal (by decide) (by decide) root t h
end PEqualNP.Outside.V_meta_104675__k12_aux

open PEqualNP.Outside.V_meta_104675__k12_aux in
theorem PEqualNP.Outside.V_meta_104675__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277113539089258903861142525543710720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277113539089258903861142525543710720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨upper, lower⟩
