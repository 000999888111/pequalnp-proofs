import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_121566_aux

-- Binary gate lower-bound lemmas from PEqualNP.Outside.L_meta_11237.
namespace Engine
abbrev Word := Nat
abbrev RowState := Nat × List Word × List (Word × Word × Word)
def insertWord (w : Word) (ws : List Word) : List Word :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

abbrev Bound := Nat × List Word × Nat × Word

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def AvailableWord (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

theorem restrictWord (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp

def AgreesAt (i j : Nat) (word : Word) : Prop :=
  word.testBit i = word.testBit j

def properWord (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b

variable {mask : Nat} {target : Word}

def wordRep (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬properWord mask w



def Masked (mask word : Nat) : Prop := word &&& mask = word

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


variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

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

def projectedStock (m : Word) (s : Finset (Word)) := insert 0 (insert m (visibleWords m s))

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

abbrev Witness := Word × Nat × Nat

def witnessWord (w : Witness) : Word := w.1

def essentialB (mask target : Word) (stock : List Word) (entry : Witness) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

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

def dagShift (mask : Word) (move : WordMove) (word : Word) : Word :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Word) (move : WordMove) : Nat → Word → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Word) (move : WordMove) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Word) (move : WordMove) (i : Nat) :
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

theorem dagShiftUniqueSpec {mask : Word} {move : WordMove} {n : Nat} {occupied : Word}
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

theorem dagShiftGates {mask : Word} {move : WordMove} {width : Nat}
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




def GateWordMono (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)

theorem gateMonoOfAvailable {mask : Nat} {bank : List Word} {w : Word}
    (av : AvailableWord mask bank w) : GateWordMono mask bank w :=
  ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

def normWord (mask w : Word) : Word :=
  if w < mask ^^^ w then w else mask ^^^ w

theorem xor_cancel_left (mask w : Word) : mask ^^^ (mask ^^^ w) = w := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem normWord_symm (mask w : Word) : normWord mask (mask ^^^ w) = normWord mask w := by
  unfold normWord
  rw [xor_cancel_left]
  by_cases h : w < mask ^^^ w
  · have h' : ¬(mask ^^^ w < w) := Nat.lt_asymm h
    simp [h, h']
  · by_cases h' : mask ^^^ w < w
    · simp [h, h']
    · have eq : w = mask ^^^ w := Nat.le_antisymm (Nat.le_of_not_lt h') (Nat.le_of_not_lt h)
      rw [if_neg h', if_neg h]; exact eq

theorem normWord_eq_or (mask w : Word) : normWord mask w = w ∨ normWord mask w = mask ^^^ w := by
  unfold normWord; split <;> simp

theorem normWord_idem (mask w : Word) : normWord mask (normWord mask w) = normWord mask w := by
  rcases normWord_eq_or mask w with h | h
  · rw [h, h]
  · rw [h, normWord_symm, h]

theorem normWord_zero (mask : Word) : normWord mask 0 = 0 := by
  unfold normWord
  rw [Nat.xor_zero]
  by_cases h : 0 < mask
  · rw [if_pos h]
  · have hm : mask = 0 := Nat.eq_zero_of_not_pos h
    rw [hm]; rfl

theorem normWord_mask (mask : Word) : normWord mask mask = 0 := by
  have h : normWord mask (mask ^^^ 0) = normWord mask 0 := normWord_symm mask 0
  rwa [Nat.xor_zero, normWord_zero] at h

theorem masked_xor {mask w : Word} (hw : Masked mask w) : Masked mask (mask ^^^ w) := by
  apply Nat.eq_of_testBit_eq; intro i
  have bit := congrArg (fun n : Nat => n.testBit i) hw
  simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
  cases hm : mask.testBit i <;> simp_all

theorem masked_norm {mask w : Word} (hw : Masked mask w) : Masked mask (normWord mask w) := by
  rcases normWord_eq_or mask w with h | h
  · rw [h]; exact hw
  · rw [h]; exact masked_xor hw

theorem proper_xor {mask w : Word} (hp : properWord mask w) : properWord mask (mask ^^^ w) := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg (fun x => mask ^^^ x) h
    rw [xor_cancel_left, Nat.xor_zero] at this
    exact hp.2 this
  · intro h
    have := congrArg (fun x => mask ^^^ x) h
    rw [xor_cancel_left, Nat.xor_self] at this
    exact hp.1 this

theorem proper_norm {mask w : Word} (hp : properWord mask w) : properWord mask (normWord mask w) := by
  rcases normWord_eq_or mask w with h | h
  · rw [h]; exact hp
  · rw [h]; exact proper_xor hp

theorem demorgan_and {mask a b : Word} (ma : Masked mask a) (mb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  have bb := congrArg (fun n : Nat => n.testBit i) mb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at ba bb ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem demorgan_or {mask a b : Word} (ma : Masked mask a) (mb : Masked mask b) :
    mask ^^^ (a ||| b) = (mask ^^^ a) &&& (mask ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  have bb := congrArg (fun n : Nat => n.testBit i) mb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at ba bb ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem masked_and_self_xor {mask a : Word} (ma : Masked mask a) : a &&& (mask ^^^ a) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at ba ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> simp_all

theorem masked_or_self_xor {mask a : Word} (ma : Masked mask a) : a ||| (mask ^^^ a) = mask := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at ba ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> simp_all

theorem masked_or_mask {mask a : Word} (ma : Masked mask a) : a ||| mask = mask := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  simp only [Nat.testBit_and, Nat.testBit_or] at ba ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> simp_all

def AvBin (mask : Word) (bank : List Word) (w : Word) : Prop :=
  w = 0 ∨ w = mask ∨ w ∈ bank ∨ (mask ^^^ w) ∈ bank

theorem avBin_not {mask : Word} {bank : List Word} {w : Word}
    (h : AvBin mask bank w) : AvBin mask bank (mask ^^^ w) := by
  rcases h with rfl | hmask | hm | hm
  · exact Or.inr (Or.inl (Nat.xor_zero mask))
  · rw [hmask]; exact Or.inl (Nat.xor_self mask)
  · exact Or.inr (Or.inr (Or.inr (by rwa [xor_cancel_left])))
  · exact Or.inr (Or.inr (Or.inl hm))

theorem avBin_weaken {mask : Word} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvBin mask big x) (av : AvBin mask small w) : AvBin mask big w := by
  rcases av with rfl | rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
  · simpa [xor_cancel_left] using avBin_not (sub (mask ^^^ w) h)

theorem avBin_of_av {mask : Word} {bank : List Word} {w : Word}
    (h : AvailableWord mask bank w) : AvBin mask bank w := by
  rcases h with rfl | rfl | hm
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl hm))

theorem masked_avBin {mask : Word} {bank : List Word} {w : Word}
    (all : ∀ x ∈ bank, Masked mask x) (av : AvBin mask bank w) : Masked mask w := by
  rcases av with rfl | rfl | hm | hm
  · simp [Masked]
  · simp [Masked]
  · exact all _ hm
  · simpa [xor_cancel_left] using masked_xor (all _ hm)

def GateBin (mask : Word) (bank : List Word) (out : Word) : Prop :=
  ∃ a b, AvBin mask bank a ∧ AvBin mask bank b ∧ (out = a &&& b ∨ out = a ||| b)

theorem gateBin_weaken {mask : Word} {small big : List Word} {out : Word}
    (sub : ∀ x ∈ small, AvBin mask big x) (g : GateBin mask small out) : GateBin mask big out := by
  rcases g with ⟨a, b, ha, hb, eq⟩
  exact ⟨a, b, avBin_weaken sub ha, avBin_weaken sub hb, eq⟩

theorem masked_gateBin {mask : Word} {bank : List Word} {out : Word}
    (all : ∀ x ∈ bank, Masked mask x) (g : GateBin mask bank out) : Masked mask out := by
  rcases g with ⟨a, b, ha, hb, rfl | rfl⟩
  · have ma := masked_avBin all ha; have mb := masked_avBin all hb
    simp only [Masked] at ma mb ⊢; rw [Nat.land_assoc, mb]
  · have ma := masked_avBin all ha; have mb := masked_avBin all hb
    apply Nat.eq_of_testBit_eq; intro i
    have ba := congrArg (fun n : Nat => n.testBit i) ma
    have bb := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at ba bb ⊢
    cases hm : mask.testBit i <;> simp_all

def WordBuildsBin (mask : Word) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateBin mask roots w ∧ WordBuildsBin mask (w :: roots) ws

def BinLower (mask : Word) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuildsBin mask roots values →
    AvBin mask (values ++ roots) target → minimum ≤ values.length

theorem buildsBin_weaken {mask : Word} {small big values : List Word}
    (supply : ∀ w ∈ small, AvBin mask big w) (build : WordBuildsBin mask small values) :
    WordBuildsBin mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateBin_weaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
    · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (supply _ hw)

theorem buildsBin_append {mask : Word} {roots first second : List Word}
    (left : WordBuildsBin mask roots first)
    (right : WordBuildsBin mask (first ++ roots) second) :
    WordBuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    exact buildsBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (by
      simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hx)))) right

def binOp4 (mask : Word) (op : Nat) (a b : Word) : Word :=
  if op == 0 then a &&& b
  else if op == 1 then a ||| b
  else if op == 2 then a &&& (mask ^^^ b)
  else (mask ^^^ a) &&& b

def normBinOp4 (mask : Word) (op : Nat) (a b : Word) : Word :=
  normWord mask (binOp4 mask op a b)

def swapOp4 (op : Nat) : Nat :=
  if op == 2 then 3 else if op == 3 then 2 else op

theorem swapOp4_lt {op : Nat} (h : op < 4) : swapOp4 op < 4 := by
  unfold swapOp4
  split
  · decide
  · split
    · decide
    · exact h

theorem binOp4_swap (mask : Word) {op : Nat} (hop : op < 4) (a b : Word) :
    binOp4 mask (swapOp4 op) b a = binOp4 mask op a b := by
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [binOp4, swapOp4, Nat.land_comm, Nat.lor_comm]

theorem normBinOp4_swap (mask : Word) {op : Nat} (hop : op < 4) (a b : Word) :
    normBinOp4 mask (swapOp4 op) b a = normBinOp4 mask op a b := by
  unfold normBinOp4; rw [binOp4_swap mask hop]

theorem gateBin_normBinOp4 {mask : Word} {bank : List Word} {op : Nat} {a b : Word}
    (hop : op < 4) (ma : Masked mask a) (mb : Masked mask b)
    (ha : AvBin mask bank a) (hb : AvBin mask bank b) :
    GateBin mask bank (normBinOp4 mask op a b) := by
  have hna := avBin_not ha
  have hnb := avBin_not hb
  have mna := masked_xor ma
  have mnb := masked_xor mb
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  unfold normBinOp4
  rcases normWord_eq_or mask (binOp4 mask op a b) with heq | heq
  · rw [heq]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨a, b, ha, hb, Or.inl rfl⟩
    · exact ⟨a, b, ha, hb, Or.inr rfl⟩
    · exact ⟨a, mask ^^^ b, ha, hnb, Or.inl rfl⟩
    · exact ⟨mask ^^^ a, b, hna, hb, Or.inl rfl⟩
  · rw [heq]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨mask ^^^ a, mask ^^^ b, hna, hnb, Or.inr (demorgan_and ma mb)⟩
    · exact ⟨mask ^^^ a, mask ^^^ b, hna, hnb, Or.inl (demorgan_or ma mb)⟩
    · refine ⟨mask ^^^ a, b, hna, hb, Or.inr ?_⟩
      change mask ^^^ (a &&& (mask ^^^ b)) = (mask ^^^ a) ||| b
      rw [demorgan_and ma mnb, xor_cancel_left]
    · refine ⟨a, mask ^^^ b, ha, hnb, Or.inr ?_⟩
      change mask ^^^ ((mask ^^^ a) &&& b) = a ||| (mask ^^^ b)
      rw [demorgan_and mna mb, xor_cancel_left]

def LiveBin (mask target : Word) : Nat → Finset Word → Prop
  | 0, S => S = {normWord mask target} ∧ properWord mask target
  | k + 1, S =>
    ∃ (U : Finset Word) (a b : Word) (op : Nat),
      op < 4 ∧ S = insert a (insert b U) ∧
      properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      normWord mask a = a ∧ normWord mask b = b ∧
      normBinOp4 mask op a b ∉ insert a (insert b U) ∧
      LiveBin mask target k (insert (normBinOp4 mask op a b) U)

theorem LiveBin.stop {mask target : Word} (hp : properWord mask target) :
    LiveBin mask target 0 {normWord mask target} := ⟨rfl, hp⟩

theorem LiveBin.step {mask target : Word} {k : Nat} {U : Finset Word} {a b : Word} {op : Nat}
    (hop : op < 4) (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (na : normWord mask a = a) (nb : normWord mask b = b)
    (hfresh : normBinOp4 mask op a b ∉ insert a (insert b U))
    (tail : LiveBin mask target k (insert (normBinOp4 mask op a b) U)) :
    LiveBin mask target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, op, hop, rfl, ha, hb, hab, na, nb, hfresh, tail⟩

theorem LiveBin.ind {mask target : Word}
    {motive : ∀ (k : Nat) (S : Finset Word), LiveBin mask target k S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 {normWord mask target} (LiveBin.stop hp))
    (step : ∀ {k : Nat} {U : Finset Word} {a b : Word} {op : Nat}
      (hop : op < 4) (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (na : normWord mask a = a) (nb : normWord mask b = b)
      (hfresh : normBinOp4 mask op a b ∉ insert a (insert b U))
      (tail : LiveBin mask target k (insert (normBinOp4 mask op a b) U)),
      motive k (insert (normBinOp4 mask op a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (LiveBin.step hop ha hb hab na nb hfresh tail))
    {k : Nat} {S : Finset Word} (h : LiveBin mask target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, op, hop, rfl, ha, hb, hab, na, nb, hf, tail⟩ := h
    exact step hop ha hb hab na nb hf tail (ih tail)

theorem liveBinProps {mask target : Word} {k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S) : ∀ a ∈ S, properWord mask a ∧ normWord mask a = a := by
  induction h using LiveBin.ind with
  | stop hp =>
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨proper_norm hp, normWord_idem mask target⟩
  | step hop ha hb hab na nb hf tail ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨⟨ha, na⟩, ⟨hb, nb⟩, fun w hw => ih w (Finset.mem_insert_of_mem hw)⟩

theorem liveBinSize {mask target : Word} {k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S) : S.card ≤ k + 1 := by
  induction h using LiveBin.ind with
  | stop => simp
  | @step k U a b op hop ha hb hab na nb hf tail ih =>
    have hu : normBinOp4 mask op a b ∉ U := fun hm =>
      hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    omega

def binWitness (mask : Word) (nws : List Word) (w : Word) : Prop :=
  ∃ op a b, op < 4 ∧ a ∈ nws ∧ b ∈ nws ∧ properWord mask a ∧ properWord mask b ∧
    normWord mask a = a ∧ normWord mask b = b ∧ a ≠ b ∧ w = normBinOp4 mask op a b

theorem classifyGateBin {mask : Word} {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateBin mask bank out) :
    wordRep mask (bank.map (normWord mask)) (normWord mask out) ∨
    binWitness mask (bank.map (normWord mask)) (normWord mask out) := by
  let nbank := bank.map (normWord mask)
  have c0 : wordRep mask nbank 0 := Or.inr fun h => h.1 rfl
  have cnorm (x : Word) (hx : AvBin mask bank x) :
      x = 0 ∨ x = mask ∨ (normWord mask x ∈ nbank ∧ properWord mask (normWord mask x)) := by
    by_cases hz : x = 0
    · exact Or.inl hz
    by_cases hm : x = mask
    · exact Or.inr (Or.inl hm)
    have hp : properWord mask x := ⟨hz, hm⟩
    refine Or.inr (Or.inr ⟨?_, proper_norm hp⟩)
    rcases (hx.resolve_left hz).resolve_left hm with hmem | hmem
    · exact List.mem_map_of_mem hmem
    · rw [← normWord_symm]; exact List.mem_map_of_mem hmem
  rcases g with ⟨a, b, ha, hb, eq⟩
  have ma := masked_avBin all ha
  have mb := masked_avBin all hb
  have trivial_word (w : Word) (hw : AvBin mask bank w) : wordRep mask nbank (normWord mask w) := by
    rcases cnorm w hw with rfl | rfl | ⟨hm, _⟩
    · rw [normWord_zero]; exact c0
    · rw [normWord_mask]; exact c0
    · exact Or.inl hm
  rcases cnorm a ha with rfl | rfl | ⟨hma, pa⟩
  · rcases eq with rfl | rfl
    · simp only [Nat.zero_and, normWord_zero]; exact Or.inl c0
    · simp only [Nat.zero_or]; exact Or.inl (trivial_word b hb)
  · rcases eq with rfl | rfl
    · rw [Nat.land_comm, mb]; exact Or.inl (trivial_word b hb)
    · rw [Nat.lor_comm, masked_or_mask mb, normWord_mask]; exact Or.inl c0
  rcases cnorm b hb with rfl | rfl | ⟨hmb, pb⟩
  · rcases eq with rfl | rfl
    · simp only [Nat.and_zero, normWord_zero]; exact Or.inl c0
    · simp only [Nat.or_zero]; exact Or.inl (trivial_word a ha)
  · rcases eq with rfl | rfl
    · rw [ma]; exact Or.inl (trivial_word a ha)
    · rw [masked_or_mask ma, normWord_mask]; exact Or.inl c0
  let na := normWord mask a
  let nb := normWord mask b
  have mna : Masked mask na := masked_norm ma
  have mnb : Masked mask nb := masked_norm mb
  by_cases same : na = nb
  · have hrel : b = a ∨ b = mask ^^^ a := by
      rcases normWord_eq_or mask a with ea | ea <;> rcases normWord_eq_or mask b with eb | eb
      · left; exact eb.symm.trans (same.symm.trans ea)
      · right
        have h1 : a = mask ^^^ b := ea.symm.trans (same.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1
        rw [xor_cancel_left] at this; exact this.symm
      · right; exact eb.symm.trans (same.symm.trans ea)
      · left
        have h1 : mask ^^^ a = mask ^^^ b := ea.symm.trans (same.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1
        rw [xor_cancel_left, xor_cancel_left] at this; exact this.symm
    rcases hrel with rfl | rfl <;> rcases eq with rfl | rfl
    · rw [Nat.and_self]; exact Or.inl (Or.inl hma)
    · rw [Nat.or_self]; exact Or.inl (Or.inl hma)
    · rw [masked_and_self_xor ma, normWord_zero]; exact Or.inl c0
    · rw [masked_or_self_xor ma, normWord_mask]; exact Or.inl c0
  -- General case: na ≠ nb, map all 8 sign/op combinations to op ∈ {0,1,2,3}!
  have ea : a = na ∨ a = mask ^^^ na := by
    rcases normWord_eq_or mask a with h | h
    · exact Or.inl h.symm
    · right; have := congrArg (fun z => mask ^^^ z) h; rw [xor_cancel_left] at this; exact this.symm
  have eb : b = nb ∨ b = mask ^^^ nb := by
    rcases normWord_eq_or mask b with h | h
    · exact Or.inl h.symm
    · right; have := congrArg (fun z => mask ^^^ z) h; rw [xor_cancel_left] at this; exact this.symm
  have mkWit (op : Nat) (hop : op < 4) (heq : normWord mask out = normBinOp4 mask op na nb) :
      binWitness mask nbank (normWord mask out) :=
    ⟨op, na, nb, hop, hma, hmb, pa, pb, normWord_idem mask a, normWord_idem mask b, same, heq⟩
  right
  rcases eq with hout | hout <;> rcases ea with hea | hea <;> rcases eb with heb | heb
  · exact mkWit 0 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 2 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 3 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 1 (by decide) (by rw [hout, hea, heb, ← demorgan_or mna mnb, normWord_symm]; rfl)
  · exact mkWit 1 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 3 (by decide) (by
      have h1 : mask ^^^ ((mask ^^^ na) &&& nb) = na ||| (mask ^^^ nb) := by
        rw [demorgan_and (masked_xor mna) mnb, xor_cancel_left]
      rw [hout, hea, heb, ← h1, normWord_symm]; rfl)
  · exact mkWit 2 (by decide) (by
      have h1 : mask ^^^ (na &&& (mask ^^^ nb)) = (mask ^^^ na) ||| nb := by
        rw [demorgan_and mna (masked_xor mnb), xor_cancel_left]
      rw [hout, hea, heb, ← h1, normWord_symm]; rfl)
  · exact mkWit 0 (by decide) (by rw [hout, hea, heb, ← demorgan_and mna mnb, normWord_symm]; rfl)

theorem pullBin {mask target : Word} {nws : List Word} {z : Word} {k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S)
    (hz : wordRep mask nws z ∨ binWitness mask nws z) (sub : ∀ a ∈ S, a ∈ nws ++ [z]) :
    ∃ k' S', k' ≤ k + 1 ∧ LiveBin mask target k' S' ∧ ∀ a ∈ S', a ∈ nws := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ nws
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      rcases (by simpa using sub a ha : a ∈ nws ∨ a = z) with hu | rfl
      · exact hu
      · exact hw
    · have hp := (liveBinProps h z hm).1
      rcases hz with hr | ⟨op, a, b, hop, ha, hb, pa, pb, na, nb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (normBinOp4 mask op a b)
        have ht : LiveBin mask target k (insert (normBinOp4 mask op a b) U) := by
          simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ nws := by
          intro v hv
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hmem
        have hf : normBinOp4 mask op a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨k + 1, insert a (insert b U), Nat.le_refl _,
          LiveBin.step hop pa pb hab na nb hf ht, by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

theorem extractBinLive {mask target : Word} {roots values : List Word}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuildsBin mask roots values)
    (hit : AvBin mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k S, k ≤ values.length ∧ LiveBin mask target k S ∧ ∀ w ∈ S, w ∈ roots.map (normWord mask) := by
  have hm : normWord mask target ∈ (values ++ roots).map (normWord mask) := by
    rcases (hit.resolve_left p.1).resolve_left p.2 with hmem | hmem
    · exact List.mem_map_of_mem hmem
    · rw [← normWord_symm]; exact List.mem_map_of_mem hmem
  induction values generalizing roots with
  | nil =>
    exact ⟨0, {normWord mask target}, Nat.zero_le _, LiveBin.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact masked_gateBin all builds.1
      · exact all _ hv
    have ht : AvBin mask (ws ++ w :: roots) target := by
      rcases hit with rfl | rfl | hmem | hmem
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hmem)))
      · exact Or.inr (Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hmem)))
    have hm' : normWord mask target ∈ (ws ++ w :: roots).map (normWord mask) := by
      rcases (ht.resolve_left p.1).resolve_left p.2 with hmem | hmem
      · exact List.mem_map_of_mem hmem
      · rw [← normWord_symm]; exact List.mem_map_of_mem hmem
    obtain ⟨k, S, hk, live, sub⟩ := ih next builds.2 ht hm'
    have available : ∀ v ∈ S, v ∈ roots.map (normWord mask) ++ [normWord mask w] := by
      intro v h
      simpa [List.map_cons, or_comm] using sub v h
    obtain ⟨k', S', hk', hl, hsub⟩ := pullBin live (classifyGateBin all builds.1) available
    exact ⟨k', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem agreesNorm {i j mask w : Word} (m : AgreesAt i j mask) (hw : AgreesAt i j w) :
    AgreesAt i j (normWord mask w) := by
  rcases normWord_eq_or mask w with h | h
  · rw [h]; exact hw
  · rw [h]; simp only [AgreesAt, Nat.testBit_xor] at m hw ⊢; rw [m, hw]

theorem liveBinAgrees {mask target : Word} {i j k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveBin.ind with
  | stop =>
    have hn := all _ (Finset.mem_singleton_self _)
    rcases normWord_eq_or mask target with h | h
    · rwa [h] at hn
    · rw [h] at hn
      change mask.testBit i = mask.testBit j at m
      change (mask ^^^ target).testBit i = (mask ^^^ target).testBit j at hn
      rw [Nat.testBit_xor, Nat.testBit_xor, m] at hn
      change target.testBit i = target.testBit j
      cases hmj : mask.testBit j <;> cases hti : target.testBit i <;> cases htj : target.testBit j <;> simp_all
  | @step k U a b op hop pa pb hab na nb hf tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · unfold normBinOp4
      apply agreesNorm m
      have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have mm : mask.testBit i = mask.testBit j := m
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl <;>
        simp [binOp4, AgreesAt, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, aa, bb, mm]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem essentialRequiredBin {mask target : Word} {stock : List Word} {entry : Witness}
    {S : Finset Word} {k : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock.map (normWord mask)) (live : LiveBin mask target k S) :
    normWord mask (witnessWord entry) ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp, mn⟩, tp⟩, tn⟩, unequal⟩, rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    obtain ⟨orig, omem, rfl⟩ := List.mem_map.mp (sub x hx)
    have horig : orig ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    have h := List.all_eq_true.mp rest orig omem
    have hag : AgreesAt p n orig := by simpa [horig, AgreesAt] using h
    exact agreesNorm (mp.trans mn.symm) hag
  have agree := liveBinAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

theorem essentialWordsInBin {mask target : Word} {stock : List Word} {witnesses : List Witness}
    {S : Finset Word} {k : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock.map (normWord mask)) (live : LiveBin mask target k S) :
    (witnesses.map (fun e => normWord mask (witnessWord e))).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequiredBin (List.all_eq_true.mp ok entry mem) sub live

theorem essentialLowerBin {mask target : Word} {stock : List Word} {witnesses : List Witness} {minimum : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (bound : minimum ≤ (witnesses.map (fun e => normWord mask (witnessWord e))).toFinset.card - 1) :
    BinLower mask stock target minimum := by
  intro values build hit
  obtain ⟨k, S, hk, live, sub⟩ := extractBinLive masked build hit proper
  have card := Finset.card_le_card (essentialWordsInBin ok sub live)
  have size := liveBinSize live
  omega

def buildableBin (m g : Word) : Nat → Finset Word → Prop
  | 0, s => g ∈ s ∨ (m ^^^ g) ∈ s
  | n + 1, s => buildableBin m g n s ∨
      ∃ a b, (a ∈ s ∨ m ^^^ a ∈ s) ∧ (b ∈ s ∨ m ^^^ b ∈ s) ∧
        ∃ d : Bool, buildableBin m g n (insert (binWord d a b) s)

theorem supplyPoolBin {m g : Word} {n : Nat} {s q : Finset Word}
    (sub : ∀ w ∈ s, w ∈ q ∨ m ^^^ w ∈ q) (h : buildableBin m g n s) : buildableBin m g n q := by
  induction n generalizing s q with
  | zero =>
    rcases h with h1 | h1
    · exact sub g h1
    · rcases sub (m ^^^ g) h1 with h2 | h2
      · exact Or.inr h2
      · rw [xor_cancel_left] at h2; exact Or.inl h2
  | succ n ih =>
    have subPair {x : Word} (hx : x ∈ s ∨ m ^^^ x ∈ s) : x ∈ q ∨ m ^^^ x ∈ q := by
      rcases hx with h1 | h1
      · exact sub x h1
      · rcases sub (m ^^^ x) h1 with h2 | h2
        · exact Or.inr h2
        · rw [xor_cancel_left] at h2; exact Or.inl h2
    rcases h with h | ⟨a, b, ha, hb, d, h⟩
    · exact Or.inl (ih sub h)
    · refine Or.inr ⟨a, b, subPair ha, subPair hb, d, ih ?_ h⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inl (Finset.mem_insert_self _ _)
      · rcases sub w hw with hq | hq
        · exact Or.inl (Finset.mem_insert_of_mem hq)
        · exact Or.inr (Finset.mem_insert_of_mem hq)

theorem buildableBinWords {mask goal n : Nat} {pool : Finset Word} {bank : List Word}
    (h : buildableBin mask goal n pool) (supply : ∀ w ∈ pool, AvBin mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuildsBin mask bank values ∧
      AvBin mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero =>
    refine ⟨[], Nat.le_refl _, trivial, ?_⟩
    rcases h with h1 | h1
    · exact supply goal h1
    · simpa [xor_cancel_left] using avBin_not (supply _ h1)
  | succ n ih =>
    have supPair {w : Word} (hw : w ∈ pool ∨ mask ^^^ w ∈ pool) : AvBin mask bank w := by
      rcases hw with h1 | h1
      · exact supply w h1
      · simpa [xor_cancel_left] using avBin_not (supply _ h1)
    rcases h with h | ⟨a, b, ha, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · let w := binWord d a b
      have g : GateBin mask bank w :=
        ⟨a, b, supPair ha, supPair hb, by cases d <;> simp [w, binWord]⟩
      have growing : ∀ v ∈ insert w pool, AvBin mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
        · exact avBin_weaken (fun _ hh => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hh)))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih h growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)))) hit

theorem cofBinOp4 {mask m : Word} (sub : mask &&& m = m) {op : Nat} (hop : op < 4) (a b : Word) :
    binOp4 mask op a b &&& m = binOp4 m op (a &&& m) (b &&& m) := by
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · exact cofBinary m a b false
  · exact cofBinary m a b true
  · change (a &&& (mask ^^^ b)) &&& m = (a &&& m) &&& (m ^^^ (b &&& m))
    rw [← cofNot sub b]; exact cofBinary m a (mask ^^^ b) false
  · change ((mask ^^^ a) &&& b) &&& m = (m ^^^ (a &&& m)) &&& (b &&& m)
    rw [← cofNot sub a]; exact cofBinary m (mask ^^^ a) b false

theorem flNorm {mask m : Word} (sub : mask &&& m = m) (a : Word) :
    maskedFlat m (normWord mask a) ↔ maskedFlat m a := by
  rcases normWord_eq_or mask a with h | h
  · rw [h]
  · rw [h]; exact flNot sub a

theorem flBothOp4 {mask m : Word} (sub : mask &&& m = m) {op : Nat} (hop : op < 4) {a b : Word}
    (ha : maskedFlat m a) (hb : maskedFlat m b) : maskedFlat m (normBinOp4 mask op a b) := by
  rw [normBinOp4, flNorm sub]
  unfold maskedFlat at *
  rw [cofBinOp4 sub hop]
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;>
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [binOp4, ha, hb]

theorem simpleBinOp4 {mask m : Word} (sub : mask &&& m = m) {op : Nat} (hop : op < 4) {a b : Word}
    (h : maskedFlat m a ∨ maskedFlat m b) :
    binOp4 mask op a b &&& m = 0 ∨ binOp4 mask op a b &&& m = m ∨
    binOp4 mask op a b &&& m = a &&& m ∨ binOp4 mask op a b &&& m = m ^^^ (a &&& m) ∨
    binOp4 mask op a b &&& m = b &&& m ∨ binOp4 mask op a b &&& m = m ^^^ (b &&& m) := by
  rw [cofBinOp4 sub hop]
  have top1 (x : Word) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]; simp
  have top2 (x : Word) : m ||| (x &&& m) = m := by rw [Nat.lor_comm]; exact masked_or_mask (restrictWord m x)
  have top3 (x : Word) : (m ^^^ (x &&& m)) &&& m = m ^^^ (x &&& m) :=
    masked_xor (restrictWord m x)
  have right1 (x : Word) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Word) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  have right3 (x : Word) : m &&& (m ^^^ (x &&& m)) = m ^^^ (x &&& m) := by
    rw [Nat.land_comm]; exact top3 x
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> rcases h with (ha | ha) | (hb | hb) <;>
    simp [binOp4, *, top1, top2, top3, right1, right2, right3]

theorem maskedBuildBin {mask goal : Word} {k : Nat} {s : Finset Word}
    (run : LiveBin mask goal k s) (m : Word) (submask : mask &&& m = m)
    (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n + (flatSet m s).card ≤ k ∧ buildableBin m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveBin.ind with
  | stop =>
    refine ⟨0, ?_, ?_⟩
    · have pgn : ¬ maskedFlat m (normWord mask goal) := by rwa [flNorm submask]
      simp only [flatSet, Finset.filter_singleton, pgn, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · rcases normWord_eq_or mask goal with h | h
      · left; simp [projectedStock, visibleWords, h]
      · right; rw [← cofNot submask goal, ← h]; simp [projectedStock, visibleWords]
  | @step k u a b op hop pa pb ab na nb fresh tail ih =>
    let v := normBinOp4 mask op a b
    obtain ⟨n, cap, built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n + (flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    have hv_rel : v &&& m = binOp4 mask op a b &&& m ∨
        v &&& m = m ^^^ (binOp4 mask op a b &&& m) := by
      rcases normWord_eq_or mask (binOp4 mask op a b) with h | h
      · left; simp [v, normBinOp4, h]
      · right; simp [v, normBinOp4, h, cofNot submask]
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k + 1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBothOp4 submask hop fa fb; simp only [vf, ite_true] at cap; omega | omega | tauto
      refine ⟨n, budget, supplyPoolBin ?_ built⟩
      intro w hw
      simp only [projectedStock, prIns, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | rfl | h
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · have sc := simpleBinOp4 submask hop simple
        rcases hv_rel with e | e <;> rw [e]
        · rcases sc with c | c | c | c | c | c <;> rw [c]
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rcases sc with c | c | c | c | c | c <;> rw [c]
          · exact Or.inl (Or.inr (Or.inl (Nat.xor_zero m)))
          · exact Or.inl (Or.inl (Nat.xor_self m))
          · exact Or.inr (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inl (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa, fb, ite_false] at ca cb
      have ha_in : a &&& m ∈ projectedStock m (insert a (insert b u)) := by simp [projectedStock, prIns]
      have hb_in : b &&& m ∈ projectedStock m (insert a (insert b u)) := by simp [projectedStock, prIns]
      have hna_in : m ^^^ (m ^^^ (a &&& m)) ∈ projectedStock m (insert a (insert b u)) := by
        rwa [xor_cancel_left]
      have hnb_in : m ^^^ (m ^^^ (b &&& m)) ∈ projectedStock m (insert a (insert b u)) := by
        rwa [xor_cancel_left]
      have mkStep {a' b' : Word} {d : Bool}
          (ha' : a' ∈ projectedStock m (insert a (insert b u)) ∨ m ^^^ a' ∈ projectedStock m (insert a (insert b u)))
          (hb' : b' ∈ projectedStock m (insert a (insert b u)) ∨ m ^^^ b' ∈ projectedStock m (insert a (insert b u)))
          (heq : binOp4 mask op a b &&& m = binWord d a' b') :
          ∃ n', n' + (flatSet m (insert a (insert b u))).card ≤ k + 1 ∧
            buildableBin m (goal &&& m) n' (projectedStock m (insert a (insert b u))) := by
        refine ⟨n + 1, by omega, Or.inr ⟨a', b', ha', hb', d, supplyPoolBin ?_ built⟩⟩
        intro w hw
        simp only [projectedStock, prIns, Finset.mem_insert] at hw ⊢
        rcases hw with rfl | rfl | rfl | h
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · rcases hv_rel with e | e
          · exact Or.inl (Or.inl (e.trans heq))
          · exact Or.inr (by rw [e, xor_cancel_left]; exact Or.inl heq)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · exact mkStep (d := false) (Or.inl ha_in) (Or.inl hb_in) (cofBinOp4 (op := 0) submask (by decide) a b)
      · exact mkStep (d := true) (Or.inl ha_in) (Or.inl hb_in) (cofBinOp4 (op := 1) submask (by decide) a b)
      · exact mkStep (d := false) (Or.inl ha_in) (Or.inr hnb_in) (cofBinOp4 (op := 2) submask (by decide) a b)
      · exact mkStep (d := false) (Or.inr hna_in) (Or.inl hb_in) (cofBinOp4 (op := 3) submask (by decide) a b)

def availableBinB (mask : Word) (bank : List Word) (w : Word) : Bool :=
  w == 0 || w == mask || bank.contains w || bank.contains (mask ^^^ w)

theorem availableBinB_spec {mask : Word} {bank : List Word} {v : Word} :
    availableBinB mask bank v = true ↔ AvBin mask bank v := by
  simp [availableBinB, AvBin, or_assoc]

def stockWordBin (mask : Word) (stock needed : List Word) (word : Word) : List Word :=
  let v := normWord mask (word &&& mask)
  if availableBinB mask stock v || needed.contains v then needed else v :: needed

def recipeStartBin (mask : Word) (stock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (stockWordBin mask stock seen word)) words) []

def recipeClosureBin (mask : Word) (stock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (normWord mask (out &&& mask)) then
        stockWordBin mask stock (stockWordBin mask stock seen a) b else seen))
    history start

def recipeGateBin (mask : Word) (bank : List Word) (w a b : Word) : Bool :=
  availableBinB mask bank a && availableBinB mask bank b &&
    (w == normWord mask (a &&& b) || w == normWord mask (a ||| b) ||
     w == normWord mask (a &&& (mask ^^^ b)) || w == normWord mask ((mask ^^^ a) &&& b))

theorem recipeGateBin_spec {mask : Word} {bank : List Word} {v a b : Word}
    (ma : Masked mask a) (mb : Masked mask b)
    (h : recipeGateBin mask bank v a b = true) : GateBin mask bank v := by
  simp only [recipeGateBin, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableBinB_spec] at h
  obtain ⟨⟨ha, hb⟩, eq⟩ := h
  rcases eq with ((rfl | rfl) | rfl) | rfl
  · exact gateBin_normBinOp4 (op := 0) (by decide) ma mb ha hb
  · exact gateBin_normBinOp4 (op := 1) (by decide) ma mb ha hb
  · exact gateBin_normBinOp4 (op := 2) (by decide) ma mb ha hb
  · exact gateBin_normBinOp4 (op := 3) (by decide) ma mb ha hb

def replayRecipesBin (mask : Word) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := normWord mask (w &&& mask)
      if needed.contains v && !availableBinB mask bank v &&
          recipeGateBin mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

theorem replayRecipesBinBuilds (mask : Word) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : WordBuildsBin mask bank (replayRecipesBin mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuildsBin mask bank
      (if needed.contains (normWord mask (w &&& mask)) && !availableBinB mask bank (normWord mask (w &&& mask)) &&
          recipeGateBin mask bank (normWord mask (w &&& mask)) (a &&& mask) (b &&& mask) then
        normWord mask (w &&& mask) :: replayRecipesBin mask needed recipes (normWord mask (w &&& mask) :: bank)
      else replayRecipesBin mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGateBin_spec (restrictWord mask a) (restrictWord mask b) (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _

def dagBoundClosesBin (target : Word) (state : RowState) (bound : Bound) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStartBin mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosureBin mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipesBin mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableBinB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)

def KnownBin (bounds : List Bound) : Prop :=
  ∀ bound ∈ bounds, BinLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

def BinViable (mask target : Word) (state : RowState) : Prop :=
  state.2.1.Nodup ∧ ∃ k, k ≤ state.1 ∧ LiveBin mask target k state.2.1.toFinset

theorem boundClosesBinSound {mask target : Word} {state : RowState} {bound : Bound}
    (known : BinLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : BinViable mask target state) :
    dagBoundClosesBin target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveBin mask target k ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let needed := recipeClosureBin cut stock history (recipeStartBin cut stock ws)
  let replay := replayRecipesBin cut needed history.reverse stock
  simp only [dagBoundClosesBin, dagForceWordEq, dagForceWordsEq, Nat.blt_eq,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have hlen : replay.length + (fuel - flatCount cut ws) < minimum := length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuildBin live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvBin cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableBinB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableBinWords build supply
  have both := buildsBin_append (replayRecipesBinBuilds cut needed history.reverse stock) built
  have hit : AvBin cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact avBin_weaken (fun v hv => Or.inr (Or.inr (Or.inl (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv)))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega

theorem buildsBinMap {m n : Word} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word}
    (supply : ∀ v ∈ roots, AvBin n bank (f v))
    {values : List Word} (h : WordBuildsBin m roots values) :
    WordBuildsBin n bank (values.map f) := by
  have av {bank roots : List Word} {v : Word}
      (src : ∀ v ∈ roots, AvBin n bank (f v))
      (h : AvBin m roots v) : AvBin n bank (f v) := by
    rcases h with rfl | rfl | hv | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
    · have h1 := src _ hv; rw [invert] at h1; simpa [xor_cancel_left] using avBin_not h1
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, b, ha, hb, eq | eq⟩
      · exact ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
      · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (supply _ hw)

theorem lowerBinMap {m n : Word} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word} {goal : Word} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvBin n bank (f v))
    (bound : BinLower n bank (f goal) minimum) :
    BinLower m roots goal minimum := by
  intro values build hit
  suffices AvBin n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsBinMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (Or.inl (List.mem_append_left _ (List.mem_map_of_mem hv))))
    · exact avBin_weaken (fun w hw => Or.inr (Or.inr (Or.inl (List.mem_append_right _ hw)))) (supply _ hr)
  · rcases List.mem_append.mp mem with hv | hr
    · have h1 : f (m ^^^ goal) ∈ values.map f ++ bank := List.mem_append_left _ (List.mem_map_of_mem hv)
      rw [invert] at h1
      exact Or.inr (Or.inr (Or.inr h1))
    · have h1 := supply _ hr
      rw [invert] at h1
      exact avBin_weaken (fun w hw => Or.inr (Or.inr (Or.inl (List.mem_append_right _ hw))))
        (by simpa [xor_cancel_left] using avBin_not h1)

theorem suppliesBinOfCheck {oldMask : Word} {old new : List Word} {rename : Word → Word}
    (h : new.all (fun w => availableBinB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvBin oldMask old (rename w) := by
  intro w hw
  exact availableBinB_spec.mp (List.all_eq_true.mp h w hw)

def dagShiftCheckBin (width mask goal oldMask oldGoal : Word) (stock old : List Word) (move : WordMove) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableBinB oldMask old (dagShift mask move w))

theorem dagShiftLowerBin {width mask goal oldMask oldGoal : Word} {stock old : List Word} {min : Nat}
    (move : WordMove) (origin : BinLower oldMask old oldGoal min)
    (ok : dagShiftCheckBin width mask goal oldMask oldGoal stock old move = true) :
    BinLower mask stock goal min := by
  simp only [dagShiftCheckBin, Bool.and_eq_true, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨bounded, unique⟩, masks⟩, goals⟩, supply⟩ := ok
  obtain ⟨andG, orG, xorG⟩ := dagShiftGates bounded unique
  have zero : dagShift mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr; rw [dagShiftLinear]; simp
  apply lowerBinMap (dagShift mask move) zero masks (fun w => by rw [xorG, masks]) andG orG (suppliesBinOfCheck supply)
  rwa [goals]


def gateTokenBin (a b op keep : Nat) : Nat := ((a * 64 + b) * 4 + op) * 4 + keep

theorem gateTokenBinFields {a b op keep : Nat} (hb : b < 64) (ho : op < 4) (hk : keep < 4) :
    gateTokenBin a b op keep % 4 = keep ∧
    gateTokenBin a b op keep / 4 % 4 = op ∧
    gateTokenBin a b op keep / (4 * 4 * 64) = a ∧
    gateTokenBin a b op keep / (4 * 4) % 64 = b := by
  unfold gateTokenBin; omega

def childStateBin (mask token : Nat) (state : RowState) : Option RowState :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 4
  let a := token / (4 * 4 * 64)
  let b := (token / (4 * 4)) % 64
  if fuel == 0 || b ≥ ws.length || a ≥ b then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := normBinOp4 mask op x y
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def HasChildBin (mask : Nat) (state child : RowState) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧ a < b ∧ b < state.2.1.length ∧ op < 4 ∧ keep < 4 ∧
    childStateBin mask (gateTokenBin a b op keep) state = some child

theorem binaryChildBin {mask fuel a b op : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x y : Word} {keep : Nat}
    (hop : op < 4) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (normBinOp4 mask op x y)) (fresh : normBinOp4 mask op x y ∉ ws) :
    childStateBin mask (gateTokenBin a b op keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (normBinOp4 mask op x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (normBinOp4 mask op x y, x, y) :: history) := by
  obtain ⟨ke, ope, aa, bb⟩ := gateTokenBinFields (a := a) hb64 hop hk
  simp only [childStateBin, ke, ope, aa, bb, hx, hy]
  simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, properWord]

theorem stepProgressBin {mask fuel k op : Nat} {x y target : Word} {U : Finset Word}
    {ws : List Word} {history : List (Word × Word × Word)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel) (hop : op < 4)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : normBinOp4 mask op x y ∉ insert x (insert y U))
    (tail : LiveBin mask target k (insert (normBinOp4 mask op x y) U)) :
    ∃ child, HasChildBin mask (fuel, ws, history) child ∧ BinViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := normBinOp4 mask op x y
  have p := (liveBinProps tail v (Finset.mem_insert_self _ _)).1
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep; cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : RowState := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, op, keep, ha, hab, hb, hop, keepLt, ?_⟩, ?_⟩
  · have eq := binaryChildBin (fuel := fuel) (history := history) hop hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveBin mask target k (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgressBin {mask target : Word} {state : RowState}
    (width : state.2.1.length ≤ 64) (h : BinViable mask target state) :
    normWord mask target ∈ state.2.1 ∨ ∃ child, HasChildBin mask state child ∧ BinViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨eq, _⟩ := live
    left
    change ws.toFinset = {normWord mask target} at eq
    rw [← List.mem_toFinset, eq]; simp
  | succ k =>
    right
    obtain ⟨U, x, y, op, hop, eq, px, py, xy, nx, ny, fresh, tail⟩ := live
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same; apply xy; rw [← getWord xm, same, getWord ym]
    by_cases hord : ws.idxOf x < ws.idxOf y
    · exact stepProgressBin nd width cap hop eq xy hord fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : normBinOp4 mask (swapOp4 op) y x ∉ insert y (insert x U) := by
        rw [normBinOp4_swap mask hop, Finset.insert_comm]; exact fresh
      have tail' : LiveBin mask target k (insert (normBinOp4 mask (swapOp4 op) y x) U) := by
        rw [normBinOp4_swap mask hop]; exact tail
      exact stepProgressBin nd width cap (swapOp4_lt hop) eq' xy.symm (by omega) fresh' tail'

theorem hcsGateWordMono {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or)
    (hlen : g.inputs.length ≤ 2) :
    GateWordMono (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) := Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact gateMonoOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateMonoOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateMonoOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateMonoOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen

def isNotOp : PEqualNP.CircuitLowerBounds.GateOp → Bool
  | PEqualNP.CircuitLowerBounds.GateOp.not => true
  | _ => false

def countNonNot : List PEqualNP.CircuitLowerBounds.Gate → Nat
  | [] => 0
  | g :: rest => (if isNotOp g.op then 0 else 1) + countNonNot rest

theorem countNonNot_le_sub {gs : List PEqualNP.CircuitLowerBounds.Gate}
    (h : ∃ g ∈ gs, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) :
    countNonNot gs + 1 ≤ gs.length := by
  induction gs with
  | nil => obtain ⟨_, hm, _⟩ := h; simp at hm
  | cons g gs ih =>
    have hle : ∀ l, countNonNot l ≤ l.length := by
      intro l; induction l with
      | nil => simp [countNonNot]
      | cons x xs ihx => simp only [countNonNot, List.length_cons]; cases isNotOp x.op <;> simp <;> omega
    obtain ⟨g', hm, hop⟩ := h
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [countNonNot, hop, isNotOp, ite_true, Nat.zero_add, List.length_cons]
      have := hle gs; omega
    · have := ih ⟨g', hm, hop⟩
      simp only [countNonNot, List.length_cons]
      cases isNotOp g.op <;> simp <;> omega

theorem hcsBuildsBin {rows : Nat} (raw : List (BitVec rows)) (bank : List Word)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (sub0 : ∀ v ∈ raw, AvBin (fullMask rows) bank v.toNat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length ≤ countNonNot gs ∧ WordBuildsBin (fullMask rows) bank vs ∧
      ∀ v ∈ gs.foldl hcsStep raw, AvBin (fullMask rows) (vs ++ bank) v.toNat := by
  induction gs generalizing raw bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, fun v hv => sub0 v hv⟩
  | cons g gs ih =>
    let v := hcsGateVal raw g
    have hg := hfan g List.mem_cons_self
    have hop := hg.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have avRaw (i : Nat) : AvBin (fullMask rows) bank (raw.getD i 0).toNat := by
      rw [List.getD_eq_getElem?_getD]
      cases h : raw[i]? with
      | none => exact Or.inl rfl
      | some a => exact sub0 a (List.mem_of_getElem? h)
    rcases hop with h_and | h_or | h_not
    · have gm : GateWordMono (fullMask rows) (raw.map BitVec.toNat) v.toNat :=
        hcsGateWordMono raw g (Or.inl h_and) hg.2
      have gbin : GateBin (fullMask rows) bank v.toNat := by
        rcases gm with ⟨a, b, ha, hb, eq⟩
        exact ⟨a, b, avBin_weaken (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (avBin_of_av ha),
          avBin_weaken (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (avBin_of_av hb), eq⟩
      have sub1 : ∀ u ∈ hcsStep raw g, AvBin (fullMask rows) (v.toNat :: bank) u.toNat := by
        intro u hu
        simp only [hcsStep, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (sub0 u hu)
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
      obtain ⟨xs, len, built, reach⟩ := ih (hcsStep raw g) (v.toNat :: bank) sub1 (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
      refine ⟨v.toNat :: xs, ?_, ⟨gbin, built⟩, fun u hu => ?_⟩
      · simp only [countNonNot, h_and, isNotOp, Bool.false_eq_true, ite_false, List.length_cons]; omega
      · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (by
          simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hx)))) (reach u hu)
    · have gm : GateWordMono (fullMask rows) (raw.map BitVec.toNat) v.toNat :=
        hcsGateWordMono raw g (Or.inr h_or) hg.2
      have gbin : GateBin (fullMask rows) bank v.toNat := by
        rcases gm with ⟨a, b, ha, hb, eq⟩
        exact ⟨a, b, avBin_weaken (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (avBin_of_av ha),
          avBin_weaken (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (avBin_of_av hb), eq⟩
      have sub1 : ∀ u ∈ hcsStep raw g, AvBin (fullMask rows) (v.toNat :: bank) u.toNat := by
        intro u hu
        simp only [hcsStep, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (sub0 u hu)
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
      obtain ⟨xs, len, built, reach⟩ := ih (hcsStep raw g) (v.toNat :: bank) sub1 (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
      refine ⟨v.toNat :: xs, ?_, ⟨gbin, built⟩, fun u hu => ?_⟩
      · simp only [countNonNot, h_or, isNotOp, Bool.false_eq_true, ite_false, List.length_cons]; omega
      · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (by
          simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hx)))) (reach u hu)
    · have hv : AvBin (fullMask rows) bank v.toNat := by
        obtain ⟨op, ins⟩ := g
        simp only at h_not; subst op
        cases ins with
        | nil =>
          have : v.toNat = fullMask rows ^^^ 0 := by simpa [v, hcsGateVal] using notNat (0 : BitVec rows)
          rw [this]; exact avBin_not (Or.inl rfl)
        | cons a _ =>
          have : v.toNat = fullMask rows ^^^ (raw.getD a 0).toNat := by
            simpa [v, hcsGateVal] using notNat (raw.getD a 0)
          rw [this]; exact avBin_not (avRaw a)
      have sub1 : ∀ u ∈ hcsStep raw g, AvBin (fullMask rows) bank u.toNat := by
        intro u hu
        simp only [hcsStep, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact sub0 u hu
        · exact hv
      obtain ⟨xs, len, built, reach⟩ := ih (hcsStep raw g) bank sub1 (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
      refine ⟨xs, ?_, built, reach⟩
      simp only [countNonNot, h_not, isNotOp, ite_true, Nat.zero_add]; exact len
end Engine


-- Shared truth tables and branch certificates for the binary gate lower bound.
namespace Edge121566.CertificateData
def v0 : Nat := 4294967295
def v1 : Nat := 4294897312
def v2 : Nat := 2863311530
def v3 : Nat := 3435973836
def v4 : Nat := 4042322160
def v5 : Nat := 4278255360
def v6 : Nat := 4294901760
def v7 : Nat := 1431655765
def v8 : Nat := 1145324612
def v9 : Nat := 1347440720
def v10 : Nat := 1426085120
def v11 : Nat := 1431633920
def v12 : Nat := 1431585792
def v13 : Nat := 858993459
def v14 : Nat := 572662306
def v15 : Nat := 808464432
def v16 : Nat := 855651072
def v17 : Nat := 858980352
def v18 : Nat := 858923552
def v19 : Nat := 252645135
def v20 : Nat := 168430090
def v21 : Nat := 202116108
def v22 : Nat := 251662080
def v23 : Nat := 252641280
def v24 : Nat := 252579328
def v25 : Nat := 16711935
def v26 : Nat := 11141290
def v27 : Nat := 13369548
def v28 : Nat := 15728880
def v29 : Nat := 16711680
def v30 : Nat := 16646304
def v31 : Nat := (1844*10000000000000000+6744073709551615)
def v32 : Nat := (1844*10000000000000000+6744069397737120)
def v33 : Nat := (1229*10000000000000000+7829382473034410)
def v34 : Nat := (1475*10000000000000000+7395258967641292)
def v35 : Nat := (1736*10000000000000000+1641481138401520)
def v36 : Nat := (1837*10000000000000000+4966859414961920)
def v37 : Nat := (1844*10000000000000000+6462603027742720)
def v38 : Nat := (1844*10000000000000000+6744069414584320)
def v39 : Nat := (614*10000000000000000+8914691236517205)
def v40 : Nat := (491*10000000000000000+9131752989213764)
def v41 : Nat := (578*10000000000000000+7213827046133840)
def v42 : Nat := (612*10000000000000000+4988953138320640)
def v43 : Nat := (614*10000000000000000+8820867675914240)
def v44 : Nat := (614*10000000000000000+8914689804861440)
def v45 : Nat := (614*10000000000000000+8914686924702720)
def v46 : Nat := (368*10000000000000000+9348814741910323)
def v47 : Nat := (245*10000000000000000+9565876494606882)
def v48 : Nat := (347*10000000000000000+2328296227680304)
def v49 : Nat := (367*10000000000000000+4993371882992384)
def v50 : Nat := (368*10000000000000000+9292520605548544)
def v51 : Nat := (368*10000000000000000+9348813882916864)
def v52 : Nat := (368*10000000000000000+9348810430095904)
def v53 : Nat := 71777214294589695
def v54 : Nat := 47851476196393130
def v55 : Nat := 57421771435671756
def v56 : Nat := 67555025218437360
def v57 : Nat := 71776119077928960
def v58 : Nat := 71777214277877760
def v59 : Nat := 71777209999556768
def v60 : Nat := 281470681808895
def v61 : Nat := 187647121205930
def v62 : Nat := 225176545447116
def v63 : Nat := 264913582878960
def v64 : Nat := 280375465148160
def v65 : Nat := 281470681743360
def v66 : Nat := 281466386837152
def v67 : Nat := (108*10000000000000000+5102592571150095)
def v68 : Nat := 723401728380766730
def v69 : Nat := 868082074056920076
def v70 : Nat := (108*10000000000000000+880403494997760)
def v71 : Nat := (108*10000000000000000+5086035472220160)
def v72 : Nat := (108*10000000000000000+5102592318504960)
def v73 : Nat := (108*10000000000000000+5102588259339776)
def v74 : Nat := 4278120096
def v75 : Nat := (1157*10000000000000000+4427654092267680)
def v76 : Nat := (1388*10000000000000000+9313184910721216)
def v77 : Nat := (1729*10000000000000000+4086455919964160)
def v78 : Nat := (1736*10000000000000000+1376567555522560)
def v79 : Nat := (1736*10000000000000000+1641477096079360)
def v80 : Nat := (1736*10000000000000000+1641481138397344)
def v81 : Nat := 235802112
def v82 : Nat := 1073741824
def v83 : Nat := 268435456
def v84 : Nat := 67108864
def v85 : Nat := 16777216
def v86 : Nat := 4194304
def v87 : Nat := 1048576
def v88 : Nat := 805306368
def v89 : Nat := 50331648
def v90 : Nat := 3145728
def v91 : Nat := 251658240
def v92 : Nat := 4294897320
def v93 : Nat := 252579336
def v94 : Nat := 4294901408
def v95 : Nat := 858927648
def v96 : Nat := 4294897376
def v97 : Nat := 1431585856
def v98 : Nat := 842146336
def v99 : Nat := 4294967274
def v100 : Nat := (461*10000000000000000+1686018427387904)
def v101 : Nat := (115*10000000000000000+2921504606846976)
def v102 : Nat := 288230376151711744
def v103 : Nat := 72057594037927936
def v104 : Nat := 18014398509481984
def v105 : Nat := 4503599627370496
def v106 : Nat := 1125899906842624
def v107 : Nat := 281474976710656
def v108 : Nat := 70368744177664
def v109 : Nat := 17592186044416
def v110 : Nat := 4398046511104
def v111 : Nat := 1099511627776
def v112 : Nat := 274877906944
def v113 : Nat := 68719476736
def v114 : Nat := 17179869184
def v115 : Nat := 4294967296
def v116 : Nat := (345*10000000000000000+8764513820540928)
def v117 : Nat := 216172782113783808
def v118 : Nat := 13510798882111488
def v119 : Nat := 844424930131968
def v120 : Nat := 52776558133248
def v121 : Nat := 3298534883328
def v122 : Nat := 206158430208
def v123 : Nat := 12884901888
def v124 : Nat := 71776119061217280
def v125 : Nat := 1095216660480
def v126 : Nat := (108*10000000000000000+863910568919040)
def v127 : Nat := 4222124650659840
def v128 : Nat := 16492674416640
def v129 : Nat := 64424509440
def v130 : Nat := (1729*10000000000000000+3822569102704640)
def v131 : Nat := 67553994410557440
def v132 : Nat := 263882790666240
def v133 : Nat := 1030792151040
def v134 : Nat := 4026531840
def v135 : Nat := 15728640
def v136 : Nat := ((3402823*10000000000000000+6692093846346337)*10000000000000000+4607431768211455)
def v137 : Nat := ((2268549*10000000000000000+1128062564230891)*10000000000000000+6404954512140970)
def v138 : Nat := ((2722258*10000000000000000+9353675077077069)*10000000000000000+9685945414569164)
def v139 : Nat := ((3202657*10000000000000000+5710205973031847)*10000000000000000+218759311257840)
def v140 : Nat := ((3389583*10000000000000000+1101852236049269)*10000000000000000+9998064329424640)
def v141 : Nat := ((3402771*10000000000000000+7470330688224263)*10000000000000000+7262502835978240)
def v142 : Nat := ((3402823*10000000000000000+6684171030096755)*10000000000000000+7013907638845440)
def v143 : Nat := ((3402823*10000000000000000+6692093846344492)*10000000000000000+7863358058659840)
def v144 : Nat := ((3402823*10000000000000000+6684171030093066)*10000000000000000+3525760202895008)
def v145 : Nat := (7922816249581*10000000000000000+7593524129366015)
def v146 : Nat := (5281877499721*10000000000000000+1729016086244010)
def v147 : Nat := (6338252999665*10000000000000000+4074819303492812)
def v148 : Nat := (7456768234900*10000000000000000+4793905062932720)
def v149 : Nat := (7891988170789*10000000000000000+6124288626917120)
def v150 : Nat := (7922695358844*10000000000000000+4722968664145920)
def v151 : Nat := (7922816249581*10000000000000000+7593519834398720)
def v152 : Nat := (7922816247737*10000000000000000+849450402967200)
def v153 : Nat := ((1134274*10000000000000000+5564031282115445)*10000000000000000+8202477256070485)
def v154 : Nat := ((680564*10000000000000000+7338418769269267)*10000000000000000+4921486353642291)
def v155 : Nat := ((200166*10000000000000000+981887873314490)*10000000000000000+4388672456953615)
def v156 : Nat := ((13240*10000000000000000+5590241610297067)*10000000000000000+4609367438786815)
def v157 : Nat := ((51*10000000000000000+9221763158122073)*10000000000000000+7344928932233215)
def v158 : Nat := ((11579208923731*10000000000000000+6195423570985008)*10000000000000000+6879078532699846)
def v159 : Nat := 10000000000000000
def v160 : Nat := 6564056403945758
def v161 : Nat := 4007913129639935
def v162 : Nat := ((7719472615821*10000000000000000+796949047323339)*10000000000000000+1252719021799897)
def v163 : Nat := 7709370935963838
def v164 : Nat := 9338608753093290
def v165 : Nat := ((9263367138985*10000000000000000+2956338856788006)*10000000000000000+9503262826159877)
def v166 : Nat := 3251245123156606
def v167 : Nat := 7206330503711948
def v168 : Nat := ((10898078987041*10000000000000000+5242751596221184)*10000000000000000+6474426854305738)
def v169 : Nat := 295582497831302
def v170 : Nat := 242741769072880
def v171 : Nat := ((11534153636090*10000000000000000+6404779899502576)*10000000000000000+7474879783545372)
def v172 : Nat := 5449021165019899
def v173 : Nat := 4186870666100480
def v174 : Nat := ((11579032241721*10000000000000000+952336529717160)*10000000000000000+2204972621862721)
def v175 : Nat := 655690686009265
def v176 : Nat := 3394915770695680
def v177 : Nat := ((11579208921035*10000000000000000+6248762697446947)*10000000000000000+9460718930955228)
def v178 : Nat := 6384911150127064
def v179 : Nat := 965525260206080
def v180 : Nat := ((11579208923731*10000000000000000+6195417293883273)*10000000000000000+3012270897744776)
def v181 : Nat := 935383608680015
def v182 : Nat := 6426807153786880
def v183 : Nat := ((11579208923731*10000000000000000+6195423570985008)*10000000000000000+6879078529297022)
def v184 : Nat := 9871962557599420
def v185 : Nat := 9400481361428480
def v186 : Nat := ((11579208923731*10000000000000000+6195417293883273)*10000000000000000+3012270890939128)
def v187 : Nat := 7551195915987340
def v188 : Nat := 6930464059337216
def v189 : Nat := ((681129936690*10000000000000000+952671974763824)*10000000000000000+404651678394108)
def v190 : Nat := 6268473906114456
def v191 : Nat := 3765171360567055
def v192 : Nat := ((454086624460*10000000000000000+635114649842549)*10000000000000000+3603101118929405)
def v193 : Nat := 7512315937409637
def v194 : Nat := 5843447573711370
def v195 : Nat := ((544903949352*10000000000000000+762137579811059)*10000000000000000+2323721342715286)
def v196 : Nat := 9014779124891565
def v197 : Nat := 1012137088453644
def v198 : Nat := ((678479625652*10000000000000000+3906163523500151)*10000000000000000+5733816457855610)
def v199 : Nat := 1497001245001170
def v200 : Nat := 5540404156829440
def v201 : Nat := ((681119543630*10000000000000000+6526608031159832)*10000000000000000+9541468977756630)
def v202 : Nat := 6509158275647603
def v203 : Nat := 8434995045335040
def v204 : Nat := ((681129936531*10000000000000000+5073456629261585)*10000000000000000+1732983466526778)
def v205 : Nat := 1552053597066297
def v206 : Nat := 8880325015306240
def v207 : Nat := ((681129936690*10000000000000000+952671605522545)*10000000000000000+4883074758690869)
def v208 : Nat := 1819728447569412
def v209 : Nat := 6848635714928640
def v210 : Nat := ((681129936690*10000000000000000+952671974763824)*10000000000000000+404651678193942)
def v211 : Nat := 5286586032799965
def v212 : Nat := 9376498903613440
def v213 : Nat := ((681129936690*10000000000000000+952665697662088)*10000000000000000+6537844036633390)
def v214 : Nat := 7255613418156038
def v215 : Nat := 6687722559769088
def v216 : Nat := ((678469272874*10000000000000000+8995825599862402)*10000000000000000+8528071007775381)
def v217 : Nat := 6400237679918696
def v218 : Nat := 7812963659939840
def v219 : Nat := ((2650270597*10000000000000000+1675764943749462)*10000000000000000+5111437777374122)
def v220 : Nat := 5845313428437182
def v221 : Nat := 4093019389296640
def v222 : Nat := ((10352619*10000000000000000+5201858456811521)*10000000000000000+3379341553817867)
def v223 : Nat := 6663458255579832
def v224 : Nat := 7437863356989440
def v225 : Nat := ((40439*10000000000000000+9200007259596920)*10000000000000000+52263052944601)
def v226 : Nat := 455716633810858
def v227 : Nat := 7216554153738240
def v228 : Nat := ((157*10000000000000000+9684375028357800)*10000000000000000+4687704152550564)
def v229 : Nat := 8478342643100823
def v230 : Nat := 6668814664663040
def v231 : Nat := ((6170642089954522*10000000000000000+6580811344345900)*10000000000000000+6439368525949612)
def v232 : Nat := 5924487557283840
def v233 : Nat := ((24104070663884*10000000000000000+8541331294313851)*10000000000000000+1743903783304490)
def v234 : Nat := 6741892529520640
def v235 : Nat := ((94156526030*10000000000000000+8002114575368413)*10000000000000000+4811499624153533)
def v236 : Nat := 1666960517693440
def v237 : Nat := ((367798929*10000000000000000+8078133260060032)*10000000000000000+8651607420406849)
def v238 : Nat := 7389324064522240
def v239 : Nat := ((1436714*10000000000000000+5695617708047109)*10000000000000000+5033795341485964)
def v240 : Nat := 2567927047127040
def v241 : Nat := ((5612*10000000000000000+1662873506672059)*10000000000000000+214975763052679)
def v242 : Nat := 5478780965027840
def v243 : Nat := ((21*10000000000000000+9225245599635437)*10000000000000000+7305527249074424)
def v244 : Nat := 5294838988144640
def v245 : Nat := ((856348615623575*10000000000000000+9286349715816696)*10000000000000000+9708182964797440)
def v246 : Nat := ((3345111779779*10000000000000000+5934712303577408)*10000000000000000+9725422589706240)
def v247 : Nat := ((13066842889*10000000000000000+7640369969935849)*10000000000000000+2537989931991040)
def v248 : Nat := ((51042355*10000000000000000+381407695195061)*10000000000000000+9111476523171840)
def v249 : Nat := ((199384*10000000000000000+1993677373809355)*10000000000000000+7105904205168640)
def v250 : Nat := ((778*10000000000000000+8445287802241442)*10000000000000000+7957444938301440)
def v251 : Nat := ((3*10000000000000000+423614405477505)*10000000000000000+6359208769290240)
def v252 : Nat := (118842243771396*10000000000000000+5063903159255040)
def v253 : Nat := (464227514732*10000000000000000+176030871715840)
def v254 : Nat := (1813388729*10000000000000000+4219437620592640)
def v255 : Nat := (7083549*10000000000000000+7243044678205440)
def v256 : Nat := (27670*10000000000000000+1161105643274240)
def v257 : Nat := ((3859736307910*10000000000000000+5398474523661669)*10000000000000000+5626359510899948)
def v258 : Nat := 8854685467981919
def v259 : Nat := 4669304376546645
def v260 : Nat := ((2315841784746*10000000000000000+3239084714197001)*10000000000000000+7375815706539969)
def v261 : Nat := 3312811280789151
def v262 : Nat := 6801582625927987
def v263 : Nat := ((45055287640*10000000000000000+9790643671482431)*10000000000000000+9404198749154474)
def v264 : Nat := 1115035238925858
def v265 : Nat := 9821042463539455
def v266 : Nat := ((176682010*10000000000000000+5243087041267848)*10000000000000000+4674105910837125)
def v267 : Nat := 5908365717936493
def v268 : Nat := 612997358944255
def v269 : Nat := ((2695*10000000000000000+9946660873538060)*10000000000000000+7418359601744618)
def v270 : Nat := 179145253818694
def v271 : Nat := 3042387869433855
def v272 : Nat := ((6277101735*10000000000000000+3866807634955070)*10000000000000000+5628672795265742)
def v273 : Nat := 7581105975853055
def h0 : List Nat := [1769,11,13,1,2284,10,12,1,1768,11,12,1,1768,10,13,1]
def h1 : List Nat := [2281,11,15,1,1770,10,14,1,2280,11,14,1,2280,10,15,1]
def h2 : List Nat := [2538,13,15,1,1769,12,14,1,2536,13,14,1,2536,12,15,1]
def h3 : List Nat := [11,1,1,1,10,1,1,1,10,1,1,1,11,1,1,1]
def h4 : List Nat := [13,1,1,1,12,1,1,1,12,1,1,1,13,1,1,1]
def h5 : List Nat := [11,1,1,1,10,1,1,1,11,1,1,1,10,1,1,1]
def h6 : List Nat := [14,1,1,1,15,1,1,1,14,1,1,1,15,1,1,1]
def h7 : List Nat := [13,1,1,1,12,1,1,1,13,1,1,1,12,1,1,1]
def h8 : List Nat := [2286,10,11,10,10,10,10,10,11,10,11,10,10,10,10,10]
def h9 : List Nat := [2281,10,12,10,10,10,10,10,12,10,12,10,10,10,10,10]
def h10 : List Nat := [3572,11,12,11,11,11,11,11,12,11,12,11,11,11,11,11]
def h11 : List Nat := [3305,10,13,10,10,10,10,10,13,10,13,10,10,10,10,10]
def h12 : List Nat := [3562,11,13,11,11,11,11,11,13,11,13,11,11,11,11,11]
def h13 : List Nat := [3566,12,13,12,12,12,12,12,13,12,13,12,12,12,12,12]
def h14 : List Nat := [5353,10,5368,10,10,10,10,10,5352,10,14,10,10,10,10,10]
def h15 : List Nat := [5610,11,5624,11,11,11,11,11,5608,11,14,11,11,11,11,11]
def h16 : List Nat := [6124,12,6136,12,12,12,12,12,6120,12,14,12,12,12,12,12]
def h17 : List Nat := [7152,13,7160,13,13,13,13,13,7144,13,14,13,13,13,13,13]
def h18 : List Nat := [1769,10,11,10,10,10,10,10,11,10,11,10,10,10,10,10]
def h19 : List Nat := [2538,11,12,11,11,11,11,11,12,11,12,11,11,11,11,11]
def h20 : List Nat := [4076,12,13,12,12,12,12,12,13,12,13,12,12,12,12,12]
def h21 : List Nat := [2281,10,2284,10,10,10,10,10,2280,10,14,10,10,10,10,10]
def h22 : List Nat := [3572,11,4596,11,11,11,11,11,9736,11,14,11,11,11,11,11]
def h23 : List Nat := [3305,10,12,10,10,10,10,10,12,10,12,10,10,10,10,10]
def h24 : List Nat := [3562,11,12,11,11,11,11,11,12,11,12,11,11,11,11,11]
def h25 : List Nat := [6144,4590,12,12,12,12,12,12,12,12,12,12,11272,14,12,12]
def h26 : List Nat := [5353,10,13,10,10,10,10,10,13,10,13,10,10,10,10,10]
def h27 : List Nat := [5610,11,13,11,11,11,11,11,13,11,13,11,11,11,11,11]
def h28 : List Nat := [6124,6124,13,13,13,13,13,13,13,13,13,13,6120,14,13,13]
def h29 : List Nat := [6132,12,13,12,12,12,12,12,13,12,13,12,12,12,12,12]
def h30 : List Nat := [9449,10,9480,10,10,10,10,10,9448,10,15,10,10,10,10,10]
def h31 : List Nat := [9706,11,9736,11,11,11,11,11,9704,11,15,11,11,11,11,11]
def h32 : List Nat := [10220,10220,10248,100000,6136,14,15,14,10216,10220,15,15,10216,14,10248,14]
def h33 : List Nat := [11248,12,11272,12,12,12,12,12,11240,12,15,12,12,12,12,12]
def h34 : List Nat := [13304,13,13320,13,13,13,13,13,13288,13,15,13,13,13,13,13]
def h35 : List Nat := [9480,16,10,1,10,10,10,1,10,10,10,1,5368,17,10,1]
def h36 : List Nat := [9736,16,11,1,11,11,11,1,11,11,11,1,5624,17,11,1]
def h37 : List Nat := [2286,10,11,1,10,10,10,1,11,10,11,1,10,10,10,1]
def h38 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,15,15,14,1]
def h39 : List Nat := [2284,10,14,1,10,10,10,1,14,10,14,1,10,10,10,1]
def h40 : List Nat := [4596,11,14,1,11,11,11,1,14,11,14,1,11,11,11,1]
def h41 : List Nat := [11272,16,12,1,12,12,12,1,12,12,12,1,3562,17,12,1]
def h42 : List Nat := [3305,10,12,1,10,10,10,1,12,10,12,1,10,10,10,1]
def h43 : List Nat := [3562,11,12,1,11,11,11,1,12,11,12,1,11,11,11,1]
def h44 : List Nat := [4590,14,12,1,12,12,12,1,12,12,12,1,14,14,12,1]
def h45 : List Nat := [13320,16,13,1,13,13,13,1,13,13,13,1,5610,17,13,1]
def h46 : List Nat := [5353,10,13,1,10,10,10,1,13,10,13,1,10,10,10,1]
def h47 : List Nat := [5610,11,13,1,11,11,11,1,13,11,13,1,11,11,11,1]
def h48 : List Nat := [6124,14,13,1,13,13,13,1,13,13,13,1,14,14,13,1]
def h49 : List Nat := [6132,12,13,1,12,12,12,1,13,12,13,1,12,12,12,1]
def h50 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,14,14,14,1]
def h51 : List Nat := [9480,10,15,1,10,10,10,1,15,10,15,1,10,10,10,1]
def h52 : List Nat := [9736,11,15,1,11,11,11,1,15,11,15,1,11,11,11,1]
def h53 : List Nat := [0,0,0,0,14,14,14,1,15,14,15,1,14,14,14,1]
def h54 : List Nat := [11272,12,15,1,12,12,12,1,15,12,15,1,12,12,12,1]
def h55 : List Nat := [13320,13,15,1,13,13,13,1,15,13,15,1,13,13,13,1]
end Edge121566.CertificateData
open Edge121566.CertificateData
namespace Edge121566.Checker
open Engine

def sepB (m g i j : Nat) (s : RowState) :=
  (m.testBit i == m.testBit j) && (g.testBit i != g.testBit j) &&
    s.2.1.all fun a => a.testBit i == a.testBit j

theorem sep_sound {m g i j s} (h : sepB m g i j s=true) : ¬ BinViable m g s := by
  simp only [sepB,Bool.and_eq_true] at h
  obtain ⟨⟨hm,hg⟩,ha⟩ := h
  intro ⟨_,k,_,live⟩
  have eq := liveBinAgrees live (beq_iff_eq.mp hm) (fun w hw => beq_iff_eq.mp (List.all_eq_true.mp ha w (List.mem_toFinset.mp hw)))
  simp [AgreesAt] at eq
  simp [eq] at hg

def testCode (m g : Nat) (bs : List Bound) (dest : Nat → RowState → Bool) (s : RowState) (c : Nat) : Bool :=
  if c < 10 then s.2.1.length > s.1+1
  else if c < 1000 then (bs[c-10]?).any (fun b => dagBoundClosesBin g s b)
  else if c < 100000 then sepB m g ((c-1000)/256) ((c-1000)%256) s
  else dest (c-100000) s

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem test_sound {m g bs dest s c} (known : KnownBin bs) (ms : ∀ b∈bs,m &&& b.1=b.1)
    (prev : ∀ i s, dest i s=true → ¬BinViable m g s)
    (h : testCode m g bs dest s c=true) : ¬ BinViable m g s := by
  unfold testCode at h
  split at h
  · intro ⟨nd,k,cap,live⟩
    have card:=liveBinSize live
    rw [List.toFinset_card_of_nodup nd] at card
    have too := of_decide_eq_true h
    omega
  · split at h
    · cases e : bs[c-10]? with
      | none => simp [e] at h
      | some b =>
        have yes : dagBoundClosesBin g s b=true := by simpa only [e,Option.any_some] using h
        intro viable
        have no:=boundClosesBinSound (known b (List.mem_of_getElem? e)) (ms b (List.mem_of_getElem? e)) viable
        exact Bool.noConfusion (yes.symm.trans no)
    · split at h
      · exact sep_sound h
      · exact prev _ _ h

def pairOK (m g : Nat) (bs : List Bound) (dest : Nat → RowState → Bool)
    (s : RowState) (a b : Nat) (hints : List Nat) : Bool :=
  (List.range 4).all fun op => (List.range 4).all fun keep =>
    match childStateBin m (gateTokenBin a b op keep) s with
    | none => true
    | some t => testCode m g bs dest t (hints.getD (4*op+keep) 0)

theorem node_ok {m g bs dest s} (known : KnownBin bs) (ms : ∀ b∈bs,m &&& b.1=b.1)
    (prev : ∀ i s, dest i s=true → ¬BinViable m g s)
    (wide : s.2.1.length ≤ 64) (absent : normWord m g ∉ s.2.1)
    (pairs : ∀ b : Fin s.2.1.length, ∀ a : Fin b.val,
      ∃ hints, pairOK m g bs dest s a.val b.val hints=true) : ¬BinViable m g s := by
  intro viable
  rcases wordProgressBin wide viable with hit|⟨child,h,v⟩
  · exact absent hit
  obtain ⟨a,b,op,k,_,ab,bl,ol,kl,e⟩:=h
  obtain ⟨hints,yes⟩:=pairs ⟨b,bl⟩ ⟨a,ab⟩
  obtain yes:=List.all_eq_true.mp yes op (List.mem_range.mpr ol)
  obtain yes:=List.all_eq_true.mp yes k (List.mem_range.mpr kl)
  rw [e] at yes
  exact test_sound known ms prev yes v

theorem root_lower {m g fuel : Nat} {raw : List Word} {wits : List Witness}
    (proper : properWord m g) (rm : ∀ w∈raw,Masked m w)
    (nd : (raw.map (normWord m)).Nodup)
    (ess : wits.all (essentialB m g raw)=true) (all : wits.map witnessWord=raw)
    (closed : ¬ BinViable m g (fuel,raw.map (normWord m),[])) :
    BinLower m raw g (fuel+1) := by
  intro vs built hit
  by_contra! small
  obtain ⟨k,S,le,live,sub⟩:=extractBinLive rm built hit proper
  have eq : (raw.map (normWord m)).toFinset=S := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hx)
      rw [←all] at ha
      obtain ⟨e,he,rfl⟩:=List.mem_map.mp ha
      exact essentialRequiredBin (List.all_eq_true.mp ess e he) sub live
    · intro h; exact List.mem_toFinset.mpr (sub x h)
  exact closed ⟨nd,k,by change k ≤ fuel; omega, eq ▸ live⟩

end Edge121566.Checker

namespace Edge121566.Checker
open Engine
def byPair (m g : Nat) (bs : List Bound) (dest : Nat → RowState → Bool)
    (s : RowState) (h : Array (List Nat)) :=
  (List.range s.2.1.length).all fun b => (List.range b).all fun a =>
    pairOK m g bs dest s a b (h[b*(b-1)/2+a]?.getD [])
theorem byPair_ok {m g bs dest s} (known : KnownBin bs) (ms : ∀ b∈bs,m &&& b.1=b.1)
    (prev : ∀ i s, dest i s=true → ¬BinViable m g s)
    (wide : s.2.1.length ≤ 64) (absent : normWord m g ∉ s.2.1) {h}
    (ok : byPair m g bs dest s h=true) : ¬BinViable m g s := by
  apply node_ok known ms prev wide absent
  intro b a
  exact ⟨_,List.all_eq_true.mp (List.all_eq_true.mp ok b (List.mem_range.mpr b.isLt)) a (List.mem_range.mpr a.isLt)⟩
end Edge121566.Checker

namespace Edge121566.LowerBounds.Treeg5
open Edge121566.Checker
open Engine
def M : Word := 255
def G : Word := 232
def R : List Word := [170,204,240]
def W : List Witness := [(170,3,2),(204,3,1),(240,5,1)]
def cuts : List Bound := [(85,[68,80],1,64),(170,[136,160],1,168),(51,[34,48],1,32),(204,[136,192],1,200),(15,[10,12],1,8),(240,[160,192],1,224)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (3,[85,51,15],[])
def D0 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h0,h1,h2]) known masks (dest:=D0)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem lower (known : KnownBin cuts) : BinLower M R G 4 := by
  apply root_lower (wits:=W) (fuel:=3)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge121566.LowerBounds.Treeg5

namespace Edge121566.LowerBounds.Treeg9
open Edge121566.Checker
open Engine
def M : Word := 65535
def G : Word := 61088
def R : List Word := [43690,52428,61680,65280]
def W : List Witness := [(43690,5,4),(52428,10,8),(61680,5,1),(65280,9,1)]
def cuts : List Bound := [(13107,[8738,12336,13056],2,8736),(52428,[34952,49344,52224],2,52352),(3855,[2570,3084,3840],2,3584),(61680,[41120,49344,61440],2,57504),(8738,[8224,8704],1,8736),(1285,[1028,1280],1,1024)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (3,[21845,13107,3855,255],[])
def D0 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h3,h4,h5,h6,h5,h7]) known masks (dest:=D0)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem lower (known : KnownBin cuts) : BinLower M R G 4 := by
  apply root_lower (wits:=W) (fuel:=3)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge121566.LowerBounds.Treeg9

namespace Edge121566.LowerBounds.Treeg37
open Edge121566.Checker
open Engine
def M : Word := v0
def G : Word := v1
def R : List Word := [v2,v3,v4,v5,v6]
def W : List Witness := [(v2,5,4),(v3,10,8),(v4,5,1),(v5,9,1),(v6,17,1)]
def cuts : List Bound := [(v7,[v8,v9,v10,v11],5,v12),(v13,[v14,v15,v16,v17],5,v18),(v19,[v20,v21,v22,v23],5,v24),(v25,[v26,v27,v28,v29],5,v30),(65535,[43690,52428,61680,65280],4,61088)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (6,[v7,v13,v19,v25,65535],[])
def D0 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]) known masks (dest:=D0)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem lower (known : KnownBin cuts) : BinLower M R G 7 := by
  apply root_lower (wits:=W) (fuel:=6)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge121566.LowerBounds.Treeg37

namespace Edge121566.LowerBounds.Treeg18
open Edge121566.Checker
open Engine
def M : Word := 65535
def G : Word := 65256
def R : List Word := [43690,52428,61680,65280]
def W : List Witness := [(43690,3,2),(52428,3,1),(61680,5,1),(65280,9,1)]
def cuts : List Bound := [(21845,[17476,20560,21760],4,21568),(13107,[8738,12336,13056],4,12832),(3855,[2570,3084,3840],4,3592),(255,[170,204,240],4,232)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (5,[21845,13107,3855,255],[])
def D0 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h18,h9,h19,h11,h12,h20]) known masks (dest:=D0)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem lower (known : KnownBin cuts) : BinLower M R G 6 := by
  apply root_lower (wits:=W) (fuel:=5)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge121566.LowerBounds.Treeg18

namespace Edge121566.LowerBounds.Treeg64
open Edge121566.Checker
open Engine
def M : Word := v31
def G : Word := v32
def R : List Word := [v33,v34,v35,v36,v37,v38]
def W : List Witness := [(v33,5,4),(v34,10,8),(v35,5,1),(v36,9,1),(v37,17,1),(v38,33,1)]
def cuts : List Bound := [(v39,[v40,v41,v42,v43,v44],7,v45),(v46,[v47,v48,v49,v50,v51],7,v52),(v53,[v54,v55,v56,v57,v58],7,v59),(v60,[v61,v62,v63,v64,v65],7,v66),(v67,[v68,v69,v70,v71,v72],6,v73),(v0,[v2,v3,v4,v5,v6],6,v74),(v35,[v75,v76,v77,v78,v79],4,v80),(v19,[v20,v21,v22,v23],3,v81)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (8,[v39,v46,v67,v53,v60,v0],[])
def S1 : RowState := (7,[v19,v39,v46,v67,v53,v60,v0],[(v19,v67,v0)])
def D1 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed1 (known : KnownBin cuts) : ¬BinViable M G S1 := by
  apply byPair_ok (h:=#[h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55]) known masks (dest:=D1)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D0 : Nat → RowState → Bool
  | 0,s => s==S1
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h8,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34]) known masks (dest:=D0)
  · intro i s h
    unfold D0 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed1 known
    · contradiction
  · decide
  · decide
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem lower (known : KnownBin cuts) : BinLower M R G 9 := by
  apply root_lower (wits:=W) (fuel:=8)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge121566.LowerBounds.Treeg64

namespace Edge121566.LowerBounds.Combined
open Edge121566.Checker
open Engine
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound0 : BinLower 15 [10,12] 8 1 := by
  apply essentialLowerBin (witnesses:=[(10,3,2),(12,3,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound1 : BinLower 15 [10,12] 14 1 := by
  apply essentialLowerBin (witnesses:=[(10,1,0),(12,2,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound2 : BinLower 255 [170,204,240] 232 4 := by
  apply Edge121566.LowerBounds.Treeg5.lower
  have b0 : BinLower 85 [68,80] 64 1 := by
    apply dagShiftLowerBin (width:=8) (move:=[([(1,0)],[(64,3),(16,2),(4,1)])]) (origin:=restrictionBound0)
    decide +kernel
  have b1 : BinLower 170 [136,160] 168 1 := by
    apply dagShiftLowerBin (width:=8) (move:=[([],[(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound1)
    decide +kernel
  have b2 : BinLower 51 [34,48] 32 1 := by
    apply dagShiftLowerBin (width:=8) (move:=[([(3,0)],[(48,2)])]) (origin:=restrictionBound0)
    decide +kernel
  have b3 : BinLower 204 [136,192] 200 1 := by
    apply dagShiftLowerBin (width:=8) (move:=[([],[(192,4),(12,2)])]) (origin:=restrictionBound1)
    decide +kernel
  have b4 : BinLower 15 [10,12] 8 1 := by
    apply dagShiftLowerBin (width:=8) (move:=[([(15,0)],[])]) (origin:=restrictionBound0)
    decide +kernel
  have b5 : BinLower 240 [160,192] 224 1 := by
    apply dagShiftLowerBin (width:=8) (move:=[([],[(240,4)])]) (origin:=restrictionBound1)
    decide +kernel
  intro b hb
  simp only [Edge121566.LowerBounds.Treeg5.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound3 : BinLower 65535 [43690,52428,61680,65280] 65184 5 := by
  have b0 : BinLower 13107 [8738,12336,13056] 12832 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,5,4),(52428,10,8),(61680,5,1),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(13107,[8738,12336,13056],4,12832)) b0 (by decide) v
    have yes : dagBoundClosesBin 65184 (4,[21845,13107,3855,255],[]) (13107,[8738,12336,13056],4,12832)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound4 : BinLower 65535 [43690,52428,61680,65280] 65192 5 := by
  have b0 : BinLower 13107 [8738,12336,13056] 12832 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,3,2),(52428,3,1),(61680,5,1),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(13107,[8738,12336,13056],4,12832)) b0 (by decide) v
    have yes : dagBoundClosesBin 65192 (4,[21845,13107,3855,255],[]) (13107,[8738,12336,13056],4,12832)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound5 : BinLower 65535 [43690,52428,61680,65280] 65248 5 := by
  have b0 : BinLower 21845 [17476,20560,21760] 21568 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,5,4),(52428,6,4),(61680,5,1),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(21845,[17476,20560,21760],4,21568)) b0 (by decide) v
    have yes : dagBoundClosesBin 65248 (4,[21845,13107,3855,255],[]) (21845,[17476,20560,21760],4,21568)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound6 : BinLower 255 [170,204,240] 168 2 := by
  apply essentialLowerBin (witnesses:=[(170,3,2),(204,3,1),(240,5,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound7 : BinLower 255 [170,204,240] 248 2 := by
  apply essentialLowerBin (witnesses:=[(170,3,2),(204,3,1),(240,4,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound8 : BinLower 255 [170,204,240] 224 2 := by
  apply essentialLowerBin (witnesses:=[(170,5,4),(204,6,4),(240,5,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound9 : BinLower 255 [170,204,240] 234 2 := by
  apply essentialLowerBin (witnesses:=[(170,1,0),(204,6,4),(240,6,2)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound10 : BinLower 65535 [43690,52428,61680,65280] 61088 4 := by
  apply Edge121566.LowerBounds.Treeg9.lower
  have b0 : BinLower 13107 [8738,12336,13056] 8736 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound6)
    decide +kernel
  have b1 : BinLower 52428 [34952,49344,52224] 52352 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound7)
    decide +kernel
  have b2 : BinLower 3855 [2570,3084,3840] 3584 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(15,0)],[(3840,4)])]) (origin:=restrictionBound8)
    decide +kernel
  have b3 : BinLower 61680 [41120,49344,61440] 57504 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(61440,8),(240,4)])]) (origin:=restrictionBound9)
    decide +kernel
  have b8 : BinLower 8738 [8224,8704] 8736 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(8192,10),(512,7),(32,4),(2,1)])]) (origin:=restrictionBound1)
    decide +kernel
  have b10 : BinLower 1285 [1028,1280] 1024 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(1024,7),(256,6),(4,1)])]) (origin:=restrictionBound0)
    decide +kernel
  intro b hb
  simp only [Edge121566.LowerBounds.Treeg9.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b8
  · exact b10
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound11 : BinLower v0 [v2,v3,v4,v5,v6] v1 7 := by
  apply Edge121566.LowerBounds.Treeg37.lower
  have b0 : BinLower v7 [v8,v9,v10,v11] v12 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(v82,15),(v83,14),(v84,13),(v85,12),(v86,11),(v87,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound3)
    decide +kernel
  have b1 : BinLower v13 [v14,v15,v16,v17] v18 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v88,14),(v89,12),(v90,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound4)
    decide +kernel
  have b2 : BinLower v19 [v20,v21,v22,v23] v24 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(15,0)],[(v91,12),(983040,8),(3840,4)])]) (origin:=restrictionBound5)
    decide +kernel
  have b3 : BinLower v25 [v26,v27,v28,v29] v30 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(255,0)],[(v29,8)])]) (origin:=restrictionBound3)
    decide +kernel
  have b4 : BinLower 65535 [43690,52428,61680,65280] 61088 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(65535,0)],[])]) (origin:=restrictionBound10)
    decide +kernel
  intro b hb
  simp only [Edge121566.LowerBounds.Treeg37.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound12 : BinLower 65535 [43690,52428,61680,65280] 65256 6 := by
  apply Edge121566.LowerBounds.Treeg18.lower
  have b0 : BinLower 21845 [17476,20560,21760] 21568 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound2)
    decide +kernel
  have b1 : BinLower 13107 [8738,12336,13056] 12832 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound2)
    decide +kernel
  have b2 : BinLower 3855 [2570,3084,3840] 3592 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(15,0)],[(3840,4)])]) (origin:=restrictionBound2)
    decide +kernel
  have b3 : BinLower 255 [170,204,240] 232 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(255,0)],[])]) (origin:=restrictionBound2)
    decide +kernel
  intro b hb
  simp only [Edge121566.LowerBounds.Treeg18.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound13 : BinLower v0 [v2,v3,v4,v5,v6] v92 7 := by
  have b0 : BinLower v19 [v20,v21,v22,v23] v93 6 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(15,0)],[(v91,12),(983040,8),(3840,4)])]) (origin:=restrictionBound12)
    decide +kernel
  apply root_lower (wits:=[(v2,3,2),(v3,3,1),(v4,5,1),(v5,9,1),(v6,17,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v19,[v20,v21,v22,v23],6,v93)) b0 (by decide) v
    have yes : dagBoundClosesBin v92 (6,[v7,v13,v19,v25,65535],[]) (v19,[v20,v21,v22,v23],6,v93)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound14 : BinLower v0 [v2,v3,v4,v5,v6] v94 7 := by
  have b0 : BinLower v13 [v14,v15,v16,v17] v95 6 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v88,14),(v89,12),(v90,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound12)
    decide +kernel
  apply root_lower (wits:=[(v2,5,4),(v3,10,8),(v4,5,1),(v5,9,1),(v6,17,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v13,[v14,v15,v16,v17],6,v95)) b0 (by decide) v
    have yes : dagBoundClosesBin v94 (6,[v7,v13,v19,v25,65535],[]) (v13,[v14,v15,v16,v17],6,v95)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound15 : BinLower v0 [v2,v3,v4,v5,v6] v96 6 := by
  have b0 : BinLower v7 [v8,v9,v10,v11] v97 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(v82,15),(v83,14),(v84,13),(v85,12),(v86,11),(v87,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound4)
    decide +kernel
  apply root_lower (wits:=[(v2,5,4),(v3,6,4),(v4,5,1),(v5,9,1),(v6,17,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v7,[v8,v9,v10,v11],5,v97)) b0 (by decide) v
    have yes : dagBoundClosesBin v96 (5,[v7,v13,v19,v25,65535],[]) (v7,[v8,v9,v10,v11],5,v97)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound16 : BinLower 65535 [43690,52428,61680,65280] 61096 5 := by
  have b0 : BinLower 3855 [2570,3084,3840] 3592 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(15,0)],[(3840,4)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,3,2),(52428,3,1),(61680,5,1),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(3855,[2570,3084,3840],4,3592)) b0 (by decide) v
    have yes : dagBoundClosesBin 61096 (4,[21845,13107,3855,255],[]) (3855,[2570,3084,3840],4,3592)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound17 : BinLower v0 [v2,v3,v4,v5,v6] v74 6 := by
  have b0 : BinLower v13 [v14,v15,v16,v17] v98 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v88,14),(v89,12),(v90,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound16)
    decide +kernel
  apply root_lower (wits:=[(v2,5,4),(v3,10,8),(v4,5,1),(v5,9,1),(v6,17,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v13,[v14,v15,v16,v17],5,v98)) b0 (by decide) v
    have yes : dagBoundClosesBin v74 (5,[v7,v13,v19,v25,65535],[]) (v13,[v14,v15,v16,v17],5,v98)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound18 : BinLower v0 [v2,v3,v4,v5,v6] v99 4 := by
  apply essentialLowerBin (witnesses:=[(v2,1,0),(v3,6,4),(v4,6,2),(v5,8,0),(v6,16,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound19 : BinLower 65535 [43690,52428,61680,65280] 61152 3 := by
  apply essentialLowerBin (witnesses:=[(43690,5,4),(52428,6,4),(61680,5,1),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound20 : BinLower v31 [v33,v34,v35,v36,v37,v38] v32 9 := by
  apply Edge121566.LowerBounds.Treeg64.lower
  have b0 : BinLower v39 [v40,v41,v42,v43,v44] v45 7 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(1,0)],[(v100,31),(v101,30),(v102,29),(v103,28),(v104,27),(v105,26),(v106,25),(v107,24),(v108,23),(v109,22),(v110,21),(v111,20),(v112,19),(v113,18),(v114,17),(v115,16),(v82,15),(v83,14),(v84,13),(v85,12),(v86,11),(v87,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound11)
    decide +kernel
  have b1 : BinLower v46 [v47,v48,v49,v50,v51] v52 7 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(3,0)],[(v116,30),(v117,28),(v118,26),(v119,24),(v120,22),(v121,20),(v122,18),(v123,16),(v88,14),(v89,12),(v90,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound13)
    decide +kernel
  have b2 : BinLower v53 [v54,v55,v56,v57,v58] v59 7 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(255,0)],[(v124,24),(v125,16),(v29,8)])]) (origin:=restrictionBound14)
    decide +kernel
  have b3 : BinLower v60 [v61,v62,v63,v64,v65] v66 7 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(65535,0)],[(v65,16)])]) (origin:=restrictionBound11)
    decide +kernel
  have b4 : BinLower v67 [v68,v69,v70,v71,v72] v73 6 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(15,0)],[(v126,28),(v127,24),(v128,20),(v129,16),(v91,12),(983040,8),(3840,4)])]) (origin:=restrictionBound15)
    decide +kernel
  have b5 : BinLower v0 [v2,v3,v4,v5,v6] v74 6 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(v0,0)],[])]) (origin:=restrictionBound17)
    decide +kernel
  have b19 : BinLower v35 [v75,v76,v77,v78,v79] v80 4 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v130,32),(v131,28),(v132,24),(v133,20),(v134,16),(v135,12),(61440,8),(240,4)])]) (origin:=restrictionBound18)
    decide +kernel
  have b39 : BinLower v19 [v20,v21,v22,v23] v81 3 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(15,0)],[(v91,12),(983040,8),(3840,4)])]) (origin:=restrictionBound19)
    decide +kernel
  intro b hb
  simp only [Edge121566.LowerBounds.Treeg64.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b19
  · exact b39
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound21 : BinLower v136 [v137,v138,v139,v140,v141,v142,v143] v144 10 := by
  have b0 : BinLower v145 [v146,v147,v148,v149,v150,v151] v152 9 := by
    apply dagShiftLowerBin (width:=128) (move:=[([(v0,0)],[(v151,32)])]) (origin:=restrictionBound20)
    decide +kernel
  apply root_lower (wits:=[(v137,5,4),(v138,10,8),(v139,5,1),(v140,9,1),(v141,17,1),(v142,33,1),(v143,65,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v145,[v146,v147,v148,v149,v150,v151],9,v152)) b0 (by decide) v
    have yes : dagBoundClosesBin v144 (9,[v153,v154,v155,v156,v157,v145,v31],[]) (v145,[v146,v147,v148,v149,v150,v151],9,v152)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound22 : BinLower ((v158*v159+v160)*v159+v161) [((v162*v159+v163)*v159+v164),((v165*v159+v166)*v159+v167),((v168*v159+v169)*v159+v170),((v171*v159+v172)*v159+v173),((v174*v159+v175)*v159+v176),((v177*v159+v178)*v159+v179),((v180*v159+v181)*v159+v182),((v183*v159+v184)*v159+v185)] ((v186*v159+v187)*v159+v188) 11 := by
  have b0 : BinLower ((v189*v159+v190)*v159+v191) [((v192*v159+v193)*v159+v194),((v195*v159+v196)*v159+v197),((v198*v159+v199)*v159+v200),((v201*v159+v202)*v159+v203),((v204*v159+v205)*v159+v206),((v207*v159+v208)*v159+v209),((v210*v159+v211)*v159+v212)] ((v213*v159+v214)*v159+v215) 10 := by
    apply dagShiftLowerBin (width:=256) (move:=[([(15,0)],[(((v216*v159+v217)*v159+v218),124),(((v219*v159+v220)*v159+v221),120),(((v222*v159+v223)*v159+v224),116),(((v225*v159+v226)*v159+v227),112),(((v228*v159+v229)*v159+v230),108),((v231*v159+v232),104),((v233*v159+v234),100),((v235*v159+v236),96),((v237*v159+v238),92),((v239*v159+v240),88),((v241*v159+v242),84),((v243*v159+v244),80),(v245,76),(v246,72),(v247,68),(v248,64),(v249,60),(v250,56),(v251,52),(v252,48),(v253,44),(v254,40),(v255,36),(v256,32),(v126,28),(v127,24),(v128,20),(v129,16),(v91,12),(983040,8),(3840,4)])]) (origin:=restrictionBound21)
    decide +kernel
  apply root_lower (wits:=[(((v162*v159+v163)*v159+v164),9,8),(((v165*v159+v166)*v159+v167),18,16),(((v168*v159+v169)*v159+v170),36,32),(((v171*v159+v172)*v159+v173),9,1),(((v174*v159+v175)*v159+v176),17,1),(((v177*v159+v178)*v159+v179),33,1),(((v180*v159+v181)*v159+v182),65,1),(((v183*v159+v184)*v159+v185),129,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(((v189*v159+v190)*v159+v191),[((v192*v159+v193)*v159+v194),((v195*v159+v196)*v159+v197),((v198*v159+v199)*v159+v200),((v201*v159+v202)*v159+v203),((v204*v159+v205)*v159+v206),((v207*v159+v208)*v159+v209),((v210*v159+v211)*v159+v212)],10,((v213*v159+v214)*v159+v215))) b0 (by decide) v
    have yes : dagBoundClosesBin ((v186*v159+v187)*v159+v188) (10,[((v257*v159+v258)*v159+v259),((v260*v159+v261)*v159+v262),((v189*v159+v190)*v159+v191),((v263*v159+v264)*v159+v265),((v266*v159+v267)*v159+v268),((v269*v159+v270)*v159+v271),(v272*v159+v273),v136],[]) (((v189*v159+v190)*v159+v191),[((v192*v159+v193)*v159+v194),((v195*v159+v196)*v159+v197),((v198*v159+v199)*v159+v200),((v201*v159+v202)*v159+v203),((v204*v159+v205)*v159+v206),((v207*v159+v208)*v159+v209),((v210*v159+v211)*v159+v212)],10,((v213*v159+v214)*v159+v215))=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
end Edge121566.LowerBounds.Combined

namespace Edge121566
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Engine
def F (x : Fin 8 → Bool) := decide (∃ i < ([0, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def witness : Circuit := ⟨[⟨.or, [1,0]⟩,⟨.or, [5,4]⟩,⟨.or, [7,6]⟩,⟨.or, [8,2]⟩,⟨.or, [10,5]⟩,⟨.or, [10,8]⟩,⟨.or, [12,0]⟩,⟨.and, [12,11]⟩,⟨.and, [13,9]⟩,⟨.and, [14,3]⟩,⟨.or, [16,15]⟩,⟨.or, [18,17]⟩],19⟩
theorem mono : Monotone2 witness := by simp [Monotone2,witness]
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

def bank : List (BitVec 256) := [BitVec.ofNat 256 ((v162*v159+v163)*v159+v164),BitVec.ofNat 256 ((v165*v159+v166)*v159+v167),BitVec.ofNat 256 ((v168*v159+v169)*v159+v170),BitVec.ofNat 256 ((v171*v159+v172)*v159+v173),BitVec.ofNat 256 ((v174*v159+v175)*v159+v176),BitVec.ofNat 256 ((v177*v159+v178)*v159+v179),BitVec.ofNat 256 ((v180*v159+v181)*v159+v182),BitVec.ofNat 256 ((v183*v159+v184)*v159+v185)]
def goal : BitVec 256 := BitVec.ofNat 256 ((v186*v159+v187)*v159+v188)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem rawOK : hcsCheckPow (fun r => (bank.map fun v => v.getLsbD r) == List.ofFn fun j : Fin 8 => r.testBit j.val) 8 0 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem targetOK : hcsCheckPow (fun r => goal.getLsbD r == F (fun j : Fin 8 => r.testBit j.val)) 8 0 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem eval_witness : ∀ x : Fin 8 → Bool, witness.eval (List.ofFn x) = F x := by
  exact hcsWitnessEval bank goal witness F (by simp [FanInTwo,witness]) rawOK targetOK (by decide +kernel)
end Edge121566

namespace Edge121566
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Engine
theorem binaryCostBound {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (binClaim : BinLower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : Nat)
    (hfan : ∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2)
    (hev : ∀ x : Fin n → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = f x) :
    min ≤ countNonNot gates := by
  have hfanSet : ∀ g ∈ gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2 := by
    intro g hg
    rcases hfan g hg with ⟨hop, hlen⟩
    refine ⟨?_, hlen⟩
    rcases hop with h1 | h1 | h1 <;> simp [h1]
  let eb := gates.foldl hcsStep raw
  have same : eb.getD o 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let y : Fin n → Bool := fun k => j.testBit k.val
    have hbank : raw.map (fun v => v.getLsbD j) = List.ofFn y :=
      beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
    have hfg : goal.getLsbD j = f y :=
      beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
    have hbits := hcsFoldBits raw ⟨j, hj⟩ gates hfanSet
    have hevj : (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates, o⟩ (List.ofFn y)).getD o false = f y := hev y
    change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (List.ofFn y)).getD o false = f y at hevj
    rw [← hbank, ← hbits] at hevj
    rw [hfg, ← hevj, ← hcsGetDBit]
  obtain ⟨vs, len, built, reach⟩ := hcsBuildsBin raw (raw.map BitVec.toNat) gates
    (fun v hv => Or.inr (Or.inr (Or.inl (List.mem_map_of_mem hv)))) hfanSet
  have av : AvBin (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases hget : eb[o]? with
    | none => exact Or.inl rfl
    | some v => exact reach v (List.mem_of_getElem? hget)
  have lb := binClaim vs built av
  omega
theorem lower : BinLower (fullMask 256) (bank.map BitVec.toNat) goal.toNat 11 := Edge121566.LowerBounds.Combined.restrictionBound22
end Edge121566

end PEqualNP.Outside.L_meta_121566_aux

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Outside.L_meta_121566 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gs o legal _ ev
  have lb := PEqualNP.Outside.L_meta_121566_aux.Edge121566.binaryCostBound PEqualNP.Outside.L_meta_121566_aux.Edge121566.bank PEqualNP.Outside.L_meta_121566_aux.Edge121566.goal 11 PEqualNP.Outside.L_meta_121566_aux.Edge121566.F
    PEqualNP.Outside.L_meta_121566_aux.Edge121566.rawOK PEqualNP.Outside.L_meta_121566_aux.Edge121566.targetOK PEqualNP.Outside.L_meta_121566_aux.Edge121566.lower gs o legal ev
  by_cases big : 12 ≤ gs.length
  · exact ⟨PEqualNP.Outside.L_meta_121566_aux.Edge121566.witness.gates, PEqualNP.Outside.L_meta_121566_aux.Edge121566.witness.output, PEqualNP.Outside.L_meta_121566_aux.Edge121566.mono, big, PEqualNP.Outside.L_meta_121566_aux.Edge121566.eval_witness⟩
  · refine ⟨gs,o,?_,le_rfl,ev⟩
    intro g hg
    obtain ⟨hop,hlen⟩ := legal g hg
    refine ⟨?_,hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have loss := PEqualNP.Outside.L_meta_121566_aux.Engine.countNonNot_le_sub (show ∃ v ∈ gs, v.op = .not from ⟨g,hg,h⟩)
      omega
