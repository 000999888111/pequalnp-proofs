import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120670_aux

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
namespace Edge120670.CertificateData
def v0 : Nat := 4294967295
def v1 : Nat := 4278123176
def v2 : Nat := 2863311530
def v3 : Nat := 3435973836
def v4 : Nat := 4042322160
def v5 : Nat := 4278255360
def v6 : Nat := 4294901760
def v7 : Nat := 858993459
def v8 : Nat := 572662306
def v9 : Nat := 808464432
def v10 : Nat := 855651072
def v11 : Nat := 858980352
def v12 : Nat := 842150432
def v13 : Nat := 252645135
def v14 : Nat := 168430090
def v15 : Nat := 202116108
def v16 : Nat := 251662080
def v17 : Nat := 252641280
def v18 : Nat := 235801096
def v19 : Nat := 16711935
def v20 : Nat := 11141290
def v21 : Nat := 13369548
def v22 : Nat := 15728880
def v23 : Nat := 16711680
def v24 : Nat := 16646312
def v25 : Nat := 1431655765
def v26 : Nat := 1145324612
def v27 : Nat := 1347440720
def v28 : Nat := 1426085120
def v29 : Nat := 1431633920
def v30 : Nat := 1414811648
def v31 : Nat := 4278123168
def v32 : Nat := 2290649224
def v33 : Nat := 3233857728
def v34 : Nat := 3422604288
def v35 : Nat := 3435921408
def v36 : Nat := 3435972736
def v37 : Nat := 16646304
def v38 : Nat := 235801088
def v39 : Nat := 2852170240
def v40 : Nat := 4026593280
def v41 : Nat := 4278190080
def v42 : Nat := 4261476864
def v43 : Nat := 538976288
def v44 : Nat := 570434048
def v45 : Nat := 572653568
def v46 : Nat := 572662304
def v47 : Nat := 805318656
def v48 : Nat := 808452096
def v49 : Nat := 808464416
def v50 : Nat := 84215045
def v51 : Nat := 16384250
def v52 : Nat := 4294897344
def v53 : Nat := 1431585856
def v54 : Nat := 858923520
def v55 : Nat := 252579328
def v56 : Nat := 16646336
def v57 : Nat := 4293848768
def v58 : Nat := 1430537280
def v59 : Nat := 2694881440
def v60 : Nat := 4042260480
def v61 : Nat := 4041269440
def v62 : Nat := 857874944
def v63 : Nat := 15597760
def v64 : Nat := 50529027
def v65 : Nat := 33686018
def v66 : Nat := 50332416
def v67 : Nat := 50528256
def v68 : Nat := 50463232
def v69 : Nat := 2863267840
def v70 : Nat := 2863311488
def v71 : Nat := 2155905152
def v72 : Nat := 2281736192
def v73 : Nat := 2290614272
def v74 : Nat := 2290649216
def v75 : Nat := 167774720
def v76 : Nat := 201329664
def v77 : Nat := 251658240
def v78 : Nat := 251661824
def v79 : Nat := 168427520
def v80 : Nat := 202113024
def v81 : Nat := 252575744
def v82 : Nat := 1431655680
def v83 : Nat := (1844*10000000000000000+6744073709551615)
def v84 : Nat := (1844*10000000000000000+6462594436755136)
def v85 : Nat := (1229*10000000000000000+7829382473034410)
def v86 : Nat := (1475*10000000000000000+7395258967641292)
def v87 : Nat := (1736*10000000000000000+1641481138401520)
def v88 : Nat := (1837*10000000000000000+4966859414961920)
def v89 : Nat := (1844*10000000000000000+6462603027742720)
def v90 : Nat := (1844*10000000000000000+6744069414584320)
def v91 : Nat := (614*10000000000000000+8914691236517205)
def v92 : Nat := (491*10000000000000000+9131752989213764)
def v93 : Nat := (578*10000000000000000+7213827046133840)
def v94 : Nat := (612*10000000000000000+4988953138320640)
def v95 : Nat := (614*10000000000000000+8820867675914240)
def v96 : Nat := (614*10000000000000000+8914689804861440)
def v97 : Nat := (614*10000000000000000+8633211963720768)
def v98 : Nat := (368*10000000000000000+9348814741910323)
def v99 : Nat := (245*10000000000000000+9565876494606882)
def v100 : Nat := (347*10000000000000000+2328296227680304)
def v101 : Nat := (367*10000000000000000+4993371882992384)
def v102 : Nat := (368*10000000000000000+9292520605548544)
def v103 : Nat := (368*10000000000000000+9348813882916864)
def v104 : Nat := (368*10000000000000000+9067335469113856)
def v105 : Nat := 281470681808895
def v106 : Nat := 187647121205930
def v107 : Nat := 225176545447116
def v108 : Nat := 264913582878960
def v109 : Nat := 280375465148160
def v110 : Nat := 281470681743360
def v111 : Nat := 281466386837184
def v112 : Nat := (108*10000000000000000+5102592571150095)
def v113 : Nat := 723401728380766730
def v114 : Nat := 868082074056920076
def v115 : Nat := (108*10000000000000000+880403494997760)
def v116 : Nat := (108*10000000000000000+5086035472220160)
def v117 : Nat := (108*10000000000000000+5102592318504960)
def v118 : Nat := (108*10000000000000000+4821113299406336)
def v119 : Nat := (1157*10000000000000000+4427654092267680)
def v120 : Nat := (1388*10000000000000000+9313184910721216)
def v121 : Nat := (1729*10000000000000000+4086455919964160)
def v122 : Nat := (1736*10000000000000000+1376567555522560)
def v123 : Nat := (1736*10000000000000000+1641477096079360)
def v124 : Nat := (1736*10000000000000000+1641481137348800)
def v125 : Nat := 71777214294589695
def v126 : Nat := 47851476196393130
def v127 : Nat := 57421771435671756
def v128 : Nat := 67555025218437360
def v129 : Nat := 71776119077928960
def v130 : Nat := 71777214277877760
def v131 : Nat := 71495735021797568
def v132 : Nat := 4222189076152335
def v133 : Nat := 805306368
def v134 : Nat := 50331648
def v135 : Nat := 3145728
def v136 : Nat := 1073741824
def v137 : Nat := 268435456
def v138 : Nat := 67108864
def v139 : Nat := 16777216
def v140 : Nat := 4194304
def v141 : Nat := 1048576
def v142 : Nat := 3221225472
def v143 : Nat := 201326592
def v144 : Nat := 12582912
def v145 : Nat := 536870912
def v146 : Nat := 33554432
def v147 : Nat := 2097152
def v148 : Nat := 4026531840
def v149 : Nat := 15728640
def v150 : Nat := 2147483648
def v151 : Nat := 134217728
def v152 : Nat := 8388608
def v153 : Nat := 4278124256
def v154 : Nat := 1414812736
def v155 : Nat := 4294967020
def v156 : Nat := 858993184
def v157 : Nat := 4278120128
def v158 : Nat := 1414808640
def v159 : Nat := (461*10000000000000000+1686018427387904)
def v160 : Nat := (115*10000000000000000+2921504606846976)
def v161 : Nat := 288230376151711744
def v162 : Nat := 72057594037927936
def v163 : Nat := 18014398509481984
def v164 : Nat := 4503599627370496
def v165 : Nat := 1125899906842624
def v166 : Nat := 281474976710656
def v167 : Nat := 70368744177664
def v168 : Nat := 17592186044416
def v169 : Nat := 4398046511104
def v170 : Nat := 1099511627776
def v171 : Nat := 274877906944
def v172 : Nat := 68719476736
def v173 : Nat := 17179869184
def v174 : Nat := 4294967296
def v175 : Nat := (345*10000000000000000+8764513820540928)
def v176 : Nat := 216172782113783808
def v177 : Nat := 13510798882111488
def v178 : Nat := 844424930131968
def v179 : Nat := 52776558133248
def v180 : Nat := 3298534883328
def v181 : Nat := 206158430208
def v182 : Nat := 12884901888
def v183 : Nat := (108*10000000000000000+863910568919040)
def v184 : Nat := 4222124650659840
def v185 : Nat := 16492674416640
def v186 : Nat := 64424509440
def v187 : Nat := (1729*10000000000000000+3822569102704640)
def v188 : Nat := 67553994410557440
def v189 : Nat := 263882790666240
def v190 : Nat := 1030792151040
def v191 : Nat := 71776119061217280
def v192 : Nat := 1095216660480
def v193 : Nat := ((3402823*10000000000000000+6692093846346337)*10000000000000000+4607431768211455)
def v194 : Nat := ((2268549*10000000000000000+1128062564230891)*10000000000000000+6404954512140970)
def v195 : Nat := ((2722258*10000000000000000+9353675077077069)*10000000000000000+9685945414569164)
def v196 : Nat := ((3202657*10000000000000000+5710205973031847)*10000000000000000+218759311257840)
def v197 : Nat := ((3389583*10000000000000000+1101852236049269)*10000000000000000+9998064329424640)
def v198 : Nat := ((3402771*10000000000000000+7470330688224263)*10000000000000000+7262502835978240)
def v199 : Nat := ((3402823*10000000000000000+6684171030096755)*10000000000000000+7013907638845440)
def v200 : Nat := ((3402823*10000000000000000+6692093846344492)*10000000000000000+7863358058659840)
def v201 : Nat := ((3402823*10000000000000000+6684171030093066)*10000000000000000+3524660421782688)
def v202 : Nat := ((200166*10000000000000000+981887873314490)*10000000000000000+4388672456953615)
def v203 : Nat := ((133444*10000000000000000+654591915542993)*10000000000000000+6259114971302410)
def v204 : Nat := ((160132*10000000000000000+8785510298651592)*10000000000000000+3510937965562892)
def v205 : Nat := ((199387*10000000000000000+2417756013885251)*10000000000000000+1764592019377920)
def v206 : Nat := ((200163*10000000000000000+439431216954368)*10000000000000000+4544853107998720)
def v207 : Nat := ((200166*10000000000000000+981421825299809)*10000000000000000+1589053390520320)
def v208 : Nat := ((200166*10000000000000000+981887873314381)*10000000000000000+9286079885803520)
def v209 : Nat := ((200166*10000000000000000+973965057061219)*10000000000000000+3305901380013056)
def v210 : Nat := ((199384*10000000000000000+1993677373809355)*10000000000000000+7105904205168640)
def v211 : Nat := ((778*10000000000000000+8445287802241442)*10000000000000000+7957444938301440)
def v212 : Nat := ((3*10000000000000000+423614405477505)*10000000000000000+6359208769290240)
def v213 : Nat := (118842243771396*10000000000000000+5063903159255040)
def v214 : Nat := (464227514732*10000000000000000+176030871715840)
def v215 : Nat := (1813388729*10000000000000000+4219437620592640)
def v216 : Nat := (7083549*10000000000000000+7243044678205440)
def v217 : Nat := (27670*10000000000000000+1161105643274240)
def v218 : Nat := ((1134274*10000000000000000+5564031282115445)*10000000000000000+8202477256070485)
def v219 : Nat := ((680564*10000000000000000+7338418769269267)*10000000000000000+4921486353642291)
def v220 : Nat := ((13240*10000000000000000+5590241610297067)*10000000000000000+4609367438786815)
def v221 : Nat := ((51*10000000000000000+9221763158122073)*10000000000000000+7344928932233215)
def v222 : Nat := (7922816249581*10000000000000000+7593524129366015)
def v223 : Nat := ((11579208923731*10000000000000000+6195423570985008)*10000000000000000+6879078532699846)
def v224 : Nat := 10000000000000000
def v225 : Nat := 6564056403945758
def v226 : Nat := 4007913129639935
def v227 : Nat := ((7719472615821*10000000000000000+796949047323339)*10000000000000000+1252719021799897)
def v228 : Nat := 7709370935963838
def v229 : Nat := 9338608753093290
def v230 : Nat := ((9263367138985*10000000000000000+2956338856788006)*10000000000000000+9503262826159877)
def v231 : Nat := 3251245123156606
def v232 : Nat := 7206330503711948
def v233 : Nat := ((10898078987041*10000000000000000+5242751596221184)*10000000000000000+6474426854305738)
def v234 : Nat := 295582497831302
def v235 : Nat := 242741769072880
def v236 : Nat := ((11534153636090*10000000000000000+6404779899502576)*10000000000000000+7474879783545372)
def v237 : Nat := 5449021165019899
def v238 : Nat := 4186870666100480
def v239 : Nat := ((11579032241721*10000000000000000+952336529717160)*10000000000000000+2204972621862721)
def v240 : Nat := 655690686009265
def v241 : Nat := 3394915770695680
def v242 : Nat := ((11579208921035*10000000000000000+6248762697446947)*10000000000000000+9460718930955228)
def v243 : Nat := 6384911150127064
def v244 : Nat := 965525260206080
def v245 : Nat := ((11579208923731*10000000000000000+6195417293883273)*10000000000000000+3012270897744776)
def v246 : Nat := 935383608680015
def v247 : Nat := 6426807153786880
def v248 : Nat := ((11579208923731*10000000000000000+6195423570985008)*10000000000000000+6879078529297022)
def v249 : Nat := 9871962557599420
def v250 : Nat := 9400481361428480
def v251 : Nat := ((11579208923731*10000000000000000+6195417293883273)*10000000000000000+3012270890939128)
def v252 : Nat := 7551195795094751
def v253 : Nat := 5257141604428288
def v254 : Nat := ((2315841784746*10000000000000000+3239084714197001)*10000000000000000+7375815706539969)
def v255 : Nat := 3312811280789151
def v256 : Nat := 6801582625927987
def v257 : Nat := ((1543894523164*10000000000000000+2159389809464667)*10000000000000000+8250543804359979)
def v258 : Nat := 5541874187192767
def v259 : Nat := 7867721750618658
def v260 : Nat := ((2179615797408*10000000000000000+3048550319244236)*10000000000000000+9294885370861147)
def v261 : Nat := 6059116499566260
def v262 : Nat := 4048548353814576
def v263 : Nat := ((2306830727218*10000000000000000+1280955979900515)*10000000000000000+3494975956709074)
def v264 : Nat := 5089804233003979
def v265 : Nat := 8837374133220096
def v266 : Nat := ((2315806448344*10000000000000000+2190467305943432)*10000000000000000+440994524372544)
def v267 : Nat := 2131138137201853
def v268 : Nat := 678983154139136
def v269 : Nat := ((2315841784207*10000000000000000+1249752539489389)*10000000000000000+5892143786191045)
def v270 : Nat := 7276982230025412
def v271 : Nat := 8193105052041216
def v272 : Nat := ((2315841784746*10000000000000000+3239083458776654)*10000000000000000+6602454179548955)
def v273 : Nat := 2187076721736003
def v274 : Nat := 1285361430757376
def v275 : Nat := ((2315841784746*10000000000000000+3239084714197001)*10000000000000000+7375815705859404)
def v276 : Nat := 5974392511519884
def v277 : Nat := 1880096272285696
def v278 : Nat := ((2315841784746*10000000000000000+3239078437095266)*10000000000000000+3509008064779251)
def v279 : Nat := 4299950671938144
def v280 : Nat := 8050811100733952
def v281 : Nat := ((2171101673199*10000000000000000+6786641919559689)*10000000000000000+1289827224881221)
def v282 : Nat := 2480760575739829
def v283 : Nat := 7001483711807488
def v284 : Nat := ((135693854574*10000000000000000+9799165119972480)*10000000000000000+5705614201555076)
def v285 : Nat := 3280047535983739
def v286 : Nat := 3562592731987968
def v287 : Nat := ((8480865910*10000000000000000+9362447819998280)*10000000000000000+356600887597192)
def v288 : Nat := 2705002970998983
def v289 : Nat := 7097662045749248
def v290 : Nat := ((530054119*10000000000000000+4335152988749892)*10000000000000000+5022287555474824)
def v291 : Nat := 5169062685687436
def v292 : Nat := 4818603877859328
def v293 : Nat := ((33128382*10000000000000000+4645947061796868)*10000000000000000+2813892972217176)
def v294 : Nat := 5323066417855464
def v295 : Nat := 7801162742366208
def v296 : Nat := ((2070523*10000000000000000+9040371691362304)*10000000000000000+2675868310763573)
def v297 : Nat := 5332691651115966
def v298 : Nat := 5487572671397888
def v299 : Nat := ((129407*10000000000000000+7440023230710144)*10000000000000000+167241769422723)
def v300 : Nat := 3458293228194747
def v301 : Nat := 9092973291962368
def v302 : Nat := ((8087*10000000000000000+9840001451919384)*10000000000000000+10452610588920)
def v303 : Nat := 2091143326762171
def v304 : Nat := 7443310830747648
def v305 : Nat := ((505*10000000000000000+4990000090744961)*10000000000000000+5000653288161807)
def v306 : Nat := 5130696457922635
def v307 : Nat := 7340206926921728
def v308 : Nat := ((31*10000000000000000+5936875005671560)*10000000000000000+937540830510112)
def v309 : Nat := 9695668528620164
def v310 : Nat := 7333762932932608
def v311 : Nat := ((1*10000000000000000+9746054687854472)*10000000000000000+5058596301906882)
def v312 : Nat := 605979283038760
def v313 : Nat := 2958360183308288
def v314 : Nat := ((1234128417990904*10000000000000000+5316162268869180)*10000000000000000+1287873705189922)
def v315 : Nat := 5184897511456768
def v316 : Nat := ((77133026124431*10000000000000000+5332260141804323)*10000000000000000+7580492106574370)
def v317 : Nat := 1574056094466048
def v318 : Nat := ((4820814132776*10000000000000000+9708266258862770)*10000000000000000+2348780756660898)
def v319 : Nat := 1348378505904128
def v320 : Nat := ((301300883298*10000000000000000+5606766641178923)*10000000000000000+1396798797291306)
def v321 : Nat := 1334273656619008
def v322 : Nat := ((18831305206*10000000000000000+1600422915073682)*10000000000000000+6962299924830706)
def v323 : Nat := 6333392103538688
def v324 : Nat := ((1176956575*10000000000000000+3850026432192105)*10000000000000000+1685143745301919)
def v325 : Nat := 1645837006471168
def v326 : Nat := ((73559785*10000000000000000+9615626652012006)*10000000000000000+5730321484081369)
def v327 : Nat := 9477864812904448
def v328 : Nat := ((4597486*10000000000000000+6225976665750750)*10000000000000000+4108145092755085)
def v329 : Nat := 6217366550806528
def v330 : Nat := ((287342*10000000000000000+9139123541609421)*10000000000000000+9006759068297192)
def v331 : Nat := 8513585409425408
def v332 : Nat := ((17958*10000000000000000+9321195221350588)*10000000000000000+8687922441768574)
def v333 : Nat := 5532099088089088
def v334 : Nat := ((1122*10000000000000000+4332574701334411)*10000000000000000+8042995152610535)
def v335 : Nat := 9095756193005568
def v336 : Nat := ((70*10000000000000000+1520785918833400)*10000000000000000+7377687197038158)
def v337 : Nat := 4943484762062848
def v338 : Nat := ((4*10000000000000000+3845049119927087)*10000000000000000+5461105449814884)
def v339 : Nat := 9058967797628928
def v340 : Nat := ((2740315569995442*10000000000000000+9716319090613430)*10000000000000000+3066185487351808)
def v341 : Nat := ((171269723124715*10000000000000000+1857269943163339)*10000000000000000+3941636592959488)
def v342 : Nat := ((10704357695294*10000000000000000+6991079371447708)*10000000000000000+7121352287059968)
def v343 : Nat := ((669022355955*10000000000000000+9186942460715481)*10000000000000000+7945084517941248)
def v344 : Nat := ((41813897247*10000000000000000+2449183903794717)*10000000000000000+6121567782371328)
def v345 : Nat := ((2613368577*10000000000000000+9528073993987169)*10000000000000000+8507597986398208)
def v346 : Nat := ((163335536*10000000000000000+1220504624624198)*10000000000000000+1156724874149888)
def v347 : Nat := ((10208471*10000000000000000+76281539039012)*10000000000000000+3822295304634368)
def v348 : Nat := ((638029*10000000000000000+4379767596189938)*10000000000000000+2738893456539648)
def v349 : Nat := ((39876*10000000000000000+8398735474761871)*10000000000000000+1421180841033728)
def v350 : Nat := ((2492*10000000000000000+3024920967172616)*10000000000000000+9463823802564608)
def v351 : Nat := ((155*10000000000000000+7689057560448288)*10000000000000000+5591488987660288)
def v352 : Nat := ((9*10000000000000000+7355566097528018)*10000000000000000+349468061728768)
def v353 : Nat := (6084722881095501*10000000000000000+1271841753858048)
def v354 : Nat := (380295180068468*10000000000000000+8204490109616128)
def v355 : Nat := (23768448754279*10000000000000000+3012780631851008)
def v356 : Nat := (1485528047142*10000000000000000+4563298789490688)
def v357 : Nat := (92845502946*10000000000000000+4035206174343168)
def v358 : Nat := (5802843934*10000000000000000+1502200385896448)
def v359 : Nat := (362677745*10000000000000000+8843887524118528)
def v360 : Nat := (22667359*10000000000000000+1177742970257408)
def v361 : Nat := (1416709*10000000000000000+9448608935641088)
def v362 : Nat := (88544*10000000000000000+3715538058477568)
def v363 : Nat := (5534*10000000000000000+232221128654848)
def v364 : Nat := ((3859736307910*10000000000000000+5398474523661669)*10000000000000000+5626359510899948)
def v365 : Nat := 8854685467981919
def v366 : Nat := 4669304376546645
def v367 : Nat := ((681129936690*10000000000000000+952671974763824)*10000000000000000+404651678394108)
def v368 : Nat := 6268473906114456
def v369 : Nat := 3765171360567055
def v370 : Nat := ((45055287640*10000000000000000+9790643671482431)*10000000000000000+9404198749154474)
def v371 : Nat := 1115035238925858
def v372 : Nat := 9821042463539455
def v373 : Nat := ((176682010*10000000000000000+5243087041267848)*10000000000000000+4674105910837125)
def v374 : Nat := 5908365717936493
def v375 : Nat := 612997358944255
def v376 : Nat := ((2695*10000000000000000+9946660873538060)*10000000000000000+7418359601744618)
def v377 : Nat := 179145253818694
def v378 : Nat := 3042387869433855
def v379 : Nat := ((6277101735*10000000000000000+3866807634955070)*10000000000000000+5628672795265742)
def v380 : Nat := 7581105975853055
def h0 : List Nat := [1769,11,13,1,2284,10,12,1,1768,11,12,1,1768,10,13,1]
def h1 : List Nat := [2281,11,15,1,1770,10,14,1,2280,11,14,1,2280,10,15,1]
def h2 : List Nat := [2538,13,15,1,1769,12,14,1,2536,13,14,1,2536,12,15,1]
def h3 : List Nat := [11,1,1,1,10,1,1,1,11,1,1,1,10,1,1,1]
def h4 : List Nat := [13,1,1,1,12,1,1,1,12,1,1,1,13,1,1,1]
def h5 : List Nat := [14,1,1,1,15,1,1,1,14,1,1,1,16,1,1,1]
def h6 : List Nat := [13,1,1,1,12,1,1,1,13,1,1,1,12,1,1,1]
def h7 : List Nat := [1769,1769,10,10,10,10,10,10,10,10,10,10,1768,14,10,10]
def h8 : List Nat := [2281,2281,11,11,11,11,11,11,11,11,11,11,2280,14,11,11]
def h9 : List Nat := [4082,10,11,10,10,10,10,10,11,10,11,10,10,10,10,10]
def h10 : List Nat := [3305,3305,12,12,12,12,12,12,12,12,12,12,3304,14,12,12]
def h11 : List Nat := [5632,10,12,10,10,10,10,10,12,10,12,10,10,10,10,10]
def h12 : List Nat := [4076,11,12,11,11,11,11,11,12,11,12,11,11,11,11,11]
def h13 : List Nat := [5353,5353,13,13,13,13,13,13,13,13,13,13,5352,14,13,13]
def h14 : List Nat := [5610,10,13,10,10,10,10,10,13,10,13,10,10,10,10,10]
def h15 : List Nat := [6124,11,13,11,11,11,11,11,13,11,13,11,11,11,11,11]
def h16 : List Nat := [5618,12,13,12,12,12,12,12,13,12,13,12,12,12,12,12]
def h17 : List Nat := [11,1,1,1,10,1,1,1,10,1,1,1,11,1,1,1]
def h18 : List Nat := [14,1,1,1,15,1,1,1,14,1,1,1,15,1,1,1]
def h19 : List Nat := [11,11,10,10,10,10,10,10,10,10,10,10,11,11,10,10]
def h20 : List Nat := [2281,2281,2284,100000,5368,13,14,13,2280,2281,14,14,2280,13,2284,13]
def h21 : List Nat := [11,10,11,10,10,10,10,10,11,10,11,10,10,10,10,10]
def h22 : List Nat := [3305,3305,12,12,12,12,12,12,12,12,12,12,3304,13,12,12]
def h23 : List Nat := [4076,4076,12,12,12,12,12,12,12,12,12,12,4072,14,12,12]
def h24 : List Nat := [5353,5353,16,16,16,13,15,13,16,16,15,15,5352,13,16,13]
def h25 : List Nat := [6124,6124,16,16,16,14,15,14,16,16,15,15,6120,14,16,14]
def h26 : List Nat := [5618,12,16,12,12,12,12,12,16,12,15,12,12,12,12,12]
def h27 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,14,1,1,1]
def h28 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,13,1,1,1]
def h29 : List Nat := [0,0,0,0,13,1,1,1,14,1,1,1,13,1,1,1]
def h30 : List Nat := [18,1,1,1,12,1,1,1,12,1,1,1,100000,1,1,1]
def h31 : List Nat := [18,1,1,1,12,1,1,1,12,1,1,1,13,1,1,1]
def h32 : List Nat := [19,1,1,1,12,1,1,1,12,1,1,1,14,1,1,1]
def h33 : List Nat := [18,1,1,1,15,1,1,1,15,1,1,1,5610,1,1,1]
def h34 : List Nat := [18,1,1,1,13,1,1,1,16,1,1,1,13,1,1,1]
def h35 : List Nat := [19,1,1,1,14,1,1,1,16,1,1,1,14,1,1,1]
def h36 : List Nat := [5618,1,1,1,12,1,1,1,16,1,1,1,12,1,1,1]
def h37 : List Nat := [14,1,1,1,12,1,1,1,12,1,1,1,12,1,1,1]
def h38 : List Nat := [13,1,1,1,12,1,1,1,12,1,1,1,12,1,1,1]
def h39 : List Nat := [10,1,1,1,13,1,1,1,14,1,1,1,13,1,1,1]
def h40 : List Nat := [17,1,1,1,15,1,1,1,15,1,1,1,6124,1,1,1]
def h41 : List Nat := [2541,10,11,10,10,10,10,10,11,10,11,10,10,10,10,10]
def h42 : List Nat := [3316,10,12,10,10,10,10,10,12,10,12,10,10,10,10,10]
def h43 : List Nat := [2538,11,12,11,11,11,11,11,12,11,12,11,11,11,11,11]
def h44 : List Nat := [3305,10,13,10,10,10,10,10,13,10,13,10,10,10,10,10]
def h45 : List Nat := [3562,11,13,11,11,11,11,11,13,11,13,11,11,11,11,11]
def h46 : List Nat := [3309,12,13,12,12,12,12,12,13,12,13,12,12,12,12,12]
def h47 : List Nat := [5353,10,5368,10,10,10,10,10,5352,10,14,10,10,10,10,10]
def h48 : List Nat := [5610,11,5624,11,11,11,11,11,5608,11,14,11,11,11,11,11]
def h49 : List Nat := [6124,12,6136,12,12,12,12,12,6120,12,14,12,12,12,12,12]
def h50 : List Nat := [7152,13,7160,13,13,13,13,13,7144,13,14,13,13,13,13,13]
def h51 : List Nat := [2541,10,16,10,10,10,10,10,16,10,13,10,10,10,10,10]
def h52 : List Nat := [12,10,11,10,10,10,10,10,11,10,11,10,10,10,10,10]
def h53 : List Nat := [12,12,11,11,11,11,11,11,11,11,11,11,12,12,11,11]
def h54 : List Nat := [3305,10,3312,10,10,10,10,10,3304,10,14,10,10,10,10,10]
def h55 : List Nat := [3562,16,3568,16,16,13,14,13,3560,16,14,14,16,13,16,13]
def h56 : List Nat := [12,11,12,11,11,11,11,11,12,11,12,11,11,11,11,11]
def h57 : List Nat := [5353,10,5368,10,10,10,10,10,5352,10,15,10,10,10,10,10]
def h58 : List Nat := [5610,16,5624,16,16,13,15,13,5608,16,15,15,16,13,16,13]
def h59 : List Nat := [7152,7152,7160,100000,3562,14,15,14,7144,7152,15,15,7144,14,7160,14]
def h60 : List Nat := [19,1,1,1,10,1,1,1,10,1,1,1,100000,1,1,1]
def h61 : List Nat := [19,1,1,1,13,1,1,1,13,1,1,1,2540,1,1,1]
def h62 : List Nat := [2541,1,1,1,10,1,1,1,16,1,1,1,10,1,1,1]
def h63 : List Nat := [12,1,1,1,11,1,1,1,11,1,1,1,12,1,1,1]
def h64 : List Nat := [12,1,1,1,10,1,1,1,11,1,1,1,10,1,1,1]
def h65 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,15,1,1,1]
def h66 : List Nat := [19,1,1,1,10,1,1,1,14,1,1,1,10,1,1,1]
def h67 : List Nat := [19,1,1,1,14,1,1,1,14,1,1,1,16,1,1,1]
def h68 : List Nat := [12,1,1,1,11,1,1,1,12,1,1,1,11,1,1,1]
def h69 : List Nat := [20,1,1,1,10,1,1,1,15,1,1,1,10,1,1,1]
def h70 : List Nat := [20,1,1,1,15,1,1,1,15,1,1,1,16,1,1,1]
def h71 : List Nat := [0,0,0,0,14,1,1,1,15,1,1,1,14,1,1,1]
def h72 : List Nat := [18,1,1,1,14,1,1,1,14,1,1,1,16,1,1,1]
def h73 : List Nat := [18,1,1,1,15,1,1,1,15,1,1,1,16,1,1,1]
def h74 : List Nat := [10,1,1,1,14,1,1,1,15,1,1,1,14,1,1,1]
def h75 : List Nat := [17,1,1,1,13,1,1,1,5624,1,1,1,13,1,1,1]
def h76 : List Nat := [15,1,1,1,10,1,1,1,10,1,1,1,10,1,1,1]
def h77 : List Nat := [14,1,1,1,10,1,1,1,10,1,1,1,10,1,1,1]
def h78 : List Nat := [5372,10,15,10,10,10,10,10,9480,10,14,10,10,10,10,10]
def h79 : List Nat := [2538,11,15,11,11,11,11,11,2536,11,14,11,11,11,11,11]
def h80 : List Nat := [3305,10,3312,10,10,10,10,10,3304,10,16,10,10,10,10,10]
def h81 : List Nat := [3562,11,3568,11,11,11,11,11,3560,11,16,11,11,11,11,11]
def h82 : List Nat := [7164,15,100000,15,10248,14,16,14,10248,15,16,15,11272,14,100001,14]
def h83 : List Nat := [5353,10,12,10,10,10,10,10,12,10,12,10,10,10,10,10]
def h84 : List Nat := [5610,11,12,11,11,11,11,11,12,11,12,11,11,11,11,11]
def h85 : List Nat := [10264,15,12,12,12,12,12,12,12,12,12,12,14344,14,12,12]
def h86 : List Nat := [7152,7152,12,12,12,12,12,12,12,12,12,12,7144,16,12,12]
def h87 : List Nat := [9449,10,13,10,10,10,10,10,13,10,13,10,10,10,10,10]
def h88 : List Nat := [9706,11,13,11,11,11,11,11,13,11,13,11,11,11,11,11]
def h89 : List Nat := [10220,15,13,13,13,13,13,13,13,13,13,13,10216,14,13,13]
def h90 : List Nat := [11248,11248,13,13,13,13,13,13,13,13,13,13,11240,16,13,13]
def h91 : List Nat := [10236,12,13,12,12,12,12,12,13,12,13,12,12,12,12,12]
def h92 : List Nat := [15,15,10,10,10,10,10,10,10,10,10,10,9480,15,10,10]
def h93 : List Nat := [15,15,11,11,11,11,11,11,11,11,11,11,2536,15,11,11]
def h94 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,14,14,14,14]
def h95 : List Nat := [3309,10,16,10,10,10,10,10,16,10,16,10,10,10,10,10]
def h96 : List Nat := [2544,11,16,11,11,11,11,11,16,11,16,11,11,11,11,11]
def h97 : List Nat := [15,15,12,12,12,12,12,12,12,12,12,12,14344,15,12,12]
def h98 : List Nat := [7152,16,12,12,12,12,12,12,12,12,12,12,16,16,12,12]
def h99 : List Nat := [15,15,13,13,13,13,13,13,13,13,13,13,10216,15,13,13]
def h100 : List Nat := [10224,16,13,13,13,13,13,13,13,13,13,13,16,16,13,13]
def h101 : List Nat := [14,14,10,10,10,10,10,10,10,10,10,10,5372,14,10,10]
def h102 : List Nat := [14,14,11,11,11,11,11,11,11,11,11,11,2538,14,11,11]
def h103 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,15,14,15,14]
def h104 : List Nat := [3305,10,16,10,10,10,10,10,16,10,16,10,10,10,10,10]
def h105 : List Nat := [3562,11,16,11,11,11,11,11,16,11,16,11,11,11,11,11]
def h106 : List Nat := [14,14,12,12,12,12,12,12,12,12,12,12,10264,14,12,12]
def h107 : List Nat := [6381,10,12,10,10,10,10,10,12,10,12,10,10,10,10,10]
def h108 : List Nat := [2556,11,12,11,11,11,11,11,12,11,12,11,11,11,11,11]
def h109 : List Nat := [14,14,13,13,13,13,13,13,13,13,13,13,10220,14,13,13]
def h110 : List Nat := [10221,10,13,10,10,10,10,10,13,10,13,10,10,10,10,10]
def h111 : List Nat := [11248,16,13,13,13,13,13,13,13,13,13,13,16,16,13,13]
end Edge120670.CertificateData
open Edge120670.CertificateData
namespace Edge120670.Checker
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

end Edge120670.Checker

namespace Edge120670.Checker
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
end Edge120670.Checker

namespace Edge120670.LowerBounds.Treeg5
open Edge120670.Checker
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
end Edge120670.LowerBounds.Treeg5

namespace Edge120670.LowerBounds.Treeg13
open Edge120670.Checker
open Engine
def M : Word := 65535
def G : Word := 61120
def R : List Word := [43690,52428,61680,65280]
def W : List Witness := [(43690,9,8),(52428,6,4),(61680,6,2),(65280,9,1)]
def cuts : List Bound := [(21845,[17476,20560,21760],2,17472),(43690,[34952,41120,43520],2,43648),(3855,[2570,3084,3840],2,3584),(61680,[41120,49344,61440],2,57536),(17476,[16448,17408],1,17472),(85,[68,80],1,64),(771,[514,768],1,512)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (3,[21845,13107,3855,255],[])
def D0 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h3,h3,h4,h3,h5,h6]) known masks (dest:=D0)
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
end Edge120670.LowerBounds.Treeg13

namespace Edge120670.LowerBounds.Treeg49
open Edge120670.Checker
open Engine
def M : Word := v0
def G : Word := v1
def R : List Word := [v2,v3,v4,v5,v6]
def W : List Witness := [(v2,3,2),(v3,3,1),(v4,5,1),(v5,9,1),(v6,17,1)]
def cuts : List Bound := [(v7,[v8,v9,v10,v11],5,v12),(v13,[v14,v15,v16,v17],5,v18),(v19,[v20,v21,v22,v23],5,v24),(65535,[43690,52428,61680,65280],5,64168),(v25,[v26,v27,v28,v29],4,v30)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (6,[v25,v7,v13,v19,65535],[])
def D0 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]) known masks (dest:=D0)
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
end Edge120670.LowerBounds.Treeg49

namespace Edge120670.LowerBounds.Treeg11
open Edge120670.Checker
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
  apply byPair_ok (h:=#[h17,h4,h3,h18,h3,h6]) known masks (dest:=D0)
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
end Edge120670.LowerBounds.Treeg11

namespace Edge120670.LowerBounds.Treeg48
open Edge120670.Checker
open Engine
def M : Word := v0
def G : Word := v31
def R : List Word := [v2,v3,v4,v5,v6]
def W : List Witness := [(v2,5,4),(v3,18,16),(v4,5,1),(v5,9,1),(v6,17,1)]
def cuts : List Bound := [(v7,[v8,v9,v10,v11],5,v12),(v3,[v32,v33,v34,v35],5,v36),(v19,[v20,v21,v22,v23],5,v37),(v25,[v26,v27,v28,v29],4,v30),(v13,[v14,v15,v16,v17],4,v38),(65535,[43690,52428,61680,65280],4,64160),(13107,[8738,12336,13056],4,12832),(v5,[v39,v34,v40,v41],3,v42),(v8,[v43,v44,v45],2,v46),(v9,[v43,v47,v48],2,v49)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (6,[v25,v7,v13,v19,65535],[])
def S1 : RowState := (5,[v50,v25,v7,v13,v19,65535],[(v50,v25,v13)])
def S2 : RowState := (4,[v51,v25,v7,v13,65535],[(v51,v50,v19),(v50,v25,v13)])
def D2 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed2 (known : KnownBin cuts) : ¬BinViable M G S2 := by
  apply byPair_ok (h:=#[h37,h17,h17,h38,h39,h3,h40,h34,h3,h35]) known masks (dest:=D2)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D1 : Nat → RowState → Bool
  | 0,s => s==S2
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed1 (known : KnownBin cuts) : ¬BinViable M G S1 := by
  apply byPair_ok (h:=#[h27,h17,h17,h28,h29,h3,h30,h31,h3,h32,h33,h34,h3,h35,h36]) known masks (dest:=D1)
  · intro i s h
    unfold D1 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed2 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D0 : Nat → RowState → Bool
  | 0,s => s==S1
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h19,h20,h21,h22,h21,h23,h24,h21,h25,h26]) known masks (dest:=D0)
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
theorem lower (known : KnownBin cuts) : BinLower M R G 7 := by
  apply root_lower (wits:=W) (fuel:=6)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge120670.LowerBounds.Treeg48

namespace Edge120670.LowerBounds.Treeg66
open Edge120670.Checker
open Engine
def M : Word := v0
def G : Word := v52
def R : List Word := [v2,v3,v4,v5,v6]
def W : List Witness := [(v2,9,8),(v3,6,4),(v4,6,2),(v5,9,1),(v6,17,1)]
def cuts : List Bound := [(v25,[v26,v27,v28,v29],5,v53),(v7,[v8,v9,v10,v11],5,v54),(v13,[v14,v15,v16,v17],5,v55),(v19,[v20,v21,v22,v23],5,v56),(65535,[43690,52428,61680,65280],4,61120)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (6,[v25,v7,v13,v19,65535],[])
def D0 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h41,h42,h43,h44,h45,h46,h47,h48,h49,h50]) known masks (dest:=D0)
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
end Edge120670.LowerBounds.Treeg66

namespace Edge120670.LowerBounds.Treeg58
open Edge120670.Checker
open Engine
def M : Word := v0
def G : Word := v57
def R : List Word := [v2,v3,v4,v5,v6]
def W : List Witness := [(v2,9,8),(v3,6,4),(v4,6,2),(v5,9,1),(v6,17,1)]
def cuts : List Bound := [(v25,[v26,v27,v28,v29],5,v58),(v13,[v14,v15,v16,v17],5,v55),(v4,[v59,v33,v40,v60],5,v61),(v7,[v8,v9,v10,v11],4,v62),(v19,[v20,v21,v22,v23],4,v63),(65535,[43690,52428,61680,65280],4,61120),(v64,[v65,v66,v67],4,v68),(v2,[v32,v59,v39,v69],3,v70),(v32,[v71,v72,v73],2,v74),(v16,[v75,v76,v77],2,v78),(v17,[v79,v80,v77],2,v81)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (6,[v25,v7,v13,v19,65535],[])
def S1 : RowState := (5,[255,v25,v7,v13,v19,65535],[(255,v19,65535)])
def S2 : RowState := (4,[v7,v13,v19,65535,v82],[(v82,255,v25),(255,v19,65535)])
def D2 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed2 (known : KnownBin cuts) : ¬BinViable M G S2 := by
  apply byPair_ok (h:=#[h63,h72,h68,h73,h68,h74,h75,h68,h76,h77]) known masks (dest:=D2)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D1 : Nat → RowState → Bool
  | 0,s => s==S2
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed1 (known : KnownBin cuts) : ¬BinViable M G S1 := by
  apply byPair_ok (h:=#[h60,h61,h62,h63,h64,h63,h65,h66,h67,h68,h27,h69,h70,h68,h71]) known masks (dest:=D1)
  · intro i s h
    unfold D1 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed2 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D0 : Nat → RowState → Bool
  | 0,s => s==S1
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h51,h52,h53,h54,h55,h56,h57,h58,h56,h59]) known masks (dest:=D0)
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
theorem lower (known : KnownBin cuts) : BinLower M R G 7 := by
  apply root_lower (wits:=W) (fuel:=6)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge120670.LowerBounds.Treeg58

namespace Edge120670.LowerBounds.Treeg97
open Edge120670.Checker
open Engine
def M : Word := v83
def G : Word := v84
def R : List Word := [v85,v86,v87,v88,v89,v90]
def W : List Witness := [(v85,9,8),(v86,6,4),(v87,6,2),(v88,9,1),(v89,17,1),(v90,33,1)]
def cuts : List Bound := [(v91,[v92,v93,v94,v95,v96],7,v97),(v98,[v99,v100,v101,v102,v103],7,v104),(v105,[v106,v107,v108,v109,v110],7,v111),(v0,[v2,v3,v4,v5,v6],7,v57),(v112,[v113,v114,v115,v116,v117],6,v118),(v87,[v119,v120,v121,v122,v123],6,v124),(v125,[v126,v127,v128,v129,v130],6,v131)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (8,[v91,v98,v112,v125,v105,v0],[])
def S1 : RowState := (7,[v132,v91,v98,v125,v105,v0],[(v132,v112,v125)])
def S2 : RowState := (7,[v128,v91,v98,v125,v105,v0],[(v128,v112,v125)])
def D2 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed2 (known : KnownBin cuts) : ¬BinViable M G S2 := by
  apply byPair_ok (h:=#[h101,h102,h41,h103,h104,h105,h106,h107,h108,h98,h109,h110,h88,h111,h91]) known masks (dest:=D2)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D1 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed1 (known : KnownBin cuts) : ¬BinViable M G S1 := by
  apply byPair_ok (h:=#[h92,h93,h41,h94,h95,h96,h97,h83,h84,h98,h99,h87,h88,h100,h91]) known masks (dest:=D1)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D0 : Nat → RowState → Bool
  | 0,s => s==S1
  | 1,s => s==S2
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h41,h78,h79,h80,h81,h82,h83,h84,h85,h86,h87,h88,h89,h90,h91]) known masks (dest:=D0)
  · intro i s h
    unfold D0 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed1 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed2 known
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
end Edge120670.LowerBounds.Treeg97

namespace Edge120670.LowerBounds.Combined
open Edge120670.Checker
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
  apply Edge120670.LowerBounds.Treeg5.lower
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
  simp only [Edge120670.LowerBounds.Treeg5.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound3 : BinLower 65535 [43690,52428,61680,65280] 61160 5 := by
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
    have yes : dagBoundClosesBin 61160 (4,[21845,13107,3855,255],[]) (3855,[2570,3084,3840],4,3592)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound4 : BinLower 65535 [43690,52428,61680,65280] 61096 5 := by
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
theorem restrictionBound5 : BinLower 65535 [43690,52428,61680,65280] 65192 5 := by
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
theorem restrictionBound6 : BinLower 65535 [43690,52428,61680,65280] 64168 5 := by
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
    have yes : dagBoundClosesBin 64168 (4,[21845,13107,3855,255],[]) (13107,[8738,12336,13056],4,12832)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound7 : BinLower 255 [170,204,240] 168 2 := by
  apply essentialLowerBin (witnesses:=[(170,3,2),(204,3,1),(240,5,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound8 : BinLower 255 [170,204,240] 248 2 := by
  apply essentialLowerBin (witnesses:=[(170,3,2),(204,3,1),(240,4,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound9 : BinLower 255 [170,204,240] 224 2 := by
  apply essentialLowerBin (witnesses:=[(170,5,4),(204,6,4),(240,5,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound10 : BinLower 255 [170,204,240] 236 2 := by
  apply essentialLowerBin (witnesses:=[(170,5,4),(204,2,0),(240,5,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound11 : BinLower 65535 [43690,52428,61680,65280] 61120 4 := by
  apply Edge120670.LowerBounds.Treeg13.lower
  have b0 : BinLower 21845 [17476,20560,21760] 17472 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound7)
    decide +kernel
  have b1 : BinLower 43690 [34952,41120,43520] 43648 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(32768,8),(8192,7),(2048,6),(512,5),(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound8)
    decide +kernel
  have b2 : BinLower 3855 [2570,3084,3840] 3584 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(15,0)],[(3840,4)])]) (origin:=restrictionBound9)
    decide +kernel
  have b3 : BinLower 61680 [41120,49344,61440] 57536 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(61440,8),(240,4)])]) (origin:=restrictionBound10)
    decide +kernel
  have b8 : BinLower 17476 [16448,17408] 17472 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(16384,11),(1024,8),(64,5),(4,2)])]) (origin:=restrictionBound1)
    decide +kernel
  have b12 : BinLower 85 [68,80] 64 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(64,3),(16,2),(4,1)])]) (origin:=restrictionBound0)
    decide +kernel
  have b14 : BinLower 771 [514,768] 512 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(768,6)])]) (origin:=restrictionBound0)
    decide +kernel
  intro b hb
  simp only [Edge120670.LowerBounds.Treeg13.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b8
  · exact b12
  · exact b14
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound12 : BinLower v0 [v2,v3,v4,v5,v6] v1 7 := by
  apply Edge120670.LowerBounds.Treeg49.lower
  have b0 : BinLower v7 [v8,v9,v10,v11] v12 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v133,14),(v134,12),(v135,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound3)
    decide +kernel
  have b1 : BinLower v13 [v14,v15,v16,v17] v18 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(15,0)],[(v77,12),(983040,8),(3840,4)])]) (origin:=restrictionBound4)
    decide +kernel
  have b2 : BinLower v19 [v20,v21,v22,v23] v24 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(255,0)],[(v23,8)])]) (origin:=restrictionBound5)
    decide +kernel
  have b3 : BinLower 65535 [43690,52428,61680,65280] 64168 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(65535,0)],[])]) (origin:=restrictionBound6)
    decide +kernel
  have b4 : BinLower v25 [v26,v27,v28,v29] v30 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(v136,15),(v137,14),(v138,13),(v139,12),(v140,11),(v141,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound11)
    decide +kernel
  intro b hb
  simp only [Edge120670.LowerBounds.Treeg49.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound13 : BinLower 65535 [43690,52428,61680,65280] 65512 5 := by
  have b0 : BinLower 255 [170,204,240] 232 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(255,0)],[])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,3,2),(52428,3,1),(61680,5,1),(65280,8,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(255,[170,204,240],4,232)) b0 (by decide) v
    have yes : dagBoundClosesBin 65512 (4,[21845,13107,3855,255],[]) (255,[170,204,240],4,232)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound14 : BinLower 65535 [43690,52428,61680,65280] 65184 5 := by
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
theorem restrictionBound15 : BinLower 255 [170,204,240] 234 2 := by
  apply essentialLowerBin (witnesses:=[(170,1,0),(204,6,4),(240,6,2)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound16 : BinLower 65535 [43690,52428,61680,65280] 61088 4 := by
  apply Edge120670.LowerBounds.Treeg11.lower
  have b0 : BinLower 13107 [8738,12336,13056] 8736 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound7)
    decide +kernel
  have b1 : BinLower 52428 [34952,49344,52224] 52352 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound8)
    decide +kernel
  have b2 : BinLower 3855 [2570,3084,3840] 3584 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(15,0)],[(3840,4)])]) (origin:=restrictionBound9)
    decide +kernel
  have b3 : BinLower 61680 [41120,49344,61440] 57504 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(61440,8),(240,4)])]) (origin:=restrictionBound15)
    decide +kernel
  have b8 : BinLower 8738 [8224,8704] 8736 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(8192,10),(512,7),(32,4),(2,1)])]) (origin:=restrictionBound1)
    decide +kernel
  have b10 : BinLower 1285 [1028,1280] 1024 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(1024,7),(256,6),(4,1)])]) (origin:=restrictionBound0)
    decide +kernel
  intro b hb
  simp only [Edge120670.LowerBounds.Treeg11.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b8
  · exact b10
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound17 : BinLower 65535 [43690,52428,61680,65280] 65274 3 := by
  apply essentialLowerBin (witnesses:=[(43690,1,0),(52428,10,8),(61680,4,0),(65280,10,2)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound18 : BinLower 255 [170,204,240] 254 2 := by
  apply essentialLowerBin (witnesses:=[(170,1,0),(204,2,0),(240,4,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound19 : BinLower v0 [v2,v3,v4,v5,v6] v31 7 := by
  apply Edge120670.LowerBounds.Treeg48.lower
  have b0 : BinLower v7 [v8,v9,v10,v11] v12 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v133,14),(v134,12),(v135,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound3)
    decide +kernel
  have b1 : BinLower v3 [v32,v33,v34,v35] v36 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v142,16),(v143,14),(v144,12),(786432,10),(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound13)
    decide +kernel
  have b2 : BinLower v19 [v20,v21,v22,v23] v37 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(255,0)],[(v23,8)])]) (origin:=restrictionBound14)
    decide +kernel
  have b3 : BinLower v25 [v26,v27,v28,v29] v30 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(v136,15),(v137,14),(v138,13),(v139,12),(v140,11),(v141,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound11)
    decide +kernel
  have b4 : BinLower v13 [v14,v15,v16,v17] v38 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(15,0)],[(v77,12),(983040,8),(3840,4)])]) (origin:=restrictionBound16)
    decide +kernel
  have b5 : BinLower 65535 [43690,52428,61680,65280] 64160 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound2)
    decide +kernel
  have b7 : BinLower 13107 [8738,12336,13056] 12832 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound2)
    decide +kernel
  have b9 : BinLower v5 [v39,v34,v40,v41] v42 3 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v41,16),(65280,8)])]) (origin:=restrictionBound17)
    decide +kernel
  have b15 : BinLower v8 [v43,v44,v45] v46 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v145,22),(v146,19),(v147,16),(131072,13),(8192,10),(512,7),(32,4),(2,1)])]) (origin:=restrictionBound18)
    decide +kernel
  have b20 : BinLower v9 [v43,v47,v48] v49 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v133,22),(v135,16),(12288,10),(48,4)])]) (origin:=restrictionBound18)
    decide +kernel
  intro b hb
  simp only [Edge120670.LowerBounds.Treeg48.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b7
  · exact b9
  · exact b15
  · exact b20
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound20 : BinLower 65535 [43690,52428,61680,65280] 65248 5 := by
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
theorem restrictionBound21 : BinLower 65535 [43690,52428,61680,65280] 65216 5 := by
  have b0 : BinLower 21845 [17476,20560,21760] 21568 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,9,8),(52428,6,4),(61680,6,2),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(21845,[17476,20560,21760],4,21568)) b0 (by decide) v
    have yes : dagBoundClosesBin 65216 (4,[21845,13107,3855,255],[]) (21845,[17476,20560,21760],4,21568)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound22 : BinLower v0 [v2,v3,v4,v5,v6] v52 7 := by
  apply Edge120670.LowerBounds.Treeg66.lower
  have b0 : BinLower v25 [v26,v27,v28,v29] v53 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(v136,15),(v137,14),(v138,13),(v139,12),(v140,11),(v141,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound5)
    decide +kernel
  have b1 : BinLower v7 [v8,v9,v10,v11] v54 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v133,14),(v134,12),(v135,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound14)
    decide +kernel
  have b2 : BinLower v13 [v14,v15,v16,v17] v55 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(15,0)],[(v77,12),(983040,8),(3840,4)])]) (origin:=restrictionBound20)
    decide +kernel
  have b3 : BinLower v19 [v20,v21,v22,v23] v56 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(255,0)],[(v23,8)])]) (origin:=restrictionBound21)
    decide +kernel
  have b4 : BinLower 65535 [43690,52428,61680,65280] 61120 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(65535,0)],[])]) (origin:=restrictionBound11)
    decide +kernel
  intro b hb
  simp only [Edge120670.LowerBounds.Treeg66.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound23 : BinLower 65535 [43690,52428,61680,65280] 65260 5 := by
  have b0 : BinLower 13107 [8738,12336,13056] 12832 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,5,4),(52428,2,0),(61680,5,1),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(13107,[8738,12336,13056],4,12832)) b0 (by decide) v
    have yes : dagBoundClosesBin 65260 (4,[21845,13107,3855,255],[]) (13107,[8738,12336,13056],4,12832)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound24 : BinLower 65535 [43690,52428,61680,65280] 65528 3 := by
  apply essentialLowerBin (witnesses:=[(43690,3,2),(52428,3,1),(61680,4,0),(65280,8,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound25 : BinLower v0 [v2,v3,v4,v5,v6] v57 7 := by
  apply Edge120670.LowerBounds.Treeg58.lower
  have b0 : BinLower v25 [v26,v27,v28,v29] v58 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(v136,15),(v137,14),(v138,13),(v139,12),(v140,11),(v141,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound6)
    decide +kernel
  have b1 : BinLower v13 [v14,v15,v16,v17] v55 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(15,0)],[(v77,12),(983040,8),(3840,4)])]) (origin:=restrictionBound20)
    decide +kernel
  have b2 : BinLower v4 [v59,v33,v40,v60] v61 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v148,16),(v149,12),(61440,8),(240,4)])]) (origin:=restrictionBound23)
    decide +kernel
  have b3 : BinLower v7 [v8,v9,v10,v11] v62 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v134,18),(196608,12),(768,6)])]) (origin:=restrictionBound2)
    decide +kernel
  have b4 : BinLower v19 [v20,v21,v22,v23] v63 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(255,0)],[(v23,8)])]) (origin:=restrictionBound11)
    decide +kernel
  have b5 : BinLower 65535 [43690,52428,61680,65280] 61120 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(65535,0)],[])]) (origin:=restrictionBound11)
    decide +kernel
  have b7 : BinLower v64 [v65,v66,v67] v68 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v134,18),(196608,12),(768,6)])]) (origin:=restrictionBound2)
    decide +kernel
  have b9 : BinLower v2 [v32,v59,v39,v69] v70 3 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v150,16),(v145,15),(v151,14),(v146,13),(v152,12),(v147,11),(524288,10),(131072,9),(32768,8),(8192,7),(2048,6),(512,5),(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound24)
    decide +kernel
  have b14 : BinLower v32 [v71,v72,v73] v74 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v150,24),(v151,21),(v152,18),(524288,15),(32768,12),(2048,9),(128,6),(8,3)])]) (origin:=restrictionBound18)
    decide +kernel
  have b22 : BinLower v16 [v75,v76,v77] v78 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v77,20),(3840,8)])]) (origin:=restrictionBound18)
    decide +kernel
  have b26 : BinLower v17 [v79,v80,v77] v81 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v77,20),(983040,16)])]) (origin:=restrictionBound18)
    decide +kernel
  intro b hb
  simp only [Edge120670.LowerBounds.Treeg58.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b7
  · exact b9
  · exact b14
  · exact b22
  · exact b26
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound26 : BinLower v0 [v2,v3,v4,v5,v6] v153 6 := by
  have b0 : BinLower v25 [v26,v27,v28,v29] v154 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(v136,15),(v137,14),(v138,13),(v139,12),(v140,11),(v141,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound3)
    decide +kernel
  apply root_lower (wits:=[(v2,5,4),(v3,6,4),(v4,5,1),(v5,9,1),(v6,17,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v25,[v26,v27,v28,v29],5,v154)) b0 (by decide) v
    have yes : dagBoundClosesBin v153 (5,[v25,v7,v13,v19,65535],[]) (v25,[v26,v27,v28,v29],5,v154)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound27 : BinLower v0 [v2,v3,v4,v5,v6] v155 6 := by
  have b0 : BinLower v7 [v8,v9,v10,v11] v156 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v133,14),(v134,12),(v135,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound13)
    decide +kernel
  apply root_lower (wits:=[(v2,5,4),(v3,2,0),(v4,5,1),(v5,9,1),(v6,16,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v7,[v8,v9,v10,v11],5,v156)) b0 (by decide) v
    have yes : dagBoundClosesBin v155 (5,[v25,v7,v13,v19,65535],[]) (v7,[v8,v9,v10,v11],5,v156)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound28 : BinLower v0 [v2,v3,v4,v5,v6] v157 6 := by
  have b0 : BinLower v25 [v26,v27,v28,v29] v158 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(v136,15),(v137,14),(v138,13),(v139,12),(v140,11),(v141,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound4)
    decide +kernel
  apply root_lower (wits:=[(v2,9,8),(v3,6,4),(v4,6,2),(v5,9,1),(v6,17,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v25,[v26,v27,v28,v29],5,v158)) b0 (by decide) v
    have yes : dagBoundClosesBin v157 (5,[v25,v7,v13,v19,65535],[]) (v25,[v26,v27,v28,v29],5,v158)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound29 : BinLower v83 [v85,v86,v87,v88,v89,v90] v84 9 := by
  apply Edge120670.LowerBounds.Treeg97.lower
  have b0 : BinLower v91 [v92,v93,v94,v95,v96] v97 7 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(1,0)],[(v159,31),(v160,30),(v161,29),(v162,28),(v163,27),(v164,26),(v165,25),(v166,24),(v167,23),(v168,22),(v169,21),(v170,20),(v171,19),(v172,18),(v173,17),(v174,16),(v136,15),(v137,14),(v138,13),(v139,12),(v140,11),(v141,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound12)
    decide +kernel
  have b1 : BinLower v98 [v99,v100,v101,v102,v103] v104 7 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(3,0)],[(v175,30),(v176,28),(v177,26),(v178,24),(v179,22),(v180,20),(v181,18),(v182,16),(v133,14),(v134,12),(v135,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound19)
    decide +kernel
  have b2 : BinLower v105 [v106,v107,v108,v109,v110] v111 7 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(65535,0)],[(v110,16)])]) (origin:=restrictionBound22)
    decide +kernel
  have b3 : BinLower v0 [v2,v3,v4,v5,v6] v57 7 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(v0,0)],[])]) (origin:=restrictionBound25)
    decide +kernel
  have b4 : BinLower v112 [v113,v114,v115,v116,v117] v118 6 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(15,0)],[(v183,28),(v184,24),(v185,20),(v186,16),(v77,12),(983040,8),(3840,4)])]) (origin:=restrictionBound26)
    decide +kernel
  have b5 : BinLower v87 [v119,v120,v121,v122,v123] v124 6 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v187,32),(v188,28),(v189,24),(v190,20),(v148,16),(v149,12),(61440,8),(240,4)])]) (origin:=restrictionBound27)
    decide +kernel
  have b6 : BinLower v125 [v126,v127,v128,v129,v130] v131 6 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(255,0)],[(v191,24),(v192,16),(v23,8)])]) (origin:=restrictionBound28)
    decide +kernel
  intro b hb
  simp only [Edge120670.LowerBounds.Treeg97.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound30 : BinLower v193 [v194,v195,v196,v197,v198,v199,v200] v201 10 := by
  have b0 : BinLower v202 [v203,v204,v205,v206,v207,v208] v209 9 := by
    apply dagShiftLowerBin (width:=128) (move:=[([(15,0)],[(v210,60),(v211,56),(v212,52),(v213,48),(v214,44),(v215,40),(v216,36),(v217,32),(v183,28),(v184,24),(v185,20),(v186,16),(v77,12),(983040,8),(3840,4)])]) (origin:=restrictionBound29)
    decide +kernel
  apply root_lower (wits:=[(v194,5,4),(v195,10,8),(v196,5,1),(v197,10,2),(v198,17,1),(v199,33,1),(v200,65,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v202,[v203,v204,v205,v206,v207,v208],9,v209)) b0 (by decide) v
    have yes : dagBoundClosesBin v201 (9,[v218,v219,v202,v220,v221,v222,v83],[]) (v202,[v203,v204,v205,v206,v207,v208],9,v209)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound31 : BinLower ((v223*v224+v225)*v224+v226) [((v227*v224+v228)*v224+v229),((v230*v224+v231)*v224+v232),((v233*v224+v234)*v224+v235),((v236*v224+v237)*v224+v238),((v239*v224+v240)*v224+v241),((v242*v224+v243)*v224+v244),((v245*v224+v246)*v224+v247),((v248*v224+v249)*v224+v250)] ((v251*v224+v252)*v224+v253) 11 := by
  have b0 : BinLower ((v254*v224+v255)*v224+v256) [((v257*v224+v258)*v224+v259),((v260*v224+v261)*v224+v262),((v263*v224+v264)*v224+v265),((v266*v224+v267)*v224+v268),((v269*v224+v270)*v224+v271),((v272*v224+v273)*v224+v274),((v275*v224+v276)*v224+v277)] ((v278*v224+v279)*v224+v280) 10 := by
    apply dagShiftLowerBin (width:=256) (move:=[([(3,0)],[(((v281*v224+v282)*v224+v283),126),(((v284*v224+v285)*v224+v286),124),(((v287*v224+v288)*v224+v289),122),(((v290*v224+v291)*v224+v292),120),(((v293*v224+v294)*v224+v295),118),(((v296*v224+v297)*v224+v298),116),(((v299*v224+v300)*v224+v301),114),(((v302*v224+v303)*v224+v304),112),(((v305*v224+v306)*v224+v307),110),(((v308*v224+v309)*v224+v310),108),(((v311*v224+v312)*v224+v313),106),((v314*v224+v315),104),((v316*v224+v317),102),((v318*v224+v319),100),((v320*v224+v321),98),((v322*v224+v323),96),((v324*v224+v325),94),((v326*v224+v327),92),((v328*v224+v329),90),((v330*v224+v331),88),((v332*v224+v333),86),((v334*v224+v335),84),((v336*v224+v337),82),((v338*v224+v339),80),(v340,78),(v341,76),(v342,74),(v343,72),(v344,70),(v345,68),(v346,66),(v347,64),(v348,62),(v349,60),(v350,58),(v351,56),(v352,54),(v353,52),(v354,50),(v355,48),(v356,46),(v357,44),(v358,42),(v359,40),(v360,38),(v361,36),(v362,34),(v363,32),(v175,30),(v176,28),(v177,26),(v178,24),(v179,22),(v180,20),(v181,18),(v182,16),(v133,14),(v134,12),(v135,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound30)
    decide +kernel
  apply root_lower (wits:=[(((v227*v224+v228)*v224+v229),9,8),(((v230*v224+v231)*v224+v232),18,16),(((v233*v224+v234)*v224+v235),20,16),(((v236*v224+v237)*v224+v238),9,1),(((v239*v224+v240)*v224+v241),18,2),(((v242*v224+v243)*v224+v244),33,1),(((v245*v224+v246)*v224+v247),65,1),(((v248*v224+v249)*v224+v250),129,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(((v254*v224+v255)*v224+v256),[((v257*v224+v258)*v224+v259),((v260*v224+v261)*v224+v262),((v263*v224+v264)*v224+v265),((v266*v224+v267)*v224+v268),((v269*v224+v270)*v224+v271),((v272*v224+v273)*v224+v274),((v275*v224+v276)*v224+v277)],10,((v278*v224+v279)*v224+v280))) b0 (by decide) v
    have yes : dagBoundClosesBin ((v251*v224+v252)*v224+v253) (10,[((v364*v224+v365)*v224+v366),((v254*v224+v255)*v224+v256),((v367*v224+v368)*v224+v369),((v370*v224+v371)*v224+v372),((v373*v224+v374)*v224+v375),((v376*v224+v377)*v224+v378),(v379*v224+v380),v193],[]) (((v254*v224+v255)*v224+v256),[((v257*v224+v258)*v224+v259),((v260*v224+v261)*v224+v262),((v263*v224+v264)*v224+v265),((v266*v224+v267)*v224+v268),((v269*v224+v270)*v224+v271),((v272*v224+v273)*v224+v274),((v275*v224+v276)*v224+v277)],10,((v278*v224+v279)*v224+v280))=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
end Edge120670.LowerBounds.Combined

namespace Edge120670
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Engine
def F (x : Fin 8 → Bool) := decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def witness : Circuit := ⟨[⟨.or, [2,1]⟩,⟨.or, [5,3]⟩,⟨.or, [7,6]⟩,⟨.or, [8,0]⟩,⟨.or, [8,7]⟩,⟨.or, [0,10]⟩,⟨.or, [10,5]⟩,⟨.and, [12,4]⟩,⟨.and, [13,9]⟩,⟨.and, [14,11]⟩,⟨.or, [16,15]⟩,⟨.or, [18,17]⟩],19⟩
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

def bank : List (BitVec 256) := [BitVec.ofNat 256 ((v227*v224+v228)*v224+v229),BitVec.ofNat 256 ((v230*v224+v231)*v224+v232),BitVec.ofNat 256 ((v233*v224+v234)*v224+v235),BitVec.ofNat 256 ((v236*v224+v237)*v224+v238),BitVec.ofNat 256 ((v239*v224+v240)*v224+v241),BitVec.ofNat 256 ((v242*v224+v243)*v224+v244),BitVec.ofNat 256 ((v245*v224+v246)*v224+v247),BitVec.ofNat 256 ((v248*v224+v249)*v224+v250)]
def goal : BitVec 256 := BitVec.ofNat 256 ((v251*v224+v252)*v224+v253)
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
end Edge120670

namespace Edge120670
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
theorem lower : BinLower (fullMask 256) (bank.map BitVec.toNat) goal.toNat 11 := Edge120670.LowerBounds.Combined.restrictionBound31
end Edge120670

end PEqualNP.Outside.L_meta_120670_aux

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Outside.L_meta_120670 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gs o legal _ ev
  have lb := PEqualNP.Outside.L_meta_120670_aux.Edge120670.binaryCostBound PEqualNP.Outside.L_meta_120670_aux.Edge120670.bank PEqualNP.Outside.L_meta_120670_aux.Edge120670.goal 11 PEqualNP.Outside.L_meta_120670_aux.Edge120670.F
    PEqualNP.Outside.L_meta_120670_aux.Edge120670.rawOK PEqualNP.Outside.L_meta_120670_aux.Edge120670.targetOK PEqualNP.Outside.L_meta_120670_aux.Edge120670.lower gs o legal ev
  -- With eleven binary gates already required, a shorter circuit has no NOT gate.
  by_cases big : 12 ≤ gs.length
  · exact ⟨PEqualNP.Outside.L_meta_120670_aux.Edge120670.witness.gates, PEqualNP.Outside.L_meta_120670_aux.Edge120670.witness.output, PEqualNP.Outside.L_meta_120670_aux.Edge120670.mono, big, PEqualNP.Outside.L_meta_120670_aux.Edge120670.eval_witness⟩
  · refine ⟨gs,o,?_,le_rfl,ev⟩
    intro g hg
    obtain ⟨hop,hlen⟩ := legal g hg
    refine ⟨?_,hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have loss := PEqualNP.Outside.L_meta_120670_aux.Engine.countNonNot_le_sub (show ∃ v ∈ gs, v.op = .not from ⟨g,hg,h⟩)
      omega
