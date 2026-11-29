import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59502.Contraction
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
abbrev Bound := Nat × List Word × Nat × Word
def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def flatCount (mask : Nat) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words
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
theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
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
namespace PackedRect
def full : ℕ := 22300745198530623141535718272648361505980415
def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')
def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)
end PackedRect
abbrev Witness := Word × Nat × Nat
def witnessWord (w : Witness) : Word := w.1
def essentialB (mask target : Word) (stock : List Word) (entry : Witness) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
def unpackWitnesses (stock : List Word) (codes : List Nat) : List Witness :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes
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
theorem maskedTransfer {mask w : Word} {select : Fin rows → Fin rows}
    (same : relabel select mask = mask) (hw : Masked mask w) :
    Masked mask (relabel select w) := by
  unfold Masked at *
  rw [← same, ← relabelAnd, hw]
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
abbrev DagLink := Nat × Nat
abbrev DagLinks := Nat → Nat → Option DagLink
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
def dagPairReject (mask goal : Word) (directed : Bool) (ws : List Word) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)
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
def dagStateOK (mask : Word) (ws : List Word) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem dagStateOKSpec {mask : Word} {ws : List Word} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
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
theorem readWordMasked {mask : Word} {ws : List Word}
    (all : ∀ w ∈ ws, Masked mask w) (i : Nat) : Masked mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [Masked]
  | some w => exact all w (List.mem_of_getElem? h)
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
def projectDAGStock (mask : Word) (source : List Word) (indices : List Nat) : List Word :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices
theorem stockMaskedOfCheck {mask : Word} {stock : List Word}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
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
def GateWordMono (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)
def WordBuildsMono (mask : Nat) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateWordMono mask roots w ∧ WordBuildsMono mask (w :: roots) ws
def MonoLower (mask : Nat) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuildsMono mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length
theorem gateMonoOfAvailable {mask : Nat} {bank : List Word} {w : Word}
    (av : AvailableWord mask bank w) : GateWordMono mask bank w :=
  ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩
def maskFlatF (mask word : Word) : Bool :=
  dagForceWord (word &&& mask) (fun v => v == 0 || v == mask)
theorem maskFlatF_eq (mask word : Word) : maskFlatF mask word = maskFlat mask word := by
  simp [maskFlatF, maskFlat, dagForceWordEq]
def flatCountF (mask : Word) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlatF mask word then count + 1 else count) words
theorem flatCountF_eq (mask : Word) (words : List Word) : flatCountF mask words = flatCount mask words := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    change (if maskFlatF mask w then flatCountF mask ws + 1 else flatCountF mask ws) =
      (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws)
    rw [maskFlatF_eq, ih]
def dagBoundHeaderOK (target : Word) (bound : Bound) : Bool :=
  let (mask, _, _, goal) := bound
  (target &&& mask) == goal && goal != 0 && goal != mask
abbrev DagLinkList := Nat → List (Nat × Nat × Nat)
def dagUnpackLinksGo (data width tokenBits destBits tokMask destMask : Nat) : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, pos =>
      dagForceWord (unpack data width pos) (fun code =>
        dagForceWord (code &&& tokMask) (fun tk =>
          dagForceWord ((code >>> tokenBits) &&& destMask) (fun ds =>
            dagForceWord (code >>> (tokenBits + destBits)) (fun au =>
              (tk, ds, au) :: dagUnpackLinksGo data width tokenBits destBits tokMask destMask n (pos + 1)))))
def dagExtractLinks (index data indexWidth sizeBits tokenBits destBits autoBits : Nat) : DagLinkList :=
  fun parent =>
    dagForceWord (unpack index indexWidth parent) (fun entry =>
      dagForceWord (entry &&& fullMask sizeBits) (fun size =>
        dagForceWord (entry >>> sizeBits) (fun offset =>
          dagUnpackLinksGo data (tokenBits + destBits + autoBits) tokenBits destBits
            (fullMask tokenBits) (fullMask destBits) size offset)))
def dagFindLink : List (Nat × Nat × Nat) → Nat → Option DagLink
  | [], _ => none
  | (tk, ds, au) :: rest, token =>
      if Nat.beq tk token then some (ds, au) else dagFindLink rest token
def dagForceLinkList (ls : List (Nat × Nat × Nat)) (cont : List (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun e _ next k =>
      dagForceWord e.1 (fun tk =>
        dagForceWord e.2.1 (fun ds =>
          dagForceWord e.2.2 (fun au =>
            next (fun rest => k ((tk, ds, au) :: rest)))))) ls) cont
theorem dagForceLinkListEq (ls : List (Nat × Nat × Nat)) (cont : List (Nat × Nat × Nat) → Bool) :
    dagForceLinkList ls cont = cont ls := by
  induction ls generalizing cont with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨tk, ds, au⟩ := e
    change dagForceWord tk (fun tk' => dagForceWord ds (fun ds' => dagForceWord au (fun au' =>
      dagForceLinkList es (fun rest => cont ((tk', ds', au') :: rest))))) = _
    rw [dagForceWordEq, dagForceWordEq, dagForceWordEq, ih]
def dagHighest7 (value : Word) : Nat :=
  (Nat.rec (motive := fun _ => Word → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset + shift))) 7) value 0
def dagSamplePairOK (mask goal : Word) (code : Nat) : Bool :=
  let p := code &&& 511
  let n := code >>> 9
  goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 256 && Nat.blt n 256
def dagSampleValid (mask goal : Word) (sample : DagSample) : Bool :=
  treeBlock 0 sample.2 (fun k => dagSamplePairOK mask goal (unpack sample.1 18 k))
def dagPackWords256 (ws : List Word) : Word :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 256) ||| (tail <<< 256)) ws
def dagLaneMarks256 (n : Nat) : Word :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 256)) n
def dagOmitted256 (aBit bBit : Word) (left right : Bool) : Word :=
  (if left then 0 else aBit) ||| (if right then 0 else bBit)
theorem dagPackBits256 {ws : List Word} {i row : Nat} (inside : i < ws.length) (width : row < 256) :
    (dagPackWords256 ws).testBit (256 * i + row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 256) ||| (dagPackWords256 ws <<< 256)).testBit (256 * i + row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      rw [fullMask, Nat.testBit_two_pow_sub_one]
      simp [width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 256 ≤ 256 * i.succ + row := by omega
      have offset : 256 * i.succ + row - 256 = 256 * i + row := by omega
      have past : ¬ 256 * i.succ + row < 256 := by omega
      rw [fullMask, Nat.testBit_two_pow_sub_one]
      simp [crossed, offset, past, ih hi]
theorem dagMarkBits256 {length i : Nat} (inside : i < length) :
    (dagLaneMarks256 length).testBit (256 * i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks256 length <<< 256)).testBit (256 * i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 256 ≤ 256 * i.succ := by omega
      have offset : 256 * i.succ - 256 = 256 * i := by omega
      simp [crossed, offset, ih hi]
def dagPackedPair256 (packed marks erased out : Word) (directed : Bool) (code : Nat) : Bool :=
  dagForceWord (code &&& 511) (fun p =>
    dagForceWord (code >>> 9) (fun n =>
      let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
      gateOK &&
        dagForceWord ((packed >>> p) &&& marks) (fun up =>
          dagForceWord ((packed >>> n) &&& marks) (fun down =>
            let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
            Nat.beq (contrast &&& (marks ^^^ erased)) 0))))
theorem dagPackedPair256Sound {mask goal out : Word} {ws : List Word} {directed : Bool}
    {code a b : Nat} {left right : Bool}
    (nd : ws.Nodup) (pairOK : dagSamplePairOK mask goal code = true)
    (checked : dagPackedPair256 (dagPackWords256 ws) (dagLaneMarks256 ws.length)
      (dagOmitted256 (1 <<< (256 * a)) (1 <<< (256 * b)) left right) out directed code = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) [code] = true := by
  apply List.any_eq_true.mpr
  refine ⟨code, List.mem_cons_self, ?_⟩
  simp only [dagSamplePairOK, Bool.and_eq_true, Nat.blt_eq] at pairOK
  obtain ⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩ := pairOK
  simp only [dagPackedPair256, dagForceWordEq, Bool.and_eq_true] at checked
  obtain ⟨output, closure⟩ := checked
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp, hn⟩, neg⟩, List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i, inside, eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted256 (1 <<< (256 * a)) (1 <<< (256 * b)) left right).testBit (256 * i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (256 * j)).testBit (256 * i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 256 * j ≠ 256 * i by omega]
    simp [dagOmitted256, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks256 ws.length
  let signal := dagPackWords256 ws
  have mark : marks.testBit (256 * i) = true := dagMarkBits256 inside
  have test {j : Nat} (within : j < 256) :
      ((signal >>> j) &&& marks).testBit (256 * i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits256 inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (256 * i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted256 (1 <<< (256 * a)) (1 <<< (256 * b)) left right)).testBit (256 * i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px, nx, pt, nt, Nat.testBit_and, Nat.testBit_xor, mark, omitted, p, n] at h ⊢
def dagSampleKill256 (sample : DagSample) (full : Word) (counts : DagCounts)
    (xC yC outC packed marks aBit bBit out : Word) (directed ka kb : Bool) : Bool :=
  let dx := if ka then 0 else xC
  let dy := if kb then 0 else yC
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| outC) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then false
    else dagForceWord (dagHighest7 missing) (fun idx =>
      if Nat.blt idx sample.2 then
        dagForceWord (unpack sample.1 18 idx) (fun code =>
          dagPackedPair256 packed marks (dagOmitted256 aBit bBit ka kb) out directed code)
      else false))
def dagNodeBoundsGo (bounds : Array Bound) (dataPacked cutBits : Nat) : Nat → Nat → List Bound
  | 0, _ => []
  | n + 1, pos =>
      match bounds[unpack dataPacked cutBits pos]? with
      | none => dagNodeBoundsGo bounds dataPacked cutBits n (pos + 1)
      | some b => b :: dagNodeBoundsGo bounds dataPacked cutBits n (pos + 1)
theorem dagNodeBoundsGo_mem {bounds : Array Bound} {dataPacked cutBits : Nat} :
    ∀ cnt off b, b ∈ dagNodeBoundsGo bounds dataPacked cutBits cnt off → b ∈ bounds.toList := by
  intro cnt
  induction cnt with
  | zero => intro _ _ h; cases h
  | succ n ih =>
    intro off b h
    unfold dagNodeBoundsGo at h
    split at h
    · exact ih _ _ h
    next x hx =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hx)
      · exact ih _ _ h
def dagNodeBounds (bounds : Array Bound) (idxPacked dataPacked indexWidth sizeBits cutBits i : Nat) : List Bound :=
  let entry := unpack idxPacked indexWidth i
  dagNodeBoundsGo bounds dataPacked cutBits (entry &&& fullMask sizeBits) (entry >>> sizeBits)
theorem dagNodeBounds_mem {bounds : Array Bound} {idxPacked dataPacked indexWidth sizeBits cutBits i : Nat} :
    ∀ b ∈ dagNodeBounds bounds idxPacked dataPacked indexWidth sizeBits cutBits i, b ∈ bounds.toList :=
  fun b h => dagNodeBoundsGo_mem _ _ b h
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
theorem dagPartitionLiveBin {mask goal : Word} {ws : List Word} {k : Nat}
    (goalMask : Masked mask goal) (live : LiveBin mask goal k ws.toFinset) :
    dagPartition false ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition false ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition false ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  have same := liveBinAgrees live (pm.trans nm.1.symm) (fun w hw => by
    simpa [AgreesAt] using agree w (List.mem_toFinset.mp hw))
  simp [AgreesAt, hp, nm.2] at same
theorem dagPairsOpenBin {mask goal : Word} {ws : List Word} {pairs : List Nat} {k : Nat}
    (masked : Masked mask goal) (live : LiveBin mask goal k ws.toFinset) :
    dagPairReject mask goal false ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code, _, check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  have h := liveBinAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
    have pair := bank _ (List.mem_toFinset.mp hw)
    simpa [AgreesAt] using pair)
  simp [AgreesAt, hp, neg] at h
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
theorem essentialLiftBin {mask target : Word} {stock cutStock : List Word} {witnesses : List Witness}
    {minimum cut prior : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : properWord cut (target &&& cut))
    (supplies : ∀ w ∈ stock, AvBin cut cutStock (w &&& cut))
    (known : BinLower cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (flatSet cut (witnesses.map (fun e => normWord mask (witnessWord e))).toFinset).card) :
    BinLower mask stock target minimum := by
  intro values build hit
  obtain ⟨k, S, hk, live, sub⟩ := extractBinLive masked build hit proper
  have subW := essentialWordsInBin ok sub live
  have subFlat : flatSet cut (witnesses.map (fun e => normWord mask (witnessWord e))).toFinset ⊆ flatSet cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬maskedFlat cut target := by simpa [maskedFlat, properWord] using cutProper
  obtain ⟨n, budget, built⟩ := maskedBuildBin live cut submask pf
  have starts : ∀ w ∈ projectedStock cut S, AvBin cut cutStock w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨orig, omem, rfl⟩ := List.mem_map.mp (sub x hx)
      rcases normWord_eq_or mask orig with e | e
      · rw [e]; exact supplies _ omem
      · rw [e, cofNot submask]; exact avBin_not (supplies _ omem)
  obtain ⟨ys, len, built', out⟩ := buildableBinWords built starts
  have lower := known ys built' out
  omega
def normWordFast (mask w : Word) : Word :=
  dagForceWord (mask ^^^ w) (fun c => if Nat.blt w c then w else c)
theorem normWordFast_eq (mask w : Word) : normWordFast mask w = normWord mask w := by
  simp [normWordFast, normWord, dagForceWordEq, Nat.blt_eq]
def normBinOp4Fast (mask op x y : Word) : Word :=
  normWordFast mask (binOp4 mask op x y)
theorem normBinOp4Fast_eq (mask op x y : Word) : normBinOp4Fast mask op x y = normBinOp4 mask op x y :=
  normWordFast_eq mask (binOp4 mask op x y)
def availableNormB (bank : List Word) (v : Word) : Bool :=
  v == 0 || bank.contains v
theorem availableNormB_spec {mask : Word} {orig bank : List Word} {w : Word}
    (mw : Masked mask w) (hbank : ∀ x ∈ bank, AvBin mask orig x)
    (h : availableNormB bank (normWord mask w) = true) : AvBin mask orig w := by
  simp only [availableNormB, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with hz | hm
  · rcases normWord_eq_or mask w with e | e
    · exact Or.inl (e.symm.trans hz)
    · have : mask ^^^ w = 0 := e.symm.trans hz
      have h1 : w = mask := by
        have h2 := congrArg (fun z => mask ^^^ z) this
        rw [xor_cancel_left, Nat.xor_zero] at h2
        exact h2
      exact Or.inr (Or.inl h1)
  · have hav := hbank _ hm
    rcases normWord_eq_or mask w with e | e
    · rwa [e] at hav
    · rw [e] at hav
      have := avBin_not hav
      rwa [xor_cancel_left] at this
def stockWordBinF (mask : Word) (nstock needed : List Word) (word : Word) : List Word :=
  dagForceWord (normWordFast mask (word &&& mask)) (fun v =>
    if availableNormB nstock v || needed.contains v then needed else v :: needed)
def recipeStartBinF (mask : Word) (nstock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (stockWordBinF mask nstock seen word)) words) []
def recipeClosureBinF (mask : Word) (nstock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (dagForceWord (normWordFast mask (out &&& mask)) (fun vo =>
        if seen.contains vo then
          stockWordBinF mask nstock (stockWordBinF mask nstock seen a) b else seen)))
    history start
def recipeGateBinNorm (mask : Word) (nbank : List Word) (v ma mb : Word) : Bool :=
  availableNormB nbank (normWordFast mask ma) && availableNormB nbank (normWordFast mask mb) &&
    (v == normWordFast mask (ma &&& mb) || v == normWordFast mask (ma ||| mb) ||
     v == normWordFast mask (ma &&& (mask ^^^ mb)) || v == normWordFast mask ((mask ^^^ ma) &&& mb))
theorem recipeGateBinNorm_spec {mask : Word} {orig nbank : List Word} {v ma mb : Word}
    (hma : Masked mask ma) (hmb : Masked mask mb)
    (hbank : ∀ x ∈ nbank, AvBin mask orig x)
    (h : recipeGateBinNorm mask nbank v ma mb = true) : GateBin mask orig v := by
  simp only [recipeGateBinNorm, normWordFast_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨ha, hb⟩, eq⟩ := h
  have havA := availableNormB_spec hma hbank ha
  have havB := availableNormB_spec hmb hbank hb
  rcases eq with ((rfl | rfl) | rfl) | rfl
  · exact gateBin_normBinOp4 (op := 0) (by decide) hma hmb havA havB
  · exact gateBin_normBinOp4 (op := 1) (by decide) hma hmb havA havB
  · exact gateBin_normBinOp4 (op := 2) (by decide) hma hmb havA havB
  · exact gateBin_normBinOp4 (op := 3) (by decide) hma hmb havA havB
def replayRecipesBinF (mask : Word) (needed : List Word) : List (Word × Word × Word) → List Word → List Word
  | [], _ => []
  | (w, a, b) :: rs, nbank =>
      dagForceWord (normWordFast mask (w &&& mask)) (fun v =>
        if needed.contains v && !availableNormB nbank v then
          dagForceWord (a &&& mask) (fun ma =>
            dagForceWord (b &&& mask) (fun mb =>
              if recipeGateBinNorm mask nbank v ma mb then
                v :: replayRecipesBinF mask needed rs (v :: nbank)
              else replayRecipesBinF mask needed rs nbank))
        else replayRecipesBinF mask needed rs nbank)
theorem replayRecipesBinFBuilds (mask : Word) (needed : List Word) (recipes : List (Word × Word × Word))
    (orig nbank : List Word) (hbank : ∀ x ∈ nbank, AvBin mask orig x) :
    WordBuildsBin mask orig (replayRecipesBinF mask needed recipes nbank) ∧
      ∀ x ∈ replayRecipesBinF mask needed recipes nbank, x ∈ replayRecipesBinF mask needed recipes nbank := by
  refine ⟨?_, fun _ h => h⟩
  induction recipes generalizing orig nbank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuildsBin mask orig (dagForceWord (normWordFast mask (w &&& mask)) (fun v =>
      if needed.contains v && !availableNormB nbank v then
        dagForceWord (a &&& mask) (fun ma =>
          dagForceWord (b &&& mask) (fun mb =>
            if recipeGateBinNorm mask nbank v ma mb then
              v :: replayRecipesBinF mask needed recipes (v :: nbank)
            else replayRecipesBinF mask needed recipes nbank))
      else replayRecipesBinF mask needed recipes nbank))
    simp only [dagForceWordEq, normWordFast_eq]
    split
    · split
      · rename_i h1 h2
        refine ⟨recipeGateBinNorm_spec (restrictWord mask a) (restrictWord mask b) hbank h2, ?_⟩
        apply ih (normWord mask (w &&& mask) :: orig) (normWord mask (w &&& mask) :: nbank)
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
        · exact avBin_weaken (fun y hy => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hy)))) (hbank x hx)
      · exact ih orig nbank hbank
    · exact ih orig nbank hbank
def dagBoundClosesBinNoHdr (state : RowState) (bound : Bound) : Bool :=
  let (mask, nstock, lower, _) := bound
  let (fuel, ws, history) := state
  dagForceWord (fuel - flatCountF mask ws) (fun remaining =>
    if Nat.blt remaining lower then
      dagForceWords (recipeStartBinF mask nstock ws) (fun start =>
        if Nat.blt (start.length + remaining) lower then
          dagForceWords (recipeClosureBinF mask nstock history start) (fun needed =>
            if Nat.blt (needed.length + remaining) lower then
              dagForceWords (replayRecipesBinF mask needed history.reverse nstock) (fun replay =>
                Nat.blt (replay.length + remaining) lower &&
                  ws.all (fun w => dagForceWord (normWordFast mask (w &&& mask)) (fun v =>
                    availableNormB (replay ++ nstock) v)))
            else false)
        else false)
    else false)
def dagKnownClosesBinNoHdr (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => dagBoundClosesBinNoHdr state bound || later) bounds
def dagFilterForceBoundsBin (target : Word) (bounds : List Bound) (cont : List Bound → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Bound → Bool) → Bool) (fun k => k [])
    (fun b _ next k =>
      dagForceWord b.1 (fun m' =>
        dagForceWord b.2.2.2 (fun g' =>
          if (target &&& m') == g' && g' != 0 && g' != m' then
            dagForceWords (b.2.1.map (fun w => normWordFast m' w)) (fun nst' =>
              next (fun rest => k ((m', nst', b.2.2.1, g') :: rest)))
          else next k))) bounds) cont
theorem dagFilterForceBoundsBinEq (target : Word) (bounds : List Bound) (cont : List Bound → Bool) :
    dagFilterForceBoundsBin target bounds cont =
      cont ((bounds.filter (dagBoundHeaderOK target)).map (fun b => (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2))) := by
  induction bounds generalizing cont with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨m, st, lo, g⟩ := b
    change dagForceWord m (fun m' => dagForceWord g (fun g' =>
      if (target &&& m') == g' && g' != 0 && g' != m' then
        dagForceWords (st.map (fun w => normWordFast m' w)) (fun nst' =>
          dagFilterForceBoundsBin target bs (fun rest => cont ((m', nst', lo, g') :: rest)))
      else dagFilterForceBoundsBin target bs cont)) = _
    simp only [dagForceWordEq, dagForceWordsEq, List.filter_cons, dagBoundHeaderOK]
    have hm : st.map (fun w => normWordFast m w) = st.map (normWord m) := by
      congr 1; funext w; exact normWordFast_eq m w
    by_cases hc : ((target &&& m) == g && g != 0 && g != m) = true
    · simp only [hc, ite_true, hm, List.map_cons]; exact ih _
    · simp only [Bool.not_eq_true] at hc; simp only [hc, Bool.false_eq_true, ite_false]; exact ih _
def dagBoundClosesBinFast (target : Word) (state : RowState) (bound : Bound) : Bool :=
  let (mask, nstock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCountF mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStartBinF mask nstock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosureBinF mask nstock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipesBinF mask needed history.reverse nstock) (fun replay =>
                  Nat.blt (replay.length + remaining) lower &&
                    ws.all (fun w => dagForceWord (normWordFast mask (w &&& mask)) (fun v =>
                      availableNormB (replay ++ nstock) v)))
              else false)
          else false)
      else false)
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
def dagKnownClosesBin (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => dagBoundClosesBin target state bound || later) bounds
def KnownBin (bounds : List Bound) : Prop :=
  ∀ bound ∈ bounds, BinLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1
theorem extendKnownBin {bound : Bound} {bounds : List Bound}
    (old : KnownBin bounds)
    (new : BinLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    KnownBin (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h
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
theorem knownClosesBinSound {mask target : Word} {bounds : List Bound} {state : RowState}
    (known : KnownBin bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : BinViable mask target state) :
    dagKnownClosesBin target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundClosesBin target state bound || dagKnownClosesBin target bounds state) = false
    rw [boundClosesBinSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
theorem boundClosesBinFastSound {mask target : Word} {state : RowState} {bound : Bound}
    (known : BinLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : BinViable mask target state) :
    dagBoundClosesBinFast target state (bound.1, bound.2.1.map (normWord bound.1), bound.2.2.1, bound.2.2.2) = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveBin mask target k ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let nstock := stock.map (normWord cut)
  let needed := recipeClosureBinF cut nstock history (recipeStartBinF cut nstock ws)
  let replay := replayRecipesBinF cut needed history.reverse nstock
  simp only [dagBoundClosesBinFast, dagForceWordEq, dagForceWordsEq, flatCountF_eq, normWordFast_eq,
    Nat.blt_eq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  have hlen : replay.length + (fuel - flatCount cut ws) < minimum := Nat.blt_eq.mp length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuildBin live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have hnst : ∀ x ∈ nstock, AvBin cut stock x := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    rcases normWord_eq_or cut s with e | e
    · rw [e]; exact Or.inr (Or.inr (Or.inl hs))
    · rw [e]; exact Or.inr (Or.inr (Or.inr (by rwa [xor_cancel_left])))
  have hrep := (replayRecipesBinFBuilds cut needed history.reverse stock nstock hnst).1
  have hbank : ∀ x ∈ replay ++ nstock, AvBin cut (replay ++ stock) x := by
    intro x hx
    rcases List.mem_append.mp hx with hr | hs
    · exact Or.inr (Or.inr (Or.inl (List.mem_append_left stock hr)))
    · exact avBin_weaken (fun y hy => Or.inr (Or.inr (Or.inl (List.mem_append_right replay hy)))) (hnst x hs)
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvBin cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableNormB_spec (restrictWord cut v) hbank (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableBinWords build supply
  have both := buildsBin_append hrep built
  have hit : AvBin cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact avBin_weaken (fun v hv => Or.inr (Or.inr (Or.inl (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv)))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega
theorem knownClosesBinNoHdrSound {mask target : Word} {bounds : List Bound} {state : RowState}
    (known : KnownBin bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hdr : ∀ b ∈ bounds, dagBoundHeaderOK target b = true)
    (viable : BinViable mask target state) :
    dagKnownClosesBinNoHdr (bounds.map (fun b => (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2))) state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundClosesBinNoHdr state (bound.1, bound.2.1.map (normWord bound.1), bound.2.2.1, bound.2.2.2) ||
      dagKnownClosesBinNoHdr (bounds.map (fun b => (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2))) state) = false
    have h1 := boundClosesBinFastSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable
    have hh := hdr bound List.mem_cons_self
    have heq : dagBoundClosesBinNoHdr state (bound.1, bound.2.1.map (normWord bound.1), bound.2.2.1, bound.2.2.2) =
        dagBoundClosesBinFast target state (bound.1, bound.2.1.map (normWord bound.1), bound.2.2.1, bound.2.2.2) := by
      obtain ⟨f, ws, hist⟩ := state
      obtain ⟨m, st, lo, g⟩ := bound
      simp only [dagBoundHeaderOK] at hh
      simp only [dagBoundClosesBinNoHdr, dagBoundClosesBinFast, hh, Bool.true_and]
    rw [heq, h1]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
      (fun b hb => hdr b (List.mem_cons_of_mem _ hb))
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
def normStock (mask : Word) (stock : List Word) : List Word :=
  List.rec [] (fun w _ rest => insertWord (normWord mask w) rest) stock
theorem normStockSet (mask : Word) (stock : List Word) :
    (normStock mask stock).toFinset = (stock.map (normWord mask)).toFinset := by
  induction stock with
  | nil => simp [normStock]
  | cons w ws ih =>
    change (insertWord (normWord mask w) (normStock mask ws)).toFinset = _
    rw [insertWordSet, ih]; simp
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
def dagDirectChildBin (mask : Word) (state : RowState) (a b op keep x y out : Nat) : Option RowState :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || a ≥ b then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    let rest := keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    some (fuel - 1, insertWord out rest, (out, x, y) :: history)
theorem dagDirectChildBinEq {mask a b op keep : Nat} {state : RowState}
    (hb : b < 64) (hop : op < 4) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChildBin mask state a b op keep x y (normBinOp4 mask op x y) =
      childStateBin mask (gateTokenBin a b op keep) state := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨keepEq, opEq, aEq, bEq⟩ := gateTokenBinFields (a := a) hb hop hk
  simp only [childStateBin, dagDirectChildBin, keepWord, keepEq, opEq, aEq, bEq]
def dagTraceBin (mask : Word) (nstock : List Word) (fuel : Nat) (forest : Forest)
    (i : Nat) : Option RowState :=
  (Nat.rec (motive := fun _ => Nat → Option RowState) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ nstock.length then some (rootState nstock fuel token) else none
      else (previous (parent - 1)).bind (childStateBin mask token)) (fuel + 1)) i
def dagMoveWordsBin (mask : Word) (m : WordMove) (ws : List Word) : List Word :=
  List.rec [] (fun w _ next => insertWord (normWord mask (mixMove m w)) next) ws
theorem dagMoveSetBin {mask : Word} {m : WordMove} {ws : List Word} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWordsBin mask m ws).toFinset = ws.toFinset.image (fun w => normWord mask (relabel select w)) := by
  induction ws with
  | nil => simp [dagMoveWordsBin]
  | cons w ws ih =>
    change (insertWord (normWord mask (mixMove m w)) (dagMoveWordsBin mask m ws)).toFinset = _
    rw [insertWordSet, ih (fun u hu => agree _ (List.mem_cons_of_mem _ hu)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
def dagRefBin (mask : Word) (count : Nat) (states : Nat → Option RowState)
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
          else match moves[auto - 1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWordsBin mask m state.2.1
theorem liveBinMaskedImage {mask goal : Word} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k : Nat} {S : Finset Word} (live : LiveBin mask goal k S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveBin mask goal k (S.image (fun w => normWord mask (relabel select w))) := by
  let g := relabel select
  let f := fun w => normWord mask (g w)
  have hmask : g mask = mask := auto.2.1
  have hxor (w : Word) : g (mask ^^^ w) = mask ^^^ g w := by dsimp only [g]; rw [relabelXor, auto.2.1]
  have fnrm (w : Word) : f (normWord mask w) = f w := by
    rcases normWord_eq_or mask w with h | h
    · rw [h]
    · simp only [f, h, hxor, normWord_symm]
  have injG {a b : Word} (ma : Masked mask a) (mb : Masked mask b) : g a = g b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have injF {a b : Word} (ma : Masked mask a) (mb : Masked mask b)
      (na : normWord mask a = a) (nb : normWord mask b = b) (eq : f a = f b) : a = b := by
    have hrel : g a = g b ∨ g a = mask ^^^ g b := by
      rcases normWord_eq_or mask (g a) with ea | ea <;> rcases normWord_eq_or mask (g b) with eb | eb
      · left; exact ea.symm.trans (eq.trans eb)
      · right; exact ea.symm.trans (eq.trans eb)
      · right
        have h1 : mask ^^^ g a = g b := ea.symm.trans (eq.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1; rw [xor_cancel_left] at this; exact this
      · left
        have h1 : mask ^^^ g a = mask ^^^ g b := ea.symm.trans (eq.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1; rw [xor_cancel_left, xor_cancel_left] at this; exact this
    rcases hrel with h1 | h1
    · exact injG ma mb h1
    · rw [← hxor] at h1
      have h2 := injG ma (masked_xor mb) h1
      rw [← na, h2, normWord_symm, nb]
  have properF {a : Word} (ma : Masked mask a) (ha : properWord mask a) : properWord mask (f a) := by
    apply proper_norm
    exact ⟨fun eq => ha.1 (injG ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (injG ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {T : Finset Word} {v : Word} (hv : v ∉ T) (mv : Masked mask v) (nv : normWord mask v = v)
      (ms : ∀ w ∈ T, Masked mask w) (ns : ∀ w ∈ T, normWord mask w = w) : f v ∉ T.image f := by
    intro hw
    obtain ⟨w, hs, eq⟩ := Finset.mem_image.mp hw
    exact hv (injF (ms w hs) mv (ns w hs) nv eq ▸ hs)
  have opImage {a b : Word} (ma : Masked mask a) (mb : Masked mask b) {op : Nat} (hop : op < 4) :
      ∃ op', op' < 4 ∧ f (normBinOp4 mask op a b) = normBinOp4 mask op' (f a) (f b) := by
    have mfa : Masked mask (f a) := masked_norm (maskedTransfer hmask ma)
    have mfb : Masked mask (f b) := masked_norm (maskedTransfer hmask mb)
    have ga_rel : g a = f a ∨ g a = mask ^^^ f a := by
      rcases normWord_eq_or mask (g a) with h | h
      · exact Or.inl h.symm
      · right; have := congrArg (fun z => mask ^^^ z) h; rw [xor_cancel_left] at this; exact this.symm
    have gb_rel : g b = f b ∨ g b = mask ^^^ f b := by
      rcases normWord_eq_or mask (g b) with h | h
      · exact Or.inl h.symm
      · right; have := congrArg (fun z => mask ^^^ z) h; rw [xor_cancel_left] at this; exact this.symm
    have hstep : f (normBinOp4 mask op a b) = normWord mask (binOp4 mask op (g a) (g b)) := by
      rw [normBinOp4, fnrm]
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · simp [f, binOp4, g, relabelAnd]
      · simp [f, binOp4, g, relabelOr]
      · simp [f, binOp4, g, relabelAnd, hxor]
      · simp [f, binOp4, g, relabelAnd, hxor]
    rw [hstep]
    have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
    rcases hcase with rfl | rfl | rfl | rfl <;> rcases ga_rel with hga | hga <;> rcases gb_rel with hgb | hgb
    · exact ⟨0, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨2, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨3, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨1, by decide, by rw [hga, hgb]; change normWord mask ((mask ^^^ f a) &&& (mask ^^^ f b)) = _; rw [← demorgan_or mfa mfb, normWord_symm]; rfl⟩
    · exact ⟨1, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨3, by decide, by
        rw [hga, hgb]; change normWord mask (f a ||| (mask ^^^ f b)) = _
        have h1 : mask ^^^ ((mask ^^^ f a) &&& f b) = f a ||| (mask ^^^ f b) := by
          rw [demorgan_and (masked_xor mfa) mfb, xor_cancel_left]
        rw [← h1, normWord_symm]; rfl⟩
    · exact ⟨2, by decide, by
        rw [hga, hgb]; change normWord mask ((mask ^^^ f a) ||| f b) = _
        have h1 : mask ^^^ (f a &&& (mask ^^^ f b)) = (mask ^^^ f a) ||| f b := by
          rw [demorgan_and mfa (masked_xor mfb), xor_cancel_left]
        rw [← h1, normWord_symm]; rfl⟩
    · exact ⟨0, by decide, by rw [hga, hgb]; change normWord mask ((mask ^^^ f a) ||| (mask ^^^ f b)) = _; rw [← demorgan_and mfa mfb, normWord_symm]; rfl⟩
    · exact ⟨2, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨0, by decide, by rw [hga, hgb]; change normWord mask (f a &&& (mask ^^^ (mask ^^^ f b))) = _; rw [xor_cancel_left]; rfl⟩
    · exact ⟨1, by decide, by rw [hga, hgb]; change normWord mask ((mask ^^^ f a) &&& (mask ^^^ f b)) = _; rw [← demorgan_or mfa mfb, normWord_symm]; rfl⟩
    · exact ⟨3, by decide, by rw [hga, hgb]; change normWord mask ((mask ^^^ f a) &&& (mask ^^^ (mask ^^^ f b))) = _; rw [xor_cancel_left]; rfl⟩
    · exact ⟨3, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨1, by decide, by rw [hga, hgb]; change normWord mask ((mask ^^^ f a) &&& (mask ^^^ f b)) = _; rw [← demorgan_or mfa mfb, normWord_symm]; rfl⟩
    · exact ⟨0, by decide, by rw [hga, hgb]; change normWord mask ((mask ^^^ (mask ^^^ f a)) &&& f b) = _; rw [xor_cancel_left]; rfl⟩
    · exact ⟨2, by decide, by rw [hga, hgb]; change normWord mask ((mask ^^^ (mask ^^^ f a)) &&& (mask ^^^ f b)) = _; rw [xor_cancel_left]; rfl⟩
  induction live using LiveBin.ind with
  | stop hp =>
    rw [Finset.image_singleton]
    have hfg : f (normWord mask goal) = normWord mask goal := by
      rw [fnrm]; simp only [f, g, auto.2.2]
    change LiveBin mask goal 0 {f (normWord mask goal)}
    rw [hfg]
    exact LiveBin.stop hp
  | @step k U a b op hop pa pb ab na nb fresh tail ih =>
    let v := normBinOp4 mask op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply masked_norm
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · exact masked_gateBin (bank := [a, b]) (by simpa using And.intro ma mb)
          ⟨a, b, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inl rfl⟩
      · exact masked_gateBin (bank := [a, b]) (by simpa using And.intro ma mb)
          ⟨a, b, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inr rfl⟩
      · exact masked_gateBin (bank := [a, b]) (by simpa using And.intro ma mb)
          ⟨a, mask ^^^ b, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inr (by rw [xor_cancel_left]; simp))), Or.inl rfl⟩
      · exact masked_gateBin (bank := [a, b]) (by simpa using And.intro ma mb)
          ⟨mask ^^^ a, b, Or.inr (Or.inr (Or.inr (by rw [xor_cancel_left]; simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inl rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have hns : ∀ w ∈ insert a (insert b U), normWord mask w = w := fun w hw =>
      (liveBinProps (LiveBin.step hop pa pb ab na nb fresh tail) w hw).2
    obtain ⟨op', hop', fve⟩ := opImage ma mb hop
    have ht := ih hnew
    have hf := freshImage fresh mv (normWord_idem mask _) masked hns
    change LiveBin mask goal (k + 1) ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveBin mask goal k (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveBin.step hop' (properF ma pa) (properF mb pb)
      (fun h => ab (injF ma mb na nb h)) (normWord_idem mask _) (normWord_idem mask _) hf ht
theorem dagLinkedBin {mask goal : Word} {width count : Nat} {states : Nat → Option RowState}
    {moves : Array WordMove} {links : DagLinks} {parent token : Nat} {state : RowState}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRefBin mask count states moves links parent token state = true)
    {k : Nat} (live : LiveBin mask goal k state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveBin mask goal k saved.2.1.toFinset := by
  unfold dagRefBin at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination, saved, hd, eq, finish.1, ?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select, hauto, agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWordsBin mask m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSetBin (fun w hw => agree w (masked w hw))]
          exact liveBinMaskedImage hauto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
def dagLocalBinFast (mask goal ngoal negGoal : Word) (cut : CutCheck) (state : RowState) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 ||
    (!ws.contains ngoal &&
      (fuel == 0 || cut state || !dagPartition false ws goal negGoal))
def dagLocalBin (mask goal : Word) (cut : CutCheck) (state : RowState) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 ||
    (!ws.contains (normWord mask goal) &&
      (fuel == 0 || cut state || !dagPartition false ws goal (mask ^^^ goal)))
theorem dagLocalBinFast_eq (mask goal : Word) (cut : CutCheck) (state : RowState) :
    dagLocalBinFast mask goal (normWord mask goal) (mask ^^^ goal) cut state =
      dagLocalBin mask goal cut state := rfl
theorem dagLocalBinOpen {mask goal : Word} {cut : CutCheck} {state : RowState}
    (masked : Masked mask goal) (viable : BinViable mask goal state) (noCut : cut state = false) :
    dagLocalBin mask goal cut state = false := by
  obtain ⟨fuel, ws, history⟩ := state
  have ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := liveBinSize live
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨eq, _⟩ := live
    have hm : normWord mask goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocalBin, fit, hm]
  have sep := dagPartitionLiveBin masked live
  simp [dagLocalBin, fit, hz, sep, noCut]
def dagSizeFloorBin (n keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) - (if keep.testBit 1 then 0 else 1)) + 1
def dagTooWideBin (n fuel token : Nat) : Bool :=
  dagSizeFloorBin n (token % 4) > (fuel - 1) + 1
theorem dagWideChildBin {mask token : Nat} {state child : RowState}
    (eval : childStateBin mask token state = some child)
    (wide : dagTooWideBin state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 4
  let i := token / (4 * 4 * 64)
  let j := token / (4 * 4) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := normBinOp4 mask op x y
  let a := keep.testBit 0
  let b := keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || i ≥ j
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, insertWord z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega
def dagTagStepBin (mask full token : Word) (bank : List DagTagged) : List DagTagged :=
  let keep := token % 4
  let op := token / 4 % 4
  let x := bank.getD (token / (4 * 4 * 64)) (0, 0, 0)
  let y := bank.getD (token / (4 * 4) % 64) (0, 0, 0)
  let raw := binOp4 mask op x.1 y.1
  let comp := mask ^^^ raw
  let up0 := binOp4 full op x.2.1 y.2.1
  let dn0 := binOp4 full op x.2.2 y.2.2
  let tag := if raw < comp then (raw, up0, dn0) else (comp, full ^^^ up0, full ^^^ dn0)
  dagTagInsert tag (dagTagKeep (keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))
def dagTraceTagsBin (mask width : Word) (root : List DagTagged) (fuel : Nat) (forest : Forest)
    (i : Nat) : List DagSignals :=
  let tags := (Nat.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStepBin mask (fullMask width) token (previous (parent - 1))) (fuel + 1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags
def dagCheckChildrenBin (mask goal : Word) (cut : CutCheck)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (tags : List DagSignals) : Bool :=
  let n := state.2.1.length
  dagForceWord (normWordFast mask goal) (fun ngoal =>
  dagForceWord (mask ^^^ goal) (fun negGoal =>
  (n ≤ 64) && !state.2.1.contains ngoal &&
  dagForceWord (dagPackWords256 state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks256 n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        treeBlock 0 n (fun a =>
          dagForceWord (state.2.1.getD a 0) (fun x =>
            dagForceWord (1 <<< (256 * a)) (fun aBit =>
              let xs := tags.getD a (0, 0)
              dagForceWord (dagSignalContrast false full xs) (fun xC =>
                treeBlock (a + 1) (n - (a + 1)) (fun b =>
                  dagForceWord (state.2.1.getD b 0) (fun y =>
                    dagForceWord (1 <<< (256 * b)) (fun bBit =>
                      let ys := tags.getD b (0, 0)
                      dagForceWord (dagSignalContrast false full ys) (fun yC =>
                        treeBlock 0 4 (fun op =>
                          dagForceWord (normBinOp4Fast mask op x y) (fun out =>
                            if out == 0 || out == mask || state.2.1.contains out then true else
                            dagForceWord (binOp4 full op xs.1 ys.1) (fun up =>
                              dagForceWord (binOp4 full op xs.2 ys.2) (fun down =>
                                dagForceWord (dagSignalContrast false full (up, down)) (fun outC =>
                                  treeBlock 0 4 (fun keep =>
                                    let ka := keep.testBit 0
                                    let kb := keep.testBit 1
                                    let nAfter := n - (if ka then 0 else 1) - (if kb then 0 else 1) + 1
                                    if Nat.blt state.1 nAfter then true
                                    else if dagSampleKill256 sample full normal xC yC outC packed marks aBit bBit out false ka kb then true
                                    else match dagDirectChildBin mask state a b op keep x y out with
                                    | none => true
                                    | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                                      let child := (fuel, forced, history)
                                      let token := gateTokenBin a b op keep
                                      reference token child || dagLocalBinFast mask goal ngoal negGoal cut child))))))))))))))))))))))
theorem dagEarlyOpenBin256 {mask goal a b op keep out : Nat} {state child : RowState}
    {sample : DagSample} (full : Word) (counts : DagCounts) (xC yC outC : Word)
    (masked : Masked mask goal) (viable : BinViable mask goal child)
    (parent : state.2.1.Nodup) (svalid : dagSampleValid mask goal sample = true)
    (eval : dagDirectChildBin mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) :
    dagSampleKill256 sample full counts xC yC outC
      (dagPackWords256 state.2.1) (dagLaneMarks256 state.2.1.length)
      (1 <<< (256 * a)) (1 <<< (256 * b)) out false (keep.testBit 0) (keep.testBit 1) = false := by
  obtain ⟨fuel, ws, history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  unfold dagSampleKill256 at closed
  simp only [dagForceWordEq] at closed
  generalize hmiss :
    (((counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& (if keep.testBit 0 then 0 else xC) &&& (if keep.testBit 1 then 0 else yC))) |||
       (counts.1 ^^^ (counts.1 &&& ((if keep.testBit 0 then 0 else xC) ||| (if keep.testBit 1 then 0 else yC))))) ||| outC) ^^^ full) = missing at closed
  by_cases hm : Nat.beq missing 0 = true
  · simp only [hm, ite_true] at closed; cases closed
  · simp only [Bool.not_eq_true] at hm
    simp only [hm, Bool.false_eq_true, ite_false] at closed
    by_cases hlt : Nat.blt (dagHighest7 missing) sample.2 = true
    · simp only [hlt, ite_true] at closed
      have hidx : dagHighest7 missing < sample.2 := Nat.blt_eq.mp hlt
      have pairOK := treeBlock_at svalid (Nat.zero_le _) (by simpa using hidx)
      have closed' := dagPackedPair256Sound parent pairOK closed
      let bad : Bool := fuel == 0 || b ≥ ws.length || a ≥ b
      let stale : Bool := out == 0 || out == mask || ws.contains out
      let bank := keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
      change (if bad then none else if stale then none else
        some (fuel - 1, insertWord out bank, (out, x, y) :: history)) = some child at eval
      by_cases h : bad = true
      · simp [h] at eval
      by_cases h' : stale = true
      · simp [h, h'] at eval
      have eq : (fuel - 1, insertWord out bank, (out, x, y) :: history) = child := by simpa [h, h'] using eval
      subst child
      obtain ⟨nd, k, cap, live⟩ := viable
      have same : (out :: bank).toFinset = (insertWord out bank).toFinset := by
        ext w
        simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
      have refuses := dagPairsOpenBin (pairs := [unpack sample.1 18 (dagHighest7 missing)]) masked
        (show LiveBin mask goal k (out :: bank).toFinset by rwa [same])
      exact Bool.noConfusion (closed'.symm.trans refuses)
    · simp only [Bool.not_eq_true] at hlt
      simp only [hlt, Bool.false_eq_true, ite_false] at closed
theorem dagChildAtBin {mask goal : Word} {cut : CutCheck} {ref : Nat → RowState → Bool}
    {state child : RowState} {sample : DagSample} {tags : List DagSignals} {a b op keep : Nat}
    (checked : dagCheckChildrenBin mask goal cut ref state sample tags = true)
    (svalid : dagSampleValid mask goal sample = true)
    (ha : a < state.2.1.length) (hab : a < b) (hb : b < state.2.1.length) (hop : op < 4) (hk : keep < 4)
    (eval : childStateBin mask (gateTokenBin a b op keep) state = some child)
    (masked : Masked mask goal) (viable : BinViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocalBin mask goal cut child = false) :
    ref (gateTokenBin a b op keep) child = true := by
  have narrow : Nat.blt state.1 (state.2.1.length - (if keep.testBit 0 then 0 else 1) - (if keep.testBit 1 then 0 else 1) + 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hlt : state.1 < state.2.1.length - (if keep.testBit 0 then 0 else 1) - (if keep.testBit 1 then 0 else 1) + 1 := Nat.blt_eq.mp h
    have hb64 : b < 64 := by
      simp only [dagCheckChildrenBin, dagForceWordEq, dagForceCacheEq, dagCountSignsEq, normWordFast_eq,
        Bool.and_eq_true, decide_eq_true_eq] at checked
      omega
    obtain ⟨ke, _, _, _⟩ := gateTokenBinFields (a := a) hb64 hop hk
    have hpos : 0 < state.1 := by
      rcases state with ⟨sf, sws, shist⟩
      by_contra! hz
      have h0 : sf = 0 := by omega
      subst h0
      simp [childStateBin] at eval
    have hwide : dagTooWideBin state.2.1.length state.1 (gateTokenBin a b op keep) = true := by
      simp only [dagTooWideBin, dagSizeFloorBin, ke, decide_eq_true_eq]
      omega
    have tooMany := dagWideChildBin eval hwide
    obtain ⟨f, w, path⟩ := child
    simp [dagLocalBin, tooMany] at openChild
  simp only [dagCheckChildrenBin, dagForceCacheEq, dagForceWordEq, dagCountSignsEq, normWordFast_eq, normBinOp4Fast_eq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  have atB := treeBlock_at atA (i := b) (by omega) (by omega)
  have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
  have fields := dagDirectChildBinEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
    (keep := keep) (by omega) hop hk
  have direct := fields.trans eval
  have notStale : (normBinOp4 mask op (state.2.1.getD a 0) (state.2.1.getD b 0) == 0 ||
      normBinOp4 mask op (state.2.1.getD a 0) (state.2.1.getD b 0) == mask ||
      state.2.1.contains (normBinOp4 mask op (state.2.1.getD a 0) (state.2.1.getD b 0))) = false := by
    apply Bool.eq_false_iff.mpr
    intro hs
    rcases state with ⟨f, ws, hist⟩
    dsimp only [dagDirectChildBin] at hs direct
    by_cases hbad : (f == 0 || b ≥ ws.length || a ≥ b) = true
    · simp only [hbad, ite_true] at direct; cases direct
    · simp only [Bool.not_eq_true] at hbad
      simp only [hbad, Bool.false_eq_true, ite_false, hs, ite_true] at direct
      cases direct
  simp only [notStale, Bool.false_eq_true, ite_false] at atOp
  have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
  have early := fun full counts xC yC outC => dagEarlyOpenBin256 full counts xC yC outC masked viable nd svalid direct
  rcases child with ⟨fuel, ws, history⟩
  simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, dagForceWordsEq, early,
    dagLocalBinFast_eq, openChild, Bool.or_false] using atKeep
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
theorem childStateBinData {mask token : Nat} {state child : RowState}
    (eval : childStateBin mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 4
  let a := token / (4 * 4 * 64)
  let b := token / (4 * 4) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := normBinOp4 mask op x y
  let rest := keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || a ≥ b
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, insertWord z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega, ?_⟩
  have mx : Masked mask x := readWordMasked masked a
  have my : Masked mask y := readWordMasked masked b
  have hm : Masked mask z := by
    apply masked_norm
    unfold binOp4
    split
    · exact masked_gateBin (bank := [x, y]) (by simpa using And.intro mx my)
        ⟨x, y, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inl rfl⟩
    split
    · exact masked_gateBin (bank := [x, y]) (by simpa using And.intro mx my)
        ⟨x, y, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inr rfl⟩
    split
    · exact masked_gateBin (bank := [x, y]) (by simpa using And.intro mx my)
        ⟨x, mask ^^^ y, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inr (by rw [xor_cancel_left]; simp))), Or.inl rfl⟩
    · exact masked_gateBin (bank := [x, y]) (by simpa using And.intro mx my)
        ⟨mask ^^^ x, y, Or.inr (Or.inr (Or.inr (by rw [xor_cancel_left]; simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inl rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (keep.testBit 1) y _ w other
def dagCheckNodeBin (mask goal : Word) (nodeBounds : Nat → List Bound)
    (count : Nat) (states : Nat → Option RowState) (moves : Array WordMove) (linkList : DagLinkList)
    (sample : DagSample) (tags : Nat → List DagSignals) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) =>
    dagForceWord goal (fun goal' =>
      dagFilterForceBoundsBin goal' (nodeBounds i) (fun activeBounds =>
        dagForceLinkList (linkList (i + 1)) (fun nlinks =>
          dagForceWords ws (fun forced =>
            dagStateOK mask forced && dagCheckChildrenBin mask goal' (dagKnownClosesBinNoHdr activeBounds)
              (dagRefBin mask count states moves (fun _ tok => dagFindLink nlinks tok) 0)
              (fuel, forced, history) sample (tags i)))))
def dagAllowedRootBin (mask : Word) (witnesses : List Witness) (ws : List Word) : Bool :=
  witnesses.all (fun entry => ws.contains (normWord mask (witnessWord entry)))
def dagCheckRootsBin (mask goal : Word) (cut : CutCheck)
    (witnesses : List Witness) (reference : Nat → RowState → Bool) (nstock : List Word)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ nstock.length) fun token =>
    let state := rootState nstock fuel token
    !dagAllowedRootBin mask witnesses state.2.1 || dagLocalBin mask goal cut state || reference token state
theorem dagAllNodesBin {mask goal : Word} {width fuel count : Nat}
    {nstock : List Word} {nodeBounds : Nat → List Bound} {forest : Forest} {moves : Array WordMove}
    {linkList : DagLinkList} {sample : DagSample} {tags : Nat → List DagSignals}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (svalid : dagSampleValid mask goal sample = true)
    (cutSound : ∀ i s, BinViable mask goal s →
      dagKnownClosesBinNoHdr (((nodeBounds i).filter (dagBoundHeaderOK goal)).map
        (fun b => (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2))) s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNodeBin mask goal nodeBounds count
      (dagTraceBin mask nstock fuel forest) moves linkList sample tags) = true) :
    ∀ cap i saved, i < count → dagTraceBin mask nstock fuel forest i = some saved →
      saved.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : RowState := (remaining, words, history)
    let states := dagTraceBin mask nstock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNodeBin mask goal nodeBounds count states moves linkList sample tags i = true at checked
    simp only [dagCheckNodeBin, stateEq, dagForceWordEq, dagFilterForceBoundsBinEq, dagForceLinkListEq,
      dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : BinViable mask goal s := ⟨nd, k, sFuel ▸ kBound, live⟩
    have scanned := ok
    simp only [dagCheckChildrenBin, dagForceWordEq, normWordFast_eq, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgressBin wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a, b, op, keep, ha, hab, hb, hop, hk, eval⟩ := possible
    have r := dagChildAtBin ok svalid ha hab hb hop hk eval goalMask cv nd
      (dagLocalBinOpen goalMask cv (cutSound i _ cv))
    have ⟨less, cm⟩ := childStateBinData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_, k', fits, clive⟩ := cv
    obtain ⟨j, dest, bound, restore, fuelEq, tail⟩ := dagLinkedBin maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' fits tail
theorem lowerDagBin {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {forest : Forest} {moves : Array WordMove} {linkList : DagLinkList}
    {sample : DagSample} {tags : Nat → List DagSignals}
    {bounds : List Bound} {nodeBounds : Nat → List Bound} {witnesses : List Witness}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (svalid : dagSampleValid mask goal sample = true)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w)
    (nstockNd : (normStock mask stock).Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : KnownBin bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nodeSub : ∀ i b, b ∈ nodeBounds i → b ∈ bounds)
    (rootCheck : dagCheckRootsBin mask goal (dagKnownClosesBin goal bounds) witnesses
      (dagRefBin mask count (dagTraceBin mask (normStock mask stock) fuel forest) moves
        (fun p tok => dagFindLink (linkList p) tok) 0)
      (normStock mask stock) fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNodeBin mask goal nodeBounds
      count (dagTraceBin mask (normStock mask stock) fuel forest) moves linkList sample tags) = true) :
    BinLower mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, S, hk, live, sub⟩ := extractBinLive stockMasked build hit proper
  let nstock := normStock mask stock
  have included : S ⊆ nstock.toFinset := by
    intro w hw
    rw [normStockSet, List.mem_toFinset]
    exact sub w hw
  obtain ⟨token, tokenBound, eq⟩ := rootToken nstock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState nstock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : BinViable mask goal state := by
    refine ⟨(rootWordSublist nstock token).nodup nstockNd, k, ?_, ?_⟩
    · change k ≤ fuel; omega
    · rwa [eq']
  have cutOpen (s : RowState) (h : BinViable mask goal s) : dagKnownClosesBin goal bounds s = false :=
    knownClosesBinSound known submasks h
  have nodeCutOpen (i : Nat) (s : RowState) (h : BinViable mask goal s) :
      dagKnownClosesBinNoHdr (((nodeBounds i).filter (dagBoundHeaderOK goal)).map
        (fun b => (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2))) s = false :=
    knownClosesBinNoHdrSound
      (fun b hb => known b (nodeSub i b (List.mem_filter.mp hb).1))
      (fun b hb => submasks b (nodeSub i b (List.mem_filter.mp hb).1))
      (fun b hb => (List.mem_filter.mp hb).2) h
  have openRoot := dagLocalBinOpen goalMask v (cutOpen _ v)
  have allowed : dagAllowedRootBin mask witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequiredBin (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRootBin mask witnesses state.2.1 || dagLocalBin mask goal (dagKnownClosesBin goal bounds) state ||
    dagRefBin mask count (dagTraceBin mask nstock fuel forest) moves
      (fun p tok => dagFindLink (linkList p) tok) 0 token state) = true at checked
  simp only [allowed, openRoot, Bool.not_true, Bool.false_or] at checked
  have finish := dagAllNodesBin maskBounds goalMask svalid nodeCutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveBin mask goal k state.2.1.toFinset := by rwa [eq']
  have nstockMasked : ∀ w ∈ nstock, Masked mask w := by
    intro w hw
    have h1 : w ∈ nstock.toFinset := List.mem_toFinset.mpr hw
    rw [normStockSet, List.mem_toFinset] at h1
    obtain ⟨orig, omem, rfl⟩ := List.mem_map.mp h1
    exact masked_norm (stockMasked orig omem)
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact nstockMasked _ ((rootWordSublist nstock token).subset hw)
  obtain ⟨i, s, hi, restore, cap, plan⟩ := dagLinkedBin maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k fits plan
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

def memB (l : List Word) (x : Word) : Bool :=
  List.rec false (fun a _ r => Nat.beq x a || r) l
theorem natBeqEq (a b : Nat) : Nat.beq a b = (a == b) := by
  cases h : Nat.beq a b
  · have hne : a ≠ b := Nat.ne_of_beq_eq_false h
    simp [hne]
  · have he : a = b := Nat.eq_of_beq_eq_true h
    simp [he]
theorem memBEq (l : List Word) (x : Word) : memB l x = l.contains x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change (Nat.beq x a || memB t x) = (a :: t).contains x
    rw [ih, natBeqEq, List.contains_cons]
def availFast (bank : List Word) (v : Word) : Bool :=
  Nat.beq v 0 || memB bank v
theorem availFastEq (bank : List Word) (v : Word) : availFast bank v = availableNormB bank v := by
  simp only [availFast, availableNormB, natBeqEq, memBEq]
def maskFlatFast (mask word : Word) : Bool :=
  dagForceWord (word &&& mask) (fun v => Nat.beq v 0 || Nat.beq v mask)
theorem maskFlatFastEq (mask word : Word) : maskFlatFast mask word = maskFlatF mask word := by
  simp only [maskFlatFast, maskFlatF, natBeqEq]
def flatCountFast (mask : Word) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlatFast mask word then count + 1 else count) words
theorem flatCountFastEq (mask : Word) (words : List Word) : flatCountFast mask words = flatCountF mask words := by
  simp only [flatCountFast, flatCountF, maskFlatFastEq]
def stockWordFast (mask : Word) (nstock needed : List Word) (word : Word) : List Word :=
  dagForceWord (normWordFast mask (word &&& mask)) (fun v =>
    if availFast nstock v || memB needed v then needed else v :: needed)
theorem stockWordFastEq (mask : Word) (nstock needed : List Word) (word : Word) :
    stockWordFast mask nstock needed word = stockWordBinF mask nstock needed word := by
  simp only [stockWordFast, stockWordBinF, availFastEq, memBEq]
def recipeStartFast (mask : Word) (nstock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (stockWordFast mask nstock seen word)) words) []
theorem recipeStartFastEq (mask : Word) (nstock words : List Word) :
    recipeStartFast mask nstock words = recipeStartBinF mask nstock words := by
  simp only [recipeStartFast, recipeStartBinF, stockWordFastEq]
def recipeClosureFast (mask : Word) (nstock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (dagForceWord (normWordFast mask (out &&& mask)) (fun vo =>
        if memB seen vo then
          stockWordFast mask nstock (stockWordFast mask nstock seen a) b else seen)))
    history start
theorem recipeClosureFastEq (mask : Word) (nstock : List Word) (history : List (Word × Word × Word))
    (start : List Word) :
    recipeClosureFast mask nstock history start = recipeClosureBinF mask nstock history start := by
  simp only [recipeClosureFast, recipeClosureBinF, stockWordFastEq, memBEq]
def recipeGateFast (mask : Word) (nbank : List Word) (v ma mb : Word) : Bool :=
  availFast nbank (normWordFast mask ma) && availFast nbank (normWordFast mask mb) &&
    (Nat.beq v (normWordFast mask (ma &&& mb)) || Nat.beq v (normWordFast mask (ma ||| mb)) ||
     Nat.beq v (normWordFast mask (ma &&& (mask ^^^ mb))) || Nat.beq v (normWordFast mask ((mask ^^^ ma) &&& mb)))
theorem recipeGateFastEq (mask : Word) (nbank : List Word) (v ma mb : Word) :
    recipeGateFast mask nbank v ma mb = recipeGateBinNorm mask nbank v ma mb := by
  simp only [recipeGateFast, recipeGateBinNorm, availFastEq, natBeqEq]
def replayFast (mask : Word) (needed : List Word) : List (Word × Word × Word) → List Word → List Word
  | [], _ => []
  | (w, a, b) :: rs, nbank =>
      dagForceWord (normWordFast mask (w &&& mask)) (fun v =>
        if memB needed v && !availFast nbank v then
          dagForceWord (a &&& mask) (fun ma =>
            dagForceWord (b &&& mask) (fun mb =>
              if recipeGateFast mask nbank v ma mb then
                v :: replayFast mask needed rs (v :: nbank)
              else replayFast mask needed rs nbank))
        else replayFast mask needed rs nbank)
theorem replayFastEq (mask : Word) (needed : List Word) :
    ∀ (rs : List (Word × Word × Word)) (nbank : List Word),
      replayFast mask needed rs nbank = replayRecipesBinF mask needed rs nbank := by
  intro rs
  induction rs with
  | nil => intro nbank; rfl
  | cons r rs ih =>
    intro nbank
    obtain ⟨w, a, b⟩ := r
    simp only [replayFast, replayRecipesBinF, memBEq, availFastEq, recipeGateFastEq, ih]
def boundClosesFast (state : RowState) (bound : Bound) : Bool :=
  let (mask, nstock, lower, _) := bound
  let (fuel, ws, history) := state
  dagForceWord (fuel - flatCountFast mask ws) (fun remaining =>
    if Nat.blt remaining lower then
      dagForceWords (recipeStartFast mask nstock ws) (fun start =>
        if Nat.blt (start.length + remaining) lower then
          dagForceWords (recipeClosureFast mask nstock history start) (fun needed =>
            if Nat.blt (needed.length + remaining) lower then
              dagForceWords (replayFast mask needed history.reverse nstock) (fun replay =>
                Nat.blt (replay.length + remaining) lower &&
                  dagForceWords (replay ++ nstock) (fun bank =>
                    ws.all (fun w => dagForceWord (normWordFast mask (w &&& mask)) (fun v =>
                      availFast bank v))))
            else false)
        else false)
    else false)
theorem boundClosesFastEq (state : RowState) (bound : Bound) :
    boundClosesFast state bound = dagBoundClosesBinNoHdr state bound := by
  simp only [boundClosesFast, dagBoundClosesBinNoHdr, flatCountFastEq, recipeStartFastEq,
    recipeClosureFastEq, replayFastEq, availFastEq, dagForceWordsEq]
def knownClosesFast (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => boundClosesFast state bound || later) bounds
theorem knownClosesFastEq (bounds : List Bound) :
    knownClosesFast bounds = dagKnownClosesBinNoHdr bounds := by
  funext state
  simp only [knownClosesFast, dagKnownClosesBinNoHdr, boundClosesFastEq]
def dagLocalFast (_mask goal ngoal negGoal : Word) (cut : CutCheck) (state : RowState) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 ||
    (!memB ws ngoal &&
      (Nat.beq fuel 0 || cut state || !dagPartition false ws goal negGoal))
theorem dagLocalFastEq (mask goal ngoal negGoal : Word) (cut : CutCheck) (state : RowState) :
    dagLocalFast mask goal ngoal negGoal cut state = dagLocalBinFast mask goal ngoal negGoal cut state := by
  simp only [dagLocalFast, dagLocalBinFast, memBEq, natBeqEq]
def dagDirectChildFast (mask : Word) (state : RowState) (a b _op keep x y out : Nat) : Option RowState :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || a ≥ b then none
  else if Nat.beq out 0 || Nat.beq out mask || memB ws out then none
  else
    let rest := keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    some (fuel - 1, insertWord out rest, (out, x, y) :: history)
theorem dagDirectChildFastEq (mask : Word) (state : RowState) (a b op keep x y out : Nat) :
    dagDirectChildFast mask state a b op keep x y out = dagDirectChildBin mask state a b op keep x y out := by
  simp only [dagDirectChildFast, dagDirectChildBin, memBEq, natBeqEq]
theorem bitAgree (out p n : Nat) :
    Nat.beq (((out >>> p) ^^^ (out >>> n)) &&& 1) 0 = (out.testBit p == out.testBit n) := by
  have hp : out.testBit p = (out >>> p).testBit 0 := by simp
  have hn : out.testBit n = (out >>> n).testBit 0 := by simp
  rw [hp, hn, natBeqEq]
  generalize out >>> p = a
  generalize out >>> n = b
  have hx : ((a ^^^ b) &&& 1) = if (a.testBit 0 ^^ b.testBit 0) then 1 else 0 := by
    rw [← Nat.testBit_xor, Nat.and_one_is_mod, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with h | h <;> simp [h]
  rw [hx]
  cases a.testBit 0 <;> cases b.testBit 0 <;> rfl
def ppF (packed marks erased out : Word) (code : Nat) : Bool :=
  dagForceWord (code &&& 511) (fun p =>
    dagForceWord (code >>> 9) (fun n =>
      Nat.beq (((out >>> p) ^^^ (out >>> n)) &&& 1) 0 &&
        Nat.beq ((((packed >>> p) ^^^ (packed >>> n)) &&& marks) &&& (marks ^^^ erased)) 0))
theorem ppFEq (packed marks erased out : Word) (code : Nat) :
    ppF packed marks erased out code = dagPackedPair256 packed marks erased out false code := by
  simp only [ppF, dagPackedPair256, dagForceWordEq, Bool.false_eq_true, ↓reduceIte]
  rw [bitAgree, Nat.and_xor_distrib_right]
def skF (sample : DagSample) (full : Word) (counts : DagCounts)
    (xC yC outC packed marks aBit bBit out : Word) (ka kb : Bool) : Bool :=
  let dx := if ka then 0 else xC
  let dy := if kb then 0 else yC
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| outC) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then false
    else dagForceWord (dagHighest7 missing) (fun idx =>
      if Nat.blt idx sample.2 then
        dagForceWord (unpack sample.1 18 idx) (fun code =>
          ppF packed marks (dagOmitted256 aBit bBit ka kb) out code)
      else false))
theorem skFEq (sample : DagSample) (full : Word) (counts : DagCounts)
    (xC yC outC packed marks aBit bBit out : Word) (ka kb : Bool) :
    skF sample full counts xC yC outC packed marks aBit bBit out ka kb =
      dagSampleKill256 sample full counts xC yC outC packed marks aBit bBit out false ka kb := by
  simp only [skF, dagSampleKill256, ppFEq]
def dagCheckChildrenFast (mask goal : Word) (cut : CutCheck)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (tags : List DagSignals) : Bool :=
  let n := state.2.1.length
  dagForceWord (normWordFast mask goal) (fun ngoal =>
  dagForceWord (mask ^^^ goal) (fun negGoal =>
  (n ≤ 64) && !memB state.2.1 ngoal &&
  dagForceWord (dagPackWords256 state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks256 n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        treeBlock 0 n (fun a =>
          dagForceWord (state.2.1.getD a 0) (fun x =>
            dagForceWord (1 <<< (256 * a)) (fun aBit =>
              let xs := tags.getD a (0, 0)
              dagForceWord (dagSignalContrast false full xs) (fun xC =>
                treeBlock (a + 1) (n - (a + 1)) (fun b =>
                  dagForceWord (state.2.1.getD b 0) (fun y =>
                    dagForceWord (1 <<< (256 * b)) (fun bBit =>
                      let ys := tags.getD b (0, 0)
                      dagForceWord (dagSignalContrast false full ys) (fun yC =>
                        treeBlock 0 4 (fun op =>
                          dagForceWord (normBinOp4Fast mask op x y) (fun out =>
                            if Nat.beq out 0 || Nat.beq out mask || memB state.2.1 out then true else
                            dagForceWord (binOp4 full op xs.1 ys.1) (fun up =>
                              dagForceWord (binOp4 full op xs.2 ys.2) (fun down =>
                                dagForceWord (dagSignalContrast false full (up, down)) (fun outC =>
                                  treeBlock 0 4 (fun keep =>
                                    let ka := keep.testBit 0
                                    let kb := keep.testBit 1
                                    let nAfter := n - (if ka then 0 else 1) - (if kb then 0 else 1) + 1
                                    if Nat.blt state.1 nAfter then true
                                    else if skF sample full normal xC yC outC packed marks aBit bBit out ka kb then true
                                    else match dagDirectChildFast mask state a b op keep x y out with
                                    | none => true
                                    | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                                      let child := (fuel, forced, history)
                                      let token := gateTokenBin a b op keep
                                      reference token child || dagLocalFast mask goal ngoal negGoal cut child))))))))))))))))))))))
theorem dagCheckChildrenFastEq (mask goal : Word) (cut : CutCheck)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (tags : List DagSignals) :
    dagCheckChildrenFast mask goal cut reference state sample tags =
      dagCheckChildrenBin mask goal cut reference state sample tags := by
  simp only [dagCheckChildrenFast, dagCheckChildrenBin, memBEq, natBeqEq, dagDirectChildFastEq, dagLocalFastEq, skFEq]
def dagCheckNodeFast (mask goal : Word) (nodeBounds : Nat → List Bound)
    (count : Nat) (states : Nat → Option RowState) (moves : Array WordMove) (linkList : DagLinkList)
    (sample : DagSample) (tags : Nat → List DagSignals) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) =>
    dagForceWord goal (fun goal' =>
      dagFilterForceBoundsBin goal' (nodeBounds i) (fun activeBounds =>
        dagForceLinkList (linkList (i + 1)) (fun nlinks =>
          dagForceWords ws (fun forced =>
            dagStateOK mask forced && dagCheckChildrenFast mask goal' (knownClosesFast activeBounds)
              (dagRefBin mask count states moves (fun _ tok => dagFindLink nlinks tok) 0)
              (fuel, forced, history) sample (tags i)))))
theorem dagCheckNodeFastEq (mask goal : Word) (nodeBounds : Nat → List Bound)
    (count : Nat) (states : Nat → Option RowState) (moves : Array WordMove) (linkList : DagLinkList)
    (sample : DagSample) (tags : Nat → List DagSignals) :
    dagCheckNodeFast mask goal nodeBounds count states moves linkList sample tags =
      dagCheckNodeBin mask goal nodeBounds count states moves linkList sample tags := by
  funext i
  simp only [dagCheckNodeFast, dagCheckNodeBin, dagCheckChildrenFastEq, knownClosesFastEq]

theorem flatCountCons (m a : Word) (t : List Word) :
    flatCount m (a :: t) = flatCount m t + (if maskFlat m a then 1 else 0) := by
  change (if maskFlat m a then flatCount m t + 1 else flatCount m t) = _
  split <;> rfl
theorem flatCountErase (m x : Word) (ws : List Word) :
    flatCount m ws ≤ flatCount m (ws.erase x) + (if maskFlat m x then 1 else 0) := by
  induction ws with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    by_cases h : a = x
    · subst h
      rw [List.erase_cons_head, flatCountCons]
    · rw [List.erase_cons_tail (by simpa using h), flatCountCons, flatCountCons]
      omega
theorem flatCountInsert (m z : Word) (ws : List Word) :
    flatCount m (insertWord z ws) = flatCount m ws + (if maskFlat m z then 1 else 0) := by
  induction ws with
  | nil => exact flatCountCons m z []
  | cons a t ih =>
    change flatCount m (if z ≤ a then z :: a :: t else a :: insertWord z t) = _
    split
    · rw [flatCountCons]
    · rw [flatCountCons, ih, flatCountCons]
      omega
theorem flatCountKeep (m x : Word) (save : Bool) (ws : List Word) :
    flatCount m ws ≤ flatCount m (keepWord save x ws) +
      (if save then 0 else if maskFlat m x then 1 else 0) := by
  cases save
  · exact flatCountErase m x ws
  · exact Nat.le_refl _
abbrev EntryV3 := Word × List Word × Nat × Nat × Nat
def cutEntryV3 (state : RowState) (b : Bound) : Option EntryV3 :=
  if state.2.1.all (fun w => availFast
      (replayFast b.1 (recipeClosureFast b.1 b.2.1 state.2.2 (recipeStartFast b.1 b.2.1 state.2.1))
        state.2.2.reverse b.2.1 ++ b.2.1) (normWordFast b.1 (w &&& b.1))) then
    some (b.1, replayFast b.1 (recipeClosureFast b.1 b.2.1 state.2.2 (recipeStartFast b.1 b.2.1 state.2.1))
        state.2.2.reverse b.2.1 ++ b.2.1, b.2.2.1,
      (replayFast b.1 (recipeClosureFast b.1 b.2.1 state.2.2 (recipeStartFast b.1 b.2.1 state.2.1))
        state.2.2.reverse b.2.1).length, flatCountFast b.1 state.2.1)
  else none
def cutPrepV3 (state : RowState) (bounds : List Bound) : List EntryV3 :=
  List.rec [] (fun b _ rest => match cutEntryV3 state b with
    | some e => e :: rest
    | none => rest) bounds
def cutPrepForceV3 (state : RowState) (bounds : List Bound) (cont : List EntryV3 → Bool) : Bool :=
  (List.rec (motive := fun _ => (List EntryV3 → Bool) → Bool) (fun k => k [])
    (fun b _ next k =>
      dagForceWords (replayFast b.1 (recipeClosureFast b.1 b.2.1 state.2.2 (recipeStartFast b.1 b.2.1 state.2.1))
          state.2.2.reverse b.2.1) (fun replayP =>
        dagForceWords (replayP ++ b.2.1) (fun bankP =>
          dagForceWord replayP.length (fun lenP =>
            dagForceWord (flatCountFast b.1 state.2.1) (fun flatP =>
              if state.2.1.all (fun w => availFast bankP (normWordFast b.1 (w &&& b.1))) then
                next (fun rest => k ((b.1, bankP, b.2.2.1, lenP, flatP) :: rest))
              else next k))))) bounds) cont
theorem cutPrepForceV3Eq (state : RowState) (bounds : List Bound) (cont : List EntryV3 → Bool) :
    cutPrepForceV3 state bounds cont = cont (cutPrepV3 state bounds) := by
  induction bounds generalizing cont with
  | nil => rfl
  | cons b bs ih =>
    change dagForceWords (replayFast b.1 (recipeClosureFast b.1 b.2.1 state.2.2 (recipeStartFast b.1 b.2.1 state.2.1))
          state.2.2.reverse b.2.1) (fun replayP =>
        dagForceWords (replayP ++ b.2.1) (fun bankP =>
          dagForceWord replayP.length (fun lenP =>
            dagForceWord (flatCountFast b.1 state.2.1) (fun flatP =>
              if state.2.1.all (fun w => availFast bankP (normWordFast b.1 (w &&& b.1))) then
                cutPrepForceV3 state bs (fun rest => cont ((b.1, bankP, b.2.2.1, lenP, flatP) :: rest))
              else cutPrepForceV3 state bs cont)))) =
      cont (match cutEntryV3 state b with
        | some e => e :: cutPrepV3 state bs
        | none => cutPrepV3 state bs)
    simp only [dagForceWordsEq, dagForceWordEq, cutEntryV3, ih]
    split <;> rfl
def earlyEntryV3 (cfuel : Nat) (ka kb : Bool) (x y out : Word) (e : EntryV3) : Bool :=
  dagForceWord (e.2.2.2.1 + (cfuel - (e.2.2.2.2
      - (if ka then 0 else if maskFlatFast e.1 x then 1 else 0)
      - (if kb then 0 else if maskFlatFast e.1 y then 1 else 0)
      + (if maskFlatFast e.1 out then 1 else 0)))) (fun base =>
    if Nat.blt base e.2.2.1 then
      dagForceWord (normWordFast e.1 (out &&& e.1)) (fun v =>
        if availFast e.2.1 v then true
        else Nat.blt (base + 1) e.2.2.1 && recipeGateFast e.1 e.2.1 v (x &&& e.1) (y &&& e.1))
    else false)
def earlyV3 (pre : List EntryV3) (cfuel : Nat) (ka kb : Bool) (x y out : Word) : Bool :=
  List.rec false (fun e _ later => earlyEntryV3 cfuel ka kb x y out e || later) pre
theorem earlyEntryV3Sound {mask target fuel : Word} {ws : List Word}
    {history : List (Word × Word × Word)} {ka kb : Bool} {x y z : Word} {b : Bound} {e : EntryV3}
    (known : BinLower b.1 b.2.1 b.2.2.2 b.2.2.1)
    (submask : mask &&& b.1 = b.1)
    (hdr : dagBoundHeaderOK target b = true)
    (viable : BinViable mask target
      (fuel - 1, insertWord z (keepWord kb y (keepWord ka x ws)), (z, x, y) :: history))
    (he : cutEntryV3 (fuel, ws, history) (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2) = some e) :
    earlyEntryV3 (fuel - 1) ka kb x y z e = false := by
  obtain ⟨cut, stock, minimum, goal⟩ := b
  obtain ⟨nd, k, steps, live⟩ := viable
  have hrest : ∀ w ∈ keepWord kb y (keepWord ka x ws), w ∈ ws := by
    intro w hw
    apply keepSubset ka x ws w
    exact keepSubset kb y _ w hw
  generalize hr : keepWord kb y (keepWord ka x ws) = rest at nd steps live hrest
  have hflat : flatCount cut ws - (if ka then 0 else if maskFlat cut x then 1 else 0)
      - (if kb then 0 else if maskFlat cut y then 1 else 0) + (if maskFlat cut z then 1 else 0)
      ≤ flatCount cut (insertWord z rest) := by
    have h1 := flatCountKeep cut x ka ws
    have h2 := flatCountKeep cut y kb (keepWord ka x ws)
    rw [hr] at h2
    rw [flatCountInsert]
    omega
  change (insertWord z rest).Nodup at nd
  change k ≤ fuel - 1 at steps
  change LiveBin mask target k (insertWord z rest).toFinset at live
  simp only [dagBoundHeaderOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hdr
  obtain ⟨⟨goalEq, nonzero⟩, nonflat⟩ := hdr
  let nstock := stock.map (normWord cut)
  let replayP := replayRecipesBinF cut (recipeClosureFast cut nstock history (recipeStartFast cut nstock ws))
    history.reverse nstock
  have hnst : ∀ x ∈ nstock, AvBin cut stock x := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    rcases normWord_eq_or cut s with e | e
    · rw [e]; exact Or.inr (Or.inr (Or.inl hs))
    · rw [e]; exact Or.inr (Or.inr (Or.inr (by rwa [xor_cancel_left])))
  have hrep : WordBuildsBin cut stock replayP :=
    (replayRecipesBinFBuilds cut _ history.reverse stock nstock hnst).1
  have hbank : ∀ x ∈ replayP ++ nstock, AvBin cut (replayP ++ stock) x := by
    intro x hx
    rcases List.mem_append.mp hx with hr | hs
    · exact Or.inr (Or.inr (Or.inl (List.mem_append_left stock hr)))
    · exact avBin_weaken (fun y hy => Or.inr (Or.inr (Or.inl (List.mem_append_right replayP hy)))) (hnst x hs)
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuildBin live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut (insertWord z rest) ≤ k at hn
  change (if ws.all (fun w => availFast (replayFast cut (recipeClosureFast cut nstock history (recipeStartFast cut nstock ws))
        history.reverse nstock ++ nstock) (normWordFast cut (w &&& cut))) then
      some (cut, replayFast cut (recipeClosureFast cut nstock history (recipeStartFast cut nstock ws))
        history.reverse nstock ++ nstock, minimum,
        (replayFast cut (recipeClosureFast cut nstock history (recipeStartFast cut nstock ws))
          history.reverse nstock).length, flatCountFast cut ws)
    else none) = some e at he
  simp only [replayFastEq, availFastEq, normWordFast_eq, flatCountFastEq, flatCountF_eq] at he
  split at he
  · rename_i okP
    injection he with he
    subst he
    have okP' : ∀ v ∈ ws, AvBin cut (replayP ++ stock) (v &&& cut) := fun v hv =>
      availableNormB_spec (restrictWord cut v) hbank (List.all_eq_true.mp okP v hv)
    apply Bool.eq_false_iff.mpr
    intro hc
    change dagForceWord (replayP.length + (fuel - 1 - (flatCount cut ws
        - (if ka then 0 else if maskFlatFast cut x then 1 else 0)
        - (if kb then 0 else if maskFlatFast cut y then 1 else 0)
        + (if maskFlatFast cut z then 1 else 0)))) (fun base =>
      if Nat.blt base minimum then
        dagForceWord (normWordFast cut (z &&& cut)) (fun v =>
          if availFast (replayP ++ nstock) v then true
          else Nat.blt (base + 1) minimum && recipeGateFast cut (replayP ++ nstock) v (x &&& cut) (y &&& cut))
      else false) = true at hc
    simp only [dagForceWordEq, maskFlatFastEq, maskFlatF_eq, normWordFast_eq, availFastEq,
      recipeGateFastEq] at hc
    generalize hBdef : replayP.length + (fuel - 1 - (flatCount cut ws
        - (if ka then 0 else if maskFlat cut x then 1 else 0)
        - (if kb then 0 else if maskFlat cut y then 1 else 0)
        + (if maskFlat cut z then 1 else 0))) = base at hc
    split at hc
    · rename_i hbase
      have hbase3 := Nat.blt_eq.mp hbase
      have hbase' : replayP.length + (fuel - 1 - flatCount cut (insertWord z rest)) < minimum := by omega
      split at hc
      · rename_i hav
        have supply : ∀ w ∈ projectedStock cut (insertWord z rest).toFinset, AvBin cut (replayP ++ stock) w := by
          intro w hw
          simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
            List.mem_toFinset] at hw
          rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · rcases insertWordMem.mp hv with rfl | hv
            · exact availableNormB_spec (restrictWord cut _) hbank hav
            · exact okP' v (hrest v hv)
        obtain ⟨ys, hy, built, avail⟩ := buildableBinWords build supply
        have both := buildsBin_append hrep built
        have hit : AvBin cut ((replayP ++ ys) ++ stock) goal := by
          rw [← goalEq]
          exact avBin_weaken (fun v hv => Or.inr (Or.inr (Or.inl (by
            simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv)))) avail
        have enough := known (replayP ++ ys) both hit
        simp only [List.length_append] at enough
        omega
      · rename_i hnav
        obtain ⟨hlen2, hgate⟩ := Bool.and_eq_true_iff.mp hc
        have hlen3 := Nat.blt_eq.mp hlen2
        have hlen2' : replayP.length + (fuel - 1 - flatCount cut (insertWord z rest)) + 1 < minimum := by omega
        have gate : GateBin cut (replayP ++ stock) (normWord cut (z &&& cut)) :=
          recipeGateBinNorm_spec (restrictWord cut x) (restrictWord cut y) hbank hgate
        have hrep2 : WordBuildsBin cut stock (replayP ++ [normWord cut (z &&& cut)]) :=
          buildsBin_append hrep ⟨gate, trivial⟩
        have supply : ∀ w ∈ projectedStock cut (insertWord z rest).toFinset,
            AvBin cut ((replayP ++ [normWord cut (z &&& cut)]) ++ stock) w := by
          intro w hw
          simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
            List.mem_toFinset] at hw
          rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · rcases insertWordMem.mp hv with rfl | hv
            · rcases normWord_eq_or cut (v &&& cut) with e | e
              · exact Or.inr (Or.inr (Or.inl (by rw [e]; simp)))
              · exact Or.inr (Or.inr (Or.inr (by rw [e]; simp)))
            · exact avBin_weaken (fun u hu => Or.inr (Or.inr (Or.inl (by
                rcases List.mem_append.mp hu with h | h
                · exact List.mem_append_left _ (List.mem_append_left _ h)
                · exact List.mem_append_right _ h)))) (okP' v (hrest v hv))
        obtain ⟨ys, hy, built, avail⟩ := buildableBinWords build supply
        have both := buildsBin_append hrep2 built
        have hit : AvBin cut (((replayP ++ [normWord cut (z &&& cut)]) ++ ys) ++ stock) goal := by
          rw [← goalEq]
          exact avBin_weaken (fun v hv => Or.inr (Or.inr (Or.inl (by
            simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv)))) avail
        have enough := known ((replayP ++ [normWord cut (z &&& cut)]) ++ ys) both hit
        simp only [List.length_append, List.length_cons, List.length_nil] at enough
        omega
    · cases hc
  · cases he
theorem earlyV3Sound {mask target fuel : Word} {ws : List Word}
    {history : List (Word × Word × Word)} {ka kb : Bool} {x y z : Word} {bounds : List Bound}
    (known : ∀ b ∈ bounds, BinLower b.1 b.2.1 b.2.2.2 b.2.2.1)
    (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hdr : ∀ b ∈ bounds, dagBoundHeaderOK target b = true)
    (viable : BinViable mask target
      (fuel - 1, insertWord z (keepWord kb y (keepWord ka x ws)), (z, x, y) :: history)) :
    earlyV3 (cutPrepV3 (fuel, ws, history)
      (bounds.map (fun b => (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2)))) (fuel - 1) ka kb x y z = false := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    have ihh := ih (fun c hc => known c (List.mem_cons_of_mem _ hc))
      (fun c hc => submask c (List.mem_cons_of_mem _ hc))
      (fun c hc => hdr c (List.mem_cons_of_mem _ hc))
    change earlyV3 (match cutEntryV3 (fuel, ws, history) (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2) with
      | some e => e :: cutPrepV3 (fuel, ws, history) (bs.map (fun b => (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2)))
      | none => cutPrepV3 (fuel, ws, history) (bs.map (fun b => (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2))))
      (fuel - 1) ka kb x y z = false
    cases he : cutEntryV3 (fuel, ws, history) (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2) with
    | none => exact ihh
    | some e =>
      change (earlyEntryV3 (fuel - 1) ka kb x y z e || earlyV3 (cutPrepV3 (fuel, ws, history)
        (bs.map (fun b => (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2)))) (fuel - 1) ka kb x y z) = false
      rw [earlyEntryV3Sound (known b List.mem_cons_self) (submask b List.mem_cons_self)
        (hdr b List.mem_cons_self) viable he, ihh]
      rfl
theorem directChildShape {mask fuel : Word} {ws : List Word} {history : List (Word × Word × Word)}
    {a b op keep x y out : Nat} {child : RowState}
    (h : dagDirectChildBin mask (fuel, ws, history) a b op keep x y out = some child) :
    child = (fuel - 1, insertWord out (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
      (out, x, y) :: history) := by
  dsimp only [dagDirectChildBin] at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact (Option.some.inj h).symm
def forceBool (b : Bool) (cont : Bool → Bool) : Bool := Bool.rec (cont false) (cont true) b
theorem forceBoolEq (b : Bool) (cont : Bool → Bool) : forceBool b cont = cont b := by cases b <;> rfl
theorem dagPairRejectSub {mask goal : Word} {directed : Bool} {small big : List Word} {pairs : List Nat}
    (sub : ∀ w ∈ small, w ∈ big) (h : dagPairReject mask goal directed big pairs = true) :
    dagPairReject mask goal directed small pairs = true := by
  obtain ⟨code, hc, check⟩ := List.any_eq_true.mp h
  apply List.any_eq_true.mpr
  refine ⟨code, hc, ?_⟩
  simp only [Bool.and_eq_true, List.all_eq_true] at check ⊢
  exact ⟨check.1, fun w hw => check.2 w (sub w hw)⟩
theorem keepWordMono {small big : List Word} (nd : small.Nodup) (ndBig : big.Nodup)
    (sub : ∀ w ∈ small, w ∈ big) {t tBig : Bool} (y : Word) (ht : t = true → tBig = true) :
    ∀ w ∈ keepWord t y small, w ∈ keepWord tBig y big := by
  intro w hw
  cases t <;> cases tBig
  · have h := (nd.mem_erase_iff).mp (show w ∈ small.erase y from hw)
    exact (ndBig.mem_erase_iff).mpr ⟨h.1, sub w h.2⟩
  · exact sub w (List.mem_of_mem_erase (show w ∈ small.erase y from hw))
  · exact absurd (ht rfl) (by decide)
  · exact sub w hw
theorem dagEarlyOpenSub256 {mask goal a b op keep out : Nat} {state child : RowState}
    {sample : DagSample} (full : Word) (counts : DagCounts) (xC yC outC : Word) {ka kb : Bool}
    (hka : keep.testBit 0 = true → ka = true) (hkb : keep.testBit 1 = true → kb = true)
    (masked : Masked mask goal) (viable : BinViable mask goal child)
    (parent : state.2.1.Nodup) (svalid : dagSampleValid mask goal sample = true)
    (eval : dagDirectChildBin mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) :
    dagSampleKill256 sample full counts xC yC outC
      (dagPackWords256 state.2.1) (dagLaneMarks256 state.2.1.length)
      (1 <<< (256 * a)) (1 <<< (256 * b)) out false ka kb = false := by
  obtain ⟨fuel, ws, history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  unfold dagSampleKill256 at closed
  simp only [dagForceWordEq] at closed
  generalize hmiss :
    (((counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& (if ka then 0 else xC) &&& (if kb then 0 else yC))) |||
       (counts.1 ^^^ (counts.1 &&& ((if ka then 0 else xC) ||| (if kb then 0 else yC))))) ||| outC) ^^^ full) = missing at closed
  by_cases hm : Nat.beq missing 0 = true
  · simp only [hm, ite_true] at closed; cases closed
  · simp only [Bool.not_eq_true] at hm
    simp only [hm, Bool.false_eq_true, ite_false] at closed
    by_cases hlt : Nat.blt (dagHighest7 missing) sample.2 = true
    · simp only [hlt, ite_true] at closed
      have hidx : dagHighest7 missing < sample.2 := Nat.blt_eq.mp hlt
      have pairOK := treeBlock_at svalid (Nat.zero_le _) (by simpa using hidx)
      have closedBig := dagPackedPair256Sound parent pairOK closed
      let bad : Bool := fuel == 0 || b ≥ ws.length || a ≥ b
      let stale : Bool := out == 0 || out == mask || ws.contains out
      let bank := keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
      change (if bad then none else if stale then none else
        some (fuel - 1, insertWord out bank, (out, x, y) :: history)) = some child at eval
      by_cases h : bad = true
      · simp [h] at eval
      by_cases hs : stale = true
      · simp [h, hs] at eval
      have eq : (fuel - 1, insertWord out bank, (out, x, y) :: history) = child := by simpa [h, hs] using eval
      subst child
      obtain ⟨nd, k, cap, live⟩ := viable
      have same : (out :: bank).toFinset = (insertWord out bank).toFinset := by
        ext w
        simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
      have refuses := dagPairsOpenBin (pairs := [unpack sample.1 18 (dagHighest7 missing)]) masked
        (show LiveBin mask goal k (out :: bank).toFinset by rwa [same])
      have inner := keepWordMono (small := ws) (big := ws) parent parent (fun w hw => hw) x hka
      have outer := keepWordMono (keepNodup parent (keep.testBit 0) x) (keepNodup parent ka x) inner y hkb
      have closedSmall := dagPairRejectSub (small := out :: bank)
        (fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hin
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (outer w hin)) closedBig
      exact Bool.noConfusion (closedSmall.symm.trans refuses)
    · simp only [Bool.not_eq_true] at hlt
      simp only [hlt, Bool.false_eq_true, ite_false] at closed
def tailV4 (mask goal ngoal negGoal : Word) (cut : CutCheck) (pre : List EntryV3)
    (reference : Nat → RowState → Bool) (state : RowState) (a b op keep : Nat) (ka kb : Bool)
    (x y out : Word) : Bool :=
  earlyV3 pre (state.1 - 1) ka kb x y out ||
    match dagDirectChildFast mask state a b op keep x y out with
    | none => true
    | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      reference (gateTokenBin a b op keep) (fuel, forced, history) ||
        dagLocalFast mask goal ngoal negGoal cut (fuel, forced, history))
def keepsV4 (mask goal ngoal negGoal : Word) (cut : CutCheck) (pre : List EntryV3)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (full : Word)
    (normal : DagCounts) (packed marks : Word) (n a b : Nat) (x y aBit bBit xC yC : Word)
    (op : Nat) (out outC : Word) : Bool :=
  if Nat.blt state.1 n then
    skF sample full normal xC yC outC packed marks aBit bBit out false false ||
      tailV4 mask goal ngoal negGoal cut pre reference state a b op 0 false false x y out
  else
    forceBool (skF sample full normal xC yC outC packed marks aBit bBit out true false) (fun k1 =>
      forceBool (skF sample full normal xC yC outC packed marks aBit bBit out false true) (fun k2 =>
        (k1 || tailV4 mask goal ngoal negGoal cut pre reference state a b op 1 true false x y out) &&
        (k2 || tailV4 mask goal ngoal negGoal cut pre reference state a b op 2 false true x y out) &&
        (k1 || k2 || skF sample full normal xC yC outC packed marks aBit bBit out false false ||
          tailV4 mask goal ngoal negGoal cut pre reference state a b op 0 false false x y out) &&
        (Nat.blt state.1 (n + 1) ||
          tailV4 mask goal ngoal negGoal cut pre reference state a b op 3 true true x y out)))
def opV4 (mask goal ngoal negGoal : Word) (cut : CutCheck) (pre : List EntryV3)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (full : Word)
    (normal : DagCounts) (packed marks : Word) (n a b : Nat) (x y aBit bBit xC yC : Word)
    (op : Nat) (outRaw outCRaw : Word) : Bool :=
  dagForceWord (normWordFast mask outRaw) (fun out =>
    if Nat.beq out 0 then true
    else dagForceWord outCRaw (fun outC =>
      keepsV4 mask goal ngoal negGoal cut pre reference state sample full normal packed marks n a b
        x y aBit bBit xC yC op out outC))
theorem opV4Eq (mask goal ngoal negGoal : Word) (cut : CutCheck) (pre : List EntryV3)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (full : Word)
    (normal : DagCounts) (packed marks : Word) (n a b : Nat) (x y aBit bBit xC yC : Word)
    (op : Nat) (outRaw outCRaw : Word) :
    opV4 mask goal ngoal negGoal cut pre reference state sample full normal packed marks n a b
        x y aBit bBit xC yC op outRaw outCRaw =
      (if (normWord mask outRaw == 0) = true then true
       else keepsV4 mask goal ngoal negGoal cut pre reference state sample full normal packed marks n a b
        x y aBit bBit xC yC op (normWord mask outRaw) outCRaw) := by
  simp only [opV4, dagForceWordEq, normWordFast_eq, natBeqEq]
def dagCheckChildrenV4 (mask goal : Word) (cut : CutCheck) (pre : List EntryV3)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (tags : List DagSignals) : Bool :=
  let n := state.2.1.length
  dagForceWord (normWordFast mask goal) (fun ngoal =>
  dagForceWord (mask ^^^ goal) (fun negGoal =>
  (n ≤ 64) && !memB state.2.1 ngoal &&
  dagForceWord (dagPackWords256 state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks256 n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        treeBlock 0 n (fun a =>
          dagForceWord (state.2.1.getD a 0) (fun x =>
            dagForceWord (1 <<< (256 * a)) (fun aBit =>
              let xs := tags.getD a (0, 0)
              dagForceWord (dagSignalContrast false full xs) (fun xC =>
                treeBlock (a + 1) (n - (a + 1)) (fun b =>
                  dagForceWord (state.2.1.getD b 0) (fun y =>
                    dagForceWord (1 <<< (256 * b)) (fun bBit =>
                      let ys := tags.getD b (0, 0)
                      dagForceWord (dagSignalContrast false full ys) (fun yC =>
                        opV4 mask goal ngoal negGoal cut pre reference state sample full normal packed marks
                          n a b x y aBit bBit xC yC 0 (x &&& y) ((xs.1 &&& ys.1) ^^^ (xs.2 &&& ys.2)) &&
                        opV4 mask goal ngoal negGoal cut pre reference state sample full normal packed marks
                          n a b x y aBit bBit xC yC 1 (x ||| y) ((xs.1 ||| ys.1) ^^^ (xs.2 ||| ys.2)) &&
                        opV4 mask goal ngoal negGoal cut pre reference state sample full normal packed marks
                          n a b x y aBit bBit xC yC 2 (x &&& (mask ^^^ y))
                          ((xs.1 &&& (full ^^^ ys.1)) ^^^ (xs.2 &&& (full ^^^ ys.2))) &&
                        opV4 mask goal ngoal negGoal cut pre reference state sample full normal packed marks
                          n a b x y aBit bBit xC yC 3 ((mask ^^^ x) &&& y)
                          (((full ^^^ xs.1) &&& ys.1) ^^^ ((full ^^^ xs.2) &&& ys.2)))))))))))))))))
theorem tailV4Sound {mask goal : Word} {cut : CutCheck} {pre : List EntryV3} {ref : Nat → RowState → Bool}
    {state child : RowState} {a b op keep : Nat} {ka kb : Bool} {x y out : Word}
    (tail : tailV4 mask goal (normWord mask goal) (mask ^^^ goal) cut pre ref state a b op keep ka kb
      x y out = true)
    (noEarly : earlyV3 pre (state.1 - 1) ka kb x y out = false)
    (direct : dagDirectChildBin mask state a b op keep x y out = some child)
    (openChild : dagLocalBin mask goal cut child = false) :
    ref (gateTokenBin a b op keep) child = true := by
  rcases child with ⟨fuel, ws, history⟩
  simpa only [tailV4, noEarly, Bool.false_or, dagDirectChildFastEq, direct, dagForceWordsEq, dagLocalFastEq,
    dagLocalBinFast_eq, openChild, Bool.or_false] using tail
theorem keepsV4Sound {mask goal ngoal negGoal : Word} {cut : CutCheck} {pre : List EntryV3}
    {ref : Nat → RowState → Bool} {state child : RowState} {sample : DagSample} {full : Word}
    {normal : DagCounts} {xC yC outC : Word} {a b op keep : Nat}
    (checked : keepsV4 mask goal ngoal negGoal cut pre ref state sample full normal
      (dagPackWords256 state.2.1) (dagLaneMarks256 state.2.1.length) state.2.1.length a b
      (state.2.1.getD a 0) (state.2.1.getD b 0) (1 <<< (256 * a)) (1 <<< (256 * b)) xC yC op
      (normBinOp4 mask op (state.2.1.getD a 0) (state.2.1.getD b 0)) outC = true)
    (svalid : dagSampleValid mask goal sample = true) (hk : keep < 4)
    (_hab : a < b) (_hb : b < state.2.1.length)
    (masked : Masked mask goal) (viable : BinViable mask goal child) (nd : state.2.1.Nodup)
    (direct : dagDirectChildBin mask state a b op keep (state.2.1.getD a 0) (state.2.1.getD b 0)
      (normBinOp4 mask op (state.2.1.getD a 0) (state.2.1.getD b 0)) = some child)
    (narrow : Nat.blt state.1 (state.2.1.length - (if keep.testBit 0 then 0 else 1) -
      (if keep.testBit 1 then 0 else 1) + 1) = false) :
    tailV4 mask goal ngoal negGoal cut pre ref state a b op keep (keep.testBit 0) (keep.testBit 1)
      (state.2.1.getD a 0) (state.2.1.getD b 0)
      (normBinOp4 mask op (state.2.1.getD a 0) (state.2.1.getD b 0)) = true := by
  have own := dagEarlyOpenBin256 full normal xC yC outC masked viable nd svalid direct
  have fits : ¬ state.1 < state.2.1.length - (if keep.testBit 0 then 0 else 1) -
      (if keep.testBit 1 then 0 else 1) + 1 := by
    intro h
    rw [Nat.blt_eq.mpr h] at narrow
    cases narrow
  have t00 : (0 : Nat).testBit 0 = false := by decide
  have t01 : (0 : Nat).testBit 1 = false := by decide
  have t10 : (1 : Nat).testBit 0 = true := by decide
  have t11 : (1 : Nat).testBit 1 = false := by decide
  have t20 : (2 : Nat).testBit 0 = false := by decide
  have t21 : (2 : Nat).testBit 1 = true := by decide
  have t30 : (3 : Nat).testBit 0 = true := by decide
  have t31 : (3 : Nat).testBit 1 = true := by decide
  simp only [keepsV4, forceBoolEq, skFEq] at checked
  have hcase : keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  ·
    simp only [t00, t01] at own fits ⊢
    have subA := dagEarlyOpenSub256 (ka := true) (kb := false) full normal xC yC outC
      (fun h => by simp [t00] at h) (fun h => by simp [t01] at h) masked viable nd svalid direct
    have subB := dagEarlyOpenSub256 (ka := false) (kb := true) full normal xC yC outC
      (fun h => by simp [t00] at h) (fun h => by simp [t01] at h) masked viable nd svalid direct
    by_cases hw : Nat.blt state.1 state.2.1.length = true
    · simpa only [hw, ite_true, own, Bool.false_or] using checked
    · simp only [Bool.not_eq_true] at hw
      simp only [hw, Bool.false_eq_true, ite_false, Bool.and_eq_true] at checked
      simpa only [subA, subB, own, Bool.false_or] using checked.1.2
  ·
    simp only [t10, t11] at own fits ⊢
    by_cases hw : Nat.blt state.1 state.2.1.length = true
    · exact absurd (Nat.blt_eq.mp hw) (by simp only [ite_true, Bool.false_eq_true, ite_false] at fits; omega)
    · simp only [Bool.not_eq_true] at hw
      simp only [hw, Bool.false_eq_true, ite_false, Bool.and_eq_true] at checked
      simpa only [own, Bool.false_or] using checked.1.1.1
  ·
    simp only [t20, t21] at own fits ⊢
    by_cases hw : Nat.blt state.1 state.2.1.length = true
    · exact absurd (Nat.blt_eq.mp hw) (by simp only [ite_true, Bool.false_eq_true, ite_false] at fits; omega)
    · simp only [Bool.not_eq_true] at hw
      simp only [hw, Bool.false_eq_true, ite_false, Bool.and_eq_true] at checked
      simpa only [own, Bool.false_or] using checked.1.1.2
  ·
    simp only [t30, t31] at fits ⊢
    by_cases hw : Nat.blt state.1 state.2.1.length = true
    · exact absurd (Nat.blt_eq.mp hw) (by simp only [ite_true] at fits; omega)
    · simp only [Bool.not_eq_true] at hw
      simp only [hw, Bool.false_eq_true, ite_false, Bool.and_eq_true] at checked
      have room : Nat.blt state.1 (state.2.1.length + 1) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        exact absurd (Nat.blt_eq.mp h) (by simp only [ite_true] at fits; omega)
      simpa only [room, Bool.false_or] using checked.2
theorem dagChildAtV4 {mask goal : Word} {cut : CutCheck} {pre : List EntryV3} {ref : Nat → RowState → Bool}
    {state child : RowState} {sample : DagSample} {tags : List DagSignals} {a b op keep : Nat}
    (checked : dagCheckChildrenV4 mask goal cut pre ref state sample tags = true)
    (svalid : dagSampleValid mask goal sample = true)
    (ha : a < state.2.1.length) (hab : a < b) (hb : b < state.2.1.length) (hop : op < 4) (hk : keep < 4)
    (eval : childStateBin mask (gateTokenBin a b op keep) state = some child)
    (masked : Masked mask goal) (viable : BinViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocalBin mask goal cut child = false)
    (noEarly : earlyV3 pre (state.1 - 1) (keep.testBit 0) (keep.testBit 1) (state.2.1.getD a 0)
      (state.2.1.getD b 0) (normBinOp4 mask op (state.2.1.getD a 0) (state.2.1.getD b 0)) = false) :
    ref (gateTokenBin a b op keep) child = true := by
  simp only [dagCheckChildrenV4, memBEq] at checked
  have narrow : Nat.blt state.1 (state.2.1.length - (if keep.testBit 0 then 0 else 1) - (if keep.testBit 1 then 0 else 1) + 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hlt : state.1 < state.2.1.length - (if keep.testBit 0 then 0 else 1) - (if keep.testBit 1 then 0 else 1) + 1 := Nat.blt_eq.mp h
    have hb64 : b < 64 := by
      simp only [dagForceWordEq, dagForceCacheEq, dagCountSignsEq, normWordFast_eq,
        Bool.and_eq_true, decide_eq_true_eq] at checked
      omega
    obtain ⟨ke, _, _, _⟩ := gateTokenBinFields (a := a) hb64 hop hk
    have hpos : 0 < state.1 := by
      rcases state with ⟨sf, sws, shist⟩
      by_contra! hz
      have h0 : sf = 0 := by omega
      subst h0
      simp [childStateBin] at eval
    have hwide : dagTooWideBin state.2.1.length state.1 (gateTokenBin a b op keep) = true := by
      simp only [dagTooWideBin, dagSizeFloorBin, ke, decide_eq_true_eq]
      omega
    have tooMany := dagWideChildBin eval hwide
    obtain ⟨f, w, path⟩ := child
    simp [dagLocalBin, tooMany] at openChild
  simp only [dagForceCacheEq, dagForceWordEq, dagCountSignsEq, normWordFast_eq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  have atB := treeBlock_at atA (i := b) (by omega) (by omega)
  simp only [Bool.and_eq_true, opV4Eq] at atB
  have fields := dagDirectChildBinEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
    (keep := keep) (by omega) hop hk
  have direct := fields.trans eval
  have notStale : (normBinOp4 mask op (state.2.1.getD a 0) (state.2.1.getD b 0) == 0 ||
      normBinOp4 mask op (state.2.1.getD a 0) (state.2.1.getD b 0) == mask ||
      state.2.1.contains (normBinOp4 mask op (state.2.1.getD a 0) (state.2.1.getD b 0))) = false := by
    apply Bool.eq_false_iff.mpr
    intro hs
    rcases state with ⟨f, ws, hist⟩
    dsimp only [dagDirectChildBin] at hs direct
    by_cases hbad : (f == 0 || b ≥ ws.length || a ≥ b) = true
    · simp only [hbad, ite_true] at direct; cases direct
    · simp only [Bool.not_eq_true] at hbad
      simp only [hbad, Bool.false_eq_true, ite_false, hs, ite_true] at direct
      cases direct
  have nz : (normBinOp4 mask op (state.2.1.getD a 0) (state.2.1.getD b 0) == 0) = false :=
    (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp notStale).1).1
  have fin : ∀ outC : Word, keepsV4 mask goal (normWord mask goal) (mask ^^^ goal) cut pre ref state sample
      (fullMask sample.2)
      (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast false (fullMask sample.2) tag)) (0, 0, 0))
      (dagPackWords256 state.2.1) (dagLaneMarks256 state.2.1.length) state.2.1.length a b
      (state.2.1.getD a 0) (state.2.1.getD b 0) (1 <<< (256 * a)) (1 <<< (256 * b))
      (dagSignalContrast false (fullMask sample.2) (tags.getD a (0, 0)))
      (dagSignalContrast false (fullMask sample.2) (tags.getD b (0, 0))) op
      (normBinOp4 mask op (state.2.1.getD a 0) (state.2.1.getD b 0)) outC = true →
      ref (gateTokenBin a b op keep) child = true := by
    intro outC hkeeps
    exact tailV4Sound (keepsV4Sound hkeeps svalid hk hab hb masked viable nd direct narrow)
      noEarly direct openChild
  have e0 : normWord mask (state.2.1.getD a 0 &&& state.2.1.getD b 0) =
      normBinOp4 mask 0 (state.2.1.getD a 0) (state.2.1.getD b 0) := rfl
  have e1 : normWord mask (state.2.1.getD a 0 ||| state.2.1.getD b 0) =
      normBinOp4 mask 1 (state.2.1.getD a 0) (state.2.1.getD b 0) := rfl
  have e2 : normWord mask (state.2.1.getD a 0 &&& (mask ^^^ state.2.1.getD b 0)) =
      normBinOp4 mask 2 (state.2.1.getD a 0) (state.2.1.getD b 0) := rfl
  have e3 : normWord mask ((mask ^^^ state.2.1.getD a 0) &&& state.2.1.getD b 0) =
      normBinOp4 mask 3 (state.2.1.getD a 0) (state.2.1.getD b 0) := rfl
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · have h := atB.1.1.1
    rw [e0] at h
    simp only [nz, Bool.false_eq_true, ite_false] at h
    exact fin _ h
  · have h := atB.1.1.2
    rw [e1] at h
    simp only [nz, Bool.false_eq_true, ite_false] at h
    exact fin _ h
  · have h := atB.1.2
    rw [e2] at h
    simp only [nz, Bool.false_eq_true, ite_false] at h
    exact fin _ h
  · have h := atB.2
    rw [e3] at h
    simp only [nz, Bool.false_eq_true, ite_false] at h
    exact fin _ h
def dagCheckNodeV4 (mask goal : Word) (nodeBounds : Nat → List Bound)
    (count : Nat) (states : Nat → Option RowState) (moves : Array WordMove) (linkList : DagLinkList)
    (sample : DagSample) (tags : Nat → List DagSignals) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) =>
    dagForceWord goal (fun goal' =>
      dagFilterForceBoundsBin goal' (nodeBounds i) (fun activeBounds =>
        dagForceLinkList (linkList (i + 1)) (fun nlinks =>
          dagForceWords ws (fun forced =>
            cutPrepForceV3 (fuel, forced, history) activeBounds (fun pre =>
              dagStateOK mask forced && dagCheckChildrenV4 mask goal' (knownClosesFast activeBounds) pre
                (dagRefBin mask count states moves (fun _ tok => dagFindLink nlinks tok) 0)
                (fuel, forced, history) sample (tags i))))))
theorem dagAllNodesV4 {mask goal : Word} {width fuel count : Nat}
    {nstock : List Word} {nodeBounds : Nat → List Bound} {forest : Forest} {moves : Array WordMove}
    {linkList : DagLinkList} {sample : DagSample} {tags : Nat → List DagSignals}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (svalid : dagSampleValid mask goal sample = true)
    (known : ∀ i b, b ∈ nodeBounds i → BinLower b.1 b.2.1 b.2.2.2 b.2.2.1)
    (submask : ∀ i b, b ∈ nodeBounds i → mask &&& b.1 = b.1)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNodeV4 mask goal nodeBounds count
      (dagTraceBin mask nstock fuel forest) moves linkList sample tags) = true) :
    ∀ cap i saved, i < count → dagTraceBin mask nstock fuel forest i = some saved →
      saved.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : RowState := (remaining, words, history)
    let states := dagTraceBin mask nstock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNodeV4 mask goal nodeBounds count states moves linkList sample tags i = true at checked
    simp only [dagCheckNodeV4, stateEq, dagForceWordEq, dagFilterForceBoundsBinEq, dagForceLinkListEq,
      dagForceWordsEq, cutPrepForceV3Eq, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : BinViable mask goal s := ⟨nd, k, sFuel ▸ kBound, live⟩
    have scanned := ok
    simp only [dagCheckChildrenV4, memBEq, dagForceWordEq, normWordFast_eq, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgressBin wide viable with hit | ⟨child, possible, cv⟩
    · simp [hit] at absent
    obtain ⟨a, b, op, keep, ha, hab, hb, hop, hk, eval⟩ := possible
    have hb64 : b < 64 := by
      change b < words.length at hb
      change words.length ≤ 64 at wide
      omega
    have fields := dagDirectChildBinEq (mask := mask) (state := s) (a := a) (b := b) (op := op)
      (keep := keep) hb64 hop hk
    have shape := directChildShape (fields.trans eval)
    have cv' := cv
    rw [shape] at cv'
    have cutOpen : knownClosesFast (((nodeBounds i).filter (dagBoundHeaderOK goal)).map
        (fun b => (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2))) child = false := by
      rw [knownClosesFastEq]
      exact knownClosesBinNoHdrSound
        (fun b hb => known i b (List.mem_filter.mp hb).1)
        (fun b hb => submask i b (List.mem_filter.mp hb).1)
        (fun b hb => (List.mem_filter.mp hb).2) cv
    have r := dagChildAtV4 ok svalid ha hab hb hop hk eval goalMask cv nd
      (dagLocalBinOpen goalMask cv cutOpen)
      (earlyV3Sound
        (fun b hb => known i b (List.mem_filter.mp hb).1)
        (fun b hb => submask i b (List.mem_filter.mp hb).1)
        (fun b hb => (List.mem_filter.mp hb).2) cv')
    have ⟨less, cm⟩ := childStateBinData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_, k', fits, clive⟩ := cv
    obtain ⟨j, dest, bound, restore, fuelEq, tail⟩ := dagLinkedBin maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' fits tail
theorem lowerDagV4 {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {forest : Forest} {moves : Array WordMove} {linkList : DagLinkList}
    {sample : DagSample} {tags : Nat → List DagSignals}
    {bounds : List Bound} {nodeBounds : Nat → List Bound} {witnesses : List Witness}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (svalid : dagSampleValid mask goal sample = true)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w)
    (nstockNd : (normStock mask stock).Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : KnownBin bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nodeSub : ∀ i b, b ∈ nodeBounds i → b ∈ bounds)
    (rootCheck : dagCheckRootsBin mask goal (dagKnownClosesBin goal bounds) witnesses
      (dagRefBin mask count (dagTraceBin mask (normStock mask stock) fuel forest) moves
        (fun p tok => dagFindLink (linkList p) tok) 0)
      (normStock mask stock) fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNodeV4 mask goal nodeBounds
      count (dagTraceBin mask (normStock mask stock) fuel forest) moves linkList sample tags) = true) :
    BinLower mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, S, hk, live, sub⟩ := extractBinLive stockMasked build hit proper
  let nstock := normStock mask stock
  have included : S ⊆ nstock.toFinset := by
    intro w hw
    rw [normStockSet, List.mem_toFinset]
    exact sub w hw
  obtain ⟨token, tokenBound, eq⟩ := rootToken nstock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState nstock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : BinViable mask goal state := by
    refine ⟨(rootWordSublist nstock token).nodup nstockNd, k, ?_, ?_⟩
    · change k ≤ fuel; omega
    · rwa [eq']
  have cutOpen (s : RowState) (h : BinViable mask goal s) : dagKnownClosesBin goal bounds s = false :=
    knownClosesBinSound known submasks h
  have openRoot := dagLocalBinOpen goalMask v (cutOpen _ v)
  have allowed : dagAllowedRootBin mask witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequiredBin (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRootBin mask witnesses state.2.1 || dagLocalBin mask goal (dagKnownClosesBin goal bounds) state ||
    dagRefBin mask count (dagTraceBin mask nstock fuel forest) moves
      (fun p tok => dagFindLink (linkList p) tok) 0 token state) = true at checked
  simp only [allowed, openRoot, Bool.not_true, Bool.false_or] at checked
  have finish := dagAllNodesV4 maskBounds goalMask svalid
    (fun i b hb => known b (nodeSub i b hb)) (fun i b hb => submasks b (nodeSub i b hb)) autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveBin mask goal k state.2.1.toFinset := by rwa [eq']
  have nstockMasked : ∀ w ∈ nstock, Masked mask w := by
    intro w hw
    have h1 : w ∈ nstock.toFinset := List.mem_toFinset.mpr hw
    rw [normStockSet, List.mem_toFinset] at h1
    obtain ⟨orig, omem, rfl⟩ := List.mem_map.mp h1
    exact masked_norm (stockMasked orig omem)
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact nstockMasked _ ((rootWordSublist nstock token).subset hw)
  obtain ⟨i, s, hi, restore, cap, plan⟩ := dagLinkedBin maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k fits plan

end PEqualNP.Outside.L_meta_59502.Contraction

namespace PEqualNP.Outside.L_meta_59502.Cert
open PEqualNP.Outside.L_meta_59502.Contraction

def qS0 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 0)], [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 8)])
def qS1 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff, 0)], [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 16)])
def qS2 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0), (0x5555555555555555555555555555555555555555555555555555555555555555, 8)], [])
def qS3 : WordMoveStep := ([(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0), (0x3333333333333333333333333333333333333333333333333333333333333333, 4)], [])
def qS4 : WordMoveStep := ([(0x3333333333333333333333333333333333333333333333333333333333333333, 0)], [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 2)])
def qS5 : WordMoveStep := ([(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff, 0)], [(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 32)])
def qS6 : WordMoveStep := ([(0x5555555555555555555555555555555555555555555555555555555555555555, 1)], [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 1)])
def qS7 : WordMoveStep := ([(0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x3030303030303030303030303030303030303030303030303030303030303030, 2)])
def qS8 : WordMoveStep := ([(0x9999999999999999999999999999999999999999999999999999999999999999, 0), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x4444444444444444444444444444444444444444444444444444444444444444, 1)])
def qS9 : WordMoveStep := ([(0xffffffffffffffff0000000000000000ffffffffffffffff, 0)], [(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 64)])
def qS10 : WordMoveStep := ([(0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5, 0), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0x5050505050505050505050505050505050505050505050505050505050505050, 3)])
def qS11 : WordMoveStep := ([(0xcc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33, 0), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x3300330033003300330033003300330033003300330033003300330033003300, 6)])
def qS12 : WordMoveStep := ([(0xf00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f, 0), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f00, 4)])
def qS13 : WordMoveStep := ([(0xffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff, 0), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff000000000000ffff000000000000ffff000000000000ffff00000000, 16)])
def qS14 : WordMoveStep := ([(0xffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff, 0), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000000000000000, 48)])
def qS15 : WordMoveStep := ([(0xffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff, 0), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffffffff000000000000000000000000ffffffff0000000000000000, 32)])
def qS16 : WordMoveStep := ([(0xf0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f, 0), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000, 12)])
def qS17 : WordMoveStep := ([(0xff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff, 0), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff0000, 8)])
def qS18 : WordMoveStep := ([(0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f, 0), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f00000000, 28)])
def qS19 : WordMoveStep := ([(0xff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ff, 0), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00000000, 24)])
def qS20 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff, 0), (0xffff0000ffff0000ffff0000ffff0000, 112)], [(0xffff0000ffff0000ffff0000ffff00000000000000000000000000000000, 112)])
def qS21 : WordMoveStep := ([(0xffffffffffffffff00000000000000000000000000000000ffffffffffffffff, 0), (0xffffffffffffffff0000000000000000, 64)], [(0xffffffffffffffff00000000000000000000000000000000, 64)])
def qS22 : WordMoveStep := ([], [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32)])
def qS23 : WordMoveStep := ([], [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 4)])
def qS24 : WordMoveStep := ([(0xffffffff00000000ffffffff0000000000000000ffffffff00000000ffffffff, 0), (0xffffffff00000000ffffffff00000000, 96)], [(0xffffffff00000000ffffffff00000000000000000000000000000000, 96)])
def qS25 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 0)], [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 4)])
def qS26 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4)], [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 4)])
def qS27 : WordMoveStep := ([(0xaa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55, 0), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0x5500550055005500550055005500550055005500550055005500550055005500, 7)])
def qS28 : WordMoveStep := ([(0x3333333333333333333333333333333333333333333333333333333333333333, 2)], [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 2)])
def qS29 : WordMoveStep := ([(0xffffffffffffffffffffffffffffffff, 0)], [(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000, 128)])
def qS30 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0), (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 32)], [])
def qS31 : WordMoveStep := ([(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0), (0x3333333333333333333333333333333333333333333333333333333333333333, 8)], [])
def qS32 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8)], [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 8)])
def qS33 : WordMoveStep := ([(0xaaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555, 0), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0x5555000055550000555500005555000055550000555500005555000055550000, 15)])
def qS34 : WordMoveStep := ([(0xaaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555, 0), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0x5555555500000000555555550000000055555555000000005555555500000000, 31)])
def qS35 : WordMoveStep := ([(0xff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff, 0), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff0000000000000000, 56)])
def qS36 : WordMoveStep := ([(0xcccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333, 0), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x3333000033330000333300003333000033330000333300003333000033330000, 14)])
def qS37 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff, 16)], [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 16)])
def qS38 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555, 0), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)], [(0x5555555555555555000000000000000055555555555555550000000000000000, 63)])
def qS39 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa55555555555555555555555555555555, 0), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 127)], [(0x5555555555555555555555555555555500000000000000000000000000000000, 127)])
def qS40 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ff, 0), (0xff00ff00ff00ff00ff00ff00ff00ff00, 120)], [(0xff00ff00ff00ff00ff00ff00ff00ff00000000000000000000000000000000, 120)])
def qS41 : WordMoveStep := ([(0xcccccccc33333333cccccccc33333333cccccccc33333333cccccccc33333333, 0), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0x3333333300000000333333330000000033333333000000003333333300000000, 30)])
def qS42 : WordMoveStep := ([(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0), (0x3333333333333333333333333333333333333333333333333333333333333333, 32)], [])
def qS43 : WordMoveStep := ([(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff, 32)], [(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 32)])
def qS44 : WordMoveStep := ([(0xcccccccccccccccc3333333333333333cccccccccccccccc3333333333333333, 0), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0x3333333333333333000000000000000033333333333333330000000000000000, 62)])
def qS45 : WordMoveStep := ([(0xcccccccccccccccccccccccccccccccc33333333333333333333333333333333, 0), (0xcccccccccccccccccccccccccccccccc, 126)], [(0x3333333333333333333333333333333300000000000000000000000000000000, 126)])
def qBase : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def qGoal : Word := 0xfffffffffffffffeffffffffffffffeefffffffefffffffefffefffcfefeeea0
def q0M : Word := 0x1428
abbrev q0G : Word := qGoal &&& q0M
abbrev q0W : List Word := projectDAGStock q0M qBase [0, 1]
def q0E := unpackWitnesses q0W [2572, 267276]
abbrev q0N : List Word := normStock q0M q0W
def q0C : List Bound := []
def q0S : DagSample := (0x18280605060281805, 4)
def q0L : DagLinkList := dagExtractLinks 0x9 0x3 2 1 2 1 1
def q0D : Forest := fun i => decodeNode 1 3 0x6 i
def q0T := dagTraceTagsBin q0M 4 (dagTagBases q0N 0xa5 0xcc 4) 2 q0D
def q0St := dagTraceBin q0M q0N 2 q0D
def q0Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q0A : DagMovesOK q0M q0G 256 q0Mv := dagMovesOfCheck (by decide +kernel)
def q0NB : Nat → List Bound := dagNodeBounds q0C.toArray 0x0 0x0 2 1 1
def q0Ck := dagCheckNodeV4 q0M q0G q0NB 1 q0St q0Mv q0L q0S q0T
def q0RA (token : Nat) : Bool :=
  let s := rootState q0N 2 token
  !dagAllowedRootBin q0M q0E s.2.1 || dagLocalBin q0M q0G (dagKnownClosesBin q0G q0C) s ||
  dagRefBin q0M 1 q0St q0Mv (fun p tok => dagFindLink (q0L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q0RB0 : treeBlock 0 4 q0RA = true := by decide +kernel
theorem q0R : dagCheckRootsBin q0M q0G (dagKnownClosesBin q0G q0C) q0E (dagRefBin q0M 1 q0St q0Mv (fun p tok => dagFindLink (q0L p) tok) 0) q0N 2 = true := q0RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q0B0 : treeBlock 0 1 q0Ck = true := by decide +kernel
theorem q0Bk : treeBlock 0 1 q0Ck = true := q0B0
theorem q0K : KnownBin q0C := (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q0Bin : BinLower q0M q0W q0G 3 := by
  apply lowerDagV4 _ _ _ _ q0A _ _ _ q0K _ (fun _ b hb => dagNodeBounds_mem b hb) q0R q0Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q0C.all (fun b => q0M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q1M : Word := 0x1040208
abbrev q1G : Word := qGoal &&& q1M
abbrev q1W : List Word := projectDAGStock q1M qBase [0, 1]
def q1F : Bound := (q1M, q1W, 3, q1G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1Bin : BinLower q1M q1W q1G 3 := dagShiftLowerBin (width := 256) [qS0, qS1, qS2, qS3] q0Bin (by decide +kernel)
def q2M : Word := 0x600000060
abbrev q2G : Word := qGoal &&& q2M
abbrev q2W : List Word := projectDAGStock q2M qBase [0, 2]
def q2F : Bound := (q2M, q2W, 3, q2G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2Bin : BinLower q2M q2W q2G 3 := dagShiftLowerBin (width := 256) [qS4, qS5, qS6, qS7, qS2, qS3] q0Bin (by decide +kernel)
def q3M : Word := 0x10200001020
abbrev q3G : Word := qGoal &&& q3M
abbrev q3W : List Word := projectDAGStock q3M qBase [0, 2]
def q3F : Bound := (q3M, q3W, 3, q3G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3Bin : BinLower q3M q3W q3G 3 := dagShiftLowerBin (width := 256) [qS0, qS5, qS6, qS7, qS2, qS3] q0Bin (by decide +kernel)
def q4M : Word := 0x1000400100040
abbrev q4G : Word := qGoal &&& q4M
abbrev q4W : List Word := projectDAGStock q4M qBase [1, 2]
def q4F : Bound := (q4M, q4W, 3, q4G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4Bin : BinLower q4M q4W q4G 3 := dagShiftLowerBin (width := 256) [qS1, qS5, qS8, qS7, qS2, qS3] q0Bin (by decide +kernel)
def q5M : Word := 0x1001000040040
abbrev q5G : Word := qGoal &&& q5M
abbrev q5W : List Word := projectDAGStock q5M qBase [1, 2]
def q5F : Bound := (q5M, q5W, 3, q5G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5Bin : BinLower q5M q5W q5G 3 := dagShiftLowerBin (width := 256) [qS1, qS5, qS8, qS7, qS2, qS3] q0Bin (by decide +kernel)
def q6M : Word := 0x1000000040000001000000040
abbrev q6G : Word := qGoal &&& q6M
abbrev q6W : List Word := projectDAGStock q6M qBase [1, 2]
def q6F : Bound := (q6M, q6W, 3, q6G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6Bin : BinLower q6M q6W q6G 3 := dagShiftLowerBin (width := 256) [qS5, qS9, qS8, qS7, qS2, qS3] q0Bin (by decide +kernel)
def q7M : Word := 0x1010000101000
abbrev q7G : Word := qGoal &&& q7M
abbrev q7W : List Word := projectDAGStock q7M qBase [2, 3]
def q7F : Bound := (q7M, q7W, 3, q7G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7Bin : BinLower q7M q7W q7G 3 := dagShiftLowerBin (width := 256) [qS1, qS5, qS10, qS11, qS2, qS3] q0Bin (by decide +kernel)
def q8M : Word := 0x330033
abbrev q8G : Word := qGoal &&& q8M
abbrev q8W : List Word := projectDAGStock q8M qBase [0, 2, 4]
def q8F : Bound := (q8M, q8W, 4, q8G)
def q8E := unpackWitnesses q8W [8720, 272400, 534532]
abbrev q8N : List Word := normStock q8M q8W
def q8C : List Bound := []
def q8S : DagSample := (0x20142011008440205080500814, 6)
def q8L : DagLinkList := dagExtractLinks 0x9 0x7 2 1 3 1 1
def q8D : Forest := fun i => decodeNode 1 4 0xe i
def q8T := dagTraceTagsBin q8M 6 (dagTagBases q8N 0x3624 0x337ad 6) 3 q8D
def q8St := dagTraceBin q8M q8N 3 q8D
def q8Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8A : DagMovesOK q8M q8G 256 q8Mv := dagMovesOfCheck (by decide +kernel)
def q8NB : Nat → List Bound := dagNodeBounds q8C.toArray 0x0 0x0 2 1 1
def q8Ck := dagCheckNodeV4 q8M q8G q8NB 1 q8St q8Mv q8L q8S q8T
def q8RA (token : Nat) : Bool :=
  let s := rootState q8N 3 token
  !dagAllowedRootBin q8M q8E s.2.1 || dagLocalBin q8M q8G (dagKnownClosesBin q8G q8C) s ||
  dagRefBin q8M 1 q8St q8Mv (fun p tok => dagFindLink (q8L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8RB0 : treeBlock 0 8 q8RA = true := by decide +kernel
theorem q8R : dagCheckRootsBin q8M q8G (dagKnownClosesBin q8G q8C) q8E (dagRefBin q8M 1 q8St q8Mv (fun p tok => dagFindLink (q8L p) tok) 0) q8N 3 = true := q8RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8B0 : treeBlock 0 1 q8Ck = true := by decide +kernel
theorem q8Bk : treeBlock 0 1 q8Ck = true := q8B0
theorem q8K : KnownBin q8C := (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8Bin : BinLower q8M q8W q8G 4 := by
  apply lowerDagV4 _ _ _ _ q8A _ _ _ q8K _ (fun _ b hb => dagNodeBounds_mem b hb) q8R q8Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q8C.all (fun b => q8M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q9M : Word := 0x50500000505
abbrev q9G : Word := qGoal &&& q9M
abbrev q9W : List Word := projectDAGStock q9M qBase [1, 3, 5]
def q9F : Bound := (q9M, q9W, 4, q9G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9Bin : BinLower q9M q9W q9G 4 := dagShiftLowerBin (width := 256) [qS8, qS12, qS13] q8Bin (by decide +kernel)
def q10M : Word := 0x330000000000000033
abbrev q10G : Word := qGoal &&& q10M
abbrev q10W : List Word := projectDAGStock q10M qBase [0, 2, 6]
def q10F : Bound := (q10M, q10W, 4, q10G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10Bin : BinLower q10M q10W q10G 4 := dagShiftLowerBin (width := 256) [qS14, qS15] q8Bin (by decide +kernel)
def q11M : Word := 0x3030000000000000303
abbrev q11G : Word := qGoal &&& q11M
abbrev q11W : List Word := projectDAGStock q11M qBase [0, 3, 6]
def q11F : Bound := (q11M, q11W, 4, q11G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11Bin : BinLower q11M q11W q11G 4 := dagShiftLowerBin (width := 256) [qS12, qS14, qS15] q8Bin (by decide +kernel)
def q12M : Word := 0x5050000000000000505
abbrev q12G : Word := qGoal &&& q12M
abbrev q12W : List Word := projectDAGStock q12M qBase [1, 3, 6]
def q12F : Bound := (q12M, q12W, 4, q12G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12Bin : BinLower q12M q12W q12G 4 := dagShiftLowerBin (width := 256) [qS8, qS12, qS14, qS15] q8Bin (by decide +kernel)
def q13M : Word := 0x300030000000000030003
abbrev q13G : Word := qGoal &&& q13M
abbrev q13W : List Word := projectDAGStock q13M qBase [0, 4, 6]
def q13F : Bound := (q13M, q13W, 4, q13G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13Bin : BinLower q13M q13W q13G 4 := dagShiftLowerBin (width := 256) [qS16, qS17, qS14, qS15] q8Bin (by decide +kernel)
def q14M : Word := 0x500050000000000050005
abbrev q14G : Word := qGoal &&& q14M
abbrev q14W : List Word := projectDAGStock q14M qBase [1, 4, 6]
def q14F : Bound := (q14M, q14W, 4, q14G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14Bin : BinLower q14M q14W q14G 4 := dagShiftLowerBin (width := 256) [qS8, qS16, qS17, qS14, qS15] q8Bin (by decide +kernel)
def q15M : Word := 0x1100110000000000110011
abbrev q15G : Word := qGoal &&& q15M
abbrev q15W : List Word := projectDAGStock q15M qBase [2, 4, 6]
def q15F : Bound := (q15M, q15W, 4, q15G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15Bin : BinLower q15M q15W q15G 4 := dagShiftLowerBin (width := 256) [qS10, qS7, qS16, qS17, qS14, qS15] q8Bin (by decide +kernel)
def q16M : Word := 0x50000000500000000000000000000000500000005
abbrev q16G : Word := qGoal &&& q16M
abbrev q16W : List Word := projectDAGStock q16M qBase [1, 5, 7]
def q16F : Bound := (q16M, q16W, 4, q16G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16Bin : BinLower q16M q16W q16G 4 := dagShiftLowerBin (width := 256) [qS8, qS18, qS19, qS20, qS21] q8Bin (by decide +kernel)
def q17M : Word := 0x30003000000000003000300000000
abbrev q17G : Word := qGoal &&& q17M
abbrev q17W : List Word := projectDAGStock q17M qBase [0, 4, 6]
def q17F : Bound := (q17M, q17W, 4, q17G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17Bin : BinLower q17M q17W q17G 4 := dagShiftLowerBin (width := 256) [qS22, qS16, qS17, qS14, qS15] q8Bin (by decide +kernel)
def q18M : Word := 0x505000000000000000000000000000005050
abbrev q18G : Word := qGoal &&& q18M
abbrev q18W : List Word := projectDAGStock q18M qBase [1, 3, 7]
def q18F : Bound := (q18M, q18W, 4, q18G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18Bin : BinLower q18M q18W q18G 4 := dagShiftLowerBin (width := 256) [qS23, qS8, qS12, qS20, qS24, qS21] q8Bin (by decide +kernel)
def q19M : Word := 0xc3c3
abbrev q19G : Word := qGoal &&& q19M
abbrev q19W : List Word := projectDAGStock q19M qBase [0, 1, 3]
def q19F : Bound := (q19M, q19W, 4, q19G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19Bin : BinLower q19M q19W q19G 4 := dagShiftLowerBin (width := 256) [qS25, qS7, qS17] q8Bin (by decide +kernel)
def q20M : Word := 0xa0a00000505
abbrev q20G : Word := qGoal &&& q20M
abbrev q20W : List Word := projectDAGStock q20M qBase [0, 1, 3]
def q20F : Bound := (q20M, q20W, 4, q20G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20Bin : BinLower q20M q20W q20G 4 := dagShiftLowerBin (width := 256) [qS5, qS7, qS17] q8Bin (by decide +kernel)
def q21M : Word := 0xc300c3
abbrev q21G : Word := qGoal &&& q21M
abbrev q21W : List Word := projectDAGStock q21M qBase [0, 1, 4]
def q21F : Bound := (q21M, q21W, 4, q21G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21Bin : BinLower q21M q21W q21G 4 := dagShiftLowerBin (width := 256) [qS25, qS7] q8Bin (by decide +kernel)
def q22M : Word := 0xa000a00050005
abbrev q22G : Word := qGoal &&& q22M
abbrev q22W : List Word := projectDAGStock q22M qBase [0, 1, 4]
def q22F : Bound := (q22M, q22W, 4, q22G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q22Bin : BinLower q22M q22W q22G 4 := dagShiftLowerBin (width := 256) [qS5, qS7] q8Bin (by decide +kernel)
def q23M : Word := 0x33000000000033
abbrev q23G : Word := qGoal &&& q23M
abbrev q23W : List Word := projectDAGStock q23M qBase [0, 2, 4]
def q23F : Bound := (q23M, q23W, 4, q23G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23Bin : BinLower q23M q23W q23G 4 := dagShiftLowerBin (width := 256) [qS5] q8Bin (by decide +kernel)
def q24M : Word := 0x50055005
abbrev q24G : Word := qGoal &&& q24M
abbrev q24W : List Word := projectDAGStock q24M qBase [1, 2, 4]
def q24F : Bound := (q24M, q24W, 4, q24G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24Bin : BinLower q24M q24W q24G 4 := dagShiftLowerBin (width := 256) [qS0, qS8] q8Bin (by decide +kernel)
def q25M : Word := 0x505000000000505
abbrev q25G : Word := qGoal &&& q25M
abbrev q25W : List Word := projectDAGStock q25M qBase [1, 3, 4]
def q25F : Bound := (q25M, q25W, 4, q25G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25Bin : BinLower q25M q25W q25G 4 := dagShiftLowerBin (width := 256) [qS5, qS8, qS12] q8Bin (by decide +kernel)
def q26M : Word := 0x9900000099
abbrev q26G : Word := qGoal &&& q26M
abbrev q26W : List Word := projectDAGStock q26M qBase [0, 2, 5]
def q26F : Bound := (q26M, q26W, 4, q26G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26Bin : BinLower q26M q26W q26G 4 := dagShiftLowerBin (width := 256) [qS4, qS13] q8Bin (by decide +kernel)
def q27M : Word := 0x500500005005
abbrev q27G : Word := qGoal &&& q27M
abbrev q27W : List Word := projectDAGStock q27M qBase [1, 2, 5]
def q27F : Bound := (q27M, q27W, 4, q27G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27Bin : BinLower q27M q27W q27G 4 := dagShiftLowerBin (width := 256) [qS0, qS8, qS13] q8Bin (by decide +kernel)
def q28M : Word := 0xa000000050000000a00000005
abbrev q28G : Word := qGoal &&& q28M
abbrev q28W : List Word := projectDAGStock q28M qBase [0, 1, 6]
def q28F : Bound := (q28M, q28W, 4, q28G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28Bin : BinLower q28M q28W q28G 4 := dagShiftLowerBin (width := 256) [qS5, qS7, qS14, qS15] q8Bin (by decide +kernel)
def q29M : Word := 0x50500005050
abbrev q29G : Word := qGoal &&& q29M
abbrev q29W : List Word := projectDAGStock q29M qBase [1, 2, 3]
def q29F : Bound := (q29M, q29W, 4, q29G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29Bin : BinLower q29M q29W q29G 4 := dagShiftLowerBin (width := 256) [qS5, qS26, qS8, qS17] q8Bin (by decide +kernel)
def q30M : Word := 0x5050000000000005050
abbrev q30G : Word := qGoal &&& q30M
abbrev q30W : List Word := projectDAGStock q30M qBase [1, 2, 3]
def q30F : Bound := (q30M, q30W, 4, q30G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30Bin : BinLower q30M q30W q30G 4 := dagShiftLowerBin (width := 256) [qS9, qS26, qS8, qS17] q8Bin (by decide +kernel)
def q31M : Word := 0x3000300300030
abbrev q31G : Word := qGoal &&& q31M
abbrev q31W : List Word := projectDAGStock q31M qBase [0, 2, 4]
def q31F : Bound := (q31M, q31W, 4, q31G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q31Bin : BinLower q31M q31W q31G 4 := dagShiftLowerBin (width := 256) [qS5] q8Bin (by decide +kernel)
def q32M : Word := 0x50a0000050a
abbrev q32G : Word := qGoal &&& q32M
abbrev q32W : List Word := projectDAGStock q32M qBase [0, 1, 5]
def q32F : Bound := (q32M, q32W, 4, q32G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q32Bin : BinLower q32M q32W q32G 4 := dagShiftLowerBin (width := 256) [qS0, qS6, qS7, qS13] q8Bin (by decide +kernel)
def q33M : Word := 0x100000001000001000000010000000001000000010000010000000100
abbrev q33G : Word := qGoal &&& q33M
abbrev q33W : List Word := projectDAGStock q33M qBase [3, 5, 7]
def q33F : Bound := (q33M, q33W, 4, q33G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q33Bin : BinLower q33M q33W q33G 4 := dagShiftLowerBin (width := 256) [qS9, qS27, qS11, qS18, qS20, qS21] q8Bin (by decide +kernel)
def q34M : Word := 0xa0a00005050
abbrev q34G : Word := qGoal &&& q34M
abbrev q34W : List Word := projectDAGStock q34M qBase [0, 1, 3]
def q34F : Bound := (q34M, q34W, 4, q34G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q34Bin : BinLower q34M q34W q34G 4 := dagShiftLowerBin (width := 256) [qS25, qS5, qS7, qS17] q8Bin (by decide +kernel)
def q35M : Word := 0x3000300c000c0
abbrev q35G : Word := qGoal &&& q35M
abbrev q35W : List Word := projectDAGStock q35M qBase [0, 1, 4]
def q35F : Bound := (q35M, q35W, 4, q35G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35Bin : BinLower q35M q35W q35G 4 := dagShiftLowerBin (width := 256) [qS25, qS5, qS7] q8Bin (by decide +kernel)
def q36M : Word := 0x3000330003000
abbrev q36G : Word := qGoal &&& q36M
abbrev q36W : List Word := projectDAGStock q36M qBase [0, 2, 4]
def q36F : Bound := (q36M, q36W, 4, q36G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q36Bin : BinLower q36M q36W q36G 4 := dagShiftLowerBin (width := 256) [qS0, qS5] q8Bin (by decide +kernel)
def q37M : Word := 0x330000000000cc
abbrev q37G : Word := qGoal &&& q37M
abbrev q37W : List Word := projectDAGStock q37M qBase [0, 1, 2]
def q37F : Bound := (q37M, q37W, 4, q37G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q37Bin : BinLower q37M q37W q37G 4 := dagShiftLowerBin (width := 256) [qS1, qS5, qS28, qS11, qS12, qS17] q8Bin (by decide +kernel)
def q38M : Word := 0x330000000000000000000000cc
abbrev q38G : Word := qGoal &&& q38M
abbrev q38W : List Word := projectDAGStock q38M qBase [0, 1, 2]
def q38F : Bound := (q38M, q38W, 4, q38G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q38Bin : BinLower q38M q38W q38G 4 := dagShiftLowerBin (width := 256) [qS5, qS9, qS28, qS11, qS12, qS17] q8Bin (by decide +kernel)
def q39M : Word := 0x505000000005050
abbrev q39G : Word := qGoal &&& q39M
abbrev q39W : List Word := projectDAGStock q39M qBase [1, 2, 3]
def q39F : Bound := (q39M, q39W, 4, q39G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q39Bin : BinLower q39M q39W q39G 4 := dagShiftLowerBin (width := 256) [qS1, qS5, qS26, qS8, qS17] q8Bin (by decide +kernel)
def q40M : Word := 0x3300330000000000330033
abbrev q40G : Word := qGoal &&& q40M
abbrev q40W : List Word := projectDAGStock q40M qBase [0, 2, 4, 6]
def q40F : Bound := (q40M, q40W, 7, q40G)
def q40E := unpackWitnesses q40W [33344, 297024, 565312, 827408]
abbrev q40N : List Word := normStock q40M q40W
def q40C : List Bound := [q8F, q10F, q13F, q15F]
def q40S : DagSample := (0x80442014020500805201040205201100844009040211201402050, 12)
def q40L : DagLinkList := dagExtractLinks 0x8e11c2384708e11c2384708e11c230c608c114620c408630c210c1182104200bf17c2f81e8bd0782ec5d0b91720e05c03715f09e0fc1781f01e00b001 0xaa10154202ac4052030a11013218284404a860a31013816264404a8609a1012c182403c4609881104ea18a24293484260104a018a10292004283104e4191f43e348645c10470109e0191202277108e4211b44e348844c0c46810990190e02263104bc209243218844580f880191502e12044531089c1892442168444413880210f02e0e0443a1086c190c442168642813848210803e0e0641a0cc2a1984423060660808c08098000f 11 4 12 6 1
def q40D : Forest := fun i => decodeNode 6 18 0x3101d0186f101302c46100d830300f0a04c210a470291f104643e180646c4216108544e151085019171044841100f8402e1310838310d108304e0c108302e0e1082832091082432081382042080f820320a0cc14330508c10330408c10130403c0 i
def q40T := dagTraceTagsBin q40M 12 (dagTagBases q40N 0x63388f1f8f44 0xfb3cef3fef5d 12) 6 q40D
def q40St := dagTraceBin q40M q40N 6 q40D
def q40Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q40A : DagMovesOK q40M q40G 256 q40Mv := dagMovesOfCheck (by decide +kernel)
def q40NB : Nat → List Bound := dagNodeBounds q40C.toArray 0x1f27c1e2781d2709c0701c0701b26c1b068992641896217a5a9685a15a5293a4e1314c122449023c8f03a4e8384c4290841904409004 0x98449de213139c8d9b4e8dc99cd8e4e4 10 3 2
def q40Ck := dagCheckNodeV4 q40M q40G q40NB 43 q40St q40Mv q40L q40S q40T
def q40RA (token : Nat) : Bool :=
  let s := rootState q40N 6 token
  !dagAllowedRootBin q40M q40E s.2.1 || dagLocalBin q40M q40G (dagKnownClosesBin q40G q40C) s ||
  dagRefBin q40M 43 q40St q40Mv (fun p tok => dagFindLink (q40L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q40RB0 : treeBlock 0 16 q40RA = true := by decide +kernel
theorem q40R : dagCheckRootsBin q40M q40G (dagKnownClosesBin q40G q40C) q40E (dagRefBin q40M 43 q40St q40Mv (fun p tok => dagFindLink (q40L p) tok) 0) q40N 6 = true := q40RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q40B0 : treeBlock 0 16 q40Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q40B16 : treeBlock 16 16 q40Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q40B32 : treeBlock 32 11 q40Ck = true := by decide +kernel
theorem q40Bk : treeBlock 0 43 q40Ck = true := (@treeBlock_merge 0 32 11 q40Ck (@treeBlock_merge 0 16 16 q40Ck q40B0 q40B16) q40B32)
theorem q40K : KnownBin q40C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q15Bin) q13Bin) q10Bin) q8Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q40Bin : BinLower q40M q40W q40G 7 := by
  apply lowerDagV4 _ _ _ _ q40A _ _ _ q40K _ (fun _ b hb => dagNodeBounds_mem b hb) q40R q40Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q40C.all (fun b => q40M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q41M : Word := 0xf0f0000f0f0
abbrev q41G : Word := qGoal &&& q41M
abbrev q41W : List Word := projectDAGStock q41M qBase [0, 1, 2, 3]
def q41F : Bound := (q41M, q41W, 6, q41G)
def q41E := unpackWitnesses q41W [6668, 280097, 544780, 807457]
abbrev q41N : List Word := normStock q41M q41W
def q41C : List Bound := [q2F, q29F, q3F]
def q41S : DagSample := (0x20884207020a0420d1088c0c0703014422906034180502014180e100880c22030384205100a01828, 18)
def q41L : DagLinkList := dagExtractLinks 0xa8a8a8a199989189886c6152493a0e01 0x702c7030683c6830643e5c324c2e442260405c40502c48404440383c34232831202f1823101f0813000f 8 3 11 4 1
def q41D : Forest := fun i => decodeNode 4 15 0xc2c184040588080b10201c402078508c418882f1046207c409880f0 i
def q41T := dagTraceTagsBin q41M 18 (dagTagBases q41N 0xa01eccf87ce6d15bcc 0xa6fefe7e7ff2fa9bd9 18) 5 q41D
def q41St := dagTraceBin q41M q41N 5 q41D
def q41Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41A : DagMovesOK q41M q41G 256 q41Mv := dagMovesOfCheck (by decide +kernel)
def q41NB : Nat → List Bound := dagNodeBounds q41C.toArray 0x2cb2cb2cb2cb2995e652343 0x509a1 6 2 2
def q41Ck := dagCheckNodeV4 q41M q41G q41NB 15 q41St q41Mv q41L q41S q41T
def q41RA (token : Nat) : Bool :=
  let s := rootState q41N 5 token
  !dagAllowedRootBin q41M q41E s.2.1 || dagLocalBin q41M q41G (dagKnownClosesBin q41G q41C) s ||
  dagRefBin q41M 15 q41St q41Mv (fun p tok => dagFindLink (q41L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41RB0 : treeBlock 0 16 q41RA = true := by decide +kernel
theorem q41R : dagCheckRootsBin q41M q41G (dagKnownClosesBin q41G q41C) q41E (dagRefBin q41M 15 q41St q41Mv (fun p tok => dagFindLink (q41L p) tok) 0) q41N 5 = true := q41RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B0 : treeBlock 0 15 q41Ck = true := by decide +kernel
theorem q41Bk : treeBlock 0 15 q41Ck = true := q41B0
theorem q41K : KnownBin q41C := (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q3Bin) q29Bin) q2Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41Bin : BinLower q41M q41W q41G 6 := by
  apply lowerDagV4 _ _ _ _ q41A _ _ _ q41K _ (fun _ b hb => dagNodeBounds_mem b hb) q41R q41Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q41C.all (fun b => q41M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q42M : Word := 0x33cc33cc
abbrev q42G : Word := qGoal &&& q42M
abbrev q42W : List Word := projectDAGStock q42M qBase [0, 1, 2, 4]
def q42E := unpackWitnesses q42W [12824, 271384, 538648, 800780]
abbrev q42N : List Word := normStock q42M q42W
def q42C : List Bound := [q1F]
def q42S : DagSample := (0xc070402406130c06430090181c301c010480609060703012, 11)
def q42L : DagLinkList := dagExtractLinks 0x9 0xf 2 1 4 1 1
def q42D : Forest := fun i => decodeNode 1 5 0x1e i
def q42T := dagTraceTagsBin q42M 11 (dagTagBases q42N 0x36f3694e64 0xdb6ff69672e 11) 4 q42D
def q42St := dagTraceBin q42M q42N 4 q42D
def q42Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q42A : DagMovesOK q42M q42G 256 q42Mv := dagMovesOfCheck (by decide +kernel)
def q42NB : Nat → List Bound := dagNodeBounds q42C.toArray 0x1 0x0 2 1 1
def q42Ck := dagCheckNodeV4 q42M q42G q42NB 1 q42St q42Mv q42L q42S q42T
def q42RA (token : Nat) : Bool :=
  let s := rootState q42N 4 token
  !dagAllowedRootBin q42M q42E s.2.1 || dagLocalBin q42M q42G (dagKnownClosesBin q42G q42C) s ||
  dagRefBin q42M 1 q42St q42Mv (fun p tok => dagFindLink (q42L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q42RB0 : treeBlock 0 16 q42RA = true := by decide +kernel
theorem q42R : dagCheckRootsBin q42M q42G (dagKnownClosesBin q42G q42C) q42E (dagRefBin q42M 1 q42St q42Mv (fun p tok => dagFindLink (q42L p) tok) 0) q42N 4 = true := q42RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q42B0 : treeBlock 0 1 q42Ck = true := by decide +kernel
theorem q42Bk : treeBlock 0 1 q42Ck = true := q42B0
theorem q42K : KnownBin q42C := (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q1Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q42Bin : BinLower q42M q42W q42G 5 := by
  apply lowerDagV4 _ _ _ _ q42A _ _ _ q42K _ (fun _ b hb => dagNodeBounds_mem b hb) q42R q42Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q42C.all (fun b => q42M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q43M : Word := 0x5050000050500000000000000000000050500000505
abbrev q43G : Word := qGoal &&& q43M
abbrev q43W : List Word := projectDAGStock q43M qBase [1, 3, 5, 7]
def q43F : Bound := (q43M, q43W, 7, q43G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q43Bin : BinLower q43M q43W q43G 7 := dagShiftLowerBin (width := 256) [qS8, qS12, qS13, qS21] q40Bin (by decide +kernel)
def q44M : Word := 0x50500000505000000000000000000000050500000505
abbrev q44G : Word := qGoal &&& q44M
abbrev q44W : List Word := projectDAGStock q44M qBase [1, 2, 3, 5]
def q44F : Bound := (q44M, q44W, 7, q44G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q44Bin : BinLower q44M q44W q44G 7 := dagShiftLowerBin (width := 256) [qS29, qS8, qS17, qS15] q40Bin (by decide +kernel)
def q45M : Word := 0x330033000000000000000000330033
abbrev q45G : Word := qGoal &&& q45M
abbrev q45W : List Word := projectDAGStock q45M qBase [0, 2, 4, 5]
def q45F : Bound := (q45M, q45W, 7, q45G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q45Bin : BinLower q45M q45W q45G 7 := dagShiftLowerBin (width := 256) [qS9, qS15] q40Bin (by decide +kernel)
def q46M : Word := 0xc3c3000000000000c3c3
abbrev q46G : Word := qGoal &&& q46M
abbrev q46W : List Word := projectDAGStock q46M qBase [0, 1, 3, 6]
def q46F : Bound := (q46M, q46W, 7, q46G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46Bin : BinLower q46M q46W q46G 7 := dagShiftLowerBin (width := 256) [qS25, qS7, qS17] q40Bin (by decide +kernel)
def q47M : Word := 0xa0a0000050500000a0a00000505
abbrev q47G : Word := qGoal &&& q47M
abbrev q47W : List Word := projectDAGStock q47M qBase [0, 1, 3, 6]
def q47F : Bound := (q47M, q47W, 7, q47G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q47Bin : BinLower q47M q47W q47G 7 := dagShiftLowerBin (width := 256) [qS5, qS7, qS17] q40Bin (by decide +kernel)
def q48M : Word := 0x3030000000000000303000000000000003030000000000000303
abbrev q48G : Word := qGoal &&& q48M
abbrev q48W : List Word := projectDAGStock q48M qBase [0, 2, 3, 6]
def q48F : Bound := (q48M, q48W, 7, q48G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q48Bin : BinLower q48M q48W q48G 7 := dagShiftLowerBin (width := 256) [qS29, qS17] q40Bin (by decide +kernel)
def q49M : Word := 0x5050000000000000505000000000000005050000000000000505
abbrev q49G : Word := qGoal &&& q49M
abbrev q49W : List Word := projectDAGStock q49M qBase [1, 2, 3, 6]
def q49F : Bound := (q49M, q49W, 7, q49G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q49Bin : BinLower q49M q49W q49G 7 := dagShiftLowerBin (width := 256) [qS29, qS8, qS17] q40Bin (by decide +kernel)
def q50M : Word := 0xa000a00050005000a000a00050005
abbrev q50G : Word := qGoal &&& q50M
abbrev q50W : List Word := projectDAGStock q50M qBase [0, 1, 4, 6]
def q50F : Bound := (q50M, q50W, 7, q50G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50Bin : BinLower q50M q50W q50G 7 := dagShiftLowerBin (width := 256) [qS5, qS7] q40Bin (by decide +kernel)
def q51M : Word := 0x330000000000330033000000000033
abbrev q51G : Word := qGoal &&& q51M
abbrev q51W : List Word := projectDAGStock q51M qBase [0, 2, 4, 6]
def q51F : Bound := (q51M, q51W, 7, q51G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q51Bin : BinLower q51M q51W q51G 7 := dagShiftLowerBin (width := 256) [qS5] q40Bin (by decide +kernel)
def q52M : Word := 0x300030000000000030003000000000000300030000000000030003
abbrev q52G : Word := qGoal &&& q52M
abbrev q52W : List Word := projectDAGStock q52M qBase [0, 2, 4, 6]
def q52F : Bound := (q52M, q52W, 7, q52G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q52Bin : BinLower q52M q52W q52G 7 := dagShiftLowerBin (width := 256) [qS29] q40Bin (by decide +kernel)
def q53M : Word := 0x500550050000000050055005
abbrev q53G : Word := qGoal &&& q53M
abbrev q53W : List Word := projectDAGStock q53M qBase [1, 2, 4, 6]
def q53F : Bound := (q53M, q53W, 7, q53G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q53Bin : BinLower q53M q53W q53G 7 := dagShiftLowerBin (width := 256) [qS0, qS8] q40Bin (by decide +kernel)
def q54M : Word := 0x500050000000000050005000000000000500050000000000050005
abbrev q54G : Word := qGoal &&& q54M
abbrev q54W : List Word := projectDAGStock q54M qBase [1, 2, 4, 6]
def q54F : Bound := (q54M, q54W, 7, q54G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q54Bin : BinLower q54M q54W q54G 7 := dagShiftLowerBin (width := 256) [qS29, qS8] q40Bin (by decide +kernel)
def q55M : Word := 0x3030000000003030303000000000303
abbrev q55G : Word := qGoal &&& q55M
abbrev q55W : List Word := projectDAGStock q55M qBase [0, 3, 4, 6]
def q55F : Bound := (q55M, q55W, 7, q55G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q55Bin : BinLower q55M q55W q55G 7 := dagShiftLowerBin (width := 256) [qS5, qS12] q40Bin (by decide +kernel)
def q56M : Word := 0x5050000000005050505000000000505
abbrev q56G : Word := qGoal &&& q56M
abbrev q56W : List Word := projectDAGStock q56M qBase [1, 3, 4, 6]
def q56F : Bound := (q56M, q56W, 7, q56G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q56Bin : BinLower q56M q56W q56G 7 := dagShiftLowerBin (width := 256) [qS5, qS8, qS12] q40Bin (by decide +kernel)
def q57M : Word := 0xc3c30000000000000000000000000000c3c3
abbrev q57G : Word := qGoal &&& q57M
abbrev q57W : List Word := projectDAGStock q57M qBase [0, 1, 3, 7]
def q57F : Bound := (q57M, q57W, 7, q57G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q57Bin : BinLower q57M q57W q57G 7 := dagShiftLowerBin (width := 256) [qS25, qS7, qS17, qS21] q40Bin (by decide +kernel)
def q58M : Word := 0xa000a000500050000000000000000000a000a00050005
abbrev q58G : Word := qGoal &&& q58M
abbrev q58W : List Word := projectDAGStock q58M qBase [0, 1, 4, 7]
def q58F : Bound := (q58M, q58W, 7, q58G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58Bin : BinLower q58M q58W q58G 7 := dagShiftLowerBin (width := 256) [qS5, qS7, qS21] q40Bin (by decide +kernel)
def q59M : Word := 0x5005500500000000000000000000000050055005
abbrev q59G : Word := qGoal &&& q59M
abbrev q59W : List Word := projectDAGStock q59M qBase [1, 2, 4, 7]
def q59F : Bound := (q59M, q59W, 7, q59G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q59Bin : BinLower q59M q59W q59G 7 := dagShiftLowerBin (width := 256) [qS0, qS8, qS21] q40Bin (by decide +kernel)
def q60M : Word := 0x30300000000030300000000000000000303000000000303
abbrev q60G : Word := qGoal &&& q60M
abbrev q60W : List Word := projectDAGStock q60M qBase [0, 3, 4, 7]
def q60F : Bound := (q60M, q60W, 7, q60G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q60Bin : BinLower q60M q60W q60G 7 := dagShiftLowerBin (width := 256) [qS5, qS12, qS21] q40Bin (by decide +kernel)
def q61M : Word := 0x30300000000000000000000030300000303000000000000000000000303
abbrev q61G : Word := qGoal &&& q61M
abbrev q61W : List Word := projectDAGStock q61M qBase [0, 3, 5, 7]
def q61F : Bound := (q61M, q61W, 7, q61G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q61Bin : BinLower q61M q61W q61G 7 := dagShiftLowerBin (width := 256) [qS9, qS12, qS13, qS21] q40Bin (by decide +kernel)
def q62M : Word := 0x3333cccc
abbrev q62G : Word := qGoal &&& q62M
abbrev q62W : List Word := projectDAGStock q62M qBase [0, 1, 2, 3]
def q62F : Bound := (q62M, q62W, 6, q62G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q62Bin : BinLower q62M q62W q62G 6 := dagShiftLowerBin (width := 256) [qS1, qS27, qS11, qS12, qS30] q41Bin (by decide +kernel)
def q63M : Word := 0xf000f00f000f0
abbrev q63G : Word := qGoal &&& q63M
abbrev q63W : List Word := projectDAGStock q63M qBase [0, 1, 2, 4]
def q63F : Bound := (q63M, q63W, 6, q63G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63Bin : BinLower q63M q63W q63G 6 := dagShiftLowerBin (width := 256) [qS5, qS26, qS8, qS17, qS30] q41Bin (by decide +kernel)
def q64M : Word := 0x33003300cc00cc
abbrev q64G : Word := qGoal &&& q64M
abbrev q64W : List Word := projectDAGStock q64M qBase [0, 1, 2, 4]
def q64F : Bound := (q64M, q64W, 5, q64G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64Bin : BinLower q64M q64W q64G 5 := dagShiftLowerBin (width := 256) [qS5, qS10, qS31] q42Bin (by decide +kernel)
def q65M : Word := 0x55aa55aa
abbrev q65G : Word := qGoal &&& q65M
abbrev q65W : List Word := projectDAGStock q65M qBase [0, 1, 2, 4]
def q65F : Bound := (q65M, q65W, 6, q65G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65Bin : BinLower q65M q65W q65G 6 := dagShiftLowerBin (width := 256) [qS0, qS6, qS8, qS7, qS17, qS30] q41Bin (by decide +kernel)
def q66M : Word := 0x33003333003300
abbrev q66G : Word := qGoal &&& q66M
abbrev q66W : List Word := projectDAGStock q66M qBase [0, 2, 3, 4]
def q66F : Bound := (q66M, q66W, 5, q66G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q66Bin : BinLower q66M q66W q66G 5 := dagShiftLowerBin (width := 256) [qS5, qS32, qS11, qS16, qS31] q42Bin (by decide +kernel)
def q67M : Word := 0x303030330303030
abbrev q67G : Word := qGoal &&& q67M
abbrev q67W : List Word := projectDAGStock q67M qBase [0, 2, 3, 4]
def q67F : Bound := (q67M, q67W, 6, q67G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67Bin : BinLower q67M q67W q67G 6 := dagShiftLowerBin (width := 256) [qS5, qS26, qS27, qS11, qS17, qS30] q41Bin (by decide +kernel)
def q68M : Word := 0x505050550505050
abbrev q68G : Word := qGoal &&& q68M
abbrev q68W : List Word := projectDAGStock q68M qBase [1, 2, 3, 4]
def q68F : Bound := (q68M, q68W, 6, q68G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q68Bin : BinLower q68M q68W q68G 6 := dagShiftLowerBin (width := 256) [qS5, qS33, qS30] q41Bin (by decide +kernel)
def q69M : Word := 0x55aa000055aa
abbrev q69G : Word := qGoal &&& q69M
abbrev q69W : List Word := projectDAGStock q69M qBase [0, 1, 2, 5]
def q69F : Bound := (q69M, q69W, 6, q69G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q69Bin : BinLower q69M q69W q69G 6 := dagShiftLowerBin (width := 256) [qS0, qS10, qS19, qS13, qS30] q41Bin (by decide +kernel)
def q70M : Word := 0x55000000550000000000000000000000aa000000aa
abbrev q70G : Word := qGoal &&& q70M
abbrev q70W : List Word := projectDAGStock q70M qBase [0, 1, 2, 5]
def q70F : Bound := (q70M, q70W, 6, q70G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q70Bin : BinLower q70M q70W q70G 6 := dagShiftLowerBin (width := 256) [qS29, qS10, qS19, qS13, qS30] q41Bin (by decide +kernel)
def q71M : Word := 0x3030c0c03030c0c
abbrev q71G : Word := qGoal &&& q71M
abbrev q71W : List Word := projectDAGStock q71M qBase [0, 1, 3, 5]
def q71F : Bound := (q71M, q71W, 6, q71G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q71Bin : BinLower q71M q71W q71G 6 := dagShiftLowerBin (width := 256) [qS1, qS28, qS11, qS12, qS19, qS13, qS30] q41Bin (by decide +kernel)
def q72M : Word := 0x5a5a00005a5a
abbrev q72G : Word := qGoal &&& q72M
abbrev q72W : List Word := projectDAGStock q72M qBase [0, 1, 3, 5]
def q72F : Bound := (q72M, q72W, 5, q72G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q72Bin : BinLower q72M q72W q72G 5 := dagShiftLowerBin (width := 256) [qS25, qS6, qS27, qS11, qS12, qS13, qS31] q42Bin (by decide +kernel)
def q73M : Word := 0x5050a0a05050a0a
abbrev q73G : Word := qGoal &&& q73M
abbrev q73W : List Word := projectDAGStock q73M qBase [0, 1, 3, 5]
def q73F : Bound := (q73M, q73W, 5, q73G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q73Bin : BinLower q73M q73W q73G 5 := dagShiftLowerBin (width := 256) [qS1, qS8, qS18, qS19, qS13, qS31] q42Bin (by decide +kernel)
def q74M : Word := 0x505505005055050
abbrev q74G : Word := qGoal &&& q74M
abbrev q74W : List Word := projectDAGStock q74M qBase [1, 2, 3, 5]
def q74F : Bound := (q74M, q74W, 5, q74G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q74Bin : BinLower q74M q74W q74G 5 := dagShiftLowerBin (width := 256) [qS1, qS8, qS7, qS12, qS13, qS31] q42Bin (by decide +kernel)
def q75M : Word := 0x505000005050000505000005050
abbrev q75G : Word := qGoal &&& q75M
abbrev q75W : List Word := projectDAGStock q75M qBase [1, 2, 3, 5]
def q75F : Bound := (q75M, q75W, 6, q75G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q75Bin : BinLower q75M q75W q75G 6 := dagShiftLowerBin (width := 256) [qS9, qS34, qS13, qS30] q41Bin (by decide +kernel)
def q76M : Word := 0x1111444411114444
abbrev q76G : Word := qGoal &&& q76M
abbrev q76W : List Word := projectDAGStock q76M qBase [1, 2, 3, 5]
def q76F : Bound := (q76M, q76W, 6, q76G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q76Bin : BinLower q76M q76W q76G 6 := dagShiftLowerBin (width := 256) [qS1, qS28, qS10, qS11, qS12, qS19, qS13, qS30] q41Bin (by decide +kernel)
def q77M : Word := 0x50a050a050a050a
abbrev q77G : Word := qGoal &&& q77M
abbrev q77W : List Word := projectDAGStock q77M qBase [0, 1, 4, 5]
def q77F : Bound := (q77M, q77W, 6, q77G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q77Bin : BinLower q77M q77W q77G 6 := dagShiftLowerBin (width := 256) [qS0, qS33, qS16, qS19, qS30] q41Bin (by decide +kernel)
def q78M : Word := 0x33003300000000000000000033003300000000
abbrev q78G : Word := qGoal &&& q78M
abbrev q78W : List Word := projectDAGStock q78M qBase [0, 2, 4, 5]
def q78F : Bound := (q78M, q78W, 6, q78G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q78Bin : BinLower q78M q78W q78G 6 := dagShiftLowerBin (width := 256) [qS29, qS10, qS7, qS18, qS17, qS13, qS30] q41Bin (by decide +kernel)
def q79M : Word := 0x1122112211221122
abbrev q79G : Word := qGoal &&& q79M
abbrev q79W : List Word := projectDAGStock q79M qBase [0, 2, 4, 5]
def q79F : Bound := (q79M, q79W, 6, q79G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q79Bin : BinLower q79M q79W q79G 6 := dagShiftLowerBin (width := 256) [qS0, qS6, qS34, qS7, qS18, qS17, qS13, qS30] q41Bin (by decide +kernel)
def q80M : Word := 0x11110000111100000000000000001111000011110000
abbrev q80G : Word := qGoal &&& q80M
abbrev q80W : List Word := projectDAGStock q80M qBase [2, 3, 4, 5]
def q80F : Bound := (q80M, q80W, 6, q80G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q80Bin : BinLower q80M q80W q80G 6 := dagShiftLowerBin (width := 256) [qS29, qS10, qS11, qS16, qS19, qS30] q41Bin (by decide +kernel)
def q81M : Word := 0xf000000f00000000f000000f0
abbrev q81G : Word := qGoal &&& q81M
abbrev q81W : List Word := projectDAGStock q81M qBase [0, 1, 2, 6]
def q81F : Bound := (q81M, q81W, 6, q81G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q81Bin : BinLower q81M q81W q81G 6 := dagShiftLowerBin (width := 256) [qS5, qS26, qS8, qS35, qS14, qS15, qS30] q41Bin (by decide +kernel)
def q82M : Word := 0x33000000cc00000033000000cc
abbrev q82G : Word := qGoal &&& q82M
abbrev q82W : List Word := projectDAGStock q82M qBase [0, 1, 2, 6]
def q82F : Bound := (q82M, q82W, 5, q82G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q82Bin : BinLower q82M q82W q82G 5 := dagShiftLowerBin (width := 256) [qS5, qS10, qS14, qS15, qS31] q42Bin (by decide +kernel)
def q83M : Word := 0x55000000000000005500000000000000aa00000000000000aa
abbrev q83G : Word := qGoal &&& q83M
abbrev q83W : List Word := projectDAGStock q83M qBase [0, 1, 2, 6]
def q83F : Bound := (q83M, q83W, 6, q83G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83Bin : BinLower q83M q83W q83G 6 := dagShiftLowerBin (width := 256) [qS29, qS6, qS8, qS7, qS35, qS14, qS15, qS30] q41Bin (by decide +kernel)
def q84M : Word := 0x33000033000000003300003300
abbrev q84G : Word := qGoal &&& q84M
abbrev q84W : List Word := projectDAGStock q84M qBase [0, 2, 3, 6]
def q84F : Bound := (q84M, q84W, 6, q84G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84Bin : BinLower q84M q84W q84G 6 := dagShiftLowerBin (width := 256) [qS5, qS32, qS10, qS7, qS12, qS35, qS14, qS15, qS30] q41Bin (by decide +kernel)
def q85M : Word := 0x30003003000300003000300300030
abbrev q85G : Word := qGoal &&& q85M
abbrev q85W : List Word := projectDAGStock q85M qBase [0, 2, 4, 6]
def q85F : Bound := (q85M, q85W, 7, q85G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q85Bin : BinLower q85M q85W q85G 7 := dagShiftLowerBin (width := 256) [qS5] q40Bin (by decide +kernel)
def q86M : Word := 0x110011004400440011001100440044
abbrev q86G : Word := qGoal &&& q86M
abbrev q86W : List Word := projectDAGStock q86M qBase [1, 2, 4, 6]
def q86F : Bound := (q86M, q86W, 6, q86G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q86Bin : BinLower q86M q86W q86G 6 := dagShiftLowerBin (width := 256) [qS5, qS28, qS10, qS36, qS16, qS35, qS15, qS30] q41Bin (by decide +kernel)
def q87M : Word := 0x1111000000000000111100000000111100000000000011110000
abbrev q87G : Word := qGoal &&& q87M
abbrev q87W : List Word := projectDAGStock q87M qBase [2, 3, 4, 6]
def q87F : Bound := (q87M, q87W, 6, q87G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q87Bin : BinLower q87M q87W q87G 6 := dagShiftLowerBin (width := 256) [qS29, qS37, qS27, qS7, qS16, qS35, qS14, qS15, qS30] q41Bin (by decide +kernel)
def q88M : Word := 0x1100000011000000110000001100000022000000220000002200000022
abbrev q88G : Word := qGoal &&& q88M
abbrev q88W : List Word := projectDAGStock q88M qBase [0, 2, 5, 6]
def q88F : Bound := (q88M, q88W, 6, q88G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q88Bin : BinLower q88M q88W q88G 6 := dagShiftLowerBin (width := 256) [qS29, qS6, qS34, qS7, qS18, qS35, qS13, qS15, qS30] q41Bin (by decide +kernel)
def q89M : Word := 0x1100000011000000110000001100110000001100000011000000110000
abbrev q89G : Word := qGoal &&& q89M
abbrev q89W : List Word := projectDAGStock q89M qBase [2, 4, 5, 6]
def q89F : Bound := (q89M, q89W, 6, q89G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q89Bin : BinLower q89M q89W q89G 6 := dagShiftLowerBin (width := 256) [qS29, qS37, qS34, qS7, qS16, qS35, qS13, qS30] q41Bin (by decide +kernel)
def q90M : Word := 0x10100000101000001010000010101010000010100000101000001010000
abbrev q90G : Word := qGoal &&& q90M
abbrev q90W : List Word := projectDAGStock q90M qBase [3, 4, 5, 6]
def q90F : Bound := (q90M, q90W, 6, q90G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q90Bin : BinLower q90M q90W q90G 6 := dagShiftLowerBin (width := 256) [qS29, qS38, qS11, qS16, qS19, qS14, qS30] q41Bin (by decide +kernel)
def q91M : Word := 0x110011000000001100110000000000001100110000000011001100
abbrev q91G : Word := qGoal &&& q91M
abbrev q91W : List Word := projectDAGStock q91M qBase [2, 3, 4, 7]
def q91F : Bound := (q91M, q91W, 6, q91G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q91Bin : BinLower q91M q91W q91G 6 := dagShiftLowerBin (width := 256) [qS9, qS39, qS7, qS12, qS17, qS20, qS24, qS21, qS30] q41Bin (by decide +kernel)
def q92M : Word := 0x500500005005000000000000000000005005000050050
abbrev q92G : Word := qGoal &&& q92M
abbrev q92W : List Word := projectDAGStock q92M qBase [1, 2, 5, 7]
def q92F : Bound := (q92M, q92W, 6, q92G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92Bin : BinLower q92M q92W q92G 6 := dagShiftLowerBin (width := 256) [qS1, qS34, qS40, qS13, qS24, qS21, qS30] q41Bin (by decide +kernel)
def q93M : Word := 0x1100000011000011000000110000000011000000110000110000001100
abbrev q93G : Word := qGoal &&& q93M
abbrev q93W : List Word := projectDAGStock q93M qBase [2, 3, 5, 7]
def q93F : Bound := (q93M, q93W, 6, q93G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93Bin : BinLower q93M q93W q93G 6 := dagShiftLowerBin (width := 256) [qS9, qS32, qS10, qS41, qS12, qS40, qS20, qS21, qS30] q41Bin (by decide +kernel)
def q94M : Word := 0xc3c300000000c3c3
abbrev q94G : Word := qGoal &&& q94M
abbrev q94W : List Word := projectDAGStock q94M qBase [0, 1, 3, 4]
def q94F : Bound := (q94M, q94W, 7, q94G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94Bin : BinLower q94M q94W q94G 7 := dagShiftLowerBin (width := 256) [qS25, qS5, qS7, qS19, qS13, qS15] q40Bin (by decide +kernel)
def q95M : Word := 0x30003300030000003000330003000
abbrev q95G : Word := qGoal &&& q95M
abbrev q95W : List Word := projectDAGStock q95M qBase [0, 2, 4, 6]
def q95F : Bound := (q95M, q95W, 7, q95G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q95Bin : BinLower q95M q95W q95G 7 := dagShiftLowerBin (width := 256) [qS0, qS5] q40Bin (by decide +kernel)
def q96M : Word := 0xf0f0f0ff0f0f0f0
abbrev q96G : Word := qGoal &&& q96M
abbrev q96W : List Word := projectDAGStock q96M qBase [0, 1, 2, 3, 4]
def q96F : Bound := (q96M, q96W, 9, q96G)
def q96E := unpackWitnesses q96W [25136, 287792, 534576, 815152, 1073697]
abbrev q96N : List Word := normStock q96M q96W
def q96C : List Bound := [q41F, q63F, q29F, q31F, q7F, q3F, q68F, q2F, q36F, q4F, q39F, q67F, q34F, q35F]
def q96S : DagSample := (0x400e180880831100e0422802070402a180a00c2a02088182a1081c18380308c6015108544005180700815020a0420d030c840141088c0c0703014422906034180503058603203050181c180e01814020146031060384022030880c0e100a01828020504205108c46014, 47)
def q96L : DagLinkList := dagExtractLinks 0x19a8335066a0cd419a8335066a0cd419a8335066a0cd419a8335066a0cd419a8335066a0cd419a07330e660ccc199833306660ccc199833306622cbc5968b2b16541ca4394072806500ca0194032806500ca0194032806500ca0194032806500ca0194032806500ca0194032806500c947910f2206440c8819103210e401c80190031f0e3c1c7818f031e063a1c7038d0b18162c2c5438a8315062a0c50389871306260c4c1888b100e1e1c3c187830f06164c2838313050e024c0417e92fc0df80bec37d06fa05f40be817c86f80dee1bd837a86f125da4bb417492e80dd00b9c37382e705cc1b9817302e225c21b8036f86dd15ba0b7036d86da0db40b6436c06d425a42b4056802ce15982b285640ac6158a1b1035e9eba1d6e3ad835a86b40d661ab0f548ea61d482a8c3508a9f153c1a7814f029e053c0a7054e029a15321a6034b0a94151c6a34346068b0d122a2414406870d064a0453f8a7d14f629e833c86780cec29d0539867304e609cc139067204e409c433882700cde19bc137066e04da19b4136066b0cd419a813296602cb65958b2a0a511c9e293072396422c8408f0d1e023254548890d0abe1314168820704020043eca7b90f511ea03c8678c2ef15d833a4671d6dfa1b7436076b08d1299e232c86314c3198032eab5b50b2a16122aea5582aa85502a9844f5e9c91298246646d0863d0c020c641807f20fb19dcd3a886dbcdb01aa6354065a8c9118282f865e84b73150f265e43c868f897d0bba07fc0170001 0x24a43ce4803c64804c24a01c64804ce4801c64803c24602c64803c24802c24804c24603424604ca420351e402124201524003d644029244019244840244c40242850242c501fc0101f80202408401f6020a3605c1e2020240c4023e04c9fe0509fa05023c04c23e44063c43823c4401f4430e3a44e63a42ea3a04e23a02e1f2020a1605c21602c20c01c1e00101f0020a0604e9ee04220601e1ee012a0204e9ec04220201e1ec0121ea02023a040a1c05c23ac401da02023604c23403c23203c62404022403022e02c20802062c43e62243222c42e22242262a03e62003222a02e22002222803c61e04023805ce38c49a3884963843e23842e2380502040301d801023645023405c23005c22e05c236c5023485022803c23284223043e22e43220442da2a05c22c01ca2a05c22a01c22805c1d801c20443c22604c22645c1d602022445c21e44c21c05c21604c21403c21204c22483221a03e21803d21003c20a03520803220402da2045c22242c20e04ca2045c22042c20c04c21e84021c45021a05c21845c21644221404e21204d21004c20e04520c0421d601d20a45c60604c20203c20845c60604c20603c20445c2020441fe43c2004501e40505f44401f643c5fc44c200c509de43c1fe4289e20501fa4201f84205f64401f64305f68401fc43c1fa84e1f883e1f68321e804e1e20425dc03e1d843c1d642c1f48401f4c401f244c1f24401ea42c1f04321e604e1e00421d601d5ee44c1ec43c5ee44c1ee43c1ec4441da42c1ea44c1da43c1e802c1e80201e603c1e4c501e243c9e2c501e24301e044c1de0501dc04c1dec501dc0401da02c1da43c1d843c1d843c1d644c1d485090a0519c003510a0211c00151d28405960411b203d1080211c80191d4c5096e05d1b003d0ce0211be0151d2c405ae04d1ae03d5c60291c601990c0511ac02d1aa03d1d00191ce0155b604d1060111040211cc0191ca0151c8c421c68421a843d1c405e1c204e1c0c521be8521bc4521ba4421020219b48521b442194405e8f405214401e0f4012db30529b2c529b885e5b24411b24311b842994205e8f205214201e0f20129b10601b08401aa4401a043894006c14002c13401c0cc0105b2c501ae8401a28381b644c59a05c0f00209a4c5e1b4c4e1b2c421b08521ae8421a683a1ac45e1aa45294805e8f805219a04e5940420fa0210ee0201a80191a684013e02c1a4c521a28421a045219e44e94605e8f605219804e59204219c46c14a44c0ec020d9b052d98c5e99a85299845e59a04159803919a02119801999705219684192a45e8e845219044118e44012a42e0e842297c05e17c02e92846c12843c11e42c0ca42097a06c18a05c17a03c17802c19705019445c0e643018c05c995052992c5e19444119243997405e17401e19105018ec40d7245e57242e97205e17202e98d05218c44191805e8e205211801e0e201291645e8e045211642e0e042298005e18002e988c4318a44318843392c04f91404e8ea0438de04212c01f11401e0ea0130de01291245e8dc45211242e0dc42297e05e58604c18203c17e02e91045e8da45211042e0da42298405e58604c18603c18402e90e45e8d845210e42e0d842297005e18204417002e0d643018005c17e05417004c17cc4217a85217845217644e91a05e8e405217404e17204217003d0ae02116e86016c46c8fe06014804c16846c55c45c15c44c15843c52a05012a04014203c11003056f05116ec5155684e15683e15205d15005c54004e52804214003e12803256cc5116c85153c03e52603213c02e12602256044e16043e53a04e52404213a03e12403256ac4316a84316883354c03f53803e52e03352203214c02f13802e12e02312202296245c55e44e15e43e16642c53604e52004213603e12003296245c56444e16443e16242c53404e51e04213403e11e03216046c15e4640aa42c13004c15cc4215a85e15884215645214e05e90005253204e51c04214a03d0aa01115445c152860d4ec4994e84915045054e03e14e02e14c46c14a44c10e0400a8020148c5214685e14484e14284210e83d14045213e42a13c05e13a05d13805c13605513405213204e13003d0a801d12e86c10e44c0a643012c05c12ac4212885212645e12445d12245c12045511e45211c44e0a642d11a05e11804e11604d11404c11204511004210e03d10a84010c8388fc4600f844c8ce0600c204c5088501088401048304e84500e84400f243c0da4300be03c10ac52108c4210684e1048420fe45e0fc4524f044e4e64420fa43d0ee43c1024250d405e0ce0524bc04e0c603d500c491008494fe4320fe4224ba03e0ba02ecfd0518fcc514fc8420fc832cb844e8b843e4b804e0b803e0fa8400d84400a842c0f8c520f685e0f484e0f28420d883d0f04420ee4300ec4220d205e0cc0524b604e0b20310a801d0d884c0a683c0ea45c0ae43c0e8c420e68420e445e0e244e0e044d0de44c0dc4450da4420d843d0d642d0d005e0ca0524b404e0c403d0a602d4d44320d44224d203e4d00320d202e0d0022ccf0518cec514ce8420ce8324cc44e4ca4420cc43e0ca4324c804e0c803e0c68400c44400c2c520c085e0be8420bc4420ba05e0b80520b604e0b40420b284c0b005c0ae03c0ac04c4aa84e0aa83e4a844e4a64420a843e0a6432ca10528a0c528948520a44534a04410a043109442185605f83405347604107603108802d06002105601f034013c9f05189ec510a4c4349e84209e83249844209843285405d48604f47404308603f07403305402d04a01d01a0110a2c520a0c4209e85209c84209a45e09845209644e09444285805f83605348404f47204308203d03202104401d092019090015012011885053882c5288085f87e85e87c85384485208e84f08c84e08a84308884205e83d08645308444308243108042b07e42907c42304442183e05f83c05e82805382605207a04f07804e47004346e04205e03103e01f03c01e028013026012873053076c4207485307284383a45f83845e82445382245207044f06e44e06c44306a44205e43d03a42f03842e02442302242285c05f85a05e81205206804e06604d06404c06204506004205e03d05c02f05a02e012022459053058c53056c4305485205245e05045d04e45c04c45504a45244844f44644e44444204843f04643e04443201042d04205f04005e83005382e05243e04f43c04e43a04343804203e03f03c03e03a033038032010021437053036c53034c4343284203283203045f02e45e02c45302a45242844f42644e42444342244202843f02643e02443302243201042d02005f01e05e01c05301a05241804f41604e41404341204201803f01603e01403301203201002dc0ac4380a84300e83300c44340a43300a42380404f80204340803f40603300802f00602300401f00201300001f 15 5 13 9 2
def q96D : Forest := fun i => decodeNode 9 22 0xe42009904026409880e4628381880d8220338880cd6202e80a0a86282850a09f42127487c9d2192740389c00e26c0b89922e25d064922162448589042023c8a08e02e2348b88c22122c09c8b026a2c0988b022a2c0848b22e2288b88901e2248b8880222218a07f2141f4878794271e107c784191e1880742201c88647021e1b88886d2261b00406a01e1a58a06821819c898666281740805c21e160878552261518a05062013c0324d00a9340324b00a92d8844a4211280bc4a0271298a4494291248a4492211248524522610d89c426211090a4424211088bc42229108032424201058a4404211008a4402271008d83f0108f40323d8280e88823821c8e20a0376200d8882352218cc8663301e0c405c310220c00b82f02a0bd8842e4290b88a42e2270b809c2e0210b807a2e6288ad0a22a4218a10662821609c87c262160988d8252320958842442f091084242290908b8234300888a0210170848d8202260818a41f42f07d09c1f42107c8a41f21507c0bc1f02e87c0b81f02a87c0a41f02707c07a1f4360780b81e6210750a41d22f0748ba1d22e0748aa1d22907489c1d02f07409c1d0268740981d0228740841d01e8750701c6290698841a4270690841a21286909218211061064164200558a41442f05109c14421050884142180508441422e04d884124210488bc1222704889a1222604888a1222104887a12216848844100170400441041903887c0e21903807c0e4200348800d6290310bc0c4210308840c02f0300a40c0270300840c42602c0b80b01e02c0980a41f02487c0921902588607629019884064290190840622f0188a4062270188840600c81802a0642781509c054218150840522981488605218814856052148148460502781409c056210110a60442181089e042270108860422101009c04026810098040228100840401e81005e040170118a60362180d0a40322f00c8ba0322e00c8aa0322900c87e0321f00c8640302f80c0bc0301f80c07c0301980c06403629809886024190088be0222f0088a60222900887e0221f008866022190080be0202f0080a60202900807e0201f0080660201900805a024198048860121180405e0101180403e0100980403e00 i
def q96T := dagTraceTagsBin q96M 47 (dagTagBases q96N 0x6ff42b03f3f93d0bfa79f87ec0af4f9e763f2fd267e05fa4209f56eda4d 0x7bf77b6ffff9ff7bfb3afe7fffafffceb7befbf6fff6dff12761a6edad8 47) 8 q96D
def q96St := dagTraceBin q96M q96N 8 q96D
def q96Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 3, 2, 1, 4, 5, 6, 7] 0 i.val)
def q96Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 3, 2, 1, 4, 5, 6, 7] 0 i.val)
def q96Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 0, 5, 6, 7] 0 i.val)
def q96Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 0, 5, 6, 7] 0 i.val)
def q96Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 1, 0, 5, 6, 7] 0 i.val)
def q96Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 1, 0, 5, 6, 7] 0 i.val)
def q96Mv := dagMoves ([([qS11], q96Mp0, q96Mi0), ([qS33], q96Mp1, q96Mi1), ([qS33, qS11], q96Mp2, q96Mi2)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96A : DagMovesOK q96M q96G 256 q96Mv := dagMovesOfCheck (by decide +kernel)
def q96NB : Nat → List Bound := dagNodeBounds q96C.toArray 0x3e61f30f987c87e23f01f78fbc3de1ef0f787bc3de1ee1f68fb43da1ed0f687b43da1ed0f687b43da1ed0f687b43da1ed0f687b43da1ed0f687b43da1ec1f607b03d81ec0f607b03d81ec0f607b03d81ec0f58fa87d41e91f487a43d21e90f40f94fc47e11f087843c03df1ef0f747ba1dc1ed8f6c3b43da0ec8f643b03d71ea97543a83d31e90f447a03cf1e7873c39c3ce0e59f24b921c72e21f0c7843c20e107083823c01e006fc77c3be0df06f0b781bc0dc9ee07701b71db0ed836c1b51da86d07681b40d98ec87605ad3d686b07563ab0d50ea474e5a61d306947483a13d00e7c73a59d0ce0e6c73619b0cd866c33439a0cd066833419a0cd06647321990cc866072c5951ca86507263912c7963871a38c1c58e287123881c29e0cb043811c085fcafc37d1bd1de46f03780bc05e02ee3761ba8dd06e45720b88dc42e03700b78db86dc16e0b68db06d456a0b48da06d01671b30d7a2b67583aa9d48ea054d3a59520e8a74239f9ce966e730795ac9d244b1e48c345122090888314091fe6fb47ab3c8dde6e78712b791b48d736a9348d9aaca36323109790b7559a2bd1586a93522a7993669834a223d518687541a1f94f2a75437b1ad0c705e52bb94d09ca4b323290cc7ac39419b0bd052c263112079030c1440730218088004 0x3233b12620642593423382a27985982804353945588338d80303213459a120325a22ac175b10511b0122b9b61055a93a627c2765b1b957670962006103366a001024444b724661905432724503412439447125470342473478db458bdb8dd81472304352b395857308470a15904604718d3495718d338b052589d813d19783d833d8971d6083610388601453832838470950419a561432a570cb1a2b102aab10942a32a42195140a17204ca22ca6a0195b10b6795107629519243a9721a6c26a94c20ac249570ac2a8710b695710b81095610ac649a6c6acca0572a471950814b14780371462a16030b1232710460b1b816036a0b12b160b610 13 4 4
def q96Ck := dagCheckNodeV4 q96M q96G q96NB 294 q96St q96Mv q96L q96S q96T
def q96RA (token : Nat) : Bool :=
  let s := rootState q96N 8 token
  !dagAllowedRootBin q96M q96E s.2.1 || dagLocalBin q96M q96G (dagKnownClosesBin q96G q96C) s ||
  dagRefBin q96M 294 q96St q96Mv (fun p tok => dagFindLink (q96L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96RB0 : treeBlock 0 32 q96RA = true := by decide +kernel
theorem q96R : dagCheckRootsBin q96M q96G (dagKnownClosesBin q96G q96C) q96E (dagRefBin q96M 294 q96St q96Mv (fun p tok => dagFindLink (q96L p) tok) 0) q96N 8 = true := q96RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B0 : treeBlock 0 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B16 : treeBlock 16 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B32 : treeBlock 32 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B48 : treeBlock 48 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B64 : treeBlock 64 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B80 : treeBlock 80 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B96 : treeBlock 96 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B112 : treeBlock 112 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B128 : treeBlock 128 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B144 : treeBlock 144 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B160 : treeBlock 160 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B176 : treeBlock 176 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B192 : treeBlock 192 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B208 : treeBlock 208 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B224 : treeBlock 224 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B240 : treeBlock 240 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B256 : treeBlock 256 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B272 : treeBlock 272 16 q96Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96B288 : treeBlock 288 6 q96Ck = true := by decide +kernel
theorem q96Bk : treeBlock 0 294 q96Ck = true := (@treeBlock_merge 0 160 134 q96Ck (@treeBlock_merge 0 80 80 q96Ck (@treeBlock_merge 0 48 32 q96Ck (@treeBlock_merge 0 32 16 q96Ck (@treeBlock_merge 0 16 16 q96Ck q96B0 q96B16) q96B32) (@treeBlock_merge 48 16 16 q96Ck q96B48 q96B64)) (@treeBlock_merge 80 48 32 q96Ck (@treeBlock_merge 80 32 16 q96Ck (@treeBlock_merge 80 16 16 q96Ck q96B80 q96B96) q96B112) (@treeBlock_merge 128 16 16 q96Ck q96B128 q96B144))) (@treeBlock_merge 160 80 54 q96Ck (@treeBlock_merge 160 48 32 q96Ck (@treeBlock_merge 160 32 16 q96Ck (@treeBlock_merge 160 16 16 q96Ck q96B160 q96B176) q96B192) (@treeBlock_merge 208 16 16 q96Ck q96B208 q96B224)) (@treeBlock_merge 240 32 22 q96Ck (@treeBlock_merge 240 16 16 q96Ck q96B240 q96B256) (@treeBlock_merge 272 16 6 q96Ck q96B272 q96B288))))
theorem q96K : KnownBin q96C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q35Bin) q34Bin) q67Bin) q39Bin) q4Bin) q36Bin) q2Bin) q68Bin) q3Bin) q7Bin) q31Bin) q29Bin) q63Bin) q41Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96Bin : BinLower q96M q96W q96G 9 := by
  apply lowerDagV4 _ _ _ _ q96A _ _ _ q96K _ (fun _ b hb => dagNodeBounds_mem b hb) q96R q96Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q96C.all (fun b => q96M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q97M : Word := 0x33003300cc00cc0033003300cc00cc
abbrev q97G : Word := qGoal &&& q97M
abbrev q97W : List Word := projectDAGStock q97M qBase [0, 1, 2, 4, 6]
def q97E := unpackWitnesses q97W [49760, 296032, 575584, 843872, 1105968]
abbrev q97N : List Word := normStock q97M q97W
def q97C : List Bound := [q17F, q86F, q5F, q6F, q37F, q38F, q64F, q82F]
def q97S : DagSample := (0x6310190c0661108c40613180c40612030586034030480607030900c0730184402403118c064300900412301c0607001108601210984c042, 25)
def q97L : DagLinkList := dagExtractLinks 0x40810204064c0681 0x704e60265833442f30332023101b001f 7 3 12 3 1
def q97D : Forest := fun i => decodeNode 4 16 0x4e30263833142f10331023101b101f0 i
def q97T := dagTraceTagsBin q97M 25 (dagTagBases q97N 0x7a7fdfe443fb01fe2d2da49b3ff4c4 0xbbffdfea6fffdbffafade491fff65e 25) 7 q97D
def q97St := dagTraceBin q97M q97N 7 q97D
def q97Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q97A : DagMovesOK q97M q97G 256 q97Mv := dagMovesOfCheck (by decide +kernel)
def q97NB : Nat → List Bound := dagNodeBounds q97C.toArray 0xb05828513791e08604 0x2220757819c45f81 9 4 3
def q97Ck := dagCheckNodeV4 q97M q97G q97NB 8 q97St q97Mv q97L q97S q97T
def q97RA (token : Nat) : Bool :=
  let s := rootState q97N 7 token
  !dagAllowedRootBin q97M q97E s.2.1 || dagLocalBin q97M q97G (dagKnownClosesBin q97G q97C) s ||
  dagRefBin q97M 8 q97St q97Mv (fun p tok => dagFindLink (q97L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q97RB0 : treeBlock 0 32 q97RA = true := by decide +kernel
theorem q97R : dagCheckRootsBin q97M q97G (dagKnownClosesBin q97G q97C) q97E (dagRefBin q97M 8 q97St q97Mv (fun p tok => dagFindLink (q97L p) tok) 0) q97N 7 = true := q97RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q97B0 : treeBlock 0 8 q97Ck = true := by decide +kernel
theorem q97Bk : treeBlock 0 8 q97Ck = true := q97B0
theorem q97K : KnownBin q97C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q82Bin) q64Bin) q38Bin) q37Bin) q6Bin) q5Bin) q86Bin) q17Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q97Bin : BinLower q97M q97W q97G 8 := by
  apply lowerDagV4 _ _ _ _ q97A _ _ _ q97K _ (fun _ b hb => dagNodeBounds_mem b hb) q97R q97Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q97C.all (fun b => q97M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q98M : Word := 0x3333cccc3333cccc
abbrev q98G : Word := qGoal &&& q98M
abbrev q98W : List Word := projectDAGStock q98M qBase [0, 1, 2, 3, 5]
def q98F : Bound := (q98M, q98W, 9, q98G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q98Bin : BinLower q98M q98W q98G 9 := dagShiftLowerBin (width := 256) [qS1, qS28, qS11, qS12, qS19, qS13, qS30] q96Bin (by decide +kernel)
def q99M : Word := 0x55aa55aa55aa55aa
abbrev q99G : Word := qGoal &&& q99M
abbrev q99W : List Word := projectDAGStock q99M qBase [0, 1, 2, 4, 5]
def q99F : Bound := (q99M, q99W, 9, q99G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q99Bin : BinLower q99M q99W q99G 9 := dagShiftLowerBin (width := 256) [qS0, qS6, qS8, qS7, qS17, qS13, qS30] q96Bin (by decide +kernel)
def q100M : Word := 0xf0f0000f0f000000f0f0000f0f0
abbrev q100G : Word := qGoal &&& q100M
abbrev q100W : List Word := projectDAGStock q100M qBase [0, 1, 2, 3, 6]
def q100F : Bound := (q100M, q100W, 9, q100G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q100Bin : BinLower q100M q100W q100G 9 := dagShiftLowerBin (width := 256) [qS5, qS14, qS15, qS30] q96Bin (by decide +kernel)
def q101M : Word := 0x330033330033000033003333003300
abbrev q101G : Word := qGoal &&& q101M
abbrev q101W : List Word := projectDAGStock q101M qBase [0, 2, 3, 4, 6]
def q101F : Bound := (q101M, q101W, 8, q101G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q101Bin : BinLower q101M q101W q101G 8 := dagShiftLowerBin (width := 256) [qS5, qS33, qS11, qS42] q97Bin (by decide +kernel)
def q102M : Word := 0x5050505505050500505050550505050
abbrev q102G : Word := qGoal &&& q102M
abbrev q102W : List Word := projectDAGStock q102M qBase [1, 2, 3, 4, 6]
def q102F : Bound := (q102M, q102W, 9, q102G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q102Bin : BinLower q102M q102W q102G 9 := dagShiftLowerBin (width := 256) [qS5, qS26, qS8, qS36, qS35, qS14, qS15, qS30] q96Bin (by decide +kernel)
def q103M : Word := 0x55000000550000005500000055000000aa000000aa000000aa000000aa
abbrev q103G : Word := qGoal &&& q103M
abbrev q103W : List Word := projectDAGStock q103M qBase [0, 1, 2, 5, 6]
def q103F : Bound := (q103M, q103W, 9, q103G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103Bin : BinLower q103M q103W q103G 9 := dagShiftLowerBin (width := 256) [qS29, qS6, qS8, qS7, qS35, qS13, qS15, qS30] q96Bin (by decide +kernel)
def q104M : Word := 0x330033000000000033003300330033000000000033003300000000
abbrev q104G : Word := qGoal &&& q104M
abbrev q104W : List Word := projectDAGStock q104M qBase [0, 2, 4, 5, 6]
def q104F : Bound := (q104M, q104W, 8, q104G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q104Bin : BinLower q104M q104W q104G 8 := dagShiftLowerBin (width := 256) [qS29, qS43, qS38, qS41, qS19, qS14, qS42] q97Bin (by decide +kernel)
def q105M : Word := 0x111100001111000011110000111111110000111100001111000011110000
abbrev q105G : Word := qGoal &&& q105M
abbrev q105W : List Word := projectDAGStock q105M qBase [2, 3, 4, 5, 6]
def q105F : Bound := (q105M, q105W, 9, q105G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q105Bin : BinLower q105M q105W q105G 9 := dagShiftLowerBin (width := 256) [qS29, qS10, qS11, qS16, qS19, qS14, qS15, qS30] q96Bin (by decide +kernel)
def q106M : Word := 0xf000f00f000f00000000000000000000f000f00f000f0
abbrev q106G : Word := qGoal &&& q106M
abbrev q106W : List Word := projectDAGStock q106M qBase [0, 1, 2, 4, 7]
def q106F : Bound := (q106M, q106W, 9, q106G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q106Bin : BinLower q106M q106W q106G 9 := dagShiftLowerBin (width := 256) [qS5, qS40, qS24, qS21, qS30] q96Bin (by decide +kernel)
def q107M : Word := 0x3300000033000000cc000000cc0000003300000033000000cc000000cc
abbrev q107G : Word := qGoal &&& q107M
abbrev q107W : List Word := projectDAGStock q107M qBase [0, 1, 2, 5, 7]
def q107F : Bound := (q107M, q107W, 9, q107G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q107Bin : BinLower q107M q107W q107G 9 := dagShiftLowerBin (width := 256) [qS9, qS28, qS41, qS18, qS40, qS13, qS24, qS21, qS30] q96Bin (by decide +kernel)
def q108M : Word := 0x5a5a00005a5a000000000000000000005a5a00005a5a
abbrev q108G : Word := qGoal &&& q108M
abbrev q108W : List Word := projectDAGStock q108M qBase [0, 1, 3, 5, 7]
def q108F : Bound := (q108M, q108W, 8, q108G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q108Bin : BinLower q108M q108W q108G 8 := dagShiftLowerBin (width := 256) [qS25, qS8, qS18, qS19, qS13, qS21, qS42] q97Bin (by decide +kernel)
def q109M : Word := 0x50550500505505000000000000000000505505005055050
abbrev q109G : Word := qGoal &&& q109M
abbrev q109W : List Word := projectDAGStock q109M qBase [1, 2, 3, 5, 7]
def q109F : Bound := (q109M, q109W, 8, q109G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q109Bin : BinLower q109M q109W q109G 8 := dagShiftLowerBin (width := 256) [qS1, qS26, qS27, qS7, qS18, qS13, qS21, qS42] q97Bin (by decide +kernel)
def q110M : Word := 0x50500000505000050500000505000000505000005050000505000005050
abbrev q110G : Word := qGoal &&& q110M
abbrev q110W : List Word := projectDAGStock q110M qBase [1, 2, 3, 5, 7]
def q110F : Bound := (q110M, q110W, 8, q110G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q110Bin : BinLower q110M q110W q110G 8 := dagShiftLowerBin (width := 256) [qS9, qS26, qS39, qS7, qS18, qS40, qS13, qS21, qS42] q97Bin (by decide +kernel)
def q111M : Word := 0x11001100110011110011001100110000110011001100111100110011001100
abbrev q111G : Word := qGoal &&& q111M
abbrev q111W : List Word := projectDAGStock q111M qBase [2, 3, 4, 5, 7]
def q111F : Bound := (q111M, q111W, 9, q111G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q111Bin : BinLower q111M q111W q111G 9 := dagShiftLowerBin (width := 256) [qS9, qS32, qS10, qS41, qS12, qS40, qS24, qS21, qS30] q96Bin (by decide +kernel)
def q112M : Word := 0x30300003030000003030000303000000303000030300000030300003030
abbrev q112G : Word := qGoal &&& q112M
abbrev q112W : List Word := projectDAGStock q112M qBase [0, 2, 3, 6, 7]
def q112F : Bound := (q112M, q112W, 9, q112G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q112Bin : BinLower q112M q112W q112G 9 := dagShiftLowerBin (width := 256) [qS5, qS11, qS40, qS14, qS24, qS30] q96Bin (by decide +kernel)
def q113M : Word := 0x5000500500050000500050050005000050005005000500005000500500050
abbrev q113G : Word := qGoal &&& q113M
abbrev q113W : List Word := projectDAGStock q113M qBase [1, 2, 4, 6, 7]
def q113F : Bound := (q113M, q113W, 9, q113G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q113Bin : BinLower q113M q113W q113G 9 := dagShiftLowerBin (width := 256) [qS5, qS26, qS8, qS36, qS35, qS20, qS24, qS30] q96Bin (by decide +kernel)
def q114M : Word := 0xffffffffffffffff
abbrev q114G : Word := qGoal &&& q114M
abbrev q114W : List Word := projectDAGStock q114M qBase [0, 1, 2, 3, 4, 5]
def q114F : Bound := (q114M, q114W, 10, q114G)
def q114E := unpackWitnesses q114W [25136, 287792, 550960, 815152, 1073697, 1339416]
abbrev q114N : List Word := normStock q114M q114W
def q114C : List Bound := [q8F, q9F, q19F, q96F, q24F, q22F, q65F, q99F, q26F, q98F, q66F, q23F, q62F, q74F, q20F, q21F, q25F, q27F, q94F, q29F, q31F, q67F, q72F, q73F]
def q114S : DagSample := (0x10281824000443019000141809060344225000500c12020500622030900c260c0a00028108a4182c108240231080446032180d010281088c0c07030140607060380605040240c0e0c0700c0a0104820120c02820140607060380605008050188c603118044100a100880205020904024108140209100a00422008443038108c44211, 58)
def q114L : DagLinkList := dagExtractLinks 0xd103440d103440d103440d103440d007400cf073c0cf033c0cf033c0cf03381ce03341cd03340cd03340cd03340cc07300cb07281c80b182c40b082bd16f40bd02f01ba0ae02b50ec05ac12a04a802982a40a8c19f127429c066c1961658096025809602580940a3c58f023c0881e1437f19f03751dd017401c826a2170e4d3d2054800c5701c0001 0x98020096020294c50292c4009842448e43048c43009444209043009244008e43008c430096422094c50092c4048e85248c85009084008e83208c83008a04406443008802456ec42a7a862781053a7845327844377f053a7645327644345c43105c01277d06227244146043105a01208685345e431084423058012a7486227484248245308243386a47047cc7008087c07e87007c470268c50868470262c5007a84c079478077470074c50256c4007245066c85006c46026685c37084035083006644845004087146165486407083285245e85045205203e05003296746206f06e66a43206d05166286a65686606a84e068842850462066c4206486a062842060c6205ec6005cc5005ac42058c40056442054420052062450c4205046204f06b73b06351ac4204c86ba3286323484301642204a02e739063444c62442c60048c58046c50044c42042c40a3046323044304043c03e43103c43041442101401243b06f03b06b039067037063518c4243486f43286b43086742e86303484f03284b03084702e84381846200e02232083202c03e02a03c02803402601e623463025053022c4361686a61486661a84e61884262083e31e83331c83202046e01e46301c46201a45e01845201643a01443661206e61006360e06201203e01003300e032b0705f90705b905057903053b0cc5f70cc5b70ac57708c53106c4f706c4b104c47102c4310c84f50c84b10a84710884320683f50683b204837202833a0c45f60c45b60a45760845320c43f30c43b20a43720843340642f30642b304427302423a0605f80605b80405780205390c04f80c04b80a04780804340c02f00c02b00a02700802360601f00601b00401700201300003f 14 6 13 7 4
def q114D : Forest := fun i => decodeNode 7 20 0x212332112d6282c6202c4202b4192b4182b0222801227429a2211a22199f43e1d4381d2381d4261aa3c19a381962819228194190f8370e8288d4270d4210d6210c4350c4210c6310b6300b6280b6210b6200b2210b2100b0310a2310883587435870170762c0662806621066200621e0621886218068358583385831854278542585423854218501f0401e0401a0400f04829826218223702231822310222f022290221d0221b0201f02019820190201581013810118100d8100b810098101f80 i
def q114T := dagTraceTagsBin q114M 58 (dagTagBases q114N 0xc0ff4709ff86cd1feafec9a1f67efb453bd82793e1fda7f07bd0d3ef9bcf1fe1ff4867fc2fb80a1fffb34c9 0xfeef4f6bffdecd1fe8ffe2a7f7fefb993bf96bd3f7fea7f6fbd5d5effbeffdf1ff62e7feffbfd65fffb965c 58) 9 q114D
def q114St := dagTraceBin q114M q114N 9 q114D
def q114Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 4, 3, 2, 1, 6, 7] 0 i.val)
def q114Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 4, 3, 2, 1, 6, 7] 0 i.val)
def q114Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 5, 4, 3, 2, 6, 7] 0 i.val)
def q114Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 5, 4, 3, 2, 6, 7] 0 i.val)
def q114Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 0, 1, 2, 3, 4, 6, 7] 0 i.val)
def q114Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 2, 3, 4, 5, 0, 6, 7] 0 i.val)
def q114Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [2, 1, 0, 5, 4, 3, 6, 7] 0 i.val)
def q114Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [2, 1, 0, 5, 4, 3, 6, 7] 0 i.val)
def q114Mp4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 5, 0, 1, 2, 3, 6, 7] 0 i.val)
def q114Mi4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [2, 3, 4, 5, 0, 1, 6, 7] 0 i.val)
def q114Mp5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 2, 1, 0, 5, 4, 6, 7] 0 i.val)
def q114Mi5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 2, 1, 0, 5, 4, 6, 7] 0 i.val)
def q114Mp6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 4, 5, 0, 1, 2, 6, 7] 0 i.val)
def q114Mi6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 4, 5, 0, 1, 2, 6, 7] 0 i.val)
def q114Mp7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 1, 0, 5, 6, 7] 0 i.val)
def q114Mi7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 1, 0, 5, 6, 7] 0 i.val)
def q114Mp8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [2, 3, 4, 5, 0, 1, 6, 7] 0 i.val)
def q114Mi8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 5, 0, 1, 2, 3, 6, 7] 0 i.val)
def q114Mp9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 2, 3, 4, 5, 0, 6, 7] 0 i.val)
def q114Mi9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 0, 1, 2, 3, 4, 6, 7] 0 i.val)
def q114Mp10 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 4, 3, 2, 1, 0, 6, 7] 0 i.val)
def q114Mi10 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 4, 3, 2, 1, 0, 6, 7] 0 i.val)
def q114Mv := dagMoves ([([qS41, qS16], q114Mp0, q114Mi0), ([qS8, qS18, qS17], q114Mp1, q114Mi1), ([qS34, qS41, qS18, qS19, qS13], q114Mp2, q114Mi2), ([qS10, qS19], q114Mp3, q114Mi3), ([qS33, qS41, qS16, qS19], q114Mp4, q114Mi4), ([qS27, qS7, qS13], q114Mp5, q114Mi5), ([qS27, qS36, qS18], q114Mp6, q114Mi6), ([qS33, qS11], q114Mp7, q114Mi7), ([qS10, qS11, qS16, qS19], q114Mp8, q114Mi8), ([qS8, qS7, qS12, qS17, qS13], q114Mp9, q114Mi9), ([qS34, qS36, qS12], q114Mp10, q114Mi10)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q114A : DagMovesOK q114M q114G 256 q114Mv := dagMovesOfCheck (by decide +kernel)
def q114NB : Nat → List Bound := dagNodeBounds q114C.toArray 0x560ac1582b0560ac1582b0560ac1582b0560ac1566a8d50aa1526a0d2ba4344a88509a03402804f99c732e60cab94322e4447a8e31a61f41c7f8f55ddbaa70adadad343664c8985af35c4b4956a9a5149cd2a2424567f8ee1c332c5d0a692c1fc3384b8740b61280f003 0x584c290a48211c0200422004e4080100ced31428010a2010a2059a5880b10003768a00140001bd4000c039840f500030814c580210040248c4100c0109046610400d48200c4008cc81008100a87080495880748c20519032840138c8510027181800802610d2101d23 11 3 5
def q114Ck := dagCheckNodeV4 q114M q114G q114NB 77 q114St q114Mv q114L q114S q114T
def q114RA (token : Nat) : Bool :=
  let s := rootState q114N 9 token
  !dagAllowedRootBin q114M q114E s.2.1 || dagLocalBin q114M q114G (dagKnownClosesBin q114G q114C) s ||
  dagRefBin q114M 77 q114St q114Mv (fun p tok => dagFindLink (q114L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q114RB0 : treeBlock 0 64 q114RA = true := by decide +kernel
theorem q114R : dagCheckRootsBin q114M q114G (dagKnownClosesBin q114G q114C) q114E (dagRefBin q114M 77 q114St q114Mv (fun p tok => dagFindLink (q114L p) tok) 0) q114N 9 = true := q114RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q114B0 : treeBlock 0 16 q114Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q114B16 : treeBlock 16 16 q114Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q114B32 : treeBlock 32 16 q114Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q114B48 : treeBlock 48 16 q114Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q114B64 : treeBlock 64 13 q114Ck = true := by decide +kernel
theorem q114Bk : treeBlock 0 77 q114Ck = true := (@treeBlock_merge 0 48 29 q114Ck (@treeBlock_merge 0 32 16 q114Ck (@treeBlock_merge 0 16 16 q114Ck q114B0 q114B16) q114B32) (@treeBlock_merge 48 16 13 q114Ck q114B48 q114B64))
theorem q114K : KnownBin q114C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q73Bin) q72Bin) q67Bin) q31Bin) q29Bin) q94Bin) q27Bin) q25Bin) q21Bin) q20Bin) q74Bin) q62Bin) q23Bin) q66Bin) q98Bin) q26Bin) q99Bin) q65Bin) q22Bin) q24Bin) q96Bin) q19Bin) q9Bin) q8Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q114Bin : BinLower q114M q114W q114G 10 := by
  apply lowerDagV4 _ _ _ _ q114A _ _ _ q114K _ (fun _ b hb => dagNodeBounds_mem b hb) q114R q114Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q114C.all (fun b => q114M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q115M : Word := 0xffffffff00000000ffffffff
abbrev q115G : Word := qGoal &&& q115M
abbrev q115W : List Word := projectDAGStock q115M qBase [0, 1, 2, 3, 4, 6]
def q115F : Bound := (q115M, q115W, 10, q115G)
def q115E := unpackWitnesses q115W [33344, 296000, 559168, 823360, 1089600, 1355800]
abbrev q115N : List Word := normStock q115M q115W
def q115C : List Bound := [q12F, q8F, q40F, q10F, q11F, q19F, q30F, q15F, q65F, q14F, q24F, q46F, q62F, q53F]
def q115S : DagSample := (0x805403110801120050180d06014060b0012006420190c30190c0240613000500c16030480814001100c460613000500c1600c07030140607060380605040240c0e0c0700c0a08044041208048300a08050181c06050080520104100a011088042019040205021108044031080209041208048061100241008442050201403048, 57)
def q115L : DagLinkList := dagExtractLinks 0x8d823608d823608d823418c863208c823208b8a2c18a862818a02261890624089022408886201880220087861e087061c087021c087021c087021a1860618083960e083820c18111fc47e09f237b89e83788dda47589d607489d207291c817201c807201c617105c407101c407101be36e89b626c89a476809a0068019e167819c167019c067019c066859a0660594264858e262898a062818a0620574a5a956245805584529d36a4d052e34b812e04b05282471918244110e143810e03f24f633c88dac3604d23330cca1310cc022f84b832c10b002b08ac028949c3258c7ec1c1c6e11a884b0101421000bc001 0x10c43c4321410c850c201410d0504281710b05042a1410b0504210810642042317106c5c4100f505050c0813ef40433280850201f3d004cd643040b1810046c3e10f2dc06040d180fe46c3d90f2e00603f1130fa434404180fe8603da140fc8483ea0e0f90523da14ae40523d3182da4603b8170f5460b79180f206c3b0170ea05c3a0130ef0503ca180f105e3bc148ec8523aa0e8e8848341100e643c3941b0e0460371080de86036a0c0e306c361080e045e379148d4451349140dc44e369108ce051328140d804e341100d6428355180d30503420c4cec4033d180cc04c3320c0cb0503200f6c94603220c0c2830312142c0842301144c6443a18146bc04fac010c860212f007cb001331414288051198084ba01f2b804c9c0313080a4b801f2b004cc1460268104840312a8084be0192f5188bac622e3128b646e2d1138b243ca38188b14622bb188acc4a2aa10a9246ea31188a806e298174a405c288138a08302820e09e4391e00809cc401d90c4724302731209a8411d10c4704302580f09802e25a0c05e0212411b09445ea08180920522441808886021a0c27e4619e91808e45e2311486c0619981808a05e225180804611f1180764411c9100870522120cc8245e1f914c7a4521e10f8744331c10c86e05e1a814c660521800cc824209fe1c080c701fb1027b4601f21807a8301e108076c501d31005e43c1ca100708301b90806d8701ab1006805c99d180668301901346204c1831005e03c965180588308c818432021070044568301101045c019108104300210580445b0521621485683a15114c524338f017e340531280fc400330b80845001f13804e4b4629331b848c4e1310e44a4218981882601212007a47060119102414629141ba43062112124428411020c63646e89118e224620d90b82442308908a3e06e8581883e02e0580883d4620e91b83844e8b0188360420d5188328620c21082e8300b11b82a4630a11882644e09110c224420801b81e0630701881a04e06010c1604283c14a12c5f84314c144530490ec104330390860405f80814c0c03f0280ec080370180cc0401f00804c0003f 14 5 13 8 1
def q115D : Forest := fun i => decodeNode 8 21 0x4141f20a0eec5c6f62e36c141968c0bd0605c4302e21216d070b70525a4292d5181610c0ab05e5382929a1494d074a68485221e26c1b1220d88c45e45229229139108848804e4421421d181020a07c83139a301b20c0d60a06883033221974140b4052594602b00c955188a58c452c4a29237149138a48785346228631143128a10845006e2802e940170a009c508382621c933120850824202e214181011787c0a43f0601e22f0d91486c0bc374601a8290c20cc608402ec70166200b2180550602a4201462809b1004d080248301221008e1c0418802005c104180781343c0981ec400d01e0680642a0a4108520841d04114c208661001f080098410e41c8420e01e0622002a1241108208831040170251880c8dc0644e0302101d188090c404842024180111b8088c6044620222701110c088840406e020318101880809c040430202101114c0487602433012108080fc04076020370101980807c040260203f00 i
def q115T := dagTraceTagsBin q115M 57 (dagTagBases q115N 0x3461ff13bf39dcffa69ba6a3e3dff23f90c13e1f1effa67f5d0ebbf8f93f41cfe88fffe27c7f07fffd1108 0x3f4dffd7fff9dcf7a69b8aaff5dffb3fc4cb5f1faeff9e7f5d5e9bfd7bff3fefea3ffff49ffffffffdbbbd 57) 9 q115D
def q115St := dagTraceBin q115M q115N 9 q115D
def q115Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 1, 0, 5, 6, 7] 0 i.val)
def q115Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 1, 0, 5, 6, 7] 0 i.val)
def q115Mv := dagMoves ([([qS33, qS11], q115Mp0, q115Mi0)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q115A : DagMovesOK q115M q115G 256 q115Mv := dagMovesOfCheck (by decide +kernel)
def q115NB : Nat → List Bound := dagNodeBounds q115C.toArray 0x8b98b88b88b18a98a18a08a08a08a08a089989189089089089089089088988888188087987886a86886886186085985185084984182b80c7f37d47c27b97b17a97a179977c76374b73a7237127096fa6ea6da6ca6b36a26a069268267966a66865365063b61c6035eb5e15d25bb59557b57156254b5335145024f24f04db4d14c94c14b94aa49347b46344441d4033d63c23ab39a38a37335b33c32330b2fa2ea2da2bc2a328b26525223420d1fa1e31c41ab19317415b14a13311b1030eb0cc0ba0a307d05c04301d003 0x4440473403103004723273034027809300434534181710341143131c34110c1346932081110c41720c830319301105120853203101142463462350a05052040432073032032093806190303162801310310161052024631466207101016107c205205208350210a510a5120105141620520a50a520520542461201491203b2001120db2106102b015b102db2 12 3 4
def q115Ck := dagCheckNodeV4 q115M q115G q115NB 135 q115St q115Mv q115L q115S q115T
def q115RA (token : Nat) : Bool :=
  let s := rootState q115N 9 token
  !dagAllowedRootBin q115M q115E s.2.1 || dagLocalBin q115M q115G (dagKnownClosesBin q115G q115C) s ||
  dagRefBin q115M 135 q115St q115Mv (fun p tok => dagFindLink (q115L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q115RB0 : treeBlock 0 64 q115RA = true := by decide +kernel
theorem q115R : dagCheckRootsBin q115M q115G (dagKnownClosesBin q115G q115C) q115E (dagRefBin q115M 135 q115St q115Mv (fun p tok => dagFindLink (q115L p) tok) 0) q115N 9 = true := q115RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q115B0 : treeBlock 0 16 q115Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q115B16 : treeBlock 16 16 q115Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q115B32 : treeBlock 32 16 q115Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q115B48 : treeBlock 48 16 q115Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q115B64 : treeBlock 64 16 q115Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q115B80 : treeBlock 80 16 q115Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q115B96 : treeBlock 96 16 q115Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q115B112 : treeBlock 112 16 q115Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q115B128 : treeBlock 128 7 q115Ck = true := by decide +kernel
theorem q115Bk : treeBlock 0 135 q115Ck = true := (@treeBlock_merge 0 80 55 q115Ck (@treeBlock_merge 0 48 32 q115Ck (@treeBlock_merge 0 32 16 q115Ck (@treeBlock_merge 0 16 16 q115Ck q115B0 q115B16) q115B32) (@treeBlock_merge 48 16 16 q115Ck q115B48 q115B64)) (@treeBlock_merge 80 32 23 q115Ck (@treeBlock_merge 80 16 16 q115Ck q115B80 q115B96) (@treeBlock_merge 112 16 7 q115Ck q115B112 q115B128)))
theorem q115K : KnownBin q115C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q53Bin) q62Bin) q46Bin) q24Bin) q14Bin) q65Bin) q15Bin) q30Bin) q19Bin) q11Bin) q10Bin) q40Bin) q8Bin) q12Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q115Bin : BinLower q115M q115W q115G 10 := by
  apply lowerDagV4 _ _ _ _ q115A _ _ _ q115K _ (fun _ b hb => dagNodeBounds_mem b hb) q115R q115Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q115C.all (fun b => q115M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q116M : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
abbrev q116G : Word := qGoal &&& q116M
abbrev q116W : List Word := projectDAGStock q116M qBase [0, 1, 3, 4, 5, 6]
def q116F : Bound := (q116M, q116W, 9, q116G)
def q116E := unpackWitnesses q116W [49760, 312416, 577632, 843872, 1077272, 1368112]
abbrev q116N : List Word := normStock q116M q116W
def q116C : List Bound := [q9F, q11F, q17F, q14F, q50F, q55F]
def q116S : DagSample := (0x60501088c422201028041208048300a180e060280188c6031180444022100a03038108c4421104024804104028044220108c02200824104820120c028008442050201403048009040422109844241, 35)
def q116L : DagLinkList := dagExtractLinks 0xcc61 0x264a23f 4 2 6 2 1
def q116D : Forest := fun i => decodeNode 2 8 0x6545fc i
def q116T := dagTraceTagsBin q116M 35 (dagTagBases q116N 0x2fe387bba40dbf0ffbec79ae1dee598ffc7e7843f77cbfffe9984 0x27ef9fbba73dffbffbfdfdaf7def09bffebc7909f77e7fffeccdf 35) 8 q116D
def q116St := dagTraceBin q116M q116N 8 q116D
def q116Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q116A : DagMovesOK q116M q116G 256 q116Mv := dagMovesOfCheck (by decide +kernel)
def q116NB : Nat → List Bound := dagNodeBounds q116C.toArray 0xed505 0x8611b10 7 3 3
def q116Ck := dagCheckNodeV4 q116M q116G q116NB 3 q116St q116Mv q116L q116S q116T
def q116RA (token : Nat) : Bool :=
  let s := rootState q116N 8 token
  !dagAllowedRootBin q116M q116E s.2.1 || dagLocalBin q116M q116G (dagKnownClosesBin q116G q116C) s ||
  dagRefBin q116M 3 q116St q116Mv (fun p tok => dagFindLink (q116L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q116RB0 : treeBlock 0 64 q116RA = true := by decide +kernel
theorem q116R : dagCheckRootsBin q116M q116G (dagKnownClosesBin q116G q116C) q116E (dagRefBin q116M 3 q116St q116Mv (fun p tok => dagFindLink (q116L p) tok) 0) q116N 8 = true := q116RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q116B0 : treeBlock 0 3 q116Ck = true := by decide +kernel
theorem q116Bk : treeBlock 0 3 q116Ck = true := q116B0
theorem q116K : KnownBin q116C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q55Bin) q50Bin) q14Bin) q17Bin) q11Bin) q9Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q116Bin : BinLower q116M q116W q116G 9 := by
  apply lowerDagV4 _ _ _ _ q116A _ _ _ q116K _ (fun _ b hb => dagNodeBounds_mem b hb) q116R q116Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q116C.all (fun b => q116M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q117M : Word := 0xf0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
abbrev q117G : Word := qGoal &&& q117M
abbrev q117W : List Word := projectDAGStock q117M qBase [0, 1, 2, 3, 4, 6]
def q117F : Bound := (q117M, q117W, 11, q117G)
def q117E := unpackWitnesses q117W [49760, 312416, 559200, 839776, 1106016, 1368112]
abbrev q117N : List Word := normStock q117M q117W
def q117C : List Bound := [q96F, q100F, q102F, q85F, q95F, q17F]
def q117S : DagSample := (0x20a0420d1088c0c07030144229060341805180c4423103058603203050181c180e01814060380c2203038182818050080530184402203118c06230088402806130c068300a00814301c0607002110420510984c044, 38)
def q117L : DagLinkList := dagExtractLinks 0x30c29301 0x717344fb10d43f30cc03f 6 3 11 2 1
def q117D : Forest := fun i => decodeNode 3 14 0x8b8a1f986641f8 i
def q117T := dagTraceTagsBin q117M 38 (dagTagBases q117N 0x803ff9ffe73f3c787ff39f94fe1fffc03dff8f5b2dac8937fffff4cc4 0x9bbfffffe79f5e7dffffcfa6ff7fffdb7dffef9b2df48923fffff665e 38) 10 q117D
def q117St := dagTraceBin q117M q117N 10 q117D
def q117Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 3, 2, 1, 4, 5, 6, 7] 0 i.val)
def q117Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 3, 2, 1, 4, 5, 6, 7] 0 i.val)
def q117Mv := dagMoves ([([qS11], q117Mp0, q117Mi0)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q117A : DagMovesOK q117M q117G 256 q117Mv := dagMovesOfCheck (by decide +kernel)
def q117NB : Nat → List Bound := dagNodeBounds q117C.toArray 0x744d2504 0x1116205b444443 8 3 3
def q117Ck := dagCheckNodeV4 q117M q117G q117NB 4 q117St q117Mv q117L q117S q117T
def q117RA (token : Nat) : Bool :=
  let s := rootState q117N 10 token
  !dagAllowedRootBin q117M q117E s.2.1 || dagLocalBin q117M q117G (dagKnownClosesBin q117G q117C) s ||
  dagRefBin q117M 4 q117St q117Mv (fun p tok => dagFindLink (q117L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q117RB0 : treeBlock 0 64 q117RA = true := by decide +kernel
theorem q117R : dagCheckRootsBin q117M q117G (dagKnownClosesBin q117G q117C) q117E (dagRefBin q117M 4 q117St q117Mv (fun p tok => dagFindLink (q117L p) tok) 0) q117N 10 = true := q117RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q117B0 : treeBlock 0 4 q117Ck = true := by decide +kernel
theorem q117Bk : treeBlock 0 4 q117Ck = true := q117B0
theorem q117K : KnownBin q117C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q17Bin) q95Bin) q85Bin) q102Bin) q100Bin) q96Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q117Bin : BinLower q117M q117W q117G 11 := by
  apply lowerDagV4 _ _ _ _ q117A _ _ _ q117K _ (fun _ b hb => dagNodeBounds_mem b hb) q117R q117Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q117C.all (fun b => q117M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q118M : Word := 0xffffffff000000000000000000000000ffffffff
abbrev q118G : Word := qGoal &&& q118M
abbrev q118W : List Word := projectDAGStock q118M qBase [0, 1, 2, 3, 4, 7]
def q118F : Bound := (q118M, q118W, 9, q118G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q118Bin : BinLower q118M q118W q118G 9 := dagShiftLowerBin (width := 256) [qS8, qS18, qS17, qS21] q116Bin (by decide +kernel)
def q119M : Word := 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f
abbrev q119G : Word := qGoal &&& q119M
abbrev q119W : List Word := projectDAGStock q119M qBase [0, 1, 3, 4, 5, 7]
def q119F : Bound := (q119M, q119W, 10, q119G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q119Bin : BinLower q119M q119W q119G 10 := dagShiftLowerBin (width := 256) [qS8, qS18, qS17, qS21] q115Bin (by decide +kernel)
def q120M : Word := 0xffff000000000000ffff000000000000ffff000000000000ffff
abbrev q120G : Word := qGoal &&& q120M
abbrev q120W : List Word := projectDAGStock q120M qBase [0, 1, 2, 3, 6, 7]
def q120F : Bound := (q120M, q120W, 9, q120G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q120Bin : BinLower q120M q120W q120G 9 := dagShiftLowerBin (width := 256) [qS8, qS16, qS35, qS20, qS24] q116Bin (by decide +kernel)
def q121M : Word := 0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff
abbrev q121G : Word := qGoal &&& q121M
abbrev q121W : List Word := projectDAGStock q121M qBase [0, 1, 2, 4, 6, 7]
def q121F : Bound := (q121M, q121W, 10, q121G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q121Bin : BinLower q121M q121W q121G 10 := dagShiftLowerBin (width := 256) [qS40, qS14, qS24] q115Bin (by decide +kernel)
def q122M : Word := 0x33333333000000003333333300000000333333330000000033333333
abbrev q122G : Word := qGoal &&& q122M
abbrev q122W : List Word := projectDAGStock q122M qBase [0, 2, 3, 4, 6, 7]
def q122F : Bound := (q122M, q122W, 10, q122G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q122Bin : BinLower q122M q122W q122G 10 := dagShiftLowerBin (width := 256) [qS33, qS11, qS40, qS14, qS24] q115Bin (by decide +kernel)
def q123M : Word := 0x55555555000000005555555500000000555555550000000055555555
abbrev q123G : Word := qGoal &&& q123M
abbrev q123W : List Word := projectDAGStock q123M qBase [1, 2, 3, 4, 6, 7]
def q123F : Bound := (q123M, q123W, 9, q123G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q123Bin : BinLower q123M q123W q123G 9 := dagShiftLowerBin (width := 256) [qS27, qS36, qS12, qS35, qS20, qS15, qS21] q116Bin (by decide +kernel)
def q124M : Word := 0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff
abbrev q124G : Word := qGoal &&& q124M
abbrev q124W : List Word := projectDAGStock q124M qBase [0, 1, 2, 5, 6, 7]
def q124F : Bound := (q124M, q124W, 10, q124G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q124Bin : BinLower q124M q124W q124G 10 := dagShiftLowerBin (width := 256) [qS40, qS14, qS21] q114Bin (by decide +kernel)
def q125M : Word := 0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f
abbrev q125G : Word := qGoal &&& q125M
abbrev q125W : List Word := projectDAGStock q125M qBase [0, 1, 3, 5, 6, 7]
def q125F : Bound := (q125M, q125W, 10, q125G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q125Bin : BinLower q125M q125W q125G 10 := dagShiftLowerBin (width := 256) [qS8, qS18, qS35, qS20] q115Bin (by decide +kernel)
def q126M : Word := 0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f
abbrev q126G : Word := qGoal &&& q126M
abbrev q126W : List Word := projectDAGStock q126M qBase [0, 1, 4, 5, 6, 7]
def q126F : Bound := (q126M, q126W, 9, q126G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q126Bin : BinLower q126M q126W q126G 9 := dagShiftLowerBin (width := 256) [qS40, qS14] q116Bin (by decide +kernel)
def q127M : Word := 0x303030303030303030303030303030303030303030303030303030303030303
abbrev q127G : Word := qGoal &&& q127M
abbrev q127W : List Word := projectDAGStock q127M qBase [0, 3, 4, 5, 6, 7]
def q127F : Bound := (q127M, q127W, 9, q127G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q127Bin : BinLower q127M q127W q127G 9 := dagShiftLowerBin (width := 256) [qS33, qS11, qS12, qS40, qS14] q116Bin (by decide +kernel)
def q128M : Word := 0x505050505050505050505050505050505050505050505050505050505050505
abbrev q128G : Word := qGoal &&& q128M
abbrev q128W : List Word := projectDAGStock q128M qBase [1, 3, 4, 5, 6, 7]
def q128F : Bound := (q128M, q128W, 10, q128G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q128Bin : BinLower q128M q128W q128G 10 := dagShiftLowerBin (width := 256) [qS27, qS36, qS18, qS35, qS20, qS15, qS21] q115Bin (by decide +kernel)
def q129M : Word := 0x1111111111111111111111111111111111111111111111111111111111111111
abbrev q129G : Word := qGoal &&& q129M
abbrev q129W : List Word := projectDAGStock q129M qBase [2, 3, 4, 5, 6, 7]
def q129F : Bound := (q129M, q129W, 10, q129G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q129Bin : BinLower q129M q129W q129G 10 := dagShiftLowerBin (width := 256) [qS10, qS11, qS16, qS19, qS14, qS24] q114Bin (by decide +kernel)
def q130M : Word := 0xf0f0f0ff0f0f0f000000000000000000f0f0f0ff0f0f0f0
abbrev q130G : Word := qGoal &&& q130M
abbrev q130W : List Word := projectDAGStock q130M qBase [0, 1, 2, 3, 4, 7]
def q130F : Bound := (q130M, q130W, 11, q130G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q130Bin : BinLower q130M q130W q130G 11 := dagShiftLowerBin (width := 256) [qS5, qS26, qS8, qS17, qS21, qS30] q117Bin (by decide +kernel)
def q131M : Word := 0xf0f0000f0f000000f0f0000f0f000000f0f0000f0f000000f0f0000f0f0
abbrev q131G : Word := qGoal &&& q131M
abbrev q131W : List Word := projectDAGStock q131M qBase [0, 1, 2, 3, 6, 7]
def q131F : Bound := (q131M, q131W, 11, q131G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q131Bin : BinLower q131M q131W q131G 11 := dagShiftLowerBin (width := 256) [qS5, qS26, qS8, qS35, qS14, qS15, qS21, qS30] q117Bin (by decide +kernel)
def q132M : Word := 0xf000f00f000f0000f000f00f000f0000f000f00f000f0000f000f00f000f0
abbrev q132G : Word := qGoal &&& q132M
abbrev q132W : List Word := projectDAGStock q132M qBase [0, 1, 2, 4, 6, 7]
def q132F : Bound := (q132M, q132W, 11, q132G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q132Bin : BinLower q132M q132W q132G 11 := dagShiftLowerBin (width := 256) [qS5, qS40, qS24, qS30] q117Bin (by decide +kernel)
def q133M : Word := 0x303030330303030030303033030303003030303303030300303030330303030
abbrev q133G : Word := qGoal &&& q133M
abbrev q133W : List Word := projectDAGStock q133M qBase [0, 2, 3, 4, 6, 7]
def q133F : Bound := (q133M, q133W, 11, q133G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q133Bin : BinLower q133M q133W q133G 11 := dagShiftLowerBin (width := 256) [qS5, qS11, qS40, qS24, qS30] q117Bin (by decide +kernel)
def q134M : Word := 0x505050550505050050505055050505005050505505050500505050550505050
abbrev q134G : Word := qGoal &&& q134M
abbrev q134W : List Word := projectDAGStock q134M qBase [1, 2, 3, 4, 6, 7]
def q134F : Bound := (q134M, q134W, 11, q134G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q134Bin : BinLower q134M q134W q134G 11 := dagShiftLowerBin (width := 256) [qS5, qS26, qS8, qS36, qS35, qS14, qS15, qS21, qS30] q117Bin (by decide +kernel)
def q135M : Word := 0xffffffffffffffffffffffffffffffff
abbrev q135G : Word := qGoal &&& q135M
abbrev q135W : List Word := projectDAGStock q135M qBase [0, 1, 2, 3, 4, 5, 6]
def q135F : Bound := (q135M, q135W, 12, q135G)
def q135E := unpackWitnesses q135W [49760, 312416, 575584, 839776, 1106016, 1339416, 1630256]
abbrev q135N : List Word := normStock q135M q135W
def q135C : List Bound := [q9F, q40F, q10F, q99F, q114F, q14F, q47F, q102F, q28F, q12F, q100F, q50F, q98F, q115F, q11F, q77F, q71F, q116F]
def q135S : DagSample := (0x8014301410890602406024180d1089460280184800140c06430090184c2011030580c120205060341088c0c07030140607060380605040240c0e0c0700c0a0104820120c0282014060706038060500623180c46011100880824100904205100a03038108c4421102014804104028044220108c02200814084420110c02400824104820120c028008442050201403048009040422109844241, 68)
def q135L : DagLinkList := dagExtractLinks 0x9a1342684d096524a40c5388310218c21823005e23a26e6d0d82300588a892aa41444808e21481cc2180b801 0x7946271085f61c3ca383cc707a0c0ea185c4303d47076100ee201c63839470e7100b314116203686cee8c4db1472a3134c7049085c61cb2a3932c72df0e2d51c19a3122842620c0bb2014430a4860628e4b31c97a38ad052550bc9a14d14292a872531049c2092a3922c72b68e4821cc94208a831a30e3651c70a31a1053318a443108f42f16852ab0e6751c8da3118c722d0e42a108aa3993052218e43a17864298a852868c71418e482988c430d0c61210c14198007f 11 4 13 5 1
def q135D : Forest := fun i => decodeNode 5 18 0x28e17c40528e12628c28e0da31368e4aa38a60a494392310478411e8e466391a0a6442f128e43a310d8e434390e8e62829098e4242f090a62429098861431850861419840fe0 i
def q135T := dagTraceTagsBin q135M 68 (dagTagBases q135N 0x71c3c27fe3b0f7774ff74c9a1edff0fffb09bd209e5e3df0ffff2cffd0d3fcf7f0efbf103fd213e3fff1fccff9fffa447eeef9fffffffffffe99984 0xdd77daffefb3f7774ff74e2a7efffbfffbf3fc65af5efdfbfffb3cffd5d5fef7fbef2ecbbfd8b3effffafccff9fffb113eeefcfffffffffffecccdf 68) 11 q135D
def q135St := dagTraceBin q135M q135N 11 q135D
def q135Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 1, 0, 5, 6, 7] 0 i.val)
def q135Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 1, 0, 5, 6, 7] 0 i.val)
def q135Mv := dagMoves ([([qS33, qS11], q135Mp0, q135Mi0)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q135A : DagMovesOK q135M q135G 256 q135Mv := dagMovesOfCheck (by decide +kernel)
def q135NB : Nat → List Bound := dagNodeBounds q135C.toArray 0x8e48c28938728438137d47a37647427136e36a46646155c55845445134c54754073a63462e6268206179107088008 0x222800240401024200b80228402080a208040100a2020a80804808143284107a420324203848e3040c1a42010ca1018620102b39444005e35900228c044090510c80304675102b6b0663a8244b5833902658943398811b1b13a881 12 4 5
def q135Ck := dagCheckNodeV4 q135M q135G q135NB 31 q135St q135Mv q135L q135S q135T
def q135RA (token : Nat) : Bool :=
  let s := rootState q135N 11 token
  !dagAllowedRootBin q135M q135E s.2.1 || dagLocalBin q135M q135G (dagKnownClosesBin q135G q135C) s ||
  dagRefBin q135M 31 q135St q135Mv (fun p tok => dagFindLink (q135L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q135RB0 : treeBlock 0 64 q135RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q135RB64 : treeBlock 64 64 q135RA = true := by decide +kernel
theorem q135R : dagCheckRootsBin q135M q135G (dagKnownClosesBin q135G q135C) q135E (dagRefBin q135M 31 q135St q135Mv (fun p tok => dagFindLink (q135L p) tok) 0) q135N 11 = true := (@treeBlock_merge 0 64 64 q135RA q135RB0 q135RB64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q135B0 : treeBlock 0 16 q135Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q135B16 : treeBlock 16 15 q135Ck = true := by decide +kernel
theorem q135Bk : treeBlock 0 31 q135Ck = true := (@treeBlock_merge 0 16 15 q135Ck q135B0 q135B16)
theorem q135K : KnownBin q135C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q116Bin) q71Bin) q77Bin) q11Bin) q115Bin) q98Bin) q50Bin) q100Bin) q12Bin) q28Bin) q102Bin) q47Bin) q14Bin) q114Bin) q99Bin) q10Bin) q40Bin) q9Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q135Bin : BinLower q135M q135W q135G 12 := by
  apply lowerDagV4 _ _ _ _ q135A _ _ _ q135K _ (fun _ b hb => dagNodeBounds_mem b hb) q135R q135Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q135C.all (fun b => q135M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q136M : Word := 0xf0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
abbrev q136G : Word := qGoal &&& q136M
abbrev q136W : List Word := projectDAGStock q136M qBase [0, 1, 2, 3, 4, 6, 7]
def q136F : Bound := (q136M, q136W, 13, q136G)
def q136E := unpackWitnesses q136W [68228, 330884, 606340, 858244, 1124484, 1411204, 1687648]
abbrev q136N : List Word := normStock q136M q136W
def q136C : List Bound := [q96F, q112F, q117F, q130F, q131F, q132F, q133F, q134F]
def q136S : DagSample := (0x42230301c0c05108a4180d06014180e030386031108c40c16180c80c14060706038060500c22060a06014301840c4630188c02206130c068300a0c070181c0426130110080510a85088542014402242218402842230188c0205060b04225108140321842054228040a002110c0e0423110844, 51)
def q136L : DagLinkList := dagExtractLinks 0x9 0x7f 2 1 7 1 1
def q136D : Forest := fun i => decodeNode 1 8 0xfe i
def q136T := dagTraceTagsBin q136M 51 (dagTagBases q136N 0x67fdfe87fefcf33dc7ff3fbff27cdf1ff8fffff00dfcffe1fede5a520daef2fffff890ffff87fffffff34949 0xdf7fffedffefe7b5ddfffffbff8fd5f7ffefffff6ddfefff7fede5b9205aeeafffffa46ffffdffffffff95cdc 51) 12 q136D
def q136St := dagTraceBin q136M q136N 12 q136D
def q136Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q136A : DagMovesOK q136M q136G 256 q136Mv := dagMovesOfCheck (by decide +kernel)
def q136NB : Nat → List Bound := dagNodeBounds q136C.toArray 0x8 0xd133e8 8 4 3
def q136Ck := dagCheckNodeV4 q136M q136G q136NB 1 q136St q136Mv q136L q136S q136T
def q136RA (token : Nat) : Bool :=
  let s := rootState q136N 12 token
  !dagAllowedRootBin q136M q136E s.2.1 || dagLocalBin q136M q136G (dagKnownClosesBin q136G q136C) s ||
  dagRefBin q136M 1 q136St q136Mv (fun p tok => dagFindLink (q136L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q136RB0 : treeBlock 0 64 q136RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q136RB64 : treeBlock 64 64 q136RA = true := by decide +kernel
theorem q136R : dagCheckRootsBin q136M q136G (dagKnownClosesBin q136G q136C) q136E (dagRefBin q136M 1 q136St q136Mv (fun p tok => dagFindLink (q136L p) tok) 0) q136N 12 = true := (@treeBlock_merge 0 64 64 q136RA q136RB0 q136RB64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q136B0 : treeBlock 0 1 q136Ck = true := by decide +kernel
theorem q136Bk : treeBlock 0 1 q136Ck = true := q136B0
theorem q136K : KnownBin q136C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q134Bin) q133Bin) q132Bin) q131Bin) q130Bin) q117Bin) q112Bin) q96Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q136Bin : BinLower q136M q136W q136G 13 := by
  apply lowerDagV4 _ _ _ _ q136A _ _ _ q136K _ (fun _ b hb => dagNodeBounds_mem b hb) q136R q136Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q136C.all (fun b => q136M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q137M : Word := 0xffffffffffffffff0000000000000000ffffffffffffffff
abbrev q137G : Word := qGoal &&& q137M
abbrev q137W : List Word := projectDAGStock q137M qBase [0, 1, 2, 3, 4, 5, 7]
def q137F : Bound := (q137M, q137W, 12, q137G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q137Bin : BinLower q137M q137W q137G 12 := dagShiftLowerBin (width := 256) [qS8, qS18, qS17, qS21] q135Bin (by decide +kernel)
def q138M : Word := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
abbrev q138G : Word := qGoal &&& q138M
abbrev q138W : List Word := projectDAGStock q138M qBase [0, 1, 2, 3, 5, 6, 7]
def q138F : Bound := (q138M, q138W, 12, q138G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q138Bin : BinLower q138M q138W q138G 12 := dagShiftLowerBin (width := 256) [qS8, qS18, qS35, qS20] q135Bin (by decide +kernel)
def q139M : Word := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
abbrev q139G : Word := qGoal &&& q139M
abbrev q139W : List Word := projectDAGStock q139M qBase [0, 1, 2, 4, 5, 6, 7]
def q139F : Bound := (q139M, q139W, 12, q139G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q139Bin : BinLower q139M q139W q139G 12 := dagShiftLowerBin (width := 256) [qS40, qS14] q135Bin (by decide +kernel)
def q140M : Word := 0x3333333333333333333333333333333333333333333333333333333333333333
abbrev q140G : Word := qGoal &&& q140M
abbrev q140W : List Word := projectDAGStock q140M qBase [0, 2, 3, 4, 5, 6, 7]
def q140F : Bound := (q140M, q140W, 12, q140G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q140Bin : BinLower q140M q140W q140G 12 := dagShiftLowerBin (width := 256) [qS33, qS11, qS40, qS14] q135Bin (by decide +kernel)
def q141M : Word := 0x5555555555555555555555555555555555555555555555555555555555555555
abbrev q141G : Word := qGoal &&& q141M
abbrev q141W : List Word := projectDAGStock q141M qBase [1, 2, 3, 4, 5, 6, 7]
def q141F : Bound := (q141M, q141W, 12, q141G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q141Bin : BinLower q141M q141W q141G 12 := dagShiftLowerBin (width := 256) [qS27, qS36, qS18, qS35, qS20, qS21] q135Bin (by decide +kernel)
def q142M : Word := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev q142G : Word := qGoal &&& q142M
abbrev q142W : List Word := projectDAGStock q142M qBase [0, 1, 2, 3, 4, 5, 6, 7]
def q142E := unpackWitnesses q142W [99008, 361664, 624832, 889024, 1155264, 1425600, 1673348, 1949792]
abbrev q142N : List Word := normStock q142M q142W
def q142C : List Bound := [q40F, q43F, q18F, q17F, q114F, q105F, q99F, q124F, q98F, q103F, q107F, q8F, q14F, q9F, q111F, q96F, q125F, q50F, q115F, q100F, q119F, q10F, q46F, q57F, q141F, q11F, q12F, q128F, q47F, q116F, q55F, q106F, q121F, q122F, q53F, q16F, q104F, q129F, q138F, q139F, q49F, q117F, q59F, q65F, q87F, q118F, q48F, q69F, q80F, q109F, q120F, q140F, q51F, q78F, q79F, q90F, q135F, q56F, q91F, q102F, q126F, q58F, q60F, q71F, q83F, q89F, q101F, q112F, q45F, q52F, q76F, q93F, q108F, q110F, q113F, q123F, q132F, q44F, q70F, q75F, q84F, q92F, q33F, q131F, q136F, q32F, q61F, q88F, q54F, q81F, q127F, q130F, q137F]
def q142S : DagSample := (0x611108880622002070182cc06101908c0620190d088560305080560109805060308068301028020d42218301a180c80014030580c12001100c463009080440613042810c06430090184c2011108a4182c108241028301a00c820c240c0a0301c03058181c04225180d0002430190048200a1408444223180c80623108946034030980028108a410a8460b04209040a01088c0c07030140607060380605040240c0e0c0700c0a0104820120c0282014060706038060500623180c46011100880824100904205100a03038108c4421120104044220108c022041208048300a020502014030481098580e010904080540204100a4020802050321980c460110020904221008860120021108241009042050042240280028100904c0e0423110844, 128)
def q142L : DagLinkList := dagExtractLinks 0x9ca013940272804e5009ca013940272804e5009ca013940272804e5009ca013940272804e5009ca01394027260ce4c09c9033920272404e4809c9013920272404e4809c9013910671e14e3c09c78138d0a71a04e3409c68138d0271a04e3409c68138d0271a04e3409c68138d0271a04e3409c68138d027180ce2c19c5033890671204e1c29c3813870270e04e1c09c3813870270e04e1c09c3813870270e04e1c09c3813870270e04e1c09c3813870270e04e1c09c303385067080ce1009c2013830670604e0c09c1033810670204e0019bf8337e066fa0cdf019be0137c026f804df009be0137c026f804df009be0137c026f804df009be0137c026f804df009be0137c026f60cde819bd0137a026f404de809bc83378066f004de009bc01378026ee0cddc09ba853730a6e604dcc09b9033700a6de0cdb429b60336c026d804dac19b58136b026d604dac09b58136b026d214da019b3833640e6c60cd8429b081361026c204d8409af8535e066ba0cd7019ae0135b066b40cd6029ac01357066aa14d5409aa033501269e0cd3039a4873480669004d1439a2033420a68404d0809a1013420268404d0419a0813400668004cfc199f8133f0267e04cfc099f8133e0667c04cf8099f0133e0267c04cf8099f0133e0267c04cf8099f0133e0267a0ccf4099e8133d0267a04cf4099e8133c066760cce4299c813390267204ce4099c813370a66c0ccd8099b013350666a04cd01999833330266604ccc0999033320266404cc8099883331026600ccc00998013300266004cc00998013300266004cc00998013300266004cc00998013300266004cc009980132f0665c0ccb809970132e0265c04cb029960132c0265804cb009960132b066540cca809950132a0265404ca809950132a0265404ca809950132a0265404ca8099501329066500cca00994013270664c0cc98099301325066480cc843990813200664004c800990013200264004c8009900131d0e6380cc70098d8331a066320cc64098c813190262e14c54298907311066200cc4009880130d0e60a44c08397f092f81a5dc54bb02974092e50e5c80cb88296e8b2db0a5b214b58396a052d10e5a204b440968812d0065a004b400968012d00259e0cb342966812cd0259a04b301964872c80658e0cb1c0963032c50658a04b140962032c40258804b08295f872be0657a0caf0195c872b5125680cad00959832b30256604ac42958812b00655e0cabc0957812ae0655c04ab80957012ae0255a0cab01956012ac0255804ab00956012ac0255414aa80955012aa0255404aa41954032a70654e04a9c0953812a70254e04a9c0953812a60654a0ca844950032a00254004a7c194f0329d0653a04a74094e0329c0253414a68094c83299025300ca60094c012960a52814a50094905291065200ca3c19478128e0651a0ca3019460128b0651214a201943832860650c04a180943012860250c04a180943012840a5060ca0819408327f0a4fe049fc093f8127d0a4f80c9ec193d8127a064f4049e8093d0127a024f20c9e0193c01277064ec0c9d0293983273024e6049cc093981273024e6049cc093903271064e00c9bc19370326c0a4d8049ac19358126b024d6049ac09358126b024d6049ac09358126b024d40c9a4193481268064d00499c1933032640a4c21c980192e8725c064b80496c192d03259064ae14954292985253024a01c94009268724d024980c92c1925032480a48e0c91c0923032460248a0c9140922812450248a049140921072400a474348e0291b832360646a0c8d4091a0322e1a45a0c8b019158322a064520c8a01913052230e44604888191101222024440488419100321f0643a1486c290a8d215024261484039078320b1240e248181902052010e3fa247d488f9851f3023e6047c038f7831ed0a3d80c7a828f5011ea023d4047a028f3051e5063c02c78008ef831df023be0477c08ef811df023bc0c77418ed071d80a3ae0c75428e9851d20639c2473028e4091c60a3881471008e1051c00a36e4c6d038d9831b00e35c146b418d6031aa0a34e1c67898cd091990632e1465818ca831920e31e1c63818c38f1840e3041460028bf0517c0a2e8445c438b70716b0e2d2145a018b3831650a2c80c58828af0915c0a2b41456418ac03158022b00455828aa83154062a60c54c08a903151062a00c53c18a78114f0229e0453818a70114d062980c52c18a58114a062920c51c28a1891400e280044fc189f8113e062761c4ec089d811390a272044e4089a891330a2640c4c02896871281624824484388e891171a22c0c454188a811101621c144245883071001a1fa1c3e8387c830f70a1e81c3c82877870ef021de043bc0877810ee061d8143ac1873890e50a1c41c380286d8b0d7121aa143501868090ce0a19a0c3187861870bf121742c2dc3859890b302162142b44856030ab0614a34274884b0f0921211a2c220583c9f0760e0e22c1c018370506d060cc3c18c382e0f057160a6241442828810500609e0c1303825830451a08a04104481f8503a16068340b478140b0270604624074680e8101d020380c070080d8301a060320c060180b830150a0261404818080500e0a0161c0242804030050e00a04014080281005020061400818008300005ffe0bff427fe02ffc01ff21bfd837fa04ff10dfda23fb407f680feb09fd01bf9827f204fe209fc013f6c57ec84fd709fae03f5037e886fd005fa003f3827e604fc90df882bf0c17e084fbb19f701bec087d782fac0df4e2be7c87cd88f9909f204be0cd7bf88f7f01ef623de817bd00f7611ee813dcc17b884f6d11eda03da837b404f6705eca13d9017b104f6009ebc13d6847ac82f560deac03d4067a686f4b09e901bd1827a108f4009e8003d0007a000f3d0de7223cd4479906f2d15e5a03cb4079680f2d01e5a03cb4079680f2d01e5a03cb4079602f2c01e560bca8179500f2a01e5403ca8079500f2a01e5403ca8079404f2801e4c13c94179106f1f0de3c0bc70278c86f1805e2a1bc40578800f1001e1e0bc34278506f0905e0e13c08578004efe09df813bdc577b02ef211de20bbb4477680eec05dd413ba4177288ee309dbc2bb6c376d02eda01db403b68076d00eda01db403b68076d00eda01db403b68076d00eda01db403b5847680cec629d8033ae4775a88eb015d562baac075580ea41dd421ba6c674c84e9319d2213a44074880e9005d1e0ba3c074780e8721d081ba08273f08e7c09cf8039e8273c82e7415ce21b9c4073412e5b35cac2b948472900e4d15c941b928072500e4a01c8833904372080e3a1dc68338b087138ae201dc3a1b874070a12e0735bf85b7e826fc04df801be43379cb6f206dd92db9a63708b6df08dbb0db6c2b6cc36d806db001b60036b436d488da901b52036a406d012d9b15b360365c46c988d900db1c1363806c40cd8801b082360c16c006d7725ad46b574d6aa90d4c25a941351c36a302d430da76434c896960cd2b05a483b480468e08d1a09a3403460268a08d1209a220b42c668388d001d9f23b3cc667902cec199d4133a416720ace10d9bc1b374166d06cd61199c4331886608acbd11976132e4265c02cb6099565b29c46500ec8d4d9102b208663e0cc6b458ce23164e62812c4f0589c0b12c362484c421d880130e8661c04c321985e1b0ac461406c250d84a0308c261084c210183e13068560c82c15118280b04046058ac090980242fe095f810bed0d7d02af8865ee8abd61d7a812f3c55e606bc90d7900af0865e004bba197663aebc45d684bab097540aea025d208ba01173c12e7025cc08b941172802e4045c58ab8a0570e1ae1815c282b80156ec52dd415b984b6d196c84ad7c55ae84b5a0d6ae1ad5035a70cb491567c5acccb59590b261563852c5c55880eb100160c52c0c358102afe115f61abec057c84af5115e612bb4657212ada295aa2ab24c56288ac11157242ab8b55508aa61154032a6c554a8ca8c25504529d8c53596a62254b63a948952510a4a0148052900051f82a3b11476028e8151796a27214423286c65069c9fe3d3d69a778d4eb109d30d3a40a74024e6089c90d37a626e054d51c9a70d3385a644b4c298979312dc5a5b024b1149572d29e4253c04a40e94411278424f0049a8e92c2524c32488448f0891a112320a45834871090819200423e47478908e7291c62237854679e8bf411685a2ac94548489c3512c322484448048882110c121dcf4332285a31094820ecf41816816690165a0281400927fe0cfe851fa0c3ed1c7d220f8a69eeca3d5a07a128f2c59e28c3ba2c76050ea669d4033a39273e24e7229ccc63931a72408e3c31c48c3868a70130df631bc0b373146e210dae59b09535e0c6b810d5279a4583468868c04d0e299f8933c8a67120cd8299a433328866500cc029970432c086550cca41993843258664a04c8e198fc831b1262b2cc405986473059c60320bdca979882f2825e20cbbc2176842eb085d30cba01972c52d4465a410b070958232a82053c50a58814614283a24ec6c9d41133db25cac4b708929191ca222eaa44f388923111c221e1642f348485908042099a3f5787d458f8c71eb1a3c15477048ebc91cbb0376846dc40d75119fbc3381c66430c8cf18a1e30a2861400c088180822f7285de40b9c8172842cb6855ee0a9c814d98285584ee70975a1291623c5845880849a0f7c61df403aa5073870dda61a45c324905d1e0aabe13c6424ea8474a08b0e0ff5c1ec483bc70615a097ac0ed0819cf0243e02a78003480001 0xb4443805a261c02d0b10056808700b30010259f22002cb80407628c403b1282805a022702ce88c0d67c4800b4021c059e31c02ce98c0167c86c0b3e628859e32002ce18c016798800b3a830059d52002ce28c076550504b32240259a1200ac608a0166048c1b3482815902141ac80900165847e6b22239259721b02cda90016444800b36e40159022002c808e0564c88c2b2a4460d9931f82cc90fc3664c400b34828059a41e02cc9080361c8301b0e419059931006c39080165c4900b3022c059511002ca0880164c4400b2ea40859641402cb2100563c4400b28620059531802c9988016554700b28a3f059341842c908fc563c4720b244183d905201ac8110016408500b22840059041412c711001645c800b20c39058f21f82c710e4163cc404b1ce40058e41402c688dc16344400b1a6201d8c41402c610b836208301b104180d8820c82c4887c16308723b1623f058c3140ec59080162cc400b16224058a11402c520a0162946e0b1223f058910802c41080161c4400b1063f058831002c398fc161cc400a64009053100482980040561844e2b0c22c058600e0297802074e50522adc640052d10c02c2013814ac4200b0404e0d2a51806ad18a01460430091a2100d2851802890840344d0501910628050f1080287084014344201a44c380d5441c16c098b076154823a94a3915853208aa518e4560088e2afe441157c21f8a9e90e5149e0903b0ac4005853242290412056158800b0aa480d205180eb618c2360cc531a16620956c11842c188a6142c0121b026489d6b31c46c118c23610c591a1462085811244ab588e216084610b0822c850a00482c1c13c16098920b02c48a55121c2abd08f814140201a08a3005802140282004014080101a0282805010080ea3a0e034010502a8e438153b11c02800040160109019fe8280cfc310027e002113e60900afea480cf9518067b20a013d842089eb0480cf5518027a886015f947009d80100ceb4140275804035e4c421aee636057c21802bb907015f48641af4628057810c02be292015ec8641aec62e057a21202bc98f255908520af0219156011882bc191c15dc8903ac6831057622082ba891d55798810aee840857631082ba109c15d48320ae82410cea61c02b988c15575c900ae6a480ce95180673a8c0339946039ca83004c81080e6528c0731d4700ae2238149a1088e65a0a0733d0501ae4428949810882b7805c73310600ae22381cdf51c2ab3b10073714601ae4c3f057211f8a490860337546039a8628057211442b928c0736d0500ae28381cd341802b8a8c3150907039b4a301ce34148e70a0c0734906039c0a381cc5414026180407311060098201004bf0080e5d20a015c08303972a301cb6414065aa0a072f8c420ae04211cb841402b8191c72d1060397a8291cbc3108e5920c072dd46039768291ca64180e5220a015bc06039468301ca94180e53a0c1157cc7039568291ca841802b7a8fc729506039548293d6231802af08c015744606abe238456a31c06b528c015644501a6e8302c97414064b98c0b24d050b93cc41056711c1aa108c0d5684706adc441855011406b498c035a54600aa0228254e32402a708c05534c600a9a2380d3651c0e4aa8c03255070bad0848555b324024f006175a1c9009340181c91518066820a01260030199aa300cc64140659a0a015ac8ac6aa8248056e1121ab69920d5544806ada841056d4189aa5090415284626a7a041053d01882b6a92015244603ab6a4044e2824226ac12015b0c900ad8e449d0941482b598e6d5444720a8e229053b0149aa908e015184500a8a230056411806b098c0158c4706aa6240056211c06b0a8e015844700a882281ce841802b398a0d5a8c700ad2630356832416b318a015a94780a822285d5c420569fa0c23284c42aab04408540114024b80443258c42092c0115d5c72416a7a8e0b4fd0700ad28362d4f520969fa1047530851092a011056841c8e9c20a5750cc801942629056741c16b320e0f35d0603a6a8301c94414064b18c13391c820ad0c41056761c1aa108e134e98735acca399c9441496a198e4d5988630aca429b543118824a0045750d8805a8683005664242aab9920124c03009240180565418024880601599c900acaa380cd65180eac28e0158887c3a98a38056121f0eaba8e0159187e0ac6a34856231c82b098a4158045e0ac023e055931402af9890b5594801a48a300d5631802af28d0354cc500aba6282cf351802aea0c0b4194601aa48300d5031416ab29201570c901a9c630055831402ad9920155cc500ab88388d2941442a790e2150c4700ab6831854211882ae3920156d8900ab462e048d00882ac88f015044501aac8408d4e418569f20a23230c420aac440854e218529f10a215004600918011055841c068ba0a03230c500aae831055862082aba90415308611a206200488008967820a015508830aac830254b3200691b0e015550700a94630055662042aaa902322d0520a96631054931482a990dc94f88620aa442f0545214868b28c015510611916830055121702a998a01548c600aa2628055010a02a818a0153d0900a9c830254b32402a6a0e015310602a90630054f72402a7310415354611914829054b32082a418a494f88822a78429054c51c068aa8c032290604a96e48054b41806a4a0c01528c901a90830154831c068da8c0151c89c1a92a410d4851882a499041520c620a8c447054522082a210dc54f08620a94a480d1d51802a4a0c055214701a38a3005484180e7f20a0151cc900a8c6281cf851802a2a0c01510c500a82628054332002a018a01508c800a86c40054252002a0a8fc1501472190c6210486008867720a03218c501a7e838853f21c429f190014f4c600a7e848053e324029e18c014fdc900a7ce48053b227029ea92014f14700a766481cb051c065728c072bd0603962a301cac4180e56a0a414e948009c8228053a7201a94890014e047029420382d334149a9508e414a045209c6220252d2248e9720a453948520a7222f053922092958904f4d10514a3044114d42140a899084934c87029a643014d22180a6a90e0545885029b04301519214029708b8f4d187e2a284280ca22101a9a08fc12880506a708482517224029b9080125c0402a6a42014af20c024b008054548600a6c42014b020c024a808014e107249ae43914d6218829a908053b883009280200cd9218029c28e014dd8822a6aa300536418427708a012c04420a6a83004af110029a3101527d8700a66846251112412688901527d8724a2024024d011c829a3905527d8820a64624a50f120926788e054344320a66e4125121208a87086414c98720a6242085301088298a0b014c0c490a5e21f052e414926588e053204527a5883014ca118029730e4f4b1472299222814c731c2a8d112014b086849c243825222281270112014b48680a1424e052c7208295911d74850814a4a4401521210929191209388880ba42c480d26518029090a053e884099f42485d2182402939120148085029f2420151b2140284891854748501a4ca480526224028f90a013ec4802a3c42805071230294a0c03465060191c8282cf1318028f10c0146484049e2418048e010029510901460830091a018052942402921120145c84009180200523224028e90c053e08500a2c420048b010028e10c0145484009140200529620464718a4146c85249e04200d19518064718c034450500a50444051320c02440060b3c54600a4444905276208292a8c0148cc610a0824734f9120827508a21499c810a4aa400d1a3144647988253dc85049e2419050311f9a7d08e414918810a46a408c8f314928310bc53e085249e6420a4f0210068d28c01488c61191e63025052170a90a90014850900a3e82814fa224027d09001485c810a40a39051d314427f88fc13e44720a3ec39951e518c28f18e653f487e29ee439150c21b8a7a107c53c883329de419050c11f827e88dc13dc46209e822f04f2114c27788a414794600a368301500227028ea90414714620a3684114fe2238a7c1104145cc500a34a300516318028a98c014694820a32641051431406449880144488e49e244114ef214028ca0a21460c4e0a1a427051751cc28b20e614550531912621051021f927810e413b84520a288280513323864498a0143c88e3944220051231e4288988214408400a1e419050e3238286910414304400a18620050b5184284188214044320a0c248050b723828529061424c610a0e620850512082800864340d0500a0824804ff1100a7b0860142588009fc22005086238283a8e2340d0820a0624104fd1100283290214154710a0864085033104281087c53d84320a02c47050051c427f990413f8c5209fa62004fc1238a7b090533ea09079f4a3034f9224027c90a013d484009f042804fb7209e7d2904d3e888209ee42804fa720827ca10413e106209ee82804f6223827a910413d044009e862004f3324027918c013cdc9009e4a3004f12241267110013c0880499a43924cc21c027790a013b447e09dc42004860100278b90213c188009d823f04ef414027588fc13b8c5009da62084ec1208275886413a8c9009ce21e04ea5240273087813a486809d021e04e7420827308c4526807039b083014dc218027290b0734505029b642814980180e6720c0536886009cac391cc9414026188fc326d05009bc43004d821002671060139105009ae4200c90314026b108052c483009c444804d5210064d98a0133484009c884004df220064818c0137486009c662f0c9b314826e10a41330840095622f04e461c4a4f00c4136c84209a841804da2148269908012a845e09c664104e122082691060138089209c462984a9117864e9882133883209c4a480c9d314026690801384c5e09c06298c9d3148266108012a045e09bec3884da3104a5c907c537946309bc63994c021f866010dc730047e098023704de518026e20a01368c5009baa3104dc420826d991c1368c82298244714b8213025b88dc12c446209ae64004d9418026b18c052c486009aa62904d3310026510bc131c853094e22f04d9518826c19043264c4009a244704ce220826490b8730848e292003104d841482699880132085e094c22f04d761c4a4980c4135946209aa8410c993100268111c1334882098c24704b311b825808c4524406209a863f04d331c8269189c3264c42099e43f04cc21c826590dc12fc46e096422f04af1148252889c7288442292402904d131082681084133c830094822704ce414826698a41330c40094622f04cb20c026519041324c50099044104c51238263a924131049e098c2181cc03100a5b085c7308c42098c42104c5113826208861308c50098222804c3112026120a41300440097e21804c14148260188012fc830097c82884ba110825ea8d012e4450097cc3f04b8114025ea8e412f107e097641884b41088259886012ed059096e22104b210c025d28fc12e5072097083004b720c425b08fc12d442e096882c84b32108259106012c0840095c41804b12148257908012b445e096262084ae20c825818a412bcc40095c42904ac1178256906212b0422095441884a91200253884412acc40095442004a610c0251884012acc82095444104a81208252886012a4c80095041884a3108825399041298882094a41804a4123825189041288460094483004a25181a509900d278880093a430048f118024e10c01285470092e238048c1140250b1041258460090c228048b118024a88e012284606936440348e120025000f81250460093e6470499214024488a0127cc42693443104982109a4688c41220442090e228049e51c024988e0127988209388288492118024ea8c012710600922238049d520824e20c4126cc8209326280490118824da0a21268c4e09328280498323824b18c01248860692e6390495318824a18a0d24c87209224310490218024bb1041259460092a8308486114024a20c0124d8820924a300491418424820a21230c50091ea30048b318024518c0123d482091c6410489314024398801239051091a627048c51cc245a0e61229053090e62104861148244a0a01220c8e090e628048631429b3b9206d9d470680a24804051140db2a8e00ff845005c821802001080d8200a0481003085e4e41520f620ae3619073034c71090a624a46a120e20588e251a043367f204102e1004a97eb904b1c4c83583c638a46b120ca3488660b80012a74ac41048561c96382104121084128cc2188481108c16f80241211058090622c835300c016f0024120cc4328ce421048020c8241089c5198442090282c8480216023f889c0b7402003fc0081af8414823f18bd0dd48718818238941c114c23e88720b7001278e68309af6310a1da90e34e9188208fcc395c1f5209e39a0e42ec485105b2009536172419fd812011f587278e8a399af5414a1db18e62ec8c5308f8419047c212016b00400d3c85058dea4852fb720de27a8e42bc1061341a8288b743185a3d891ccfc408207de0211b6051c023d08b80fb805035f46288bb3214423db0e4f1d94731768429847a2105a3c811c11e007c68ee047044801b1e39310611e5c8208f0c38034d10c823b8104112006078eac419ba351c0d7ca8c431d908997e08389b8b4184569a0a211d888987e0438938b21841698844113c060b8ca850cbed4244dc5210231c907118ea8348ad24146a3291430fb48912714440847221c423a90d20b4842208c004e42db824823a113cd05c49205a2218047300a216ac94411c9ca2682c251045f027056328c22cf906018d88290471217823808516fe9890167e830046f318055ab0e02c9547028b44560325114015a88600c3805018da036046e013023680582ae587016648382c5e31601590860119442203f8210043b013056028c211b105e08d042f54091240157886007e4420155aa300c6a42784fba0c011a889e055a21801f71080d1200a0489003008d68448abf414459c18a011a8c4205582100469427823419244d4887208ce22402ab1080233009010e403c08caa498abd518459b20c14ee987fa710c39bc6441ccddd20d66e2106368c843993ba21ac9c410c61190843b5790485b347245e323100acd14725578a305c2f420562320fcac59072585e830b463224423190a2b17484928ae420c2cd82482323100118d492364ea391ab7518023119244c8cc7228b244f14572248a2090fc4c34872155462082aa004855420a00aa002008c2a309b82314c55398824e0845308b621982a70048230b91c118148318bc6419b81318462f98a62a94c4108bc2419381118422f88a61168433054a00953ac620855218820a90012a68cc48845e620422ea1222a8d05146604310459210922208dc8c5046208b8227145611081500040116dc9e08b4c408c594248d90a0c42a7d05008b24491321218822c093c51584922880237130b118814f80410a7a09218aea491b2051c854da8c0115cc9226406390456227822a912450fc87e2614439029b10c062998e22a68c4108a6238829a004822a10d0114c468052e0100a99414422a1104114c48208a42213412020854b20a01148468052c0100c5151c822888e41140072a68f0500293210021688802a49870287a6460292210021108610bc5c82089ec47520e6209dfb29053029071151e828c40a21c59fb09040a3c422a6c4e483bf4624058da0c0cfd0490063622052be824699bb9200a3043008980470a8b5180a1c10f80a2c43008960470b194180145086007d8420a5f8c40844e61e4226b11c3130c831512620844c120c22588660a240128510e410a8841441440844112803d150e8288449023821380f8112006c188e63c8c3331c4dbe98a630e8832088e23c843311c49be88a611084330874210d3497244223292230ed052186e62f233121c822090a410d4838088a23f231511c822208bc10fc452088621c843310e0620a9246c7d472088464f0441224898f90e4110049e087e249043e11f898488e410f44410870220043c10e421888714ec188308768419b7c418c21d191c30d8c4e26a84310439113821c08854ebd883086e8419b7b418c21b188410d4882086824704331208219089c10c4442150aa30043011729d731042a18c41682004104304208541b0e010bcca0185823053487244217a9222a11461085c419042d11c821608a410a007e084802f53ad724854128c210b4c92681e4491b781148215813c109c07c084602f04220148616292410b0c92184c23f1b7811c821300fc4de00720856031042a6278214a0d22a050510850449340e124821380e0109804214fea30042541f82121124108c0720844239042101f861000d8108002c34fa830041f41629fb892009dc42234fca310b974188e06a0a0107885ca7e4250027610c020e913829818703804a301bf34180a0118a04fccc4004c02184366424120199204d70c8004bc2181a5d51c05ada0e04d6cc8017fe6381303318058190e0097443034f8a311bf64140a0118c4107086ea80e248025a10c0de600dc69ed052172a6291c0b31009fc10a40958420379602f02551100d3d28c42e51062381482813f3318812a08606f2806e3818620025310801290880705d09234f2830041c324812888406fb009e382cc5102501100df5815c106c49e0834226041910f020c00987055490a80e8481c074140d33a0c08e14873082843083c200b820aa100697106047084388c01218420b90b2105885307ec23803c100b820aa8c6af1105e97a6624841311b820888c60fd4462378802f03d300f820a3100300587234c4a3013e021f81f988e50ce90803812828235531c81e90098104cc70082422c841152002079064104046e081e439040e01f8206a8d2102946108108381a6f414a5b998e27014c4108084388402214c1f8885c4818422077e0173c0461c0d31a0c01018c913806620840a51c0d3220c0100486107e021703ed108c90488440ef802e7808c41040c5238205a8fc10294720812841040741c8d2ba0c02d78c6137fc620840021841fc88fc0fd847207de21712051088df4811c0f4003e060801903bd00b811200456d058800812a30bb86314cdfa18820fe84810810c38040751855e1a0bc0fdc47107ea23803f2114e9b23920101989134e2a310b984188202a0a06fd0c50a74cc411c0561c8e01a9066ff9461080a8414ba641c8dfa19046fecc7e37dc62f0a0a314820190e60ffc85307fc42083fb12381fa08e40fb842e241421104047200201a0a20ff4c4247b443e04027208200b104100187034bea3003ff41441fe18842fa888e27b243e0be2213858310840fe048e07e624103cf0138181808469c1462874e8410b9641881ff20a00ff4c8207f86310b0621888ff88600f3804c07f641883fa52401fca0a269b4c4207f022183f75200d3628c40fd946107ea8381a6b414a18e18e20fd0c4107e642983bb00b81f9290469a146007e2c3903f051cc1f7a8c269a9052173262983ee31041f6b10669a5462349a628139211841f508a20fb044907d6221824b00489c988a60fa4431049200903ea5188d2720a04f7c46e049001003e931009ad10c4091c020349883003e801f01f300d80fa106107ce82c83e651881f2a0dc690106007c84361a3e41809c808e20f8846107b021483d001c01e980e06918c4207a823883e1110c1ee88420f7042107c8a4103e3120c9c888c60f6c421348aa3103e331b81f010c40f5c83807a821c03da21001eb10700f89872347ea3003e132781f011240f6484007be24f03de11f81e780e4691105207ba64703dc31f81ed98bc0f6887226b243103d921481e900e40f3806207b0a319a4341481eb91040f5887207aa24703d412081e880e40f3406207a683803d210c41e888520f41461348282903cf114c1e708620f344290798a3883ca5184d1a20a40f2447c077e03803bb01801e528e468c9060079023f03c202001df00e40f31c820796a4703ca5208d18a0c02d60c61078204103bd01c1dc198a60f100803470a310b8c41881e308980f1443c07860481a3731081e290e22e388430792c3903c841cc5c690860f1d06e346c82903c6320a5d598e40f14882078003903bc01881e221000f0cc810784a3883c1518cd1aa0a50d2cc71078021f03bb01881dfb0e40ef9473077aa309a3341485c798a60ef043e07760395b1e620558f20c408bc422077201703ba3240117086008b0430077001603ba524011588600edc02cb698c40ab4c41881db886208a4012a6e4c409baa41881dc086208a0012076e220022700801dc98800edc44036e283103b932089d090c4cee0482368a83103b8320899710c40edc482076c844bad841441da89100dd44602736438839921841da10920dd047007662240b4e31c056ba8c20ec885e07622140b5041c05a898c16cee0a05566a3829fd51801d82118ed5cc706760e4133af62381d828e20ebd46996f46413b7a31499a489040d24452862a0410b1501481d718b00eb4c5006902385a95824554aa8c4ceb5082075a831334712081a388c56a9a091554ca314b804209dc020c40eb084c668c2410346118a18a01042c50062b416e4933a732481d318a00dcc480663823803ab32219a588e10dbcc80663c23803aa11221d49900cd3047006e42300ba031801b888e00d144500754c391a2a41499d498e42e88c526698239034511485d4a9102dbd4600752244036f118019e88a02db9470b6888488b9f41c5589a0c22858c42a688448839f21c518990c20db847006782280216008a90d31040ea1471b7348412b6e41c157620a56c74c90142c629334012081b408e00cec45286220414ae7824a90d31240e9908056d0838339822041ce90e20d9c470663623003a761c95afa0e4e96506006cc239033a11801d439240e9d89215ca8301a03414050098c00e70871072c430930721441b288e00c6445094dce415b9a620c1d330e2cd0447006c823103a561e55711884ce5c863072a421b33e118819c0884083c022b520e40db1d620558ea0c4aa4105267284398394214d99b88e40d88462066e229020e008a57bb9040e9188e06c2229333f12019c591060e6c86306c0231020d00899c511260cd8460074621c0b6a41c01d088502da98700744436032f11801d008500e88c60065c22833a161c81d0a8c2ce80c720740629332e11c819708a40e7dc9216d2c38039e51c4509a0a48cb4c9226586292313224898910a40ca8460073ae41039c61c4db4a8e06ba946207368370a13418898390c4ccac4820652231331102081cd31014dc10a0a686650035f120010580600e69c920732a349a0851841cc21240e59052670c649039322781c790bc288885206bc23803060148105006029958700728828338532801048060682147036ba830035d120010400614dc1c910730c390a7251841cba0bc0e51052071842f035c11c810300600e5987236baa390a5851801caa13c0e510926708649039222781c810fc4c1c87206b6239020500c01c9a8c4293d0510724621035a11881c8a0d229090510720621035911c01c7b0e40e3909e071a83f038c32499c191240d604723680a40436b42401c319204cacc8026224401ab151c0cfda8c02d590702652640037c223051110e16b3e09107128410b8741881c419200e14c8266682410327118998b01042c34062a5df0489acc51881c5a11c0e290838428841038432081c09138ccc8482064a231030e018a1b5b9020e254923688a39421442499c399244cb4c72070044f337e22481bd10fc4c4c8726666240035711c85ab30e42e1d4923658a390387324899618e40dfc89e06fc449037921f898910e40d58472064823052cb82441c429206b2d462670e8410387418999189040c8c462661a041030d018a139c1240e19c81070aa491b4351c81c221240e0cc9e06aa23903827224d5120a40e04c900700639037f314999808e40c844526628039030b014a94ec1226a7546266fc841037e418999009040c804626614041030a01881beb11c0df147106f6a34837a32081bc98a4ccc448206a8238031f114998a81040c2405206f00181a8051881bc10c40ddc06e06ec02e036d31819b9b1040dd548e15d683083744164d08a0a2cd9cc8206d8630036531081af10c20c1004204080115ac88246da13920ad094705590a312b1841c19b599040dacc6206c46204a7582499b839240dcdc8066cc6490364314198e090068c146206e483f037141b99b798e40da8c62663c23952fe720c1b83106ad0948256308411a1141899b41904cdb8c7206d2631036331419af90e60d748633672428b31d11c810180440dbd88e06dcc41036d51881b628c00dad08306d48348369418450a9884cd5c88306ac4218351114418d08a00d40443069c2118201008a57fb9060da188206cec390366520c1b2a8c20d9107206c68301ae941481b119040d84c7e06c062f0a1531499ae10e60d6c85366362390353117818c88a40d3c4410400011035f72481af30e00d7547114e8a30835c42481ada0a4cd54c9206b444f035921f01ac10bc2894852060602901ff00c0d9ca8e06b0546206ae841035641881aa99040d5087c144a431035211b81a990640d4843303fc009035141801a820c40d3d050669c841034e41899a6811c0d3406e067a628034c122018f08c00d290910688838ab174184562a0a20d08c900678628033b310819a91220cb48714620430831d11c00fe80440d0d063069682c8341320019d18840c704620694e48ab3551c855d28c00d2507e562e8390348418459998c00d1cc42066e6200334224419390a20d18849064042081fc0088d16a8c02cbcc60068a224034472481a1b124acd5492562e8490340324859518c00ce4c50065843883262144986108207ec0220684c40834152001a020c62b09051067e628833e313819b98840cac863064a421831b11880fc80440cf547f0678a398b3341cc597a0b62ca905313f0621033321cc19790b60ca88530648421831a11480fc00440ced8830674a410339418855720a00ce0c8e066e641033631444fc18a00cc88830652431831911880fb80440cd5c910668a488ac45184199a0c00cc905206506390323314819890fc8c40872066042f03202148197a0c00cb8428065ae49032c51c4561a8c20cad09206548300329414819419240c88c524620449130c2148193a9240c994721568a300325424819220c00c8cc9206446390321227819011240c7c87e2618439031e623818eb1040c71482151a828831b320818d18a00c64c4203ec0110b174244589a0e22c3d06106306480317224418990e20c3c8610630c408b11418c18890c60c38843062ee488316524418818e40c34c52062a43f030f21c818a10bc0c288520626e49031251c4188a1240c40c920618629030f224818410a42c354921618a39030e424818699240c30c72061644f030a224818490fc0c208723474830030721c418310c20c148510608238030100b8183b0e268f5462060a431030201b818330e468ed460060a439030311c818228c268f10520606429830000b818108c60c0546334728290300018a55c4940aae1470459a45012cd214094f1080cb34490059a238029e1181d653120ab294a0459445012ca214196509200b2846025fcc4032fe428116291408bb084005d824002c5118110b01000858040459e45012cb218094e90a04bbc84005882380273118010a00804b0c86025d4420123d20c017509000b0c470047a2281213020010980814bb90a094248405a913281164914109e089045dc420129120c193c0940cb1c490042402022ff520017fa12089c489004e22280ae651c0d0128c02808c7024e04380270114117fb904680946205fc8412275220893a10c44bac840251a41832c8120817488e00b0446204782280230112090a80e04894062042202052ee8244d7728c4cbed08e942484102fb31b9d0918c489f088224f8431228f21009479060c9bc490658024102c0118813788a0cbe044805f021c02ff720417f28e528490924598449129020c19390924cb0848005ce239026e114017b8870886807255c682902fd222113f10e449ec85225e441832c611c815f88a409b4440041e0183277128013608c16a460915522a31227a220893d10c44bc48402510418326b124195f09040af846204d6228022f112017e0870083804005f664922d3224817d10b04bc083004d4220020d00c116911440af447004d223002f910e193b092409a045035b482902f8320817b98e48b4488244fa4391279214817b091c0bd445e05e802e02f3013256a4124cbbdc9205e2a3802ef41c5d6a20c28ac889244b8440125c218092610a04ac884265b624f32d5124c14408a00b6c44e05aa221b2ee720c17928fc0bc547205da83082f04164d0820a20bacc61455e441225a21c892b90c04ab484225c841932dc123997088fcca3c4720448021020400c8177b0e6684106265d863982ea318c17498a2896487224b043112ae21409729064cb8847e6520239020300c81773904eb5188205dac381a1041c017418a22864c4124b643012b0214051310800b9883265c62473291120814708c00b6845c0446028020200c817639240bad87005d4a38b2e7424850c98a48acc892256242902e5210091d1060cb6049e051a23002d7117811e88a40888052040202002e951c017428c40b9d0821432631225e220892e90c40b90840251441802de11b811e08a0080004045cce41a2e5620917230e44b9146125ca83082e6414d9721904cb94c7205ca62902e4310916e911c8a2888245ac43f223a21c896b10bc48e885225ba427128a210996b091cc8e848265ba23f328a11c816e88bc0a2845205ac227023a1108171b9060b8988205c2c3902e041f816f98920b788334558241225611c895588640b7442203fc0112255320816e30e40b6d47305b482902d9317816c10e60b5c85344a62391251114816b08440b5588344a46411250318816a3103486187105a0a4002ce424416520a28aec89044cc44002b8210994e09000a44462a430c4102cf520816419220b14c5145744482265220815990640a9848e653a241029511c414808e007f403205a904902d3627816931274861892059883882c9414515c91248990880245843c02d121a095a90840a9448c051e2380288118016839040b3d883059a84182cb418d15e1104899c870245c43512b7210816741220b358821576a3002c4318415f18820af0890056e428129b210015910640a8c48e053c241028411440fe00640b31c820596c4102c3318416098a24ad0850056241902a2123814e89040a0044103f601902ca720c164b0e62aed482058e6418ab031444fd18820aec882056c42802b020c8154891c0a8447e0538239029811b814a08c60a3846203f401902c87244163a8c20b09060058082902c6317815f18a40ad4852055e420228c20c00fc80800b158830588a4182c3518c161210427e8c520574441122d21a815a10a40ab8840051a23101f80100160a8e42ac1460058084902bf327815f19240af4c6113f463002b9224815690804a2c830344622801f7010115db9028ae98814572c39a2bc51c815e21020aed051057462882b9310d14290fc8a0c8734540427129b210914b907c8a4c833451841902a011f994d88e40a5c46e0526231828c1188142889c0a0c4430570e4192b561cc95ba8e40add082256883102b6414015a99060ad0c51253e447129b220895410fc4a5883e2524419928b20c8154091c0a7c47e0536239029611b814908c60a2c4620566c4182b2420c158a0c60ac1051055e64102ae314015698840ab088e451844102ab213894590840a28462344c22102aa51e415498820aa0432054ec4702a6520c152a8e20a91469054664182a2314c15098820a80482053e219329c720994eb1060a79083053a831829c414594d910448ac86a05364210288118814d291c0a64c5905306208297120814b08640a55c920528a308293324814918a40a0885205002290291720c14831040a3d872051c828828d3144146110489508720516421028a20c814488fc0a20472050e22701f600c814318dc0a144820508a490283324814110e40a0447e0500239027f10f013e28e209f946904f4a309a78414813a990209c4c4144c6440027d21a093010a40978832047022f120601c013d28e4699906024c4430024511f890480e409f1c8204f6a47027a5208d2da0c009d0c6104e0620925f218013c90b009748320496247024411f090280e009ccc5304d66208267220013110a40970832046a22f1a7861ccd3328e4696d46204f06418a0731041331104098485004b64191a4a123812508fc481c06204f0a3102724188137a0a009dcc5104d66280260218812d108009d883204a8418023411b813ab90209b905004b2420120b01c813a30e409cd49204e48490a073140132912409608402476418024f127812108fc08f44722410039027161cc13828c609bd08204dc839026d3238136190609acc8204d462f0269314c50398a4099088204c6439025f214812b908009a0832049223f024111b811e08c408cc45e3446229120a0188133a100099905204ca6298264310412a106408c845e44c6c3882633105120107c090046e24c0c39926251c892fa8c4098908204c28280260320c12f9882492088e249c43f123f20f891d9064093848e049023f023f11b811d88c4097987304baa31825c420812da0a40968c8204b26390258314812b9880095888e04aa4418254220812990fc094887304a242f0250214c91d90a4093448e0498241024711f811f08dc08e8462046222f1a2611488ff80c46928c42049e421824e1108126884409308320496829824a310812490620920442048e211024651f8122a0e60911061048682c8242210c12090620900472047e221023e108811e98a608f0c410476429023a20c811c88bc08e1873046e83f023641b811a990408d0883046641882321208118884408bcc40645c448022e2140115908008a444c0460628022d214011508b808c1062045e641322c2209914091c08b9082045a831022c32081159104c89c48e0454831022932081141104089c482044c8300225318411208e0088407c044ca310223118810e807c08958720444239021f01f811228c2088d0520444629821b00f8110a0c20881059043e421821e41b810ea0a4087085e0436031321a724810ca0c2085d051042a630020a218010208e007d845003dc0273218824410c28c4c850c820428631020e31019049104082486263f824101fc118810d3904085d062642c6410213318810898a0c82c882041043131fd120810188e007ec46203e8037021961c810c2924085d0726424649021031401061880081c860040423901fa11800f980d807b004c042cc418215518810a2106084d0630418621020111880fc08a00849c83042283102104148107991c0838c82041a62f020c314990310e4081485263f2239020011880fb88a4c7c408f03e0026820b620c10528c4082508304108318207414410319040814c4203fe2313202720d901b104c8118720408a308203418410120a6c800c826402639020131481001884c7fc87203fe42931fe11f98fb08e407f845e03ec22931ef023d8f5811c07d406d03de02781eb01380feb10607f108303f683181fa41440fc990407e0c5003ee62101f611880fa88e007d0c6303e662881ec31040f9213c07c4c9203e062801ef11c80f728c607b4c5e03d862901eb018a0f430e427a1461637c03901be014a0f530e4e71d072124042881ea51f80700864c67007203d2e41399b520846f98c2037c432633604150ad720dcb03104e77548e73aea41b9e551f9cefa8e6e6694725370841a97441cc45120c22745059139a829985e41468f399062378c6133cc621a1b8220d0ba10e6257486113ac42991b7210c8f31066c58048202ba22100de10c80510844c77408e63ae041b1e501f98ef80e6c66807203ac02181d100b80e68046417802263d063f01e831b98cc00e406600629161049d10a7248cf3b904e5d989333ccc38a95a5208c6c28e0627946203ce849490a42094cc9924a768c8e33a0637086331890bb110625d486303cc42099e220e48ca9062c56849202b222800d81100cea886402e4430013c21131da02798cc8104078806e132a03101d50144c5c80a0074002e20c601140af824e88439248799c8223ccc38990851c4457a8c6c7990928210841090841880f320a48558c8222ac63121e022790ca9124876088e817844111d821b845e10c4478085e232a429315612480ab08a402744302398211005c10818ec013d42f009263c0047319502080f000dc065406203b002f18bc01480e600624170030a156e41d10662080f2b0e4079107e5382641a97a31cc0f198920788833436c241a17311cc0f0889246d443303c0211b153020806a80440270012a155049d10572480efb90565ed89252f2a4198ff51c4c5328c2246906142e4641b15222480a810a40350842013641931d312480ef09040748452039621939c20208c5200a445ac032a206c4101dd61cacbea906e711473314a82901dc31f80ed98bc0768883823e439891c214d0b808e645b845303b221c81d8108d8aa81040268012a204e4901d7720acbe3126e70d88303acc38a9c0524848da0c6075505142de641916d318d8aa1124034c842013241901d412480e989040748462039421929bf0248c5200c446cc032a150e41d10162098e8b0e4e71947303a2a3099014184c5420a6c740c83823c639891e314c0e81886c73848e639e23f01cf11780e7089cc53c082029e02150a7824e8803924c735c82738ac4181cd61c4c8028e2629d463823a841891d418d0da192446d0c520398621314e22480a710a40348842639424931cb12080e588c40728452639004f21b302498e4811c85ac0820392037116b01880e400bc46cc052038e03c019c0182051c124071989e038ac49d0626249cb4292566e509392bc840992941e4c7620e227110691386831889641468dc91270578881225243c90ec21c40e210d2070c8632378421b168124804b0844c5240920356046019b01c80cd00e00708062032003050dd7246cae312063bd4731122a3088cb41804dc20a42700c61138262f2997314887790e606f0853037042081c120e50cb90634570490019622001c010c80488844c520090033203900c101000df80640660070037c01c50948246867392346e5c831362c4151b1524444a28c223390611372829a0c831c88d818a5462088ea30a441a18c21f906010e486a485e234e42921a521390cf9086865c842636024100c8110804708608610422035204731a702080d280fc067c073032e039098801784c280a6063004e0180021018400c50de805c06f4029816d04991bc720c4d8310466c1492318aa39088d51800de21262315061236064910c531c88d4113c469c892235c447118b21f885e90e4468c84e233c421919621080d809040314442011a21801ae02780d4011c069c082034603f019e01cc0cb00e4062c04e017a02111bb00b80dd805206e802322fc011017e008688cb92606e549331dca39888f51840dc21242325060036e82910d631c80db113c865c892036a42f119621498b2892402304300368211005b10800ca80e461a80520314026106700c00d980450255c82a254c47d0ed620dcb4a90406c94700362841c96941c4c9520d663b5063112a828b1b0220c89410d643a4863036042181af51e4c7298a6222cc4121ca22981ae10cc04580240674472035a03f01ac623a88a290606ad4710354a3489a9320cc7398a62228c41035224190e7114c0d4086602280128112e415127623e8733106e69d083324e83598e6418c444a0a2c69c883224e43590e6218c0d390860224422032003101a652380d028dce591082134a64189a4316444418820694483034822c81a310cd8b201040220012034404609a101b00d08058068001ca22ae49396362484cfa926221d461033e649819e314d8b19124021c832033a249098311480c18864638405221c201950a9720e895b11d44118820338c3f019b61cc0cd30e4e545482132e841a97141cc44320a20664c83033063488c431444ca9886065c88342e24398196210c0ca9066c5444820188219008610880ca011c064c083032403f019101cc0c800e4263c04e131c021818f00b80c700474461883131884198e4418c4c51884063488e1312427018c120c87208c6062c4430314218818910a688bb106062108331c6831888541440c388dc061844e62c40415116724c0c2a92663894731108a30818432498b09124060c4720304229018102780c000fc438407202fe02f017e014a86e3923657d89132ecc399883518847a20c4658105002fa637017c318c0bd98a26544c5002ee431817421040bd107205e483302e2418d15b12400ad08e401f8422326e037017800f8099805c65a54903104a3108f6418ccaf20a24598c6202e2421007a10c0c9b00dc04f804e82bee40995f41450ac188484f487e8288427015811c803c8860651007e027a0271177720c4b33104255d87232cca49087851800bba126655d05122cc649115731088a5913c252c88e227843f10ba21c849e109c22e884202cc241015711c803c0860652c09e0296047193c01f8c5d00e404f004e01740210176720c0bab0e665a14923102a310174424a084a10423cd06232ba8282158320886b98e4455cc6202e644f0172224c0b8912405c088e02de441816e21b80b690c622e886202d4249016512080ab08e401dc430329a04f194902480a5011c650c07e3178039193501b8c3500c404ec04c02d8017016b0088cb3a101456cc8132b6620816a20ce8a108dcc4b842e3284037012e00b80b4a8e205a146302ce8381880414a06798e26570c4141d04318166214c0b29066059046e02c6231815111880b1085c0584423326802f013900f8096805d441d88202c0c39015f520c0af28e6057546102b8841015b41c8c3da0a40568c83922663988f7314c0ac9882056087302ae429815620cc0aa891c055048302a623f015211cc0a888e40540453029e217014e108c82e8844653008e3290041013800f805c806404b002e00ce011014d414cc3b1884053083121e4229814b110c0a5084601d00120292a31987541480a41882051c06e028c02f014500f80a22906050d4630284839187341480a0911c050087e027e42f013e120c09e88e643c44630278229813b10c409d085204e40720270031013761cc09b28e604d546302688411871414809999072448c7311e06298132123809888dc04c045e025e21f012e020809680e404b0062b1a2e48a8d151c9461a0e404acc406254448812a2144093908201c0422024c026012300ba888b106636d06202566413129220c87f10c601b8422624a047012200b8036886004a9492319aa39012942480941924431cc72024e44910bf21c80360860c49009e02420165110620cc8720c40498c82024a4410124120c87e08c6048443100d6009510f620c091a106643d06362446410122310887d90c4c484482024222100e011c009008b0c445c9eb216e493113624808fa93c0465093113e830811e416408ea0a66185051621464908d931800841884c3bc89301fc43c90f921c407b90c20470859023642990bb21440771086037c47201bc238011a114806208a002f004200c601158978246c683922c465c830232c39a8d051c944ba8c4c45d08e622c841811841f946120e4045d06e022c831c8eb3209c7598c40454c42020862030ed224587b110603d886301da428811421240731082c33848201ba23900ce118a0600104230006200c4011487d824ac7c3926044dc81022484f3109324808398a0c33c48001b823901117208c37a8c4044108e021e837310d320847e98c4c34448201b623800cd11880870890c30c082117e03140b4824d4863924a42dc8251f0c49a8d05249461212461850626216649310c320847d18c46368c5061f044190fa21c407a90c66330851217c420b0d0120806d08e00330462618404108be01880308044043588f0218c4188d95189c75a10623f506b11f4831885f3109875910603f486b01f443180ea210c06c88c4032845000be01148ac720c085b10604298730212a418108518c083a0e4636906231428290106323808299060410c82020663f010231cc08098bc0400c5310be62930ec220d87a10e603e486301e642980ff20cd86588e40360462019222930c101c802f0044c3f9c8201fcc38b0fd420807ea0c4c3f088e01f843730c7120806388c403ec428617e04100bf018a059412683e9c9241f2e4110f961c487d28e222c946361f284930fa420807d20c403e5052418c64910c6314905f112482ec882217643110be214986309040318462617604930be020805f00c402ec05201f0e4980f761c807b292603d547310f8a3080f44248079a0a4c3a0c9201e444f00f121f885d90e403c085e10d042900d711c805d00a40174030816704980ef720c07730e603b54923198a3918935188076212403ad08201d483100e9324807419044318c7201ce44f00e62248072911c039087e217c43900e321b807110c621a0862619024100d611c806288c4c300082017a03100e1008a8573906c36d88e61b4c4130e061f986fb0e6c37987261b8a4180e051a406fa8c6037946101ba84180dc41cc06da0d20369061315c829b0d8320986c98e40364c5201b062130d6220d86b90e6035c85301ac421b0d3120d86a88fcc350473618823900d5117806a08a6031045201a622180d2108d85c810402e404200b801100d1623c0683106033d482019c84180cd41ac06620c62241051019664100ca314006498840320883018e43580c6218c0629086031046200b601100c3623c06131062301083117e83588be418c06099040300883017e43580be218c05e908602f146330e482900bb218c05d10a602e4462017002f00b700bac4c412202d98835130a3130b3320c05998c602a4c41412a4482082220884110c44254850211242010a320c98400920c25048201282310080114003a888001c043a00c401900b5824d058b906e2618821140c3928985248c3020e4c2c4c9331406288860310504c112421fc8602124428086921008501064c26048201402390092118003f88a061a444020c00391069018003480a001800320168e4990ae61c8059a92602c947361588490860314904b912441bc87a212642910a121008391060c1f4492013e2390090118003e08a4418407200d0029005f0100058c12602c1c83015ec3980ae51c8c5028c402b5092015884100ab3278055192602a4c92015063700a7318c43018c4825889241064411081218885110800298832210c418307e124984889040278472011e231007b11400370890029443820c6039106a018802f008002900326140e41b0a1620985130e4028d4730144a3080a1418405020a6c278c83613e639809f314c04f1886823088240ee439107721488461084027483261342473099120d8390904c27047e6136239b08611c804e08bc026c453010c229009a113804c888601c844260ce0410067010802e00640261c83012ec41809661cc04aa8e4025108301268318092414404899060240c51011e621808e220903d10e441b086a011a421008c20c8045891c022847e0112239008811b804388c60218462010a2270084110cc348884016c0320106c39808251cc040a8c6020108200fe829007e320c03e98e601f0c5300f6620807a220803c90e401e085200ee4190076123803a890401d047e00e62370072118803888bc61a445220ba031306f620c038210601bd06360dc641006e3109836110401b486a00d8421306b1238035889c01a946300d28290068314c03388c4019806e00ca02f006400f98303906c18588360c6c398063518c0312106018506300c0829b05e320982f98e4017cc5200bc621305d21c802e90a4c16c47200b8231005b114982c011ec15c08e60b203f005a01bc02c80bc016004f00ae027405161c9c22a8e6214546180ac43f0856217982280e60144061008a029805600a602a30e4e12147310a8a30c02231cc41118a6c15407e00aa02f500f720e813b11d406d88260a8c3f305361cd82930e560d5483708ea39805451a4029a8c60149461508c841a83541ccc13a0d2606d061301e829b050320e01098e60144c6910426298050310d021110680c487320624299042210c0279066c0b8482005c221001610c80070844c13008e6096041d013020982700fcc1340736072039004e017802680a600e40520098027004b010cc098084012802e00920119009008a809390740a588fa040c41804861fc023b0e6e0bd4821082a390844420d41a20e6609506b302e831880d414402319060114c6b102a6288842310c022110680d0873204a4359017218c02190860108833605e241004111c800a886400344220080047003f020d816010400f807e007a039003c01b801d80d600e806300720310837013841b00866028042007001f001400c801b805c00d80232014011501f620cc1ab0e660cd4833068a399831518cc17a10460c107230188290035320e40f98e62060c53305c6208034220c01990e640608630064429803120cc018090400bc472005c231000c1088c16811c60b0082005a03f002c01c8c1580dc604c062305402f180a0148015807c004c0320054017000a0089814311f40798830052841802841acc0f20c6c09cc82004e6213025220c01310d64068863004a421800b1089812011c009004e00460174010720d80f311ec0758836044c3fb02161cd80fa906008946b0042a318020420c00fa0e6007906b003a8318810414d80d9904c070c720038629001b310980b9106c06087300344358019218c00c10a6005c843602a2390016118800a88a4c04c082602803900140148009808400240224022e41a010620d007b0e64049473201ea318012420c80820c60045053601e641b01031cc00818a6003cc43401a441200c21c880590d44030852201a421100e20c98060904c034472001c231000d11480060884002c43a6014041200a01c880480c440280520014021000900ca000b0e7400d47fa004a39c00751be00328c6e011073700a8318807416c40320a6a014c7350086319803316cc0118a62004c43a00e43fd00621ce00190df0008863201042f8008216c401909e2008843300e41f980620cd00288e68010463200622d9002114c40208864014433200e2159006108d80200e6c014063000e02d8006014c0028086001003300060158002008c000802600000ff 19 6 14 11 4
def q142D : Forest := fun i => decodeNode 11 25 0x30e163d880b0c21c56c3146a93101531480a94a30549720290a0f1448c40a2022c50b52068321014114709fea3f4fe41867f10613f5c809f4c394f831027ba0a13d8c409d86284c9112261a8dd2e442094a62049931024480712014908c622cc61827a3031251818918be84845a52422c28e114886488ca4844221921f90910f0c7987664743942061b18850d883286a241433524216a8c0fe54617ec6473da51f9df0890e2d490710e44b8231cdc128f0dc106c6d6c4136561c1b2b920d754706b8c3f35551a5aa98e4d54c526aa23e3533121a628d0d29060690e483416241a098b8cfc47867cc4133a52099d3102cd1481668830b3331419918c0cc4c5066262832f7241963104cad461656a3832a418194a920c9106064883032332419118a0c8906064262832062018e2900c7147e636a3931b7241893920c4549061ca3830d3241863900bfc8825eca382e862097320c2b990605cae412e2720970b0e4b810585be624ade10f96f30e4b6c8685a6e412d22239691090b1d8815864442c062095eb902af1480578c40abb52055d98c2ae9c81570a392b861cd5ba8c0ad948256aa312b542095aa904ac50515606272b051cd57a0e6abd05355e8282ae32395718f2ab4c4155a4202ad20c956991cab08825586202a97239532906a99880546c472a251c5512902a85471542640aa1310550887ca8588e540a38aa032095018a4a80c405402472a072094eb904a7108253883129c41414e111ca7088253862029772414a28c0a4dc8151ac4028d41414618a0a2cc4151424128a10c9452920a1086850421e28142094008c4a018724f4c38a6f320935a920998c5e4ca629a6561c53228c09854624c084126032393019049814624b882925b61c52d28c49650824b263f25831c92c189c960c424ae42125720c12ba0a4954c524aa62025520c12a1904948c504a4441252524928908493844e49c221a4e11212620a492d05249262024920c12430fc91547248883f24441652128fc90107248083024020c52008fc90042e48082ca3f21091f90608fcc4147862923b31011d90a48ec83147421123a32091a11048d0c80466418a3332091911048c883046424723212091928c089188242c03e213310908310482d482410831208414503989c81d05040c64720662090128c080906140483020162090028c0801061400828a005208fda0a27e8c4e3f4a399f941ccfca0a67e50503f06471f83140fc18a07dd8723c882c1e3310cf1089c7890593c242c1e11138f0b0e47718723b44241d961c8e7908273dc82394c381ca0208e5111271c86938c44f1c500a0e2b94471085e3842141c23180e080986f002c37882f1b94224db98846dd09e36c6491b61120db00906d949336ac401b15248d899246c5c8e358a419ac114cd631026a90913542271aa7278d4b1026a489235224f1a93248d4113c6a08923504411a51208d288d06904723460391a36238cdb0f265588e32624199310ccc9807a64408e31e03618f11e4c7292263447e31a22f18d10e4c6993c63089231824f18c1248c608fc63044131821c98c420cc5991c62c44e31622118b420cc5188462888231424718a1208c5089c6284423148411875244c29064614c923086491830188c1313c60506930244918101c0c0808460507e30044918001c8c008e45fc07e2fe01617f4160bf10b85ec89c2f264916f1278b688985b443c2da02616c2164b490a65a54632d0c4016731c0b288b25954802c823716321c8b100fc5894692c2a4715e51f8af28e45794612bac3815c5184ae312256d0822b4e401594144acb9045618822b0c381584144ac20a055cc822ae63115720c4ab29205550512a82219545200a9a8c25490702a4620952214ca929045458722a0a399505184a8188254188329e22494e110ca728c4530c402968309484164a428c451d06e28ea4114031b89fb0e44f4c9e27a44913d12789e88fc4f4c8e27863f13c31789e10e44f0852278a3193b22089d90e44ec48e27624113b41c09d08624e8429274a30939114c9c88624e4429272e4113652389b29044d987226483993241b89899044c088226084012f320497a8e24b946325c21f12e61c896a8e64b546125a21f12d01c896a9204a4c82246641122120891211248048824042491f11208f90bc47442823aa3891951a48c98b046106222c426115322089b0e443c48821ce49109624884b0e242187920ec4710410e08098c03f54611f86290fc72487da8e23edc821f4c388fa41b87d39243e14691f0c390f541787ab0e43d109e1e88490f451887998843cd0691e46210f261c878a13c3c507e1e26490f1423876a1063b54921d8a480ea41887539023a54921d28490e9327874b9123a0c901d06390e831487420c439d88e1caa388e551a4729904394c521ca4310e201b87100b838948e1be82c8df72006ea0fc37106e1b8c418db62386d31043694621b4a300da420c6d20d23690611b4c410d961c86ca9063654611b28390d941806c9904364c7e1b262f0d972486c30e03614711b08490d841486c113c36087c1b042f0d842086ba0c435cc821ae43e0d720c86b08663590601aa8310d441406a20c434c06e1a62440d2416468392233d07e19e8308cf310867909233c44819ce490cd624866b1023314801988318cc314466189c33147f196a398cb620c6529043290621946470ca32086518a2329c91192a488c9418064a0a432487e19242f0c94180640850321c9218ea388c7424863a0c031d05218e6490c752486328e431909218c8300c632486318e431889e18c4490c621f863311c31588218aa410c532086298a0314c4218ac408c2724460a92230487e18242f0c172485fa8e22fd09217e6490bf22485fa1242f8c9217c6390be22785f11242f887e17c4390be61c45e30e42ec872176a308ba214c5d08c62e54631700310b8720456a8e42b488815821c0aa32485490b02a44381506410a631c853091c29845e14c02e0a5013052a8fc28d47214682c8a361cc513904285870142e490a061c05028e228147013ea3109f42084fa0a6278c5213c62109e720c4eb10427587213a83f09d31244e906627442213ac3909b51cc4da0a426cc5e13643989b214c4d884426d88313504909762784bb12625c86812ee41096620c4b412225588212ae4109462084a390624d873126e4889251844918bc249883122a41891518c48a1042454721208490903278481924240c6112084088f41444798a223cc4311ee4188e42084720a0238c8311c62888e620c46a10623506311a82888d32084698a0234c4211a44708d213846a8f2230c4111821908c623845a90622d471116a3488b320c4598a622cc4111624108b10c845a10622906311482888a210845291c224c591126208891208448864225c92110a3088832484418a4221c8310ec4108761c843a0a221cc5110e441087210843906421c47e10e23908711384398dc21848210ca4908532484290e421447e10a23908510f042a8d2210868108e410825238412904208858104a3107f31443f90641fdc810fcc3907d52483ea1241f58730f8a3187c42083e20e41f0c8e0f864187c32083e18bc1f0c530f841907c42003da0a41ecc530f662087b31043d21041e50500f264187931043cb0e61e14630f084107841483c19041e0c720f062907831003c111c1e08830f044107821f83c10e61e085e0f0429878210c3b88841dc4220ee419076414c3a98841d48310ea22107510883aa8fc1d10730e883087441643a10861d08310e823907411083a08441d0c530e662087321483990641cc45e0e6c3987241f83920dc1c8c820e444187220c43909041c84220e483106f320837a1041b50620da64106d220836a0c41b0c820d844106c12083628c41a98720d2a3086841483418a61a10610ce82c867210c33a0dc1990520ca42f065018832b9041898720c2a4906141c830b1061814620c0841860418c30390617d0620be82905f32382f990417cc5e0be62905f620c2f28c41790830bc83185e41442f1904178c420bca3085d41842ea0a6174c520ba62105d21482e88bc1758830b884185c418c2e20a2170c820b862805c31082e08c41704700b663185a31442d213c164c920b262805911c82ca8c6160c5e0b062905801882c28fc155c820a8637052424828a0a414187209e83f04f312427906613c44909e21184f720827090413987209a63f04d317826910613443909a21184d72082630e213105109824904c12082608c413146109662184b117825889c12d87109462104a11882508a412806e09402f04a01e024b13c121893090434848218c2400c412083908e21904700c823807011802908a84984400a4220046111493086849043414821913c10c85e086211043008821a8e010908308442184251e420886610407e080c4703f51c41fa8d20fc48307e21983f210c1f291c0f448307a22c83d10cc1e81180f002c07800e03c324c1d98a60ec492076c3f03a61cc1d30e40e8c8307463483a220c1d10860e883307404703a020c1d00fc0e807307403903a00b81d00460e888e072241839110c1c88620e442907284183811b81c089c0e149306e64903711c81b88a40dc09e06e03f03701781b80a40dcc6e06c63183631441b10720d883306c01f036424c19b9060c987306484903222781911260c8892064447032220c1910dc0c886306401703200881910660c5471060a3183041c01810a60c0833060237030118c18085c0c0423060c3902f520c17a8e60bd46105e84102f41c81799060bcc4105e43982f214c1790660bc48e05e24182f11f81788e60bc47205e22982f10b81788460bd05305c41882e110c1708460b946305a62082d01b81680bc0b403e05aa4182c518c1620e40b088e05843f02c21781609060b047305822982c10c41608520b007205803102c61cc15a8e60ad46305684102b320c15891c0ac46e05622f02b10f81581040ac07205603102b320814292409909204c649026224813190409488204a241825420c12188409044204822c02352781120b208905304442c822214c1108a408987304283f02141b810a0c6084c42042424821720410213c081c8203e84701f41b80f889007d88f03ac4181d620c0e30e6071483038a3181c41c80e191c070c8303864101c31f80e18e6070c5e03862981c20cc0e30e206d06203643701b10a00da0c4069052034e4981961c80ca92606547303284901941480c913c06487e03242f019720c0c30e606149203084901842080c20c4060c9203064101822780c112406088e03043f01821b80c10c6060022030a34817518c0ba8c205d08302e83981741a40ba0c205cc5202e621017214c0b908605c45e02e229817110c0b884605d88f02cc4181652080b210605906b02c83181632080b18a0058c4202c44181621ac0b10c605884302c231016623c0ab106054c8202a44181521ac0a90c605484302aa31814218c0a10a605046202802f01400b80a310604e093024e49811524c08a8e6046093020e4181061cc0828e40410920208410103278081926040c92020637010318c08106404043802001901051cc07a8c203d06101e82980f314c07988603c83201e22f00f114c07889c03c44301ee4180e620c0730e603947201c84180e418c0720a2038c8301c62880e310c07110403884201c41900e12380708fc03847201c23700e118c0708c403844e01c22180e61cc06a8e603546301a84100d4148069906034c7301a62980d310406910403487201a42900d20c806891c03448201a23f00d11b80688c403445e01a84180c418c06188403086a01842100c11380628c602d05201662980b11880580dc02c05e01601f00b518c05210602906301482980a314805188402885201423100a11480500de02805e01402780a013805005202405e010a34807518c03a8c201cc6900e62180720cc0380bc01c05300e027007010c03805c01c02300ec3f80661cc031906018c6b00c441806210c03106601847200c047006020c0300fc01807200c03700601ac0300c601806200c01f00600b8030046018c8300a44180521cc0290a601483300a24100511c80288c401407e00a03900500f802805c01508300883580431080210d601084300802700400b80228d600d46300684180341cc01a0d600d06300662900331080190d600c863006429803210c0188c400c452006029003010801a106009053004629802310c0108c400845200422100210e801008400803200442d801016c0080a600404300201980100ac00804600401300207f800 i
def q142T := dagTraceTagsBin q142M 128 (dagTagBases q142N 0xe30ebff817fbdff709ff8ec7fd1bbbe7e47444bf7effbfff2687b7f8ffe5ffbf6faf9907eff844ed827978ffffb87f7c97ff2ff4c1eff1bff434ff3f1bef87fffffbe0fd3f45fe3bff484f8fe7fff87ffafff7dfc9907fc07ffe911edcffff9b7851ff27fdc76b7ffffffff1207e77f09f9cdffbfe3f9002fffffffffed4ccc9 0xe57ebffb57fbdff76bffbecffd7bbbe7f57e7cbf7effbfff8a9fbffbfffdffbf1fafdcb7eeffe4ed96bd7bffffbdff7c5fffeff4eb6ffdbff5757fbf7befdfffffffe7fcbf65ffbbff62cfbfebfffdfffafff7dbd5917ff27ffec44edd7ffffbfad1ffcffd9f7b7ffffffff496fe77fbbf81dffffffff26dfffffffffed6665c 128) 14 q142D
def q142St := dagTraceBin q142M q142N 14 q142D
def q142Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 7, 6, 5, 4, 3] 0 i.val)
def q142Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 7, 6, 5, 4, 3] 0 i.val)
def q142Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 5, 4, 3, 2, 7, 6] 0 i.val)
def q142Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 5, 4, 3, 2, 7, 6] 0 i.val)
def q142Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 5, 6, 7, 2, 3, 4] 0 i.val)
def q142Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 5, 6, 7, 2, 3, 4] 0 i.val)
def q142Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 4, 5, 0, 1, 2, 7, 6] 0 i.val)
def q142Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 4, 5, 0, 1, 2, 7, 6] 0 i.val)
def q142Mp4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 6, 5, 0, 1, 2, 3, 4] 0 i.val)
def q142Mi4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 4, 5, 6, 7, 2, 1, 0] 0 i.val)
def q142Mp5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 1, 0, 5, 6, 7] 0 i.val)
def q142Mi5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 1, 0, 5, 6, 7] 0 i.val)
def q142Mp6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 7, 2, 1, 0, 5, 4, 3] 0 i.val)
def q142Mi6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 7, 6, 5, 0, 1] 0 i.val)
def q142Mp7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 7, 6, 5, 0, 1] 0 i.val)
def q142Mi7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 7, 2, 1, 0, 5, 4, 3] 0 i.val)
def q142Mp8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 7, 2, 3, 4, 5, 0, 1] 0 i.val)
def q142Mi8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 7, 2, 3, 4, 5, 0, 1] 0 i.val)
def q142Mp9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 4, 5, 6, 7, 2, 1, 0] 0 i.val)
def q142Mi9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 6, 5, 0, 1, 2, 3, 4] 0 i.val)
def q142Mp10 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 6, 5, 4, 3, 2, 1, 0] 0 i.val)
def q142Mi10 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 6, 5, 4, 3, 2, 1, 0] 0 i.val)
def q142Mv := dagMoves ([([qS40, qS14], q142Mp0, q142Mi0), ([qS8, qS18, qS17, qS21], q142Mp1, q142Mi1), ([qS8, qS18, qS35, qS20], q142Mp2, q142Mi2), ([qS27, qS36, qS18, qS21], q142Mp3, q142Mi3), ([qS39, qS44, qS18, qS40, qS14, qS21], q142Mp4, q142Mi4), ([qS33, qS11], q142Mp5, q142Mi5), ([qS38, qS45, qS40, qS14], q142Mp6, q142Mi6), ([qS33, qS11, qS40, qS14], q142Mp7, q142Mi7), ([qS38, qS45], q142Mp8, q142Mi8), ([qS27, qS36, qS18, qS35, qS20, qS21], q142Mp9, q142Mi9), ([qS39, qS44, qS18, qS17], q142Mp10, q142Mi10)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142A : DagMovesOK q142M q142G 256 q142Mv := dagMovesOfCheck (by decide +kernel)
def q142NB : Nat → List Bound := dagNodeBounds q142C.toArray 0x7544ba98bd4c0ea58f520fa8c5d442ea1174fcfa7a5d3c1e9d174e0ba6a7d323e96af4acba525d245e9117480ba3c5d1c2e8d8f464ba2e5d161e8a17444fa16dd092e8397414ba065d003e7f173e579ec7cf33e78973b8f9d67ce92e731f38cf9c25cdf2e6da7360f9aa7cd23e681733c79987cc84e629f30cb9825cbe3e5e172e8b9705cb62e5a172c4f95e5cac3e549f29179427c9e3e4d9f260f92a7c923e479f22d39107c853e40a71f8f8f67c792e3b1f1ccf8e07c6d3e351f19938c67c603e2e27168b8b05c553e2997144b89e5c4d2e251f11cf88a5c432e20970fcb87a5c3a3e1b9f0d0f8645c2c6e142709138409c1e2e0d2705578265c0f4e061f01d78069c003dfd36fd1b7dafbe76df21ef84f7b8bbd66de746f1df7869bc03dddaeed5b75edbaa5dd326e85773c7b9a4dcaaee48f71e7b8b4dc3a6e0d37007b7d3dbca6dd8f6e2bb6d4db3b6d8976b8db584daa26d44f69a9b485da29ed08f678db393d9a2ecc1365a7b2a3d91bec80f63c5b1a4d8b26c45761a9b094d822ec04f5f8baf84d7a9ebc175da7aea3d739eb90f5c27ade3d6e16b6135a6bacf4d661eb19b5867abe5d5d9eae0f566baae5d559eaa0f544da9d5d4ca6a553520ba8e2d4526a11b5027a7f2d3e969e534e4fa6f3d361e9a134cc5a633d309697174b09a526d2816938b4967a492d231e90cf47cba3a4d1b9e8d4b460ba2d3d151e8a0b44a7a223d0f9e86d34307a153d091e840b41a7a0a3d039e814b4047a002cff167ecf3f259f63cf99e7c0f3d4d9e64cf126780b3b899da2cec16758b3a859d22ce79e734b39479c73ce12e6fcf37699b83cda266c8b35c99ab3cd32e690b340999d3ccd96659732859913cc62e628b30e79843cc1165fcf2f8797a2cbc165d132deb96b4cb41e59132beb95b4cac1e558b2a6794d6ca4a650db27cb9377c99a64c0f2589922ac8dbe455b220b9097c822e3f9b1f498f73c79a63b971d678e83c729e388f1be78dc3c6d16360b1a4d8cb7c6496318f18498be4c5d262e0b16c58b33c581e2b4f15478a73c51a627d313698974c4a1e244f11a98894c422e20130f6b8774c39a61aa70cc98633c2eb616170a4d84e4c24ae1153080b83b5c1ba60d0f064582d5c159609d304878204c0e9e061702898122c0726029300e78043c0115ffceff877f93bfaa5fc16fd897e48bf025f712faeb7d34be72df256f88b7c13bde2dee4ef68b7ae6bd4ade916f40979c4bcc25e49af16f7847bc025df12ef097753bb91ddb56ed297672bb1a5d80eeb117535ba7a5d2d2e9077435b9fa5ced2e6ad7323b9725ca56e4c77242b909dc752e3657183b8a25c412e1a77085b829dc016df6b6f65b7925bb92dd2b6e72b71a5b75adb656d74b6a1db39ad90d6c62b6215b04ed7c76ba4b5b9dad0ed6276ae3b5615aa8ad5056a44b5025a69ad2c96924b479da296d08d6813b3f1d9e92cf056762b399d9c0ecda766a3b339d990ecc2765e3b2c35958aca496502b269d92cac9076462b21258f56c7296372b19a58c0ec5c562a4b132588cec40761e2b0e158612c2a76114b071d8292c1056062b019d7f96bf675f92afb1d7ccebe075ea6af325781abba75d67ae99d735ab9295c36ae01d6f12b6cd5b33ad81d6b4eb50b5a53ad02d6712b3275945ac825638ab18558a2ac325610ab04557e4abd255d92ae6756e5ab5255992ac0d55c4aac9d55caaaa55523aa4cd518ea8855413a9f1d4ecea7075353a99954c4aa5e552d2a942d4912a3eb51c3a8d1545cea2695103a862541d6a0875013a7ea53e169e894ef5a74b539169c274dd4a6c2d354e9a0b4cd3a64a5318e982b4bc5a5c9d2c62958b4a75a50b526da92e94934a45c5215a900b47d3a3c2d1d4e8e2946e3a3525191a8c2745c5a2c25154e8a0b4479a21a5100e87a743a3a1b9d0d0e864542d5a151d0956844741f3a0e1d064e82a94123a079d030e81274063a0124ff927f673f839fa9cfc8e7de73ec39f49cf9527c473df39ee1cf64e7aa93d239e814f2d678ad3c149df1ceece76e93b349d6b4ea52744f39f39ce1ce522722738d49c3b4dfa66f2b37459b89cdb526ced36079ae24d6126a2f34e39a434d11267cd338699a24cc4e65a932a399234c75e632931639899cc40e616b301a97e2cbe125e892eaa972acb7da5b0f2d179662cb12257552b6495744aa1a546b29e594d24a4a251ab2867940349e9a4eab26c993244979a4ad124f79234c8eee46ad22d89142c885e438b2139906b4819e402b1fc58fabc7c8e3dc91eb38f23c77d63b0f1d538e8a4731638cd1bf78dcb46d52360b1a888d0bc678e336719748c9a463d2316918658c0ac5f162e7316f48b69459da2c8715e68acac555229ed14c38a49c518e286713e589c344c5e25a9128589224475e23291136886b441da1ff10f698799c3b961d0d0e3586e3c355e19ed0ca5861442ea216ab0b14855b428e213cb0995849b4235a110b07f983c3c1c5e0cb905c9828dc129e08ab03d88195c0aa20433016b806cc0216006affb87fab3fc15fd2efe457efabf659fa4efcc67e3abf059f74efb557d82beb4df4ecfa347cd4be591f22af8d47c24bdf99ef66f7657b8abdb51ed28f6367ae3bd611ea88f5047a443d111e790f375799a3cbd1e568f26579123c755e328f1547882bc221e088f00477d33bd91de2aeeb67741bb94ddc28ede376e13b689dac8ecf77661bb24dd86cebf475e1bad99d684eaf57543ba989d466e9e574caba461d16ce87473f4b9ecdcecae742737ab9b0dcceae65272f3b96cdcae8e5257279b91a5c848e3a871a338c4dc5e4e2c37133388cdc406e1e270d9b8649c2c6e115706a381d9c04adfc66fb337c55bd6cde386ed4b7555b9ecdc966e2a37051b76cdb476d5536919b390d9846ca236411b14cd8646c1235f55ae92d6f56b4b35951abecd5a56ab235419a94cd44669f334ddda5d2d27768fc346d1a2acd114686a341d9a068cfc767c9b3c619d12cdf966c3b342198f2cc0765e232ca994f6c9da64bb3250d91aec82b63d431cdd8d52c63762dc315d18a4ac4b76241b1099878cc366617430a19844cc1c660c9b0461814ec0465fdcafca57d8cbe575f02af65d7a6cbc9a5e1b2efd176f0bb165d5b2e91d7390b9845c932e229704cb7d55bac2da716c8ab6045ad32d55569ecb4965a2a2cfd9674ab36459652c95d63ceb14a586bac2155fd4af775792aba655c6cae0356e22b6115a2eaca7562aaaf615674aaf45543aa8d553aca9585464aa1214f36a7185353a98dd4af8a4e9521628e6546a8a2f6514b2895143b0a1945093a82dd408e9fe64fc327c993d6e9e564f02a765d3a8a9cf54e3c270d1378e9b664d74269dd340e99794c6d260352f8897574b7b259e12bb495674a74251a12848937b496d24a51243091b648a3a4411214c90554802a3e5d1e4e8eb74723a375d1ace8d154662a3199180c8ba645b222c9115508a3744fa22659124e88a8441421f550f0a87354372a19dd0c4a85d542bb2141d08d483f741bc20c5905a8822b40f220691028c80c84042200d4ffe87fa53f9b9fb1cfcae7df63eb49f418f9887c393dcd1ed14f5ae7a583cec1e59cf1ee78693bfb9dde0edf076783b0b1d6d8eb0675263a799d258e88a73f539da1cd1ce590727539039c620e210706a37f41bda0de486ee437521b918dbcc6d95369b1b31cd8ea6c1635cc1acd8d58e6a3934eb1a59cd1b26885341319edcce526699331b1971cca7264d632429905cc76c6365317b989e0c3966148306418120bf185f262f63178e4bada5cbb2e1496f54b61a5a6a2cfb96694b23258d42c1d15e68ae30566b2af415528a954541929e294d5ca5ec524b28dc9442ca0d44fca2795139b09b764d47265512fb096764aa925231279892ee4916245391fb08eee46da231d116e08a16449721ee10d9c85b2424920be90458814e3fec1f9d8fb587d0a3e351eeb0f61479d43ca41e230ef5c76ec3b071d4b8e7e8732c39271c630e15c6f56370a1b350d7286a54348a1a040cd6c65b0323a18dc0c59461ee309618138bedc5e522ea817050b53059ae2bef15870a9e453962948144609fe44e9627041335096b04ac8247f11de08c684530222710e30852041902084102207f203ddc1e770f0b076243a101c880e0b86d7035561a550cf38652831ea18960c0485e202df216870afc8561c2a10147909f484e5425f4125a08e48455c21b0107607e583d5c1d920e3906c58345c198a0c3905e382c6c147c099a045f020680eb8069c0313816dc099e045701ec00ce80552021900cc0046000f40007 0x40091014080340008c02000800824101161818b0a0c080060008c0004384060008100040071010001020008010080830a2c10d060c0031608c890c20281001408b020c08e28140800004d942004180023160100000ab020008018041ba0004581000458116382800200282005410b1a0ca8234340807c08080049400004301190008182040c10300080020008c80043400216bc1d53e0400c0018d010668a86060178c000861a020c0010608001182c001160cd030004603020010100001000230001182c001040418002303020200a8002540010c080800004080040008c04081800430100023000118000800204002060418006086020610083060928a12006824a0c00d1436082a264683063478b1a0c50708001020210301061a403043400118101010618095142028402003040e200801420907080008206002011810080680cd040c280804a28488020050608244010094303041c20100242010010080040c20100081840e04004001c30106bc08d540c104020c1970800084020c307080c2830c04a82022c381160818116145810618101160558308040036c04605160c80406000876c00087084418002080040230c04062c08c0a10001081800108040001606b88080c001080008400041110e1008008040250e10001082000108000840005782281c201002c001020008400086800230a9108000a50800101089c108201c20200081870830002002c10c10001042a340801a04a8d02002012a340951000115040cd030a100800604200348c003043c103091c3811614783041820d1c0c2012a102830200f8206103070a0c583042c1031208b0602003040614e01003419708581970e3408b022c5812e149040c1c283160418506141840a001090c541870400581068c10304340950455182160c69c061c00d042c00d1c0068716142832a085012adca950609f812a1058e025458e080868304551b7040d1951a0c10400081031e0c1040008003042c6830434182160c1021a0c6830a0068300341801a341961a0c59a1a0c085040818d062ca810638083062d207020000b060838b020c0831238383020c103040c083040c602060c10b040c582060d207020038106bc08c06080830690001020c4840e0c3032a24300020c10314020990600d02060818e00341031a881d91e2c119000871e043c1033208e0334340021a080029ef80838229b820238301063c0026e2813e0a18080341804e1825103020c68100e978902a81b02e0458e12145810618109022c2c712ad5011608385160238b0d101971424308061438402005090c2028100243080a0400e0a0c08c1422905026c19816f8503302818e023050800063800231b000228188000428002140802a000850004281001800200080020050d90020d49b2840001060c13b000ab806c3070004318110008002000800d040158c160008002320010030580023158002b0a8002b018100ac0801e00095160009516000ab062c001040402b56081811654581062dd0003002072a3dd03020078100e9d01160958b80040400e0808b045458100b049500051861c000890c04006040470c0c14700021848c160808b022c3021604600048c681163408b0a1808b220458222140010a08001008c48600683040a6809a0624103020cb17060560300341880a04188040c5812020280141c4041c04280201441610002823c144003220002322010514644021a0458a1a00299221410700082911a001090c1c28204780080a6411c10002933430182123c10302145021e641031420f800a085080438280028c40d14042820a4c1032610103103c1031e0c10304654010a0868a2214b001a70b19041c0022608f0020144192620002322038504546830420c8210080013220c9104101823234405040cc8206345cf0a347130a006840a0c00210dca801014c8004d162f0cd160d1c8c1828000686463800d1c2c6ac040c58d0c002831a4c2801a0c3121a0c405140c68b0c1c18304180ac1a2029e143402c1b0002c1a20f000a200131a0c4020a4c6800608182083418d3c084032a084232a0ca822c641196054a82020c0833414481022429a1c20205025440202544166054419042010002643911070a820604c8804642214008083020c781063010300081820630002180418c000860300081caaa0401a020c1800c6808301181800424603040c38c040cc1300201803318a9a0610d1506046030008804180c6800230200022008300080830238002000c10618081811c30380040c095020c08b040cf82022da8216085811609a8116f410b0c0818c022c2820068405160819a080400610385002404381002008314001081404008040c501002008b07180800a18100240428100340801a040037e000990600152067c0801e000991a0400e2ad40801c2c080022c1820008288000800206084860008814180c5810030002182431104001800430394180c4862240100100011a10081820608180100c4882048e160608c9c040c103340818c000820004040020c08182060858b04085840600119181000206205800434002340c00232440021854119260819a1634002180800d00086070c00602060401a940008c185430034186150200d06020c01a000860200046090c0008c180418706303000c041800c3018700300102830195160400c0404182120c398341801c2a480830c60e012a180180e041970054d160608001181838100241071810c0100181873404002060008c12040000840603000860200046070004300023030c1204a000404186040008c04180013e0400344180019cbc118281c2010018381001c08004040020200101000010c00084860008606040c4862208000040c601060008c160008300046090004001182c00118041800230780023018c0004a80025400106000860200180023c0802a0c1016a08195040c08206041030604c9a6a08a8202641030a110810628300085c0801214109040c717065459706182050408185001170012141060e0e104040008b06006830a244360200211080010a084410a044420002385071014f0400085080e1010e1a10002080010d08001072c04004041c201004c1030a00103083c103123de800210193040c5093a9400d4e8800d122021e1a004841078680154400d1e0818f08881843c08104102808314202020e0c08a0844100040c002063c1032a28182326c5090c081844a0008200100830a041030c1050336505080a240a5080051b08000840a1850100144881410001202810308000901410001121c20814180012840508040c3840004104020c4820c0c3840005789020020c04040041824304000480400044824460181080038208041850410006020c28600100950a18004020c495165c18514184120e100011418908081c0010430c0402003070a0c104020048808283010028486104838400045092444786101c20100081840c040090c1c10c080400224100830c0c2ad080400224100831e08317061008700140043018186301d68406000060e101857a6008b243c1060e0458d000838400045800260282180403604100011894411060420016001050800082201000104440870800105186020100088870804005080008220100010440a06021c2005e08a0708040010008200041c2000404300042c0800434001181c2110004686000460b1a4400114248864a502000404227040010a1004384041000214180a708088080e1010f2e081856c0421100100020a441040008300025468900042151a18001041069522000821a04aa31a1400108180951a145000804c881414c8a1010280043488508011901414200042878d062001102481030c102870200e020610b8d040c5041000c82205420004384860a100011c0c28208000880064783041c01306083160400203021570a1e581840a003042e14e0d2c081960c101850224302025821a00240172a0cb8108581920c1c20502483040e042860a10080061cd120c002010a3d704062828012182050e3808a1218401003899f0e1029f0ca81840a380801c249850c0cf95080400a1000c8f06080111e0c10e0c089000814092120c3052e10987020072a0c5c2030a05708085c18f4c140171218385061098b02005060220b960a1018608042972e345820610b820c0c90502086840014bb02e1418b0c54481045c01f125c18b08028012a100092a3808e0410005025858d1248281380c1001a703840a3400f06102961a002931c340131a002967eb80bf1a105012a2820704fc2370e2810d2a06804000838108b810814057501c2839f0934001a05c0845c08200041c0040a085840a0689708141070a0068a10080191a1c1040a646801544682121c28d046800d123c10308586800e1400d0c3c1031634016404022104110a004850040481084045c2214008221400880040f81001214100401412a0880282061c7a3080028102140020e04282063c1070a040800a0820502001031a11b80020c00203046850e10187580c18d040c3a3040c703241d201002c18218041890e10001060d20100340831458425020c0831218207061a300040c09c020c4970624300020c30c1c0418e121c3003e0418606392010038f81062430316380a40e0030e06247060e0c1821a580830404103122c001060818e121800b020c6a2060860106181a402000010624304040d2010e00006020c486301c18448004860e000832208182062c083041018e0e00681162c083160c182160c1008e2c1030a045810a2c11b28400803d14f110008a1036040110a25413020ce84260418e0864d803c384883610b1e009208a12203810070b9c986819f0e5000e1a7c781088819e8a4411e220011320002823c4c805002011e92289810e00485044449c26a00831c4c4123c4648126740830278e02027088224041933c08685380829c3c08393384410a103c0860800111243ce0106c4796043889132c4e040200e910404e8f060800422082910234e02140c7a700342110a046822050d91020030e0a00d81062845204dcf25020c7060800501066030b04280be070c8800414086080061112881910c3019b2840881002430100141890d2c0800a04007088ca8d16040090c1018e0ab40011c155180018201062430708000831c1448030f408b0425693561c00116ad50b2f1168388385831c282890c20c07080070a121828310603810028486100c2840e040490b2008022140013688486020064844382a508443b61800705080cc1022007480a0488200c01071894704020010c0e1420100181030e14201006c0804424301000a4310c08a0100040023c40a1b0200a1036440802050d810044709463430002302a31a440014424d800c308143604011220010e0a7a29136080090c888bb0008814226c1001c284a702182000428287222020100087042e3c002766c48600088d822886021420d8708008a93d148800514f111e2830502080312c3c10e2201e9104ecc04221d58c006298c08040020e30201003cc07160c2001e605840ee8a001218001621a48100464b10e24a866010080462430e0004f86023801f1c2c304020089f1c4c3072a1458908040010c3848b0c5008b0a24307022c584021401612a030034440090c301a838681800c58085345cd01040c2ac340cf890c0c9cb1c140011420b8f320c117220401f040c7132e6832a24141810c582000214b9734041032e681000c589050604b4302080052e5e205160cf890c08b050200b82885c48b0614b832c14b83242428120284040e1400e140c0900a0099000144041028385023800a10082034c4c08500008052c28b1e02140190820281001040114140132c04f0020082b9261c8820c30281100851908402800c3c513002489c0a1c1090c1c98d04140933c008191014302124c28134244070870b100a489820622b1e043cc851404713104438a3e1410d00045161010281004c11c12140a81204282342800d3814b0038781132c785002008280324410a082089c32048883a140821a38193021401c084c2963400685084c700084c6800a58b02222080500589830a2000020202962c1c8190a200003c144341219c805e7e7910005c930614f0800189920a0403914049850078f8e0c103b47200b030c042801a044040a0051e9e183841c7c001683c286105c001080c99e1c2830808b079302d090d0a4cf000849c9e0400e0e1000b01323820814002812ac418822083930004e0e0c1cd0526047280c580010a68e040c5839a0a0439962718c2681c2300004a931d082861e0c4040004b1a0a2408e10580042614c881e1cc9c024d0a004481a840842022e110210009404428010108850021e48281120d40f024900506a14045480280045d42140100021e050a0080cb8f4011081065ca1044040157619103164c18700306192a441822a3c004063153d06091110008303461c60100087d64670001342408034304a30018d061088b00026920610151810068289269480010652181000c933650199266c416064c3940030a1d36401920410a100030a840200606102408034284252604b039425128066039a0c00e06261c00106609892cb81880018c160200e222ca0186104d1165061312020cb0834000085c0c3090868b000ec821a0054b035a58b831e108031840200183c2100030e843640192042430c0e04a001e28b88240c0ab3e0008e182438e2218f8228003053e380801c7c0800a1030f540c08e00384840c0c39f2e040353e0470b6a3c01454045a4121801f0e0458a06b8c88020010e0e0c0bc00083231c2001202384030c1658024042a532982010139798281c20100283081c1c012025c4881e145010019185004808614140120214080423d1802405201008ca8b1c04016004828138511100044e80042431108741003a243082400d0212140083274d83284880c1220b1d00409022824311201060012202133858902200c48e0c2ce9404002842c20a120008a1a44011110008b1c32094811e740022200a10180c58702006090e30c060008606301c080005038c06305890240006501c20330300090c603840024c042c0c3800c1c10c0824c01004400420301890c3038128027020c60a040e0401d12441007600814180c7051e54080183828f0e1019818018020e186043004004003c80c06149861804a000abc118281c201007cb100a0419600482810e3cb050201a84260c8020a10d05485870f08000852c207051424201002870812182a50e100804038789020020c401828e12100801c147904010080422890910141b24a100801078b43040cb073e4c18214403886448203028870a1218b080a01404060450512847a6640c08400385050d18001085d116020818e14254061088b02000c2014818f831208084005cd0b0824a9706b40842e0c2861e404000410b840a5c18512083082874084002440f3a180114e101081ecc39d0410094143c28804742000e044861e4420228002970e5841302002020c2169d085090f040d1081e253843a0069d0010882101489208740932214e021a2849b28144060211280140879b0c9c20002144823018a08060420014144861060394080028212205060e100010a0840f20283840004814123c90a10180800e10289043d5180c0c08400243180e50200042430f2e1c181080050522207920861386020088a123c90610100800e44c061e1d6830800c110a180800a6039108003084a1ca04002431408040093a1808400442893a20786284538008083110e2420100143110e4ca89021001014201192610005024c410141c20500405082208385261000112483070814090242848610040130a1c22a24180040a045081eb882608140100c14487260420014248070c4c4052458080081c31208140881e0400414145090c207130200f840a1c506105c9054c4c20100183920814092081448138009880a0039308b808724102811470405121c21300350a008087904084202203c0a10880b8f368421040407814280217203c0a10880bcd0e101031e44005023c9010e102c20e3c2010a0038f1a082811e1038124166a485347c108040071a3a10f4c041840e4828d3e248870c01204020c70a12ac10800909011c2859304200242404493240c30448043801218c0706112001424986105c0014c101890c1c5941c9001d2e24305100891406243180e0c22400b4781062cf840e5120e00989844804584261c9010a2ca1b20480803acdc292050d8100f13cc2050d8100753bc5274d9028000911219e1da86d38470408803640a120200e890e202535270b02004c092200eda90c2169d045000f2404203126e62708883803a180bc361cea90800111124c8120e1409d10002193a489810e1411c0c207b34e482013aa43127e3d9814e1011d2050d8036385080b68a25200070512194cb06603843600814360070a0a248881e1c906309c080082848f0a84d86101c201003948628b4c07061000e14144980e1000e0a60386360253b36243001c14091301c2001414301301c20036508002050d807874307086c8801c1433c20754914ee0d872801481226038400187140e1001b3e2c3070838a000c4d4004c04905124c30724102811e20080082828a121841f260400e0a1c20a0c20b844c149800248953022428a2640226001449d024c90708702903810005264c8260014429027829208e40130c202120e1409320109a12405000504c81b4280a1226402284280900643c21b42808121e6d08440040171e409214010280643e5b2288500400b661420011090c4089b521ca0c004034a10153180004905130cb182098400864401436409084a2478100409090c603840098488644c39808400123e780043640906103d2870200a12362431f081c7140018405866c4844c000920874d902800909301c2001c1430f026038400a5304201c9051c2848610942920e100852080a121e28486100400708384861e80c07281000a0a248070c207b24c48080081840f669ce920210a0a12207920c603944e0020a12403080e4c9260a0420f3050ba108807a6241c0840a3850512a56861000c262811212528501b2848829669dc123640a383a52a334e6c90420410a94ee0c070801290241c226704c2905261304428094c2884c260800906103d9a74c60a120952e33709d318 17 4 7
def q142Ck := dagCheckNodeV4 q142M q142G q142NB 1443 q142St q142Mv q142L q142S q142T
def q142RA (token : Nat) : Bool :=
  let s := rootState q142N 14 token
  !dagAllowedRootBin q142M q142E s.2.1 || dagLocalBin q142M q142G (dagKnownClosesBin q142G q142C) s ||
  dagRefBin q142M 1443 q142St q142Mv (fun p tok => dagFindLink (q142L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142RB0 : treeBlock 0 64 q142RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142RB64 : treeBlock 64 64 q142RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142RB128 : treeBlock 128 64 q142RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142RB192 : treeBlock 192 64 q142RA = true := by decide +kernel
theorem q142R : dagCheckRootsBin q142M q142G (dagKnownClosesBin q142G q142C) q142E (dagRefBin q142M 1443 q142St q142Mv (fun p tok => dagFindLink (q142L p) tok) 0) q142N 14 = true := (@treeBlock_merge 0 128 128 q142RA (@treeBlock_merge 0 64 64 q142RA q142RB0 q142RB64) (@treeBlock_merge 128 64 64 q142RA q142RB128 q142RB192))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B0 : treeBlock 0 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B16 : treeBlock 16 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B32 : treeBlock 32 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B48 : treeBlock 48 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B64 : treeBlock 64 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B80 : treeBlock 80 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B96 : treeBlock 96 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B112 : treeBlock 112 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B128 : treeBlock 128 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B144 : treeBlock 144 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B160 : treeBlock 160 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B176 : treeBlock 176 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B192 : treeBlock 192 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B208 : treeBlock 208 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B224 : treeBlock 224 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B240 : treeBlock 240 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B256 : treeBlock 256 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B272 : treeBlock 272 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B288 : treeBlock 288 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B304 : treeBlock 304 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B320 : treeBlock 320 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B336 : treeBlock 336 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B352 : treeBlock 352 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B368 : treeBlock 368 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B384 : treeBlock 384 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B400 : treeBlock 400 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B416 : treeBlock 416 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B432 : treeBlock 432 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B448 : treeBlock 448 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B464 : treeBlock 464 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B480 : treeBlock 480 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B496 : treeBlock 496 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B512 : treeBlock 512 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B528 : treeBlock 528 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B544 : treeBlock 544 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B560 : treeBlock 560 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B576 : treeBlock 576 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B592 : treeBlock 592 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B608 : treeBlock 608 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B624 : treeBlock 624 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B640 : treeBlock 640 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B656 : treeBlock 656 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B672 : treeBlock 672 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B688 : treeBlock 688 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B704 : treeBlock 704 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B720 : treeBlock 720 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B736 : treeBlock 736 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B752 : treeBlock 752 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B768 : treeBlock 768 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B784 : treeBlock 784 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B800 : treeBlock 800 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B816 : treeBlock 816 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B832 : treeBlock 832 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B848 : treeBlock 848 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B864 : treeBlock 864 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B880 : treeBlock 880 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B896 : treeBlock 896 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B912 : treeBlock 912 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B928 : treeBlock 928 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B944 : treeBlock 944 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B960 : treeBlock 960 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B976 : treeBlock 976 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B992 : treeBlock 992 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1008 : treeBlock 1008 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1024 : treeBlock 1024 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1040 : treeBlock 1040 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1056 : treeBlock 1056 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1072 : treeBlock 1072 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1088 : treeBlock 1088 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1104 : treeBlock 1104 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1120 : treeBlock 1120 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1136 : treeBlock 1136 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1152 : treeBlock 1152 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1168 : treeBlock 1168 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1184 : treeBlock 1184 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1200 : treeBlock 1200 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1216 : treeBlock 1216 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1232 : treeBlock 1232 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1248 : treeBlock 1248 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1264 : treeBlock 1264 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1280 : treeBlock 1280 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1296 : treeBlock 1296 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1312 : treeBlock 1312 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1328 : treeBlock 1328 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1344 : treeBlock 1344 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1360 : treeBlock 1360 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1376 : treeBlock 1376 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1392 : treeBlock 1392 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1408 : treeBlock 1408 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1424 : treeBlock 1424 16 q142Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142B1440 : treeBlock 1440 3 q142Ck = true := by decide +kernel
theorem q142Bk : treeBlock 0 1443 q142Ck = true := (@treeBlock_merge 0 736 707 q142Ck (@treeBlock_merge 0 368 368 q142Ck (@treeBlock_merge 0 192 176 q142Ck (@treeBlock_merge 0 96 96 q142Ck (@treeBlock_merge 0 48 48 q142Ck (@treeBlock_merge 0 32 16 q142Ck (@treeBlock_merge 0 16 16 q142Ck q142B0 q142B16) q142B32) (@treeBlock_merge 48 32 16 q142Ck (@treeBlock_merge 48 16 16 q142Ck q142B48 q142B64) q142B80)) (@treeBlock_merge 96 48 48 q142Ck (@treeBlock_merge 96 32 16 q142Ck (@treeBlock_merge 96 16 16 q142Ck q142B96 q142B112) q142B128) (@treeBlock_merge 144 32 16 q142Ck (@treeBlock_merge 144 16 16 q142Ck q142B144 q142B160) q142B176))) (@treeBlock_merge 192 96 80 q142Ck (@treeBlock_merge 192 48 48 q142Ck (@treeBlock_merge 192 32 16 q142Ck (@treeBlock_merge 192 16 16 q142Ck q142B192 q142B208) q142B224) (@treeBlock_merge 240 32 16 q142Ck (@treeBlock_merge 240 16 16 q142Ck q142B240 q142B256) q142B272)) (@treeBlock_merge 288 48 32 q142Ck (@treeBlock_merge 288 32 16 q142Ck (@treeBlock_merge 288 16 16 q142Ck q142B288 q142B304) q142B320) (@treeBlock_merge 336 16 16 q142Ck q142B336 q142B352)))) (@treeBlock_merge 368 192 176 q142Ck (@treeBlock_merge 368 96 96 q142Ck (@treeBlock_merge 368 48 48 q142Ck (@treeBlock_merge 368 32 16 q142Ck (@treeBlock_merge 368 16 16 q142Ck q142B368 q142B384) q142B400) (@treeBlock_merge 416 32 16 q142Ck (@treeBlock_merge 416 16 16 q142Ck q142B416 q142B432) q142B448)) (@treeBlock_merge 464 48 48 q142Ck (@treeBlock_merge 464 32 16 q142Ck (@treeBlock_merge 464 16 16 q142Ck q142B464 q142B480) q142B496) (@treeBlock_merge 512 32 16 q142Ck (@treeBlock_merge 512 16 16 q142Ck q142B512 q142B528) q142B544))) (@treeBlock_merge 560 96 80 q142Ck (@treeBlock_merge 560 48 48 q142Ck (@treeBlock_merge 560 32 16 q142Ck (@treeBlock_merge 560 16 16 q142Ck q142B560 q142B576) q142B592) (@treeBlock_merge 608 32 16 q142Ck (@treeBlock_merge 608 16 16 q142Ck q142B608 q142B624) q142B640)) (@treeBlock_merge 656 48 32 q142Ck (@treeBlock_merge 656 32 16 q142Ck (@treeBlock_merge 656 16 16 q142Ck q142B656 q142B672) q142B688) (@treeBlock_merge 704 16 16 q142Ck q142B704 q142B720))))) (@treeBlock_merge 736 368 339 q142Ck (@treeBlock_merge 736 192 176 q142Ck (@treeBlock_merge 736 96 96 q142Ck (@treeBlock_merge 736 48 48 q142Ck (@treeBlock_merge 736 32 16 q142Ck (@treeBlock_merge 736 16 16 q142Ck q142B736 q142B752) q142B768) (@treeBlock_merge 784 32 16 q142Ck (@treeBlock_merge 784 16 16 q142Ck q142B784 q142B800) q142B816)) (@treeBlock_merge 832 48 48 q142Ck (@treeBlock_merge 832 32 16 q142Ck (@treeBlock_merge 832 16 16 q142Ck q142B832 q142B848) q142B864) (@treeBlock_merge 880 32 16 q142Ck (@treeBlock_merge 880 16 16 q142Ck q142B880 q142B896) q142B912))) (@treeBlock_merge 928 96 80 q142Ck (@treeBlock_merge 928 48 48 q142Ck (@treeBlock_merge 928 32 16 q142Ck (@treeBlock_merge 928 16 16 q142Ck q142B928 q142B944) q142B960) (@treeBlock_merge 976 32 16 q142Ck (@treeBlock_merge 976 16 16 q142Ck q142B976 q142B992) q142B1008)) (@treeBlock_merge 1024 48 32 q142Ck (@treeBlock_merge 1024 32 16 q142Ck (@treeBlock_merge 1024 16 16 q142Ck q142B1024 q142B1040) q142B1056) (@treeBlock_merge 1072 16 16 q142Ck q142B1072 q142B1088)))) (@treeBlock_merge 1104 176 163 q142Ck (@treeBlock_merge 1104 96 80 q142Ck (@treeBlock_merge 1104 48 48 q142Ck (@treeBlock_merge 1104 32 16 q142Ck (@treeBlock_merge 1104 16 16 q142Ck q142B1104 q142B1120) q142B1136) (@treeBlock_merge 1152 32 16 q142Ck (@treeBlock_merge 1152 16 16 q142Ck q142B1152 q142B1168) q142B1184)) (@treeBlock_merge 1200 48 32 q142Ck (@treeBlock_merge 1200 32 16 q142Ck (@treeBlock_merge 1200 16 16 q142Ck q142B1200 q142B1216) q142B1232) (@treeBlock_merge 1248 16 16 q142Ck q142B1248 q142B1264))) (@treeBlock_merge 1280 96 67 q142Ck (@treeBlock_merge 1280 48 48 q142Ck (@treeBlock_merge 1280 32 16 q142Ck (@treeBlock_merge 1280 16 16 q142Ck q142B1280 q142B1296) q142B1312) (@treeBlock_merge 1328 32 16 q142Ck (@treeBlock_merge 1328 16 16 q142Ck q142B1328 q142B1344) q142B1360)) (@treeBlock_merge 1376 48 19 q142Ck (@treeBlock_merge 1376 32 16 q142Ck (@treeBlock_merge 1376 16 16 q142Ck q142B1376 q142B1392) q142B1408) (@treeBlock_merge 1424 16 3 q142Ck q142B1424 q142B1440))))))
theorem q142K : KnownBin q142C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q137Bin) q130Bin) q127Bin) q81Bin) q54Bin) q88Bin) q61Bin) q32Bin) q136Bin) q131Bin) q33Bin) q92Bin) q84Bin) q75Bin) q70Bin) q44Bin) q132Bin) q123Bin) q113Bin) q110Bin) q108Bin) q93Bin) q76Bin) q52Bin) q45Bin) q112Bin) q101Bin) q89Bin) q83Bin) q71Bin) q60Bin) q58Bin) q126Bin) q102Bin) q91Bin) q56Bin) q135Bin) q90Bin) q79Bin) q78Bin) q51Bin) q140Bin) q120Bin) q109Bin) q80Bin) q69Bin) q48Bin) q118Bin) q87Bin) q65Bin) q59Bin) q117Bin) q49Bin) q139Bin) q138Bin) q129Bin) q104Bin) q16Bin) q53Bin) q122Bin) q121Bin) q106Bin) q55Bin) q116Bin) q47Bin) q128Bin) q12Bin) q11Bin) q141Bin) q57Bin) q46Bin) q10Bin) q119Bin) q100Bin) q115Bin) q50Bin) q125Bin) q96Bin) q111Bin) q9Bin) q14Bin) q8Bin) q107Bin) q103Bin) q98Bin) q124Bin) q99Bin) q105Bin) q114Bin) q17Bin) q18Bin) q43Bin) q40Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142Bin : BinLower q142M q142W q142G 15 := by
  apply lowerDagV4 _ _ _ _ q142A _ _ _ q142K _ (fun _ b hb => dagNodeBounds_mem b hb) q142R q142Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q142C.all (fun b => q142M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
theorem binLowerEq {m m2 : Word} {s s2 : List Word} {t t2 : Word} {k : Nat}
    (hm : m = m2) (hs : s = s2) (ht : t = t2) (h : BinLower m s t k) : BinLower m2 s2 t2 k := by
  subst hm; subst hs; subst ht; exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootLower : BinLower (fullMask 256) qBase qGoal 15 :=
  binLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) q142Bin

end PEqualNP.Outside.L_meta_59502.Cert

namespace PEqualNP.Outside.L_meta_59502

open PEqualNP.CircuitLowerBounds

def upperGates : List Gate :=
  [⟨.or, [2, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [13, 16]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [7, 19]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [18, 20]⟩, ⟨.or, [21, 22]⟩]

def graphList : List Nat := [0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7]

def edgeValue (s : List Bool) : Bool := decide (∃ i < graphList.length / 2,
  s.getD (graphList.getD (2*i) 0) false = true ∧ s.getD (graphList.getD (2*i+1) 0) false = true)

theorem upper_shape : ∀ g ∈ upperGates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g h
  simp only [upperGates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr rfl, by decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem upper_sem (x : Fin 8 → Bool) :
    Circuit.eval ⟨upperGates, 23⟩ (List.ofFn x) = edgeValue (List.ofFn x) := by
  have h : ∀ a b c d e f g h : Bool,
      Circuit.eval ⟨upperGates, 23⟩ [a,b,c,d,e,f,g,h] = edgeValue [a,b,c,d,e,f,g,h] := by decide
  simp only [List.ofFn_succ, List.ofFn_zero]
  apply h

end PEqualNP.Outside.L_meta_59502

namespace PEqualNP.Outside.L_meta_59502
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_59502.Contraction

def truthInputs : List (BitVec 256) := Cert.qBase.map (BitVec.ofNat 256)
def truthGoal : BitVec 256 := BitVec.ofNat 256 Cert.qGoal

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem countBinary (lb : BinLower (fullMask 256) Cert.qBase Cert.qGoal 15)
    (gates : List Gate) (o : Nat) (hfan : FanInTwo ⟨gates, o⟩)
    (he : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates,o⟩ (List.ofFn x) = edgeValue (List.ofFn x)) :
    15 ≤ countNonNot gates := by
  let eb := gates.foldl hcsStep truthInputs
  have same : eb.getD o 0 = truthGoal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let x : Fin 8 → Bool := fun k => j.testBit k.val
    have hbank : ∀ i : Fin 256, truthInputs.map (fun v => v.getLsbD i.val) =
        List.ofFn (fun k : Fin 8 => i.val.testBit k.val) := by decide +kernel
    have hgraph : ∀ i : Fin 256, truthGoal.getLsbD i.val =
        edgeValue (List.ofFn (fun k : Fin 8 => i.val.testBit k.val)) := by decide +kernel
    have bits := hcsFoldBits truthInputs ⟨j,hj⟩ gates hfan
    calc
      (eb.getD o 0).getLsbD j = (eb.map fun v => v.getLsbD j).getD o false := hcsGetDBit eb j o
      _ = edgeValue (List.ofFn x) := by
        dsimp only [eb]
        rw [bits, hbank ⟨j,hj⟩]
        exact he x
      _ = truthGoal.getLsbD j := (hgraph ⟨j,hj⟩).symm
  have hroot : truthInputs.map BitVec.toNat = Cert.qBase := by decide +kernel
  have hr : ∀ v ∈ truthInputs, AvBin (fullMask 256) Cert.qBase v.toNat := by
    intro v hv
    apply Or.inr (Or.inr (Or.inl ?_))
    rw [← hroot]
    exact List.mem_map_of_mem hv
  obtain ⟨vs, len, built, reach⟩ := hcsBuildsBin truthInputs Cert.qBase gates hr hfan
  have av : AvBin (fullMask 256) (vs ++ Cert.qBase) Cert.qGoal := by
    rw [show Cert.qGoal = truthGoal.toNat by decide +kernel, ← same, List.getD_eq_getElem?_getD]
    cases h : eb[o]? with
    | none => exact Or.inl rfl
    | some v => exact reach v (List.mem_of_getElem? h)
  exact (lb vs built av).trans len

theorem finish (lb : BinLower (fullMask 256) Cert.qBase Cert.qGoal 15)
    (gates : List Gate) (o : Nat)
    (hg : ∀ g ∈ gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (he : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates,o⟩ (List.ofFn x) = edgeValue (List.ofFn x)) :
    ∃ (out : List Gate) (p : Nat),
      (∀ g ∈ out, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ out.length ≤ gates.length ∧
      ∀ x : Fin 8 → Bool, Circuit.eval ⟨out,p⟩ (List.ofFn x) = edgeValue (List.ofFn x) := by
  by_cases hn : ∃ g ∈ gates, g.op = .not
  · have hfan : FanInTwo ⟨gates,o⟩ := by
      intro g h
      obtain ⟨hop, len⟩ := hg g h
      refine ⟨?_, len⟩
      rcases hop with h | h | h <;> simp [h]
    have floor := countBinary lb gates o hfan he
    have used := countNonNot_le_sub hn
    refine ⟨upperGates,23,upper_shape,?_,upper_sem⟩
    change 16 ≤ gates.length
    omega
  · refine ⟨gates,o,?_,Nat.le_refl _,he⟩
    intro g h
    obtain ⟨hop, len⟩ := hg g h
    refine ⟨?_,len⟩
    rcases hop with h₁ | h₂ | h₃
    · exact Or.inl h₁
    · exact Or.inr h₂
    · exact (hn ⟨g,h,h₃⟩).elim

end PEqualNP.Outside.L_meta_59502

theorem PEqualNP.Outside.L_meta_59502 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hg _ hu
  apply PEqualNP.Outside.L_meta_59502.finish _ gates o hg hu
  exact PEqualNP.Outside.L_meta_59502.Cert.rootLower
