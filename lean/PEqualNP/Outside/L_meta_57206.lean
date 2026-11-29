import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57206.Contraction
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

end PEqualNP.Outside.L_meta_57206.Contraction

namespace PEqualNP.Outside.L_meta_57206.Cert
open PEqualNP.Outside.L_meta_57206.Contraction

def qS0 : WordMoveStep := ([(0x9999999999999999999999999999999999999999999999999999999999999999, 0), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x4444444444444444444444444444444444444444444444444444444444444444, 1)])
def qS1 : WordMoveStep := ([(0xffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff, 0), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff000000000000ffff000000000000ffff000000000000ffff00000000, 16)])
def qS2 : WordMoveStep := ([(0xff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff, 0), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff0000, 8)])
def qS3 : WordMoveStep := ([(0xaa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55, 0), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0x5500550055005500550055005500550055005500550055005500550055005500, 7)])
def qS4 : WordMoveStep := ([(0xcc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33, 0), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x3300330033003300330033003300330033003300330033003300330033003300, 6)])
def qS5 : WordMoveStep := ([(0xf00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f, 0), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f00, 4)])
def qS6 : WordMoveStep := ([(0xffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff, 0), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000000000000000, 48)])
def qS7 : WordMoveStep := ([(0xffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff, 0), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffffffff000000000000000000000000ffffffff0000000000000000, 32)])
def qS8 : WordMoveStep := ([(0xff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ff, 0), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00000000, 24)])
def qS9 : WordMoveStep := ([(0xaaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555, 0), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0x5555000055550000555500005555000055550000555500005555000055550000, 15)])
def qS10 : WordMoveStep := ([(0xcccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333, 0), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x3333000033330000333300003333000033330000333300003333000033330000, 14)])
def qS11 : WordMoveStep := ([(0xf0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f, 0), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000, 12)])
def qS12 : WordMoveStep := ([], [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 4)])
def qS13 : WordMoveStep := ([], [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 2)])
def qS14 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 0)], [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 4)])
def qS15 : WordMoveStep := ([(0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x3030303030303030303030303030303030303030303030303030303030303030, 2)])
def qS16 : WordMoveStep := ([(0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f, 0), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f00000000, 28)])
def qS17 : WordMoveStep := ([(0xff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff, 0), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff0000000000000000, 56)])
def qS18 : WordMoveStep := ([(0xffffffffffffffff00000000000000000000000000000000ffffffffffffffff, 0), (0xffffffffffffffff0000000000000000, 64)], [(0xffffffffffffffff00000000000000000000000000000000, 64)])
def qS19 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f, 0), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0000000000000000, 60)])
def qS20 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555, 0), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)], [(0x5555555555555555000000000000000055555555555555550000000000000000, 63)])
def qS21 : WordMoveStep := ([(0xffffffff00000000ffffffff0000000000000000ffffffff00000000ffffffff, 0), (0xffffffff00000000ffffffff00000000, 96)], [(0xffffffff00000000ffffffff00000000000000000000000000000000, 96)])
def qBase : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def qGoal : Word := 0xfffffffffffffffffffffffffffffffafffffffffffffffaffffffeeffeeeea0
def q0M : Word := 0x3030303
abbrev q0G : Word := qGoal &&& q0M
abbrev q0W : List Word := projectDAGStock q0M qBase [0, 3, 4]
def q0F : Bound := (q0M, q0W, 4, q0G)
def q0E := unpackWitnesses q0W [8720, 274448, 536584]
abbrev q0N : List Word := normStock q0M q0W
def q0C : List Bound := []
def q0S : DagSample := (0x40242011008440209080601018, 6)
def q0L : DagLinkList := dagExtractLinks 0x9 0x7 2 1 3 1 1
def q0D : Forest := fun i => decodeNode 1 4 0xe i
def q0T := dagTraceTagsBin q0M 6 (dagTagBases q0N 0x3624 0x337ad 6) 3 q0D
def q0St := dagTraceBin q0M q0N 3 q0D
def q0Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q0A : DagMovesOK q0M q0G 256 q0Mv := dagMovesOfCheck (by decide +kernel)
def q0NB : Nat → List Bound := dagNodeBounds q0C.toArray 0x0 0x0 2 1 1
def q0Ck := dagCheckNodeV4 q0M q0G q0NB 1 q0St q0Mv q0L q0S q0T
def q0RA (token : Nat) : Bool :=
  let s := rootState q0N 3 token
  !dagAllowedRootBin q0M q0E s.2.1 || dagLocalBin q0M q0G (dagKnownClosesBin q0G q0C) s ||
  dagRefBin q0M 1 q0St q0Mv (fun p tok => dagFindLink (q0L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q0RB0 : treeBlock 0 8 q0RA = true := by decide +kernel
theorem q0R : dagCheckRootsBin q0M q0G (dagKnownClosesBin q0G q0C) q0E (dagRefBin q0M 1 q0St q0Mv (fun p tok => dagFindLink (q0L p) tok) 0) q0N 3 = true := q0RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q0B0 : treeBlock 0 1 q0Ck = true := by decide +kernel
theorem q0Bk : treeBlock 0 1 q0Ck = true := q0B0
theorem q0K : KnownBin q0C := (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q0Bin : BinLower q0M q0W q0G 4 := by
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
def q1M : Word := 0x5050505
abbrev q1G : Word := qGoal &&& q1M
abbrev q1W : List Word := projectDAGStock q1M qBase [1, 3, 4]
def q1F : Bound := (q1M, q1W, 4, q1G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1Bin : BinLower q1M q1W q1G 4 := dagShiftLowerBin (width := 256) [qS0] q0Bin (by decide +kernel)
def q2M : Word := 0x30300000303
abbrev q2G : Word := qGoal &&& q2M
abbrev q2W : List Word := projectDAGStock q2M qBase [0, 3, 5]
def q2F : Bound := (q2M, q2W, 4, q2G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2Bin : BinLower q2M q2W q2G 4 := dagShiftLowerBin (width := 256) [qS1] q0Bin (by decide +kernel)
def q3M : Word := 0x3000300030003
abbrev q3G : Word := qGoal &&& q3M
abbrev q3W : List Word := projectDAGStock q3M qBase [0, 4, 5]
def q3F : Bound := (q3M, q3W, 4, q3G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3Bin : BinLower q3M q3W q3G 4 := dagShiftLowerBin (width := 256) [qS2, qS1] q0Bin (by decide +kernel)
def q4M : Word := 0x101010101010101
abbrev q4G : Word := qGoal &&& q4M
abbrev q4W : List Word := projectDAGStock q4M qBase [3, 4, 5]
def q4F : Bound := (q4M, q4W, 4, q4G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4Bin : BinLower q4M q4W q4G 4 := dagShiftLowerBin (width := 256) [qS3, qS4, qS5, qS2, qS1] q0Bin (by decide +kernel)
def q5M : Word := 0x3030000000000000303
abbrev q5G : Word := qGoal &&& q5M
abbrev q5W : List Word := projectDAGStock q5M qBase [0, 3, 6]
def q5F : Bound := (q5M, q5W, 4, q5G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5Bin : BinLower q5M q5W q5G 4 := dagShiftLowerBin (width := 256) [qS6, qS7] q0Bin (by decide +kernel)
def q6M : Word := 0x300030000000000030003
abbrev q6G : Word := qGoal &&& q6M
abbrev q6W : List Word := projectDAGStock q6M qBase [0, 4, 6]
def q6F : Bound := (q6M, q6W, 4, q6G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6Bin : BinLower q6M q6W q6G 4 := dagShiftLowerBin (width := 256) [qS2, qS6, qS7] q0Bin (by decide +kernel)
def q7M : Word := 0x10101010000000001010101
abbrev q7G : Word := qGoal &&& q7M
abbrev q7W : List Word := projectDAGStock q7M qBase [3, 4, 6]
def q7F : Bound := (q7M, q7W, 4, q7G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7Bin : BinLower q7M q7W q7G 4 := dagShiftLowerBin (width := 256) [qS3, qS4, qS5, qS2, qS6, qS7] q0Bin (by decide +kernel)
def q8M : Word := 0x3000000030000000300000003
abbrev q8G : Word := qGoal &&& q8M
abbrev q8W : List Word := projectDAGStock q8M qBase [0, 5, 6]
def q8F : Bound := (q8M, q8W, 4, q8G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8Bin : BinLower q8M q8W q8G 4 := dagShiftLowerBin (width := 256) [qS8, qS6] q0Bin (by decide +kernel)
def q9M : Word := 0x101000001010000010100000101
abbrev q9G : Word := qGoal &&& q9M
abbrev q9W : List Word := projectDAGStock q9M qBase [3, 5, 6]
def q9F : Bound := (q9M, q9W, 4, q9G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9Bin : BinLower q9M q9W q9G 4 := dagShiftLowerBin (width := 256) [qS3, qS4, qS5, qS8, qS6] q0Bin (by decide +kernel)
def q10M : Word := 0x10001000100010001000100010001
abbrev q10G : Word := qGoal &&& q10M
abbrev q10W : List Word := projectDAGStock q10M qBase [4, 5, 6]
def q10F : Bound := (q10M, q10W, 4, q10G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10Bin : BinLower q10M q10W q10G 4 := dagShiftLowerBin (width := 256) [qS9, qS10, qS11, qS8, qS6, qS7] q0Bin (by decide +kernel)
def q11M : Word := 0x50505050
abbrev q11G : Word := qGoal &&& q11M
abbrev q11W : List Word := projectDAGStock q11M qBase [1, 3, 4]
def q11F : Bound := (q11M, q11W, 4, q11G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11Bin : BinLower q11M q11W q11G 4 := dagShiftLowerBin (width := 256) [qS12, qS0] q0Bin (by decide +kernel)
def q12M : Word := 0x505000005050
abbrev q12G : Word := qGoal &&& q12M
abbrev q12W : List Word := projectDAGStock q12M qBase [1, 3, 5]
def q12F : Bound := (q12M, q12W, 4, q12G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12Bin : BinLower q12M q12W q12G 4 := dagShiftLowerBin (width := 256) [qS12, qS0, qS1] q0Bin (by decide +kernel)
def q13M : Word := 0x50005000500050
abbrev q13G : Word := qGoal &&& q13M
abbrev q13W : List Word := projectDAGStock q13M qBase [1, 4, 5]
def q13F : Bound := (q13M, q13W, 4, q13G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13Bin : BinLower q13M q13W q13G 4 := dagShiftLowerBin (width := 256) [qS12, qS0, qS2, qS1] q0Bin (by decide +kernel)
def q14M : Word := 0xcc00000000000000cc
abbrev q14G : Word := qGoal &&& q14M
abbrev q14W : List Word := projectDAGStock q14M qBase [0, 2, 6]
def q14F : Bound := (q14M, q14W, 4, q14G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14Bin : BinLower q14M q14W q14G 4 := dagShiftLowerBin (width := 256) [qS13, qS5, qS6, qS7] q0Bin (by decide +kernel)
def q15M : Word := 0xc3c3
abbrev q15G : Word := qGoal &&& q15M
abbrev q15W : List Word := projectDAGStock q15M qBase [0, 1, 3]
def q15F : Bound := (q15M, q15W, 4, q15G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15Bin : BinLower q15M q15W q15G 4 := dagShiftLowerBin (width := 256) [qS14, qS15, qS11, qS2] q0Bin (by decide +kernel)
def q16M : Word := 0xc300c3
abbrev q16G : Word := qGoal &&& q16M
abbrev q16W : List Word := projectDAGStock q16M qBase [0, 1, 4]
def q16F : Bound := (q16M, q16W, 4, q16G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16Bin : BinLower q16M q16W q16G 4 := dagShiftLowerBin (width := 256) [qS14, qS15, qS5] q0Bin (by decide +kernel)
def q17M : Word := 0xc3000000c3
abbrev q17G : Word := qGoal &&& q17M
abbrev q17W : List Word := projectDAGStock q17M qBase [0, 1, 5]
def q17F : Bound := (q17M, q17W, 4, q17G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17Bin : BinLower q17M q17W q17G 4 := dagShiftLowerBin (width := 256) [qS14, qS15, qS5, qS1] q0Bin (by decide +kernel)
def q18M : Word := 0x41410000000000004141
abbrev q18G : Word := qGoal &&& q18M
abbrev q18W : List Word := projectDAGStock q18M qBase [1, 3, 6]
def q18F : Bound := (q18M, q18W, 4, q18G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18Bin : BinLower q18M q18W q18G 4 := dagShiftLowerBin (width := 256) [qS14, qS0, qS6, qS7] q0Bin (by decide +kernel)
def q19M : Word := 0x4100410000000000410041
abbrev q19G : Word := qGoal &&& q19M
abbrev q19W : List Word := projectDAGStock q19M qBase [1, 4, 6]
def q19F : Bound := (q19M, q19W, 4, q19G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19Bin : BinLower q19M q19W q19G 4 := dagShiftLowerBin (width := 256) [qS14, qS0, qS2, qS6, qS7] q0Bin (by decide +kernel)
def q20M : Word := 0x41000000410000004100000041
abbrev q20G : Word := qGoal &&& q20M
abbrev q20W : List Word := projectDAGStock q20M qBase [1, 5, 6]
def q20F : Bound := (q20M, q20W, 4, q20G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20Bin : BinLower q20M q20W q20G 4 := dagShiftLowerBin (width := 256) [qS14, qS0, qS8, qS6] q0Bin (by decide +kernel)
def q21M : Word := 0x303030303030303
abbrev q21G : Word := qGoal &&& q21M
abbrev q21W : List Word := projectDAGStock q21M qBase [0, 3, 4, 5]
def q21F : Bound := (q21M, q21W, 7, q21G)
def q21E := unpackWitnesses q21W [16928, 282656, 548896, 811024]
abbrev q21N : List Word := normStock q21M q21W
def q21C : List Bound := [q0F, q2F, q3F, q4F]
def q21S : DagSample := (0x80442018040601009100840209100a01028008840211100c02030, 12)
def q21L : DagLinkList := dagExtractLinks 0x8e11c2384708e11c2384708e11c230c608c114620c408630c210c1182104200bf17c2f81e8bd0782ec5d0b91720e05c03715f09e0fc1781f01e00b001 0xaa10154202ac4052030a11013218284404a860a31013816264404a8609a1012c182403c4609881104ea18a24293484260104a018a10292004283104e4191f43e348645c10470109e0191202277108e4211b44e348844c0c46810990190e02263104bc209243218844580f880191502e12044531089c1892442168444413880210f02e0e0443a1086c190c442168642813848210803e0e0641a0cc2a1984423060660808c08098000f 11 4 12 6 1
def q21D : Forest := fun i => decodeNode 6 18 0x3101d0186f101302c46100d830300f0a04c210a470291f104643e180646c4216108544e151085019171044841100f8402e1310838310d108304e0c108302e0e1082832091082432081382042080f820320a0cc14330508c10330408c10130403c0 i
def q21T := dagTraceTagsBin q21M 12 (dagTagBases q21N 0x63388f1f8f44 0xfb3cef3fef5d 12) 6 q21D
def q21St := dagTraceBin q21M q21N 6 q21D
def q21Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21A : DagMovesOK q21M q21G 256 q21Mv := dagMovesOfCheck (by decide +kernel)
def q21NB : Nat → List Bound := dagNodeBounds q21C.toArray 0x1f27c1e2781d2709c0701c0701b26c1b068992641896217a5a9685a15a5293a4e1314c122449023c8f03a4e8384c4290841904409004 0x98449de213139c8d9b4e8dc99cd8e4e4 10 3 2
def q21Ck := dagCheckNodeV4 q21M q21G q21NB 43 q21St q21Mv q21L q21S q21T
def q21RA (token : Nat) : Bool :=
  let s := rootState q21N 6 token
  !dagAllowedRootBin q21M q21E s.2.1 || dagLocalBin q21M q21G (dagKnownClosesBin q21G q21C) s ||
  dagRefBin q21M 43 q21St q21Mv (fun p tok => dagFindLink (q21L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21RB0 : treeBlock 0 16 q21RA = true := by decide +kernel
theorem q21R : dagCheckRootsBin q21M q21G (dagKnownClosesBin q21G q21C) q21E (dagRefBin q21M 43 q21St q21Mv (fun p tok => dagFindLink (q21L p) tok) 0) q21N 6 = true := q21RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21B0 : treeBlock 0 16 q21Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21B16 : treeBlock 16 16 q21Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21B32 : treeBlock 32 11 q21Ck = true := by decide +kernel
theorem q21Bk : treeBlock 0 43 q21Ck = true := (@treeBlock_merge 0 32 11 q21Ck (@treeBlock_merge 0 16 16 q21Ck q21B0 q21B16) q21B32)
theorem q21K : KnownBin q21C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q4Bin) q3Bin) q2Bin) q0Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21Bin : BinLower q21M q21W q21G 7 := by
  apply lowerDagV4 _ _ _ _ q21A _ _ _ q21K _ (fun _ b hb => dagNodeBounds_mem b hb) q21R q21Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q21C.all (fun b => q21M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q22M : Word := 0x30303030000000003030303
abbrev q22G : Word := qGoal &&& q22M
abbrev q22W : List Word := projectDAGStock q22M qBase [0, 3, 4, 6]
def q22F : Bound := (q22M, q22W, 7, q22G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q22Bin : BinLower q22M q22W q22G 7 := dagShiftLowerBin (width := 256) [qS7] q21Bin (by decide +kernel)
def q23M : Word := 0x303000003030000030300000303
abbrev q23G : Word := qGoal &&& q23M
abbrev q23W : List Word := projectDAGStock q23M qBase [0, 3, 5, 6]
def q23F : Bound := (q23M, q23W, 7, q23G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23Bin : BinLower q23M q23W q23G 7 := dagShiftLowerBin (width := 256) [qS1, qS7] q21Bin (by decide +kernel)
def q24M : Word := 0x30003000300030003000300030003
abbrev q24G : Word := qGoal &&& q24M
abbrev q24W : List Word := projectDAGStock q24M qBase [0, 4, 5, 6]
def q24F : Bound := (q24M, q24W, 7, q24G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24Bin : BinLower q24M q24W q24G 7 := dagShiftLowerBin (width := 256) [qS2, qS1, qS7] q21Bin (by decide +kernel)
def q25M : Word := 0x1010101010101010101010101010101
abbrev q25G : Word := qGoal &&& q25M
abbrev q25W : List Word := projectDAGStock q25M qBase [3, 4, 5, 6]
def q25F : Bound := (q25M, q25W, 7, q25G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25Bin : BinLower q25M q25W q25G 7 := dagShiftLowerBin (width := 256) [qS3, qS4, qS5, qS2, qS1, qS7] q21Bin (by decide +kernel)
def q26M : Word := 0x5050505050505050
abbrev q26G : Word := qGoal &&& q26M
abbrev q26W : List Word := projectDAGStock q26M qBase [1, 3, 4, 5]
def q26F : Bound := (q26M, q26W, 7, q26G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26Bin : BinLower q26M q26W q26G 7 := dagShiftLowerBin (width := 256) [qS12, qS0] q21Bin (by decide +kernel)
def q27M : Word := 0xc3c3c3c3
abbrev q27G : Word := qGoal &&& q27M
abbrev q27W : List Word := projectDAGStock q27M qBase [0, 1, 3, 4]
def q27F : Bound := (q27M, q27W, 7, q27G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27Bin : BinLower q27M q27W q27G 7 := dagShiftLowerBin (width := 256) [qS14, qS15, qS16, qS8, qS1] q21Bin (by decide +kernel)
def q28M : Word := 0xc3c30000c3c3
abbrev q28G : Word := qGoal &&& q28M
abbrev q28W : List Word := projectDAGStock q28M qBase [0, 1, 3, 5]
def q28F : Bound := (q28M, q28W, 7, q28G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28Bin : BinLower q28M q28W q28G 7 := dagShiftLowerBin (width := 256) [qS14, qS15, qS11, qS2] q21Bin (by decide +kernel)
def q29M : Word := 0xc300c300c300c3
abbrev q29G : Word := qGoal &&& q29M
abbrev q29W : List Word := projectDAGStock q29M qBase [0, 1, 4, 5]
def q29F : Bound := (q29M, q29W, 7, q29G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29Bin : BinLower q29M q29W q29G 7 := dagShiftLowerBin (width := 256) [qS14, qS15, qS5] q21Bin (by decide +kernel)
def q30M : Word := 0xc3c3000000000000c3c3
abbrev q30G : Word := qGoal &&& q30M
abbrev q30W : List Word := projectDAGStock q30M qBase [0, 1, 3, 6]
def q30F : Bound := (q30M, q30W, 7, q30G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30Bin : BinLower q30M q30W q30G 7 := dagShiftLowerBin (width := 256) [qS14, qS15, qS11, qS2, qS7] q21Bin (by decide +kernel)
def q31M : Word := 0xc300c30000000000c300c3
abbrev q31G : Word := qGoal &&& q31M
abbrev q31W : List Word := projectDAGStock q31M qBase [0, 1, 4, 6]
def q31F : Bound := (q31M, q31W, 7, q31G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q31Bin : BinLower q31M q31W q31G 7 := dagShiftLowerBin (width := 256) [qS14, qS15, qS5, qS7] q21Bin (by decide +kernel)
def q32M : Word := 0x414141410000000041414141
abbrev q32G : Word := qGoal &&& q32M
abbrev q32W : List Word := projectDAGStock q32M qBase [1, 3, 4, 6]
def q32F : Bound := (q32M, q32W, 7, q32G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q32Bin : BinLower q32M q32W q32G 7 := dagShiftLowerBin (width := 256) [qS14, qS0, qS7] q21Bin (by decide +kernel)
def q33M : Word := 0xc3000000c3000000c3000000c3
abbrev q33G : Word := qGoal &&& q33M
abbrev q33W : List Word := projectDAGStock q33M qBase [0, 1, 5, 6]
def q33F : Bound := (q33M, q33W, 7, q33G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q33Bin : BinLower q33M q33W q33G 7 := dagShiftLowerBin (width := 256) [qS14, qS15, qS5, qS1, qS7] q21Bin (by decide +kernel)
def q34M : Word := 0x4141000041410000414100004141
abbrev q34G : Word := qGoal &&& q34M
abbrev q34W : List Word := projectDAGStock q34M qBase [1, 3, 5, 6]
def q34F : Bound := (q34M, q34W, 7, q34G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q34Bin : BinLower q34M q34W q34G 7 := dagShiftLowerBin (width := 256) [qS14, qS0, qS1, qS7] q21Bin (by decide +kernel)
def q35M : Word := 0x3030303030303030303030303030303
abbrev q35G : Word := qGoal &&& q35M
abbrev q35W : List Word := projectDAGStock q35M qBase [0, 3, 4, 5, 6]
def q35F : Bound := (q35M, q35W, 10, q35G)
def q35E := unpackWitnesses q35W [33344, 299072, 565312, 835648, 1097760]
abbrev q35N : List Word := normStock q35M q35W
def q35C : List Bound := [q0F, q23F, q24F, q4F, q21F, q2F, q22F, q25F, q10F, q7F, q3F, q5F, q9F, q6F, q8F]
def q35S : DagSample := (0x1031009840229009201021009242060009804050100a41029041240231009444031100e08011200600011000840041080640018000a00048001400060080442018040604021100a01028100c02030040248041008248048041200211201402050009040221201804060, 47)
def q35L : DagLinkList := dagExtractLinks 0x8f608f608f608f608f608f608f608f418f408f218f208f208f208f208f208f208f208f208f208f018f008ec28ea18e818e428e408e408e218e208e208e208e018de18de08de08de08dc18da18d628d418d028d008d008ce18ce08ce08ce08cc18cc08ca18ca08ca08ca08ca08ca08c818c428c028c008be18bc18bc08bc08bc08bc08bc08bc08bc08bc08bc08bc08bc08bc08b448b408aa58a62898788e588e08864882287e287e087e087e087a2874386a586818642860285c285c085c085c085c085a185628560856084c58482846184608460846084608441844084408440844083a5836282e482a282a082a0828182048200814680a57f897f237ee27e457e407e407d867c887c047c007b467a487929792078e27845782177e277647703766576607660766076227585750474a374057327728571e571077100710070c270c070c07082708070806fe56fa26fa06f626f606f416ec46e826de56dc16d446d026ca36c056be16ba26ba06ba06ba06ba06ba06ba06ba06ba06ba06ba06ba06ba06ba06ba06b056a2769e2694568a567c7678267046700670066c266c066c06663660365e165e065e065e06545652165206520652064e264e064e064836423642064206420638562e562c162a1610d5fca5f065ea35d6a5ca65be65b455ae35a835a2359c359065865580357a3574355ad546a540353a3534352e3514d50e34faa4f434dad4c0d49b348e6488346ed454d43ad415340a53f6a3ea63e433de33d833c4a3aad396a38e438263785364a35a5350534463386332332c33263320331a3314330e3308330232fc32e2d2cea2baa2b242a6629c5282d27a426e6264524ad22722187200c1dd21ce71b6c1859153912f210b20fc70e4c0c6f0b870a0c082f05f203b20172002a0001 0x1a000c194101806888401d090805a220c1b4042002888406d01080ca011011412260286420050d0989a020c01424200284c4075008800a1310134042022804400d048800a091001416241280c4025018801a02100340420028044015018800a0310073321c1a5242014ec098d870081f1e628027a450447c880d8e10c092d028027e4507c68840397b10813f4270e4484204f889c88f910853a0270a5a04204f60a0f8eb10013c420223e0500c2006009da0e01382263226040644006009d01401390200270c50645c0a0d8111419020283e52c504c8588029b2141f2a6272642c4204dd09c09b2108535027026e85014da0a009b31401358282e6084004d60a009a210052a0180266c5064ac0a0d86a101b09418321a440642486108081003304280e5083003fc09807f813032e428361084004b88a0c841100122028066483004c8860196a140331420025a45004c4880d8390c1907018020005c04c1090394a0c0d1902e121c0306c9d0a038f210130d418025e45004b80a028080c012e828025ac5004b10a0d85a101908220363c8501c7908098320c191e2280a3c4404418860096014090c02002020303ca48a0d90910190e02802564503ca0880095a13812a2273642442345809c68701085276284240c401c71060e8691411062201a1805014a589d09031081294273640842444c89c8869108d130271a1a04204a50a009420e0521228222a44c049e0a108eb101b20428260a830742c88008f0142124627423ac426c9109cd8ea1085242270a3a442049009c08e810871c42826168404c1506028e114110b220220a43004700a06858100d050181e4c44034980800804150f25218064a4203494060092808010042e024c840048c840093312012542e02484304c2884009220c130a2103a14030048d07298890b930a211222202e4428044190a0c01212181e408504c25060690114110921802440503c7d0a018fa100d1f228023e440048a0a0d82a1019052200240c50047d88078f214011c4183a12450048589c08fb10811e421222044e442488468d8138d060210241050047d8a008ea101308418320a0403c7a0a008f314011d6202610830742088008e310530f41f2610832443c87c88410c8d1a01f1a0a0320c6c8a008d814011b828023444023f906818c91403152200232050045408018a1100114020063045004600a047f20e0119624023085c0c4c8a01881100118828022e450045d09c18b1138310221022c04e044008408b0140115624022885c044c8a018791001146280224430044e0a01879100110028022484e0c4489c1879108111027021e0420444060088114010f220121ac502425880186a140309420320205024318841872138309421021c44e042488408101381010210a1c85004388a0286b140908620021a8500c21080083014010d8280218c50142d88018421001092280216c420c2909c184210810a2270210442041c09c082810850a418021443014258a028431001094280210840141d06008390c0906628060c85004188a00834140505620020a840041008808201700ff026120603c0c0c05808180701030220a0485004088a1080b141b01428320245064060a0280b140101428020005c03f409847e00f02fc01601f801c04000b807f81308fe01e05fc02c03f803807e81500fc02a11db05913e60a296531080fb427255e842730888466090c00fa211195642013d009c26f81080f1018b50003003e60a2f54b1080f84270d5a84203dc8a007b1109aa821801ea42a13cc09c26881080f462891d6c4903cd88207910f9897028312603203c58c0c4721800f003601bec5123a9892068b105a8042834fa83262008a0c3e90c80ef02e81dc03e0198064276c1440ec6282598c424b8d09c95821084e902701db05103b18a0f6031080eb42701d484213a009c074b1440e8620a5bc832039c87c96e90c80e66301d9643003940780733181abf21801c803c3370860c5010a1aa001e01ca86003910a0d5021020cc82901c6c5e82c18a467111798c7029098a040038a0a306f31080e142741ba8426318084565b1404c442801c005c1b7188015010f08a002601c1060130c88045001020c883035848606ab10a036121006ac418318446062b08a026111004ac21801be06031d00a0440810007401805988600b7909036020c00cc23001bc44813008600580180c9f02e01ba04821fc060165a1806bf42001b8830036d0d806d21300d841e05b203c036405806c00700d703601ac05c03540990644180eca43035528505af9080f3ea0c0cca230315245052f8880e3e90c0caf030015a05021f808003300c0cd422801a84408228860069c1480d262f01a2c520b250a4d3e21000c922930f844003400bc05681480cf026859c03c033805806680700ca8290198c5e82bd8a476121482c142001968321aad06066391798ac229193205e32040a404781044800201995460032a0c1057b1800c8430357c8501af908093f20c18a9228095244041cc860064814087d02000ca0300321886762a138ec4421b5568420b1507c16220cc6ab419198a44e3310886c5591080c521f018843312ac86464b8138c8e0219900042025c07c04700cc080019018f051031909c0629140ec0221192c04e31fc08406231802bf620018643c13098c0a5f31420aa62001848603af90a0d5521000bc418095846071f48a083991000ac03030fa05031cc08006141440c1628097cc42030109cd5521080bf4188d5083012cc8a2255914109522720fc442324c09c63e8108ebe829017cc5202f5880d5b2179aaa4293d1a83149f106025b11784aa229211a44171f088005a81780a90290178c431ad109c359210c6a8421252483e4a3106693e20c84b4227096444312a088484910f908c219a0f843202d009c059010c0a8021192403e323006663e00c80ba621017684e02e108475b9108cb7021197505802e98b005ca1b00b842c1d6c4400ad886093d9080cb6020016c03041ec04005bb1240b6419016a43202d084084880f907b0190566c5002cd0a004591400b38300164c4002c4098158a1000b122010ea04002be0a405831780ae6291d588520aad08065611480ab220194a05e31d00a40538134cafa30015f06002b98c075521402aa42024f483032a88a0055110107a218015a05021cc08005180f0060018015905102ad8a005531080a94210150830424089c83d1108ca202718e6042029807a053c1802a6420014c44021b4080052c1440a4427014684221b507a15111080a202110da44c02200d805081702a001e014002c027d89004f21b009c42e013484c0a648c014a9140290220013206002540a0048010009e628813ac49026988214a10c80940190139052026d8bc04d3148298229013005202660a204c21380972280526442025809c0480108095829012885e024c8a4049110009102f01200520a3d8c0047a18008b230051ac5002350a0045114008f830011cc6002240d8046c14008c628010a05c022e0c043a91300880360115050219c8980420170289430011246002200c0043817028601e010c02c0a150a00429140084028010606c0a0807804100b088163010fcc5021e9880140a18027e42804f484002048c003f114007a22000e806001980a00350130060020010305112018a043eb10808042804fa84201fc89c03d110807902e80d204e019408403f414847d62908f8c4001f50a403e210007b22f00f445201dc0bc039814806c02690f2c6009e50c003c918007203000e505d01e1892035310487741904ee43201dc06403911b007602e10ea04c09d407803a80b007482890e6c4209cd084039910807202e80e204e01c009a037813006e02280c004221b407a13680b406d00e90d8c5009b10a0036114005f02800d6c5e01a98a402fb13486942904d245201a40a402f917006803610ce04c099c07803380b006682910cac5209950a4032914806402f00c605d01880b8030815406002900be04d217807a12f00b405e00e88bac51215d89242a310c45c62080ba851095d09212a210c05c4208c8c83361008a0e1e10c983c21108b603e116806622c80c805b01700b4023016404422c314445762080b0851015d082925a0cc45601f00ac02e11558c222a314445362080aa86101510a2029a10504a2191894422114807c82380c8052017188e02281320a6d21314864262134a285e693d0a6d19a1486514270c9e84318cd084c211148442221008043061440bcc27814d83302908a204e113c0862198108c5182880a2c51812d886628113805021f307e04210fc064627d18404f830b494c521929884c1f214843e421189c45201388846268179a47029009a04e191c0840265184c468290096c5e80c98a41212180e3d4290c788400929064318a0c0042230187a45210f088002510c8431218006c06100cc0c06168178c1e0290050041207408002480f804801c808e032008406200c00c0046a31408306280e18dd0193188241431347685018ed080022a0c921c418008246260ec8a021d9102027219203843000e00dc0190188c270288088050009c08240e010204301f0086039807c06400f80c4014018188505101098a2020b10c0404281c7884208f106461f9138c3e221b06244200fc87c01f10cc431219185404e309808660e810802a01f004c033007406401ec14c43c6290876c4200f10a401da10803a418086e45e10d48a62189149029227204a443407088401b8178035029806205230a409c612810cc1c0211872c4900e509201c20cce37219046e42230dc06401b8088c36a30806d06138d58a411ab108c35429006a84230908a40121108c3402f184205200d009c0108108c338288066c5100c9886718a108231419186244200c4864618013cc2f027185c043306008401800fc02f01f005c0330060064016c14c02c42f005684e08a88a4114910802a029005204200a20c4013c148226631044ac5200990c4012a148024231004645200880dc010818802002f003e052007a0a640eb14881c621043a852087108400e914801c221003605f00680bc00c814c018029002e04f005809c00a810c0140214020851204d08240920e4811419c00e83168408a2109910421221c8422433681c862906908d8100288026041004807200880cd807018a01a0233034026c084144410628c01ac4300410a2d06a10c60d419b016442102c864005908980f027301c043601c08420780f840e019880e032003c05c007008c007011181b05300358a6006310c20b4291c1484208290640059148c0a221001443200240bc004014c007029180c04e3014086602010800601f000a0330010064001b10c802421c0028330808886d0090cc60121180040436004066200808c001009800001f 16 5 13 9 5
def q35D : Forest := fun i => decodeNode 9 22 0x10812e4264958811e624451881094273e089cf88283dd080f741c3d40a0f40203d18a0f34283b18a0eb8283a5080e962838c860d3220349090cd22832e0a0ca6283280a0c942731889cc6428305070c18282fd890b742e2dd060b641cad60a0ae6272b20a0ab6282ad8a0aa6202a9882a982828c880a362426a0a0994272600a0976242598a09582825109c930182488a0912202448a0808281f98a07e6211f48607c4281ed0807b2181e20a0744201d00b86f0221b88a06a4281980b8610261840386102a1800a85f4271788445e82897509c5d2281748845d2151758a25c62097087c5c63016c0d85b02e96807c5a8289618a0584271610845862895d8825721f15d8c05543014d0a05362f14a0a2514271460c04e0301348904c0241310604b4361290984a016124038490361200b848026120880468291158bc456291140bc450269140584400e1118bc4341910e0c0420281098864182890109c402281018c03f21e0fe0a23d6280f509c3d4188f58a43c6200f18863b4270e98b0394360e50b0396248e1064382190e0840388300d9880362200d58bc348300cd8c0330280ce0a2326280c9884324210c9060328300c4880318288c109c304210c00843002e0bc0582f6240b98a22d6248b60a42c62f0b18a42c8288ad09c2b2280ac09c2b8290a90bc2a2290a88802a02f0a80a42a83009d8c0278280998a0268300960a02423008c0c02302e088058222280840a021036080058208288790a01e22707a0a41d4290750801d22f0748a41d2300718921b01906c0b81a01606a0a2192210640ba1902706409a1902606408a1900e8648a01862f05d8a41702905c0d81601605a0a4152290540bc1502e8540b81502a8540a41502685403a1542885108214017050046140110510a21342084c05c134308490a21242084805c1262884087c1083083c8840f02703e8c20e62f0388640e01f0380720e01903a8c40d4190340a00d01c8358a20c6218310a00c21f0308660c82982d0a40b42102d0600b4248290660a01102a0c20942102409c096288218860821902007e0801f0200660882981d0bc0742701c0a40702101e0c4068290190c4064290188c4062290180dc060310180bc0602901a0a6052290148840502f8140bc050298140a40502781409c0502181408405020810072040198110a20301700c04603629809886022290088640202f0080a60202900807c02019808064026218040860100980403e00 i
def q35T := dagTraceTagsBin q35M 47 (dagTagBases q35N 0x9c0a1f6f1b3cb8eb87268fefee033473e3c5253bb707fc5435fb8ffa44 0x4579fffffdb377cffffb6efffbfff7cfbfbffcf3fff2fff7fff9ffffadd 47) 9 q35D
def q35St := dagTraceBin q35M q35N 9 q35D
def q35Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 6, 5, 7] 0 i.val)
def q35Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 6, 5, 7] 0 i.val)
def q35Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 5, 4, 6, 7] 0 i.val)
def q35Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 5, 4, 6, 7] 0 i.val)
def q35Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 6, 4, 5, 7] 0 i.val)
def q35Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 5, 6, 4, 7] 0 i.val)
def q35Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 5, 6, 4, 7] 0 i.val)
def q35Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 6, 4, 5, 7] 0 i.val)
def q35Mp4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 6, 5, 4, 7] 0 i.val)
def q35Mi4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 6, 5, 4, 7] 0 i.val)
def q35Mp5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 4, 3, 5, 6, 7] 0 i.val)
def q35Mi5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 4, 3, 5, 6, 7] 0 i.val)
def q35Mp6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 4, 3, 6, 5, 7] 0 i.val)
def q35Mi6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 4, 3, 6, 5, 7] 0 i.val)
def q35Mp7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 3, 4, 6, 7] 0 i.val)
def q35Mi7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 4, 5, 3, 6, 7] 0 i.val)
def q35Mp8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 6, 3, 4, 5, 7] 0 i.val)
def q35Mi8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 4, 5, 6, 3, 7] 0 i.val)
def q35Mp9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 3, 6, 4, 7] 0 i.val)
def q35Mi9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 4, 6, 3, 5, 7] 0 i.val)
def q35Mp10 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 6, 3, 5, 4, 7] 0 i.val)
def q35Mi10 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 4, 6, 5, 3, 7] 0 i.val)
def q35Mp11 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 4, 5, 3, 6, 7] 0 i.val)
def q35Mi11 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 3, 4, 6, 7] 0 i.val)
def q35Mp12 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 4, 6, 3, 5, 7] 0 i.val)
def q35Mi12 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 3, 6, 4, 7] 0 i.val)
def q35Mp13 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 3, 6, 7] 0 i.val)
def q35Mi13 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 3, 6, 7] 0 i.val)
def q35Mp14 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 6, 4, 3, 5, 7] 0 i.val)
def q35Mi14 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 6, 3, 7] 0 i.val)
def q35Mp15 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 6, 3, 4, 7] 0 i.val)
def q35Mi15 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 6, 3, 4, 7] 0 i.val)
def q35Mv := dagMoves ([([qS7], q35Mp0, q35Mi0), ([qS1], q35Mp1, q35Mi1), ([qS6, qS7], q35Mp2, q35Mi2), ([qS1, qS7], q35Mp3, q35Mi3), ([qS6], q35Mp4, q35Mi4), ([qS2], q35Mp5, q35Mi5), ([qS2, qS7], q35Mp6, q35Mi6), ([qS8, qS1], q35Mp7, q35Mi7), ([qS17, qS6, qS7], q35Mp8, q35Mi8), ([qS8, qS1, qS7], q35Mp9, q35Mi9), ([qS17, qS6], q35Mp10, q35Mi10), ([qS2, qS1], q35Mp11, q35Mi11), ([qS2, qS6, qS7], q35Mp12, q35Mi12), ([qS8], q35Mp13, q35Mi13), ([qS17, qS7], q35Mp14, q35Mi14), ([qS8, qS6], q35Mp15, q35Mi15)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35A : DagMovesOK q35M q35G 256 q35Mv := dagMovesOfCheck (by decide +kernel)
def q35NB : Nat → List Bound := dagNodeBounds q35C.toArray 0x2a91aa42a81aa02a71a9c2a70a986a51a942a50a942a41a902a40a902a31a886a20a846a01a8029f1a7869e0a7829e0a7469c1a7029b1a6c29a1a682991a642981a5c6970a586960a582960a582951a542950a542941a4c6930a4c2930a4c2930a486920a482920a446901a4028f1a3868e0a3828e0a3468d0a3428d0a3428d0a306893a242881a0d68219fce7e19f827d19e8e7829d4e7419d027139c427109c066f19bc26b49a4a67299c2661998264298c662198825f397865d197065b196865919606553950654094c652193ce4e193464c1924e490924243690c24218fce3b48e4a3908d523418c4e3108b5227689c2261898226089462418902213878e1a4860a18085c6161854615084160f183c20a581ce04380c602180460018001ff17fc1fe17f81fd17f41fd07f05fb17e0df807dc5f617d81f337cc1f307c0dec47a4de54788ddf37749dc176c5da17609d717585d517505cf573c1ce17381c957241c81714dc4170c5c307085c117005bf16fc1be16f81be06f45ba36e45b816dc5b706d85b516d05b406cc5b306cc1b306c85b116b15a6668919e4661994464118c46211844604d7d45e517545c516e35a9165558515c556c55a155cd525535547651854154f153574c512d44a15235479517744d10f442d10654090fe43e18f443b98ea43954e3237d0db435d0d3433d0ca53154c142f50ba32dccb342c0cac42a4ca5427d89962550905238889521508051f887951cd86f41a1c6261790577141c49710d83d60e503270aa026407dc17804580b60158005 0x854a5300c050001e0e000888227a8394d98645d80a3da3d3da37408553a6830a0a93c6316350a3155bec01da503039c93501601b3c56350c9505b90ed50b215032507c0530931030e0196031e973019535302212027031c00a1e0530b570a50b52043045050040500408b15078b1502853022022020a507270777009a648d96784867ad07ad064a70468046861483a683a682642a36b6131263901341694018c42184c01365c148108e4711d4bed064a14c01633017669214300163c5632650195710d52101b72450127013e057109403193109431906431130e937601930172641212580721027103170a120b4057b4052b570b520471421b457ca4b452e432508b51607b51602b5072614727761a4b502761427226143618a7461482a3614821936421634902163c207614e702614213076725061217049321709302176472104b57210b507216481647232167407216472614 14 4 4
def q35Ck := dagCheckNodeV4 q35M q35G q35NB 325 q35St q35Mv q35L q35S q35T
def q35RA (token : Nat) : Bool :=
  let s := rootState q35N 9 token
  !dagAllowedRootBin q35M q35E s.2.1 || dagLocalBin q35M q35G (dagKnownClosesBin q35G q35C) s ||
  dagRefBin q35M 325 q35St q35Mv (fun p tok => dagFindLink (q35L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35RB0 : treeBlock 0 32 q35RA = true := by decide +kernel
theorem q35R : dagCheckRootsBin q35M q35G (dagKnownClosesBin q35G q35C) q35E (dagRefBin q35M 325 q35St q35Mv (fun p tok => dagFindLink (q35L p) tok) 0) q35N 9 = true := q35RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B0 : treeBlock 0 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B16 : treeBlock 16 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B32 : treeBlock 32 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B48 : treeBlock 48 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B64 : treeBlock 64 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B80 : treeBlock 80 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B96 : treeBlock 96 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B112 : treeBlock 112 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B128 : treeBlock 128 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B144 : treeBlock 144 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B160 : treeBlock 160 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B176 : treeBlock 176 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B192 : treeBlock 192 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B208 : treeBlock 208 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B224 : treeBlock 224 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B240 : treeBlock 240 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B256 : treeBlock 256 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B272 : treeBlock 272 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B288 : treeBlock 288 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B304 : treeBlock 304 16 q35Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B320 : treeBlock 320 5 q35Ck = true := by decide +kernel
theorem q35Bk : treeBlock 0 325 q35Ck = true := (@treeBlock_merge 0 176 149 q35Ck (@treeBlock_merge 0 96 80 q35Ck (@treeBlock_merge 0 48 48 q35Ck (@treeBlock_merge 0 32 16 q35Ck (@treeBlock_merge 0 16 16 q35Ck q35B0 q35B16) q35B32) (@treeBlock_merge 48 32 16 q35Ck (@treeBlock_merge 48 16 16 q35Ck q35B48 q35B64) q35B80)) (@treeBlock_merge 96 48 32 q35Ck (@treeBlock_merge 96 32 16 q35Ck (@treeBlock_merge 96 16 16 q35Ck q35B96 q35B112) q35B128) (@treeBlock_merge 144 16 16 q35Ck q35B144 q35B160))) (@treeBlock_merge 176 80 69 q35Ck (@treeBlock_merge 176 48 32 q35Ck (@treeBlock_merge 176 32 16 q35Ck (@treeBlock_merge 176 16 16 q35Ck q35B176 q35B192) q35B208) (@treeBlock_merge 224 16 16 q35Ck q35B224 q35B240)) (@treeBlock_merge 256 48 21 q35Ck (@treeBlock_merge 256 32 16 q35Ck (@treeBlock_merge 256 16 16 q35Ck q35B256 q35B272) q35B288) (@treeBlock_merge 304 16 5 q35Ck q35B304 q35B320))))
theorem q35K : KnownBin q35C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q8Bin) q6Bin) q9Bin) q5Bin) q3Bin) q7Bin) q10Bin) q25Bin) q22Bin) q2Bin) q21Bin) q4Bin) q24Bin) q23Bin) q0Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35Bin : BinLower q35M q35W q35G 10 := by
  apply lowerDagV4 _ _ _ _ q35A _ _ _ q35K _ (fun _ b hb => dagNodeBounds_mem b hb) q35R q35Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q35C.all (fun b => q35M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q36M : Word := 0x30303030303030300000000000000000303030303030303
abbrev q36G : Word := qGoal &&& q36M
abbrev q36W : List Word := projectDAGStock q36M qBase [0, 3, 4, 5, 7]
def q36F : Bound := (q36M, q36W, 10, q36G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q36Bin : BinLower q36M q36W q36G 10 := dagShiftLowerBin (width := 256) [qS18] q35Bin (by decide +kernel)
def q37M : Word := 0x3030303000000000303030300000000030303030000000003030303
abbrev q37G : Word := qGoal &&& q37M
abbrev q37W : List Word := projectDAGStock q37M qBase [0, 3, 4, 6, 7]
def q37F : Bound := (q37M, q37W, 10, q37G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q37Bin : BinLower q37M q37W q37G 10 := dagShiftLowerBin (width := 256) [qS7, qS18] q35Bin (by decide +kernel)
def q38M : Word := 0x30300000303000003030000030300000303000003030000030300000303
abbrev q38G : Word := qGoal &&& q38M
abbrev q38W : List Word := projectDAGStock q38M qBase [0, 3, 5, 6, 7]
def q38F : Bound := (q38M, q38W, 10, q38G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q38Bin : BinLower q38M q38W q38G 10 := dagShiftLowerBin (width := 256) [qS1, qS7, qS18] q35Bin (by decide +kernel)
def q39M : Word := 0x3000300030003000300030003000300030003000300030003000300030003
abbrev q39G : Word := qGoal &&& q39M
abbrev q39W : List Word := projectDAGStock q39M qBase [0, 4, 5, 6, 7]
def q39F : Bound := (q39M, q39W, 10, q39G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q39Bin : BinLower q39M q39W q39G 10 := dagShiftLowerBin (width := 256) [qS2, qS1, qS7, qS18] q35Bin (by decide +kernel)
def q40M : Word := 0xc3c3c3c3c3c3c3c3
abbrev q40G : Word := qGoal &&& q40M
abbrev q40W : List Word := projectDAGStock q40M qBase [0, 1, 3, 4, 5]
def q40F : Bound := (q40M, q40W, 10, q40G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q40Bin : BinLower q40M q40W q40G 10 := dagShiftLowerBin (width := 256) [qS14, qS15, qS19, qS17, qS6, qS7] q35Bin (by decide +kernel)
def q41M : Word := 0xc3c3c3c300000000c3c3c3c3
abbrev q41G : Word := qGoal &&& q41M
abbrev q41W : List Word := projectDAGStock q41M qBase [0, 1, 3, 4, 6]
def q41F : Bound := (q41M, q41W, 10, q41G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41Bin : BinLower q41M q41W q41G 10 := dagShiftLowerBin (width := 256) [qS14, qS15, qS16, qS8, qS1] q35Bin (by decide +kernel)
def q42M : Word := 0xc3c30000c3c30000c3c30000c3c3
abbrev q42G : Word := qGoal &&& q42M
abbrev q42W : List Word := projectDAGStock q42M qBase [0, 1, 3, 5, 6]
def q42F : Bound := (q42M, q42W, 10, q42G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q42Bin : BinLower q42M q42W q42G 10 := dagShiftLowerBin (width := 256) [qS14, qS15, qS11, qS2] q35Bin (by decide +kernel)
def q43M : Word := 0xc300c300c300c300c300c300c300c3
abbrev q43G : Word := qGoal &&& q43M
abbrev q43W : List Word := projectDAGStock q43M qBase [0, 1, 4, 5, 6]
def q43F : Bound := (q43M, q43W, 10, q43G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q43Bin : BinLower q43M q43W q43G 10 := dagShiftLowerBin (width := 256) [qS14, qS15, qS5] q35Bin (by decide +kernel)
def q44M : Word := 0x41414141414141414141414141414141
abbrev q44G : Word := qGoal &&& q44M
abbrev q44W : List Word := projectDAGStock q44M qBase [1, 3, 4, 5, 6]
def q44F : Bound := (q44M, q44W, 10, q44G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q44Bin : BinLower q44M q44W q44G 10 := dagShiftLowerBin (width := 256) [qS14, qS0] q35Bin (by decide +kernel)
def q45M : Word := 0x303030303030303030303030303030303030303030303030303030303030303
abbrev q45G : Word := qGoal &&& q45M
abbrev q45W : List Word := projectDAGStock q45M qBase [0, 3, 4, 5, 6, 7]
def q45F : Bound := (q45M, q45W, 12, q45G)
def q45E := unpackWitnesses q45W [66176, 331904, 598144, 868480, 1147008, 1409088]
abbrev q45N : List Word := normStock q45M q45W
def q45C : List Bound := [q35F, q36F, q37F, q38F, q39F]
def q45S : DagSample := (0x80442018040604021100a01028100c020302010480480412080500814080601018010094020402094022010880084500900824002214028040a000a0402414030080c0, 30)
def q45L : DagLinkList := dagExtractLinks 0x9 0x3f 2 1 6 1 1
def q45D : Forest := fun i => decodeNode 1 7 0x7e i
def q45T := dagTraceTagsBin q45M 30 (dagTagBases q45N 0x6f7e36ce4e7a3ff1ce7f1ff83e7f8fff01ffe3fffd244 0xffffb6cf6f7bbff3ef7fdff97f7fefff2bfffbfffd6dd 30) 11 q45D
def q45St := dagTraceBin q45M q45N 11 q45D
def q45Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q45A : DagMovesOK q45M q45G 256 q45Mv := dagMovesOfCheck (by decide +kernel)
def q45NB : Nat → List Bound := dagNodeBounds q45C.toArray 0x5 0x4688 6 3 3
def q45Ck := dagCheckNodeV4 q45M q45G q45NB 1 q45St q45Mv q45L q45S q45T
def q45RA (token : Nat) : Bool :=
  let s := rootState q45N 11 token
  !dagAllowedRootBin q45M q45E s.2.1 || dagLocalBin q45M q45G (dagKnownClosesBin q45G q45C) s ||
  dagRefBin q45M 1 q45St q45Mv (fun p tok => dagFindLink (q45L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q45RB0 : treeBlock 0 64 q45RA = true := by decide +kernel
theorem q45R : dagCheckRootsBin q45M q45G (dagKnownClosesBin q45G q45C) q45E (dagRefBin q45M 1 q45St q45Mv (fun p tok => dagFindLink (q45L p) tok) 0) q45N 11 = true := q45RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q45B0 : treeBlock 0 1 q45Ck = true := by decide +kernel
theorem q45Bk : treeBlock 0 1 q45Ck = true := q45B0
theorem q45K : KnownBin q45C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q39Bin) q38Bin) q37Bin) q36Bin) q35Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q45Bin : BinLower q45M q45W q45G 12 := by
  apply lowerDagV4 _ _ _ _ q45A _ _ _ q45K _ (fun _ b hb => dagNodeBounds_mem b hb) q45R q45Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q45C.all (fun b => q45M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q46M : Word := 0xffffffffffffffffffffffffffffffff
abbrev q46G : Word := qGoal &&& q46M
abbrev q46W : List Word := projectDAGStock q46M qBase [0, 1, 2, 3, 4, 5, 6]
def q46F : Bound := (q46M, q46W, 13, q46G)
def q46E := unpackWitnesses q46W [34370, 281636, 560194, 824386, 1090626, 1360962, 1624100]
abbrev q46N : List Word := normStock q46M q46W
def q46C : List Bound := [q26F, q14F, q35F, q1F, q42F, q12F, q43F, q15F, q27F, q11F, q21F, q41F, q30F, q13F, q16F, q0F, q40F, q18F, q17F, q28F, q22F, q29F, q5F, q31F, q25F, q23F, q32F, q24F, q4F, q20F, q19F, q44F, q33F, q2F, q8F, q6F, q7F, q9F, q34F]
def q46S : DagSample := (0x81044818008c0060a040c0026004180184402114005100184400920024000900084004801888042a011880432000e00070041280215211182060201a04041101402844100444018200448018000441029011041049010280041001400229009240448000a00030001800022211400c461211028160184418050182c844a120b04828060b0180d0613048260188428150a01406130a07028180607018181201406230a1504825211481828120d048300a0d028302110c8441031108462121900c07030140607060380605040240c0e030282011080480c16030482018040604021100880c26030884028040a04030080c0080520104100a0190c0641008148044021100209041208048210280211081408050210480241008844060201808422, 128)
def q46L : DagLinkList := dagExtractLinks 0x64300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190b072160642c0c848590903212064240c83859070320e0641c0c83819070320e0641c0c83819070320e0641c0c83039060320a0e4140c82819050320a064140c82819050320a064140c8281905032061640c0c8181903032060640c0c8181903032060640c0c8181903032060640c0c8181903032060640c0c810390107202064040c8003900031fe0e3fc0c7f818fd0b1f80e3ec1c7d818fb031f6063ec0c7d818fb031f6063ec0c7d818fb031f6063e81c7c058f7071ee063dc0c7b818f7031ee063dc0c7b818f7031ea163c83c79018f2031e4063c80c78838f1031e2063c40c78818f1031e00e3c00c77838ee071dc063b80c77018ee031dc063b80c77018ee031dc063b80c77018ed071da063b01c76018ec031d8063b00c75838ea071d20e3a40c74038e8031d0063a00c74018e8031d0063a00c73838e7031cc0e3980c73018e5071c80e3900c72018e4031c60e3881c70838e1031c2063840c70818e1031c2063840c70818e1031c2063840c70818e1031c2063840c70818e1031c00e37c1c6f818df031be0637c0c6f818df031be0637c0c6f818df031be0637c0c6f818df031be0637c0c6f818df031be0637c0c6f818df031be063781c6f018de031bc063780c6f018de031ba0e3701c6d838db031b60636c0c6d818db031b60636c0c6d818db031b60636c0c6d038da031b4063641c6c038d8031b0063600c6b838d7031ae0635c0c6b818d7031ae0635c0c6b818d7031ac0e3580c6a838d5031aa063540c6a818d20f1a20e3344c65858c80f1900631c1c62858c407184163080c61018c20317e1e2f81c5f018be0317c062f80c5f018bb0f176062ec0c5c858b807170062e00c5b838b70316e062d03c5a018b013160062bc1c57038ae03158162b00c54098a80314a1e2844c4f0789c0b134162602c4c0189803130062600c4c018950f126162442c478588c0f114162280c44058860b100361f82c3d878790b0ec1e1d41c3889871030e2061c40c380386e0b0d4261a02c3383862170c0161704c2c09858030b0061600c2a87855030aa061540c2a03854030a4161480c2805850030a0061400c2801850030a0061382c258784a070920e1183c23018440b088061100c22018410f07c1e0ec3c1c078370706c0e0cc3c178982d0b056160a03c12878220f044060802c0f8381d0b0341e0641c0b858160702c060580c0a838120f0220e03c2c078180c0f0121e01c2c03038040b008060004bfd8b7f80efec15fd41bfa817f502fe615fc03bf7837ec0efd60dfa03bf4017e60afcc05f8c3bf0077de0afb815f682bed017d906fb205f583bea057d402fa805f4c1be8857ce0ef9a0df244be3857c40ef7c35eec3bdb0b7b602f6425ec80bd7097aa12f5405ea41bd3857a50af4a05e940bd2817a502f4a05e940bd2817a112f3c1de684bcc837960ef2a0de483bc80579002f2005e400bc58b7880ef0c15e006bc00177e0aef815dec1bbc8577902ef205de01bbb8377702eea15dd01bba0177306ee605dcc0bb9817682eeca1dd883baf0975b0eeb605d6c0bad817580eeae0dd581baa8375406ea21dd383ba60574c02e8a3dd0c2b9e8d73d02e7615ccc8b988573102e6205cc40b988173102e600dcb82b970172e02e5c05cb80b970172e02e5a0dcb01b95057280ae4c15c980b920572306e4215c705b8c097121ae1c25c341b858570b02e1605c281b84057060ae0a0dc083b810170106dfe15bf42b7e816fd02dfa05bf40b7d856f90adea25bcc2b78856ef0add625ba42b74036e412dc805b882b70056e002dc005b782b6f016dd06db80db700b6e016dc02db805b700b6e016dc02db415b680b6d016da02db20db601b6b836d702dae05b5c0b6b816d702dac0db580b6a836d406da805b500b6a016d402da415b480b68836d102da00db400b68016d002da005b400b68016d002da005b400b66876cb0ad901db200b64016c706d881db082b60836c006d8005af43b5d856b90ad700dadc1b5a076b20ad6015ac00b57836ae06d5c05ab80b57016ad06d541daa41b53076a30ed3e25a646b4b856911ad1a25a1c6b410b68106d02059f44b3c0b6721ace0159b82b370166e02cd8159a43b34036660accc059980b33016630ecc40d97c3b2d8965a06cb0159504b2a0165402ca8059500b298365206ca20d9401b278364f02c9c0d9302b24096450ec82258ec6b1b8963312c640d8bc3b168562b0ac52158a01b130562602c4a0d8901b108761e0ec361d8546b09076100ac18258243b020b5fc22bea3d7d01af8875f006bda1d7a83af5015e80abce0d7981af1875e00ebbe0d7742aee035db06bb6057642aeb855d50aba41d7402ae7835cd0ab96157242ae3855c40eb821d6f83adf015be02b7c056f41ade035b90eb700d6d82adb015b40ab64156c02ad8015ad0eb56156a03ad3835a606b44256880ad00559f06b3c0d6702acc095960ab2c056484ac80558e0ab1c0562c3ac48558902b0c1d6102ac10558106b02056040ac08158006afc155f80abe8357c06af60d5dc4aba0757402ae4155c41ab78556e06adc055b41ab68156d02ad80d5ac1ab58156a06ad4055a80ab5015680aac82558c1ab08555d12ab2255544aa88954e0ea9a0d5340aa60354b06a960552c0aa50354a02a920d5183aa20554402a860d5042a9f8553c0ea70254d43a988952e0ea561d4a42a948152806a4e0d4903a92015220aa44054841a8f8551b12a2c2d4541a8a035110ea1e154285a80154ff069fa153e44a798d4ee169d8153a82a75014e6129c61d37c4a6e854d8169ac153502a670d4ce0299a0d32c2a65814cb029940d3241a64034c70698c0d3102a60874c1029800d2f82a5d874b90a9700d2d82a5b014b60296a0d2d01a59054af0e9581d2a04a54014a70694c0d28c3a51814a10a93e1527c0a4e8549d029380d2700a4e0149c02938052682a4c0549802930052543a4907491069200d2343a468148b0a9140d21c3a4207480128fa1d1ec2a3d814790a8f00d1d82a3b01475068e6151c81a388346f0a8dc0d1b02a35054680a8ca1d18c2a300745b168aa351444a28034500289c151341a258544a06894051202a24014460a88a0d1140a22034420a880151000a200143e0a87c050f41a1d8543712866250c81a180542c1284c3508c3a100741d0e8302d0504a0983413028201d03c1a060740b068160502c0a058140b02812150183a0187402068040500809ff873fb127f40cfe029f90d3f2027e20cfc409f58d3e7127ce04f9819f00d3d7267ae04f30b9e5053c5167802ced4b9d9073ae1275c04eac39d09539e0e7322ce5449c9073920272404e4029c78338e0670e3cdfc89be0737a0a6e834dc439b689369126cc1cd8849af8735f026b624d6429ac033454e68614d0c099b1b3264263e3cc5c89898930c1e60a3cbf8797c0d2f4125e024bb43975852e6165b26cb4879658f2c61658034af4395b8d2b01e55c14a9c7953812a50a54224a801950012a00254004a80094f8329a1652e1ca4c4949812910a52204a3c29478128e0651c04a3809460528c0251804a14793f0f279164e6349c429378526d0a4da049b409340b2660a4c03497049299324d1a48e34904691d8d2351a4602c8a479118d2210a43c1c870290c872170a4262482c89020f1fd1e3ee347c468f7071ed063d41c7a028f4011e11e3b43c74888e5111c80a3823c6c508d6891a71a3462466898cc831970a3262464818c58f1841e300245f048bb8b1740e2e21c5b448b30f1601a2b43454c78a78914a16284444f45899951310a2543c480a88d8b11a062244442c7883891001e1f23c3cc686ead0d03618a5c2eca85a0f0b10e1543c28c784e8d09b0a1340c234d83f1f07e020f61c1e428361b06c020c25c168782d0105a020b40415848288b048260843410808210103c1a060640b828170102d0605a040ac281485028060327c04488050effd35fde73f84e7ef84fde05fae3bf20f7dc9efb60df4a8be8447cd8cf9615f1a4be2837bf96f6371ec40bd6c77a912f4a21e8443ce497961af2c01e560bca4279480f2805e4a1bc88379004f1c11e360bc60378a86f1309e1e23c2857818ef000ddee4bbc467750eee125db43bb5c37690aec925d7a63ad4875984ead19d4a43a7c674d0ae931dd1a33a1c674206e8011cfc139d8873a04e6f15cd42b98c772c94e5121c943b900a72000e3e09c78138d867180ce2b15c501b890471008e1f05c303b85c170988e1109c1e1382c470580e0a05c140381847008adfd11bf41b7d066f904df105bde137b816f508de809bc82378046ed8addb01bae2374c46e806dce09b9a0b72836e28adc501b86136f856da92db405b64136c026d48eda21db324b64096c58ad880db04335e0a6ba86d7111adc1b5a456b10ed5b1daa44b52496a20ad4305a7a334d4869612d1f35a3a13468368a0cd0c21a0a3b3f8767b8ecea359d403380a66b14ccd2598e332f8965c8acb709962332a8765500ca22192c63238864604c8229900131f0463b0cc6d258cc3b17c762c0ec521989833110861b1cc2c2985413088860b18c12118163b01856008abfd117f02afd045f808bec117d802fb005f30cbe0197b432f5065e808bcc1179022f2005e208bbf1577622ecc85d68cbab097483ae8045cc10b921971c22e3025c504b89057100ae1045be8eb761d6e61adb465b194b5e156b422d6025a98ab510969632cfcc59b90b301d65822c9c559206b1a296224ac14c58088afb195ea32baca57016ad13d59e12b2c45628cac20d57442ac0a55410a9b3553602a3cc54390a81194fe129e4653812a70014cc52964d52b84a531149e2292855228aa3f19476228d465180aa2e0945a0a8a8351386a21194324284875060ca071540c0a80844fe0c9f7153e42a7c414f58c9e6153c03276c54ea0e9cd1d3902a70084dd8a9b7113681a6c824d9009b20135a2a6a834d28a99f1932e42634a4c212977352e42a5b454b40a964112c21a56c64ab88951192943a504949c90930252523a49c24900e91a192205243c148312900191ec52379846a148cb251960230c845c948af2915a12284c44c9088a3d10a2a1d8f43b00871150d43a1945431848582d0966a10c841c94831210600a09c9412068105100c51fd513f1a47d928fa439f2493df947bc0cf7021eb8a3d5867a80cf4a19e7873ca1478e18f1811e0c93c10277c18ef411de023bb8277310ee409dbc33b31276504ec611d8033af8275e04eba09d7013a91474d14e9419ce903971871e40e2461c14d37b1e6ed24dc651b746368986b474d5259a94434b9c67a74cec219912327aa64720c74698c493141261d2cc1c797f902f42c5d840b94716d942d88a5a140b1aa161872baa256c24ad411578c2ac0c54c30a60e14bc128ea451718a06a13b562738c4db309a83933472601a4af4494a51268b2489247c548e259198b231084572c8a23110ce2208443d1086a410b872121441e1882e390389202143f2487e010f88e1e8a23c53077a40ebce1d2163934470a70deca1b69c364246c410d60a1a6963491067670cc0b18c303160860e78bdd0175982dd3859c78b10a15e8e2b13054e50a70b14992282444e6789b0712e202465846e788d811169221f3841a9081090f8a61db583aa3073480db2e1b01834278648f0c0a216c5429cf051880934011250214403d160729e0d054174b02cc70539809a34120501f53035a405e3408eb80e4e013a40105c002780001 0x4e042204f034180b8000817c048300e0621007032130381a8c03c084600e040300702217438118c01c044600e002280701318038018801c0443c0e0021e5efc4142f7e20a01bf805cbdf88304efb414137d00b93bed0602dfe23606ff01b037f80801bfc4500dfe43006ff310137d00a01bf80600dfc23006fe214037f18c01bf403c0dfa23006fd418037d88803bf0c400df822006fc310037e28c01becc400df6a3026f9014137c989a3be804c4df222e06fa118037d18c01be90604df202686f9118037ca0c0fb38c706d9c43835f411c037c00995b350707d9a63836cd21c1af108e05bdc05c0dee02606f411c037b08d0dbd807c6deca3e06f311c1b7900e0dbc946d6de423e06f600b037888e017884680dea03e06f551f037808e018204286c1003e06ef11c02fa08d0d8204700ddc0383ec241c1b6118e0dbbc870ad7ca383ebe41c1b5f18e0dbc48700de8c3e06f311b5b7900da1bc801d0de2c3e56bc41c1f5e18e0daf08709c50838462831c037810e01bc10506ddc42e2690114037700b81bbd87c7d8063836c021c1f6218e01bb84701ddc62806ee214275f98e11afc8703dda8280ee0213137008b85b9c8504dc02281ee6314037698801bb0c5c0dd46260eeb113037588781ba842c0dd223606e8117077320a01b9c84c0dcc6209ee33100f7298927b8cc482dca42496e3212037288921b8c4480dca82806e4117077218a01b908504dac22806e33100371089a3b88c500dc442826d4114136a189a9b5085c0dc22360ee0113037008781b7846c4dac42e06dd11b036fa8c83b78c580dbc42c06dd116076e08981b7043c0db422e86db519136d20b03b68c580db442c06d7116036ca0ac1b610540dae43626d6117076b08981b5843c0daa22ea6d4113476a087a1b5042d3c3a018161d008030e80201aec460bd9e6384ecf21c036988e01b300702da662e06d33132b57a0e01b4c8700d9603806c911c036508e15ac10707d6063806c911c2b5720e01b200702d60220569510c035688401b1c470ad2c21806ac108036308e05abc4400d4c21806c511c0b5588801aac4300d4c2180ea610c2f6910817a0c8300d5201056ba61c275890e17a108300d5001006b9118035308601ae04600d4e2184eb231c036918801a984306d4a63806d1310035288601adc8600da401606d1007270488f81a400702d04020ded031c270490e09a344503c2c22006d010a036208e01b40c500d9e42806d041c035208409a384500d4622006cf10e0367a0e01b0c4702d5c22006c211c036708d01a884300d822380e8b10c1b4580e01b004700d4221806a010c035f88e05a784400d7c23806cd11a0b4e88801a744309d3883806bd11c0b4e08803a244306d1203806bc11c0b4d88801a6c4302d34220069a10c0b4c88805b30c5c0d986265ec641c036610e01b2c4700d944385ec741c276398e01b288700d9243856c541c1f6298e0db14870bd8683806c811c0b6590b81b2c84c6d8a41e06ca00f03648058db1401c2d9002e06c8013036398b81b14c4c0d8c42606c520f131400a01b1085c4d1a2281628014036218a05afc8501d1822006c121f134788a05afcc5c0d8043e268e114036190981b0987c0d8263806c021c074588601af486d4d1422006bc31f0b5f90b81afc84c0d7cc3e16bd41c035e98e01af08704d122200e8910c0b5c90a05ae08404c4a0284eb6418435d18841aec84e2d704211681010a75528e05adcc502cfe22806ba00f2759a0e01add0500d7202606b800f1f0b90c01a500610d6e0249656010434980c33a7d0600d24030967b00c4b0e80601ad8c5c1d664285e80210035508403ac8840bd0a41806a9108035b30e13ad4870bd0c41806a8108035390603ad4c701d6262006a720c035310603ad0c705d4a62006a520c035a88981ad042cbcf86215e20310034f90601acc44ebcae22106b361c035918f89a94c4c0d6222626a510b273e98837880c407c8241935e620c0f3d0882b85c4400d6043e06ab20f035790981aac83c3cf2220de203182b1010c0b8584501d1a2380e8f11c234600e03a384700d5c426069f2102b211064d7988303cf02209e171100755087d79604322cf002096170100355007d59600320d5a43e06ac213035590781aac83c0d4c2140ea600a035530e01aa487c0d5042606a520f035380781a9802c0d4a00e06a33140f0b08a058580500d3c4200699210035210d81a910600d466380e8c11c034600e01a8d0700d3c62606a121b034c98981a8085c0d44a3706a1218835010803a6046e1d16231069801b834580c41a7cc606bcc430069f518034e10ba3a444611d142300691018434500c01a6cc6c0d3c426069d51b834e18c41a6c8620d344200e9711b874488c41a5c06e0d12031069a317034c90981a600202d2e0180697008034c08b81a5c44d0d2c21e069510b0b4b20e01a58c702d2a838069531c034a10e0784c8400d26438069221c0b4890a05a50c600d246201674118031f888059600600d288304e2f4140b4918c059c84609d1082f4e2f414834998bc1a48c522ce62291657014834a28e138bd0702ce22281656014034998e05a494700d2483806913102f16a0a01a44c40bc5a8282e132142f16a0e01a44c503c2642816701140348a0e05a408500d20420468e41c1b4718e11a350700d20638368b31c034588611a250706d126381689110034488601a3c8320d14418068d214034710801a3d0700d1c6384e773106f09188079dc4415c24220068d3186f0918c11a310700d18420868a2100f3b088278484400d18838068b21b034518c01a2485d0cbe03e365f00b032f00f8197407c0d102285675110034380c01a200420d10c380687118034390b81a1d060acfc221462311023118881188c4600d0c6380684310034088c01a14c700d06620068021c034308781a1442cac3e628067f218034208781a0c42c0d04628066f1140337088019f8870ac3e628067a214033688a019f48700cee4280679214033608a019ac450bc428285e21414033c10a0193c05c0cf843806762142f10a0e1587cc700d0442806824142b1498a158a4c500cee428066a1142f1520a178a90500cec428064e0172f1520e158a4c700cc803e068041c033fa0a0389444c0d0221e067c318230c98a019a44600d0022c1655114032100c019f8c700cea238067d31c2b1618a019d04700cfe22c1654114032c00e019f50609c3882816681180b2080c019f905e9c388294619314833408a4193405e0c82029067d51c270e20e158b0c500cce228066201f033308a019f1070bc60828067311c032b80e019f1470bc60828461931c033908e0192c05cbc60831562c318833d90dc19c44620cc20370656018833d908019944400cf6620064a0132f1220a11888c50bc488280678314032480b91860c50bc48838067a31c033d20a11888c500c9002e5e1a4142f0d20a11860c500c8e02e067a61c2f0d20e019dc8700cc003e0679313833c20e11888c700cf0c38461831c033b10e019c04700cec628067731c033ba0a019d90700cea438067421c2f1720a019cc870bc5c828067221c033810a0191805cbc5c8380671218032f80f819d10609c6882806733180b1f80c019d505e9c6882906723148b2a88a4191405e0c7e029067451c271a20e019c4c502ca8228067351c033920e019c50500c8802e5e314142f18a0a019c0c500c8602e5e3141c032f00f819c10700cba03e4e2641412f800b819a48709c4c838066d31c033790a019b88400cde828066b3140337188019b50501bde22625ef017270da0a019a08704bdc02e066d61c270da0e019a88700cce430165c11f032e00f819b0c4e0ccc428066b210a715a0a097b405c9c56838066a31c0b2d88f8196c07c0cd48280dec11312f600b819a54709c6a828066831c0b2a88e097ac05c9c6a8310667318833318a0199486e2cb42371654118832d00dc19500622cd0a38066841c0333a0a0596447c1bd4226065901f12f500b819990500cca6200de810f12f40098198c4700cc42300660110032e008019904700cc2228065f01c03321080196c0400cc8620066321c033110e019848400cb4020066341a4331188419640420cc2620066021c032f00e01980c400cba038065f210032f0880197cc400cba220065e310032e908019708700cb6238065a114032e188019644600cb6620065a310032c90e019608700ca4016065721c0328805819588600ca00160658418032b98c019544600cb0a380656314032a08a0195d4700cac8280653017032a90e019508600caaa38065441412fa80b8194c4600ca642825f5014032918a019448500ca483806502100328a0e01940c400c9e428064911412f800a019204504bde028064d11c032388a097b80500c9e638064c1140327b0e019384700c96230064601c032710a097b40504bd8028064e31c0326108097a40400c9a438064b214032280e097ac0500c9a63825ea014032620dc192cc620c9423706440188325088097a00400c92638064821c0324b0e0191c8700c86038064861c032398e019188500c8a2380643114032318e019104600c8a6380644214032198e018ec03c0c84438063a00f032090e018e403c0c7803e064251c032098e018fc4700c7001e164151c0320a0e018f807c0c80032063600b031f90e058fd4700c7e838063e118031f10e018f44680c78238063c21c0b1da0e018ecc700c76c38063a41c031c88e018e04600c6e228163941c031c98e058e10620c70631063721b831b08dc38c0c500c6a620061c114031a088018d58700c562380626118030d888038bcc501c68620062f214031a108018d18701c626380e2e310031998b818cd8700c4a2300632017031930e018904700c342280631110071698a018c4c400c462300e2c414030c88a018884700c302280630310a70f188018bc4420c60c38062a11c031088c018b84400c5ec38062d31c0317188018b0c419c3c62006171100302809a18804600c5a2210612110031630e018a44700c3e2304e1e318230f10c018584500c50238461e518031388c018784501c54628062b3100714a0a018a8c421c4e62006293104713988018484400c080268e28318471398c018a08610c4e430061101b431420a0189cc401c486380e2131403131880389404c0c4a01e0e20314031218853854c400bf602895e60140711989c3888c439c2a62106232138311108718548420c0602785fc01382fd008617980420c46430062241c070fa0a01880c600c426210e1e310030600c218810600c3e6208e1e310230a90c0183c06d0c020268e1e314830f10a4187445e0c1c02f860b014e30a98c01878c400c3a418060000f470e18843854c400c384210615210030e30e03868c700c366200e17310030c908218548400bfe026861a310870a18803860c411c286200618210430a108017f804d0c32c38061841c030b98c018548600c2ea300616218430a10c0184c4610c24230060d01b430b20e018554600c286300e134140309a0e03848c400c24630061011c030788c018344400c22238060e1141b0300e01844c401c20638061021c030820d2383cc420bf0021060f31c030718803834c400c1a638360701c1b0328dad81d46d0c18438060900b030590c0d81847c0c100160e0c418030618c017dc4600c18a38060b41402fe88b8182805c6c0e23e060a118070518a018288504bc60280e09314030490a018250700c10620360601b4303003ad81c06d1c0e62806072140303a0e01818c401c0a62805ff11412ee80a0180c4700bfc22825dc014030298e018084500c0ac38060411c030088c03810c504bb6028060431c0701188018088404bb2020060331c070098a097680500c048370601318830008dc17f40621c00420060011012ec008037fcc700bfe43805ff61c02ff18e017f44601bfa62805fd21412ee989a9770c4d0bf803025db31352ec98989768c4d0bf843025d820f46f8009817c003c4bba22e0def01302fd90e037b804c0bf443825dc11702f980f837b404c0bda01e25db11702f900f837b004c1bf683805fb31c02fb88e037ac04c0bd601e05fb51c02fd20e017e047c4bb422e05f601f06f50098976044c0bf20320de800f02f4005817e04601bf063805f821c02fb90e017dd4704bc622e05f611806fb18e017d88701bea02605f500f02fa88c017d04680be663805f211c06f918e017c88702bae22e05f101302f888c017c10700bde63805f061c02f718e017b44700bd623005ef61c02f720e017b04700bd423005e911402f6a0e017b0c700bd683105ea31882f490dc17a046e4bce8380de731c02f390e0977804c1bbc01e05de00b02f380ca977404d1bba01e85e611802f080da977004d0bc0036a5db01346ed807a57990600bcc63005e401b52ed009a376803d0bca02aa5d800f46ec005a176001d0bc823025e441c06f218e017908700bbea3e25e301706f18098178c03c0bc623005e211a02ef80f857850700bc263805e011c12f020e03780c700bc043805df51f0aeea0e01774c700bbc03205dd61c02ee20e0176c4700bb423005d91140aeda0e0176cc702bb483105da31882ec90dc176046e2bae02685d700f42eb88c12e39062871c63135c02188dc700824e380310b80010bd533189adf88c4354c0310b7e008858521c1aeb28dcf528c626a9443105d601646a5006215280217a9a839354d31c9adf10e417588600b6e23905d501f82db00e4375004d0ba801ed54751c9ea3a0e4d51cc726b9043905cb21802da88e4174c07e0b6803925d201746e9009a174803d6ba0a3705d001642e8b0fc17414680b6623905cf01f82d880e416c84620b9c03785cd01b82e600c616c00626b96a3755444189ea218c4d5108624b942268dca10f42e5085a172c0594a880208d4400c42a20042172886c2b9222e05c91132aa1a0c4f50cc624a860208d4300c42d789000bf042865f804605c861faaa2a0e4f514c726a8a43905ae11c82e380fc16b40724b8c0268dc600f42e3005a971405d1b8a02685c500f6aa42100f520c806a9044032fc12002e388d8171887c0b8a43015c401702e200992e48c62872443105c301baaae18e0170c8300b84a37256c11425c820e50e40c720b8243905c021402d608e416f407e0b4c039555b52002e0a0a0d6e885c0b56240255b11401a80850cd4008c0b7402e05c041402df90b895684501b7e62805bf21402df30fcf52cc726a9643905aa11c82de00fc16940727aa8640355422019a78900f554c800b7a620335012012ac8080f540c806aa044005bc11b12be008036ecc400b7642005b911002dda0fcf55cc720b7423905a901c86dd18a016e88500b5004005b941fa6a498e515248720b4e0390db801702dc009816e08609b58838cb8841c22d618e30e20c706b58438b38821c0ed608846e204402b58219138810c02d608440e204200b3002e1da60108da700805698032269c01805a600881a70040f4b4c706a5a43835b77231e93a100d49cc806b5444005b711e06938880149c4300b5421005b601e02c600d832b4040095a01805a50081adab91954914807a4884035243201ad7110016d44784a482280d241100292086016b84200b6803c058901b125600a032b0040095801805ad0081ad9b0fad6c987c0b6623505b211a02d880d416c00680b1002e55255201e92a100d494c800b5e44005ae21f02d380b8569c04c3b4e01e05ad21f02d180b8568c04c3b4601e55315201e97a10016b1050870e64005ab220125708a016a405c1b5682905ab3149ad410bd54e8852496822905a8017929d00a555094807a5284035293202a9d110016a887c496622805a70171e97190036a4c506a5c44005a921402d40900169c450aa60a4005a6414129808a0169005caa82a4005a521f12a088a0168c05c1b4862805a421402d188a0168884e2b362211d9f4148acd18a416848520b4022f1d9c1148ecc98a0367cc423b2a620159921402cf908456548400b1e228a58a11402cf089c16744490b38221058b11042c308803664c420b36427059a210caca9084164044e0b1c221858a1108acca0b01664c580b3062015972164aca90b0165c4590b2a22c0d9741482cb98a416348520b2c22f058b11486ca988416548420b28227859311382c9088616184420b2262a0d9021602c808b0163d4681b1c834058e31a02c690d0163047c0b16234258a41606c518b016288580b12236858811b02c388b216184584a42228051f10825c9a0c50e4cc6267264311b7d11009be88600df44200b040370d1c10c028e0840f548c626aa44310585118c2c080dc161006e0b062318582310128c8080346403026f6010037b00402c0807034600200a300082517010068b8060145c02006060080d8011b82c000dc344c4300b00018058020c1a8a190015fc03c2ac24281560210029188e054384502a1822023a501401d18081343d0719ac4621057e2138ab0108414884602a1a2211472010a68820e3358cc422abe421150c1108a388085142d0713abc621155e2108a85888415f404e074602105211140683886093f444019fa218155c21002ae1060150848049ee2280cf711002a08860d2cc08049ec2280cf611002ba1100556c8500ab6420356e20c25a8891812d00802ab4428055a2100a3580a211ac041baa28394d5131c9ab710e415f047e0a8223904d701f825980e451a804108d4018dd5642026ab19012d448802ab2220055910c02be08412e90c8c2af462e057a31301d1907015cc4800a800405d654202eb220e13594c809ac86384ba422001d190e1759d0720af663f4d6431c82bd10e415c84720a7e039057122002b810e014f84800a7823834b002001d180e175a10729ad0639057021c829e88e41324072bad28394d6931c82b790e415ac8500af223f053c11c826400e555990727acc639356621c829d88e415e007e074603924f2218067910a015b88800a742404b170230abb80ba15dc04dba9c8404d4e320258b910015dcc600aec02e5d4f41c82ba98fc15b44720a7203954fb5201e7da10015d0c80a7224283b912101ab99078d5b88300a7024055005201e80210015ccc802ae442e05722131ab3107814dc080aa02a403d01420029b110015c408c0ae001e056f00b1ab3003953d548079ea840056e320029a890055b405c0ada02624ff114067f888015b043028ca028846501042b5006215b083c28c8028846401042b5805815a8c4c49e84300cf4214028f88a0541c4400ad2646056831702b3189814d04802a0222854ca11002780840159c84c0acc41e05331200a8008a013bc4400aca214056400a2a903900158cc8c0ac462e055e313268211017574850b8d842004ee0082682a10015750500a3c43804ed21002b08098158003c0abe016055e0070a7f88a013b0440ba3a8384b7f31c1dbf10e053f844036e6218146001049c9808174758700ab0438bb7221c029908e01474460b98c22124a71102eac08646dc8430098c038c4a701c2eae809c1574049a7ec02113f601049a70080157046849f8218145f00c51c9006014c448049f4228055b11002980860d2b8080472002824f911402ad08805178051471c0285d5841c82ad98e41568c507722439055911f829808e4135407e095c039145d0104a7990a053f444009d621014fc10c0db888405170031272401804ea11002ac20c01544c6029f623024aa1140274888015584282722030055852002ab90b814bc48029f42281b7011002aa88504e400500aae62815492140297090013a04300aac838855531082a81084155044e0aa642e14f91140db70880516c051271c02805533140aa190a0139c4300aa463e3d1b21c0273084015494700a5a238051c11402728840f46d8700a58238051b1181e6288443290420098a038b4a401c267c21001544c800a5624024a911402720881129808099f0a40054c21f0295090053e0450194622034a302002a8a9005524c5c0a9643e05291200a7b88a0138c4400aa021c154331702a510d853d845009c4220054f2130294090053d445009c2220054e10a02a6b0fc1530c720a96439054a214029388e4138043009a803f04ad01caa8d20e0f468c70660843814df110026f8860f46987099bc838054621b429308e0146846029bc2203cc410c865108601310071694403814dd10c026e88401514c7c2a9242e054921302928900537045009b8220054810a02a3b0fc55190720a8c639054521c82a210a0149047229b622004db10c026980fc12b00720a88636154321702a19098536845009b422005162200a9890c014c48500a84420353520c11c380c02e1c0500a80026053a0102e95a90134ad0800a846403535220125308a032984400a8221805382200a9810a014c08400a824185d335202699a1001500c802a7e42e053f213029d907814dc480ba68a404d34420029b190014f808c0a7a01e053c00b029d803974a14809a50840053a320029a910054e405c0a72026445821469c490a0d1608417712420353720f9a9b1072d4d48326788418b30520c125408a032a04400a702191b4d10c0a2c00a28e2405008b00208b89010029b807c14d80390a6a01903c400c4182806014c8c50b8b26214b8a310029590a254988500a68427053321269e2908414a0841660a4200ca510c0a2b00a24e2405099146274c57310e5c5188414b084e0a544218526210828a88c092ac44229140271457010c9c5008414c90700a62638cb8a31c029790e2ee24870494e220053010c8da6086051540412710020052f414829498a414b885e0a5042924aa1148a4480bc4e1c0520a5a63e052c21c0652084014ad4800a54840052932002941100149c87c49522280ca31100a9320e01498c700a4a438b30521c029210da928844019442184d1151c429020a45478c5228a8229052301782910078d424c800a2c44005212122678a8e0f40c8702a3a4283c622109dcb108014688300986038945101451bf80a0148004907e802083c300c45820061540d4707a068384b7931c223390a34e5885068ce420bb9621019e39062cc1c830289c028a37e014022700822df80400784018830400c0a2680a211340410782018851f2138a2600873418c700a3a6285c6d310a5cc9880cddc8702a3442853c92109983908013080712894028937e014028f00924fcc0419a0c830cc8f313a63198872e64c420a36427051a210828a88c013040612908027144b010c9bf8084147506297326313b96218828c88dc13000632892020937d010028e18dc146c8620a3023704bf018ca8d20c41468c62660e431051711b825f00c654644400a3221805171080a2400828dec04008900188b7b00c01e000420c0c0200a32419051810f828b8864520803e288e019937b00c828a9080f11883266f4418044601045bd0080145803389024274445210e1bd1084d20483e688a419b37a20c8a40809c511404326f4021048100f822280660de80320a2a630337a218028a087c144c46e097a031851320c028900d212f00631a0c6285c53310a5c198801418850a8a6421438321002789060710c45156ee2280d11113adfa8884510c05146ee0280511013a9fa80841445c800a20646050f3170285989934288801a0a4285c702100277084034290801a0882804ed31002870098143403c0a18016050b00706819885121884e88a0421c3832109a279062ce0883039002271c44110cdbc8884142442328fc027143d010c9bb80843408c50b8846214b763101a1d9062cdd48303884228ab761142285089c1428449b7e42211bf21104da6888050ec05126ea0284c7d313a61e18872dd8c4288fa427443c210e1bb108471f444e38782219b761108284084651f404e28780219376010828400661425c800a10840050720e028320e0140cc7009fc620438321c026f9060710444156e6220050661c028118e17184c42b72a62004f820c426f106032ec47119562380505113828208936fdc44237e2220ab4c110025d00e312940700a06c38050241c263318836e54c4009f6438c37621c0280907c1400839778c41904f520c5983106070e844156e422004b901c425400e013fc839387222084f4108c27f28c433f0c6e19f4631db95318867c988213f086e09f4431d395218827c9082334046e19702318ca711882798846134006e097003184a70188279806613f486809f84181c4010c55b8886013ed08009f482804f7310027a908032a848056e022804f9414027b188070fc45156dc22804f210c427c20e413dcc7209ec62804f521c866888fc32a4472387c22084cf01f825300e413d106009e682804f2318027898c213a8861670443004e620f826f906471f043e38702199b7310c8a3e007c50e003326e601904f161c027490e2cdd487009c842084de2100278107c13bc839a79041904e120c5983106032dc471194a2381c371104db9088033b843e19da21cdbf810c8df808626d30430096e03884a501c0a1b80824dc804009dc01f04ed00e69fc00644fc0031269801804ec20e427590b271e842e386c2119b711088a3d005c50d802326e201104ea61c0274a0e2138cc4209d042704e12108e3c889c6dc044228f2027137001082711884139c84e38f02271c35110cdb7088451e004e286a021936e010827328c4139486e199a2370cb6118c65208c4133406e096c03184a4018827220e4138cc7209c462804e121c827010d8333047e194623904cc01f825180e4137d46209bc63104dd21b826e10c6cc1886209b642e84da210466588dc32d4463194423104cb01b825a80c6128806209b243e14d61100a690080136086d29a202004d100c026b8040535444009aa21804d7108026b1080133802009ac63414d000c026a80446db4020099a00804d411b0a678080133003009a622e94cb00c026580401348840099c21004d231a026808601344422099621004d020c02678842132c4203868018ab6d00c026710b2133442e099821184cb1088e3b805c70cc02336da01104c73141e16988010b4450298c63004c43100261910052ec86036d8420142c118026508900efc44027f003014ca52002652100d2c048c099221e04c810b01d180301319060972e82814c43180261110052e4860096e420142a118264720bd2e5d052098a62f04c4314826090e052e8852098e421142b11489fb80a41319480972e84004c021c0a5c10a06dac840285222813f60140262990012fc870096c41814c45200262210012f8870296a42804b52100261a8c5325106e975483114c2318826098a0f1b8c422850231042711409fa80c4530d8800986a404baa4200a6018c01300c50097c6201426118021308a00ef844027e803003f401425d100801309471098283804c0414825f98bc12f8c52097a420942511489f980a412f5050097842604bb41825cf20a012e8c60096e6202b6c2180a1188c1324905e973c82904b93149e34188471d885e36d8429142411489f900a412ed480973c84004b8314025a9880508845027e202804ba520025ca10012e1050096a6202b6b214025ba0e212d8c4e096a6211c752138db59084508444227e002144a95201a54a100d2ccc80295222804a91100259886112a9480695484004b43200a5710a012b8840096641814b2217025910980e8c83c696004604b100f025800580e8c01c295e02e04af0132253a0e0d2b8c7196d263814a7110025708646da4430293e020934e0101a5210e01290420894ca4034a3420025690f85298450094622044a241c1a5118e012b086d294422004a210c025598a170c8c4296d462044a52140252906070c845156d42284c74313a61818872da8c4209504211c741138e1808866da84422942027149e010c9a6808412ad0700954638cb6a31c0253908012a48320944418149d01051a600811295070095063804a73100253106212888303862220ab69110025298c2129083e094641984a220c8e39887c70bc43336d221914a000f8a4e00664d30032694083804a00100250a0e01280440693aa40049f314024e90a0126c45007fe04633ff00b1a4e2900127d050093842803fe023024d00b8cff802c093ca40049d414024e18a00ff408c093202e049b41405a408988d2005c6932a40049a214024c88a08d200500774046049801f024b8078cee802c092c0460493217024a909c123c450a8a42214381110024000a01250042092ae400494720024909001238450a85c220048d110023f8080124d0700922238049361c024808e012300700910030048701c0248909d0e044420902030047e010824810b8121807008fa0280492010823a008012458700920838048b01c024280c0123d0708702238047c0100247b0e0123487c091403804840180247008411cc040091a638047b00c023d0060122408008f20280478014024610b81228450a8b4221438c110024620e0122c4700916427438c110824080c011d00420914838048911c61c608e011cc040091042e048611c024208a151bc442873a2200488418824398c61214462090603704864184242909d0e7444209020300484418a1ce88c4120806e090621f048200c824088c0120107008fc238047c110024030e011fc87c08fa2385469110a1ce088011fcc7008f6218047e61c023ea0e10e7044008ec038847401c023e28c411ec86e08f42370479118e1ce08c411e044108ee0370475018c23980c411dc03008ec4400475214023a08e011cc44008da8304b85414023198c10e00c500888430142011809e480c011c108008d8828045421c05d2889811c843c08e221603a30060237a0bd2e1505208c4629044621c022190a411b8842084022903e501781e480a41184c6086e86280453220022110c010c8850083e230047011609f788a00f2006008dee400469320022d11001148870085c240046e7200234190010b448008daa404b85420023399001180c500882428041e1140236b9001198c80a7286280459220022890e010c48500858240046c11609f708a00fe008008be6200440210020e88801178c60087e430046b214020e08c010f885008d4420041b1140235a0c01190c6008ba628046a310020d08a0119d0528700629044521c021e90a4106445207c802f03c7014823320c12de105008a0440043c218021810a05060460278c0300469417a5bc20a50dd0c52089e438043b21482341084106045207c602f03c60148233b900119948096f08405394314022c1100113887008744280417114020601181194c4e089a4300439214023210841058450089843004635200231210011810508700640043821401f100b8118dc8008c28405b98414022b9100112c870085e428042b12001fb81001189c8008c2a405b9841421ba1900115888008944380437214021509000f8005c08c0c39045f41fadcc20e4117905108b863f539431c822d98a211548720892430045d210821488e4102c07e07ec039045c310021b1080116d460086a43003df01b022ca0c12e3505008ae630438b3140a0a88c04f1406008b482f4b8d414822b18a411188700864429041511481ef00bc0f1405208b2a404b8d420022c19001154c50086242804141140204811811610528716629044521c021810a4104c45207ba02f03c4014822ba900115908008aa828438b320021790a0102008c07b802e04534200228a0c12eb105008a0640044b31821cd98a010a04802824230045411609f688a00fd408027860304ba20140229a8e2114905e9758829044f31c022518a41118870084e238041211481ed00bc0f0c05208a2a394bac41c822718e41134c600892628044821f821308e41044450080c03f03f401c822828e2113d070089c829439b314822290e01040452080a03e03d901781e100a41135052089862f040f11481ec00bc0f300530782029044b51c822520e411250508736639044721f821288e4101007e07e603903d701702241884111c842081c22103d601381e000841119070088a63804445200221a1001105050087a640043831401ea80b81111c8008848405b9f414021e19010e68c50084824003f20200221b9001109480b73e828043b320021b98a010c8880084624003d30170220b0e4110107eb73e839043f414421d18e410e4c50087c621043421f821890e41088472080603f03f101c821eb90010f14800876840043a41421cd18a010c0880080404603d2017021ca0a00f4405c0870c39043741c821b18fd0e68c72086a628843321f821790e41084472080203f03f001c821a188010cc840086484004314140218190010bcc5008588304ba9414021598c010a0880084843013bf018021720bd2ea50520854629042721c021190a410b484227de22903d001781df80a410b148097528400429314021310e0108885027dc22803ff0230215a90010a90800852828042521c021090a00ff808c079e02e042851c4213a0e01099052084a62913ed11481e700bc0ef80520848a400423420021120a01084c5007fa04603cd0170a1029001081080083c8280419320058708988c3805c0840e40041f52025d5a0a01060c80082a440041221c09f789008c3405c083cc39041d41fa5d5a0e41071051082e6390416314020d988410508720822430041a21089fe08fc4fb847207f803f03ee01c820cb90050614800830840041741402099100104087027f62460b0c11301fd81188c3005c082c828040f2180a0aa90010550800828828041332009fd09182c2844c07f4046230a0170a0928e410490720822828041031c820798c0103887e27f223f13ed11c858488980fe407e07da0392309017020691001028480080e238040002002061100102c84008122400406118020188800ffc08007f8020040d41e420618841014460080422103fb0108205988010204800808230040111001ff010010290790812621040821081fd0084101d069080c621040521c020210840fe404208066200402220020090800ff4080080083c83ff31081ff10840ff444207f862003fb22001fd09000fe446007f083003f731801fa91000fc886007de23003e900b01fc29000fd8c5007e843803f121401f708a00fa002c07eea4003f641401f990e00fc085007d802e03e700b01faa8e20fd105207e662903ed11481f580bd2e8805207e4a4003f141401f818a00fa805c07dea4003ee41401f690e08c6005c07d842803eb11c01f508a08c6005007d283883e831081f390840f9844e07ca64003e422001f110a00f54450461c02803e121001ed88c00f50440461602003e572001f191000f8085007bc24003da11c01e988a00f40080461a02803e472001f199000f7448007b223803d2114118600a00f6046007a222803e261c81f0a0fc0f80c7207be42883dc11c81eb88c00f3c07207bc64003dd22001ee10a08c2805007b683f03da31c81ec90e40f6086007ae42803d611f81e700e48c2405007aac3903d441f81e998e40f4887207a242803cd01c81e819000f3c850079c23803cd11401e618e00f2c07c079883803ca01301e598c00f288702792a4003c942001e399000ec403c0792e4003c852001e319000f14880078643803bf12001d800780f1dc80278ca4003c642001e211000f08870077a04603b701f01e090c00ee406d076c03613c552001e2a1000f10c80077804603b501f01d700784f0d472078683903c231c81e098c00f0087e077c23903bb01fa5d100e40ecc03d075a01e13bf52001dfa1000ef8870077404603b401f01de91000ef0480077623003ba02001dc98c00ec803c0770c3f03b721c81db10a00ed4472076803903b321c01d900f80ec5872276083903b031c81d790fc0eb8472075a2300b9931405d618852df0c40073242803ac210a1be10800de44500754221032b014518380a00ea004e074402103ac72005cf99002e60c500756620038d12001c288e00de0450075222003aa72005cf19002e5cc501752620039e22001cb90a00ea48400750e4003a732301d318b80e8cc4c07084380ba501301d280780e9002c074600e03a272001d081180e8005c172c621039d21381cd90870df084206f4230037711081a1809e0cc404e0654021830701085ca98a00e7cc4296de620038311c01bb08a00e7844206d42200329014498300a02e70c4e1734621cb6f31081ce109c0e6884386de421038211801ba88840d0804f06600270328010c18300840e758700738438038c11c01c088c00e6dc8007348400b9441401c589000e0047006e8228039941c01cb18e00e4cc4086f8438037311001a0809a0e65870072a638039831085c798800e2847006fe230039711081b488800d680716698038039661c01caa0e00e50c41171e620039121c61b790e00e2447006fc230037211001b380fa0cfc04d0726a310b9231b85c818c62e3cc62171c620839221b81c810c60e3c862071c420838811881be88a00d9806f06b80370359018c1a700c40e4883006e2218039142001c820a00e1c48006e0228437c61c21b798e00e3cc40070c238037c11801b788800e3905006dc228033e01745c518a02e34c42170c620038a21401c690840e18840064e028a30501405c498840e3084e0716421838621081bd08c00da8442067a027832f013819300860c140420714838038931c01c418800e1c871070c438036911001b200fa0cf004d17066380b7f31405c298842df0c400706438037f21401c290840df084006b00388325014518200a00e100490632020838341841c118c02df8c4207024270380210c1be10840de846006c4036833a013c196809c0c900430608021037f41881bf18c40df4c4006f8431037b11b81b080de0d5c06306720268b7b20c81bd88640ce003f065801f032300cc18180642de8c6006f4430037941c05bb98e02dccc4006ee4380373210019b809a0de587016ec6380b7831085b798800dd887006f0421036f21001ab00e20d3407006eec38037641c01ba98e02dc8c4006e8420836f21001b608e20da847006c003e833501341b9a8c40dc8c6206e24370370218c1b790c40db884106da237036b118c1b488c40d7c06f06b60370355018c1a600c42db483006da2180b6c42005b5a0a00db0c8006d66280b6a31c05b498800da887006d24200b6832001b411000d9448006c6238334502001b420f22d9cc4206c42300360110819100840d9cc8006cc620036412001b088c00d7c440668c040036541e45b218840d908420642021036341a45b118e02d84c4206c44380361210819000842d80c8016be620036022001af9080cd1c080668ae46035e31b01ae98dacd1987d06b8418035b00c19a3b0fa2d6c83006b62180b5a41801ad18c00d6088006ac430031f11801a880580d6948006b2828035721c01aa90a0cd1848c066822e035401701a800580d6147116ae8290357314819988bc0c7845206a602f031901481ab29002d5505006aa6283347123019908b80d4805c16a8628035421401a988e00d4845045fa028034412301a8a0e22d40c4206a0421034f11399a620e00d38c400698220334601f41a5809a0d1801d069a8380b4c31001a61080cd1c07d0694026b34a52005a598a00d2c850069422822fa014117d189a8be845c0634046034901f05a400980d2003c6634016034741c45a318840d18842068a227034401f45a199002d04c5006864400341214019b88a08bc805016806200340210019d88c00cd844045e0020034372001a119002cfcc50067a240033a11c019a88a08bc40500682c39034041f819f98e40cf885106782390339118019a00e42cf4c801678628033d220019e10a08bbc050067683f0b3a31c859c98a00ce88720672428033811f819980e48bb8050066ec39033641f859a98e40cd487206640390b34314019a10a00ccc470066422822f2313459890e00cc447045e0626032e0180198b0e08bc4c4d0660438032f01c019680c08bbcc4d165e438032f11c019718de8bb8c4d165a431032d118819600dc0cad4801654840032a320117908b82c3804c061c01e032b7200594a1000ca4c80064e440032521c018f89002c3404c061a01e032a7200194a9000ca1080064c440032421c019109188bc445c063a046031501f058600980c9d480164c8400326320019089188bbc45c0638046031401f058500980c2803c064aa390b2441c819218e40c8c87e064023f031e11c917708b80c6c07e06320390b11013458480980c4403d061201e0b22320019111000c844800640230031301b018fa9000c7887045fa22e031a023018900f82c74c80063a440031c120018d88c00c6808006324380b18013018c00780c5c02c45da22e0b10013018800780c5987e162a639031521c818a08e40c4c07e0624039031121c097608b80c4007c061e026030e61c8186a0e40c30c72061643f030a11c818488c08c1d070160e638030721c018400ca8bc804d15e401e82f200b4183b0e04c19070060c638030511c018208c00c0807d05ee036a2f10134578807a8c15070160a638030521c018080fa0bd806d45de0268aef00f4177805a8c1106216086310304218818188dc0c0006f05fc031a2ee0134577007a0bb802d46048400b02320018111000c04480060023032f9020017a80d8cbe587d05fea3102fe21c197c89180bd047c45fa02e0afd013017e80780bf002c65f203e82fb01b517d009a2be803d05f401682f9007417c30fc8bdd07215ee63902f721c817b08e40bd407e05e803922ed0134576807a0bb402d05e6a3702f261c8978a0e40bc4c7205e043f02ef11c817708c00bb406d25d802682ec00f595428c54a2d06264d623102a80145145808209ac011a4dea393a6541c993298e4cb4487215d622602eb10f113780a2299404104ca01882d10085953a8c52b58c6e95a0631c9253188d7518830b5886e85a0431c12521889751082cb5846e65a0231b125118817508820b04063054e0289ad600e4d680066649403125ac01492d0008c89280420b5801905a00098125004693028e4e95907205d4828412131c996710e40ba445c44c00288a56010489080620b3802174aa6390ae9314192a90e40ba4850659a23922dd114052a80620954021059a008b2a561c9d2998e4c94c872058023902a4118017400fc0b9c073057e039528551c9d2720e4c938c7245ba42e527711c817308d88a14051149c020824e00c513b8022cb9587e7498639324c21c996608e40b98450057c03982e501a45260062093002105980088ae411301720878cb8d87ea48e8393a4731c992390e4cb6847205be22802bd01cc17180d2891c041148e0188247008416d0022cb8546f65c0a3732a3518817120b40af006305c202d82e0016415180a34919472748c839324631c996c90e40b7c86c45bc22ea2dd117056f089a2b7444c05bc21e82dd10f112300a22918041048c01882d90086924a0e4e924c72649243902dc01f815180c1492148274908413248320816d91040b6887c05b243002bb120816c011c0ae808245ae02e82c4017056b809a4b1004c05ae01e9ac400f293120e4e970c7205ac620412421c816980fcca99470a51263882d531a416a18c74a1cc6115a641902d310ca94520e54a1cc7205a46363a5d21c992e88e40b4485844dc23052615209d2ca1040b41050824664102cf220816710c00ae448244be22802ca023815a81040b1c05c6544e4052845204567a0a40b3cc52658c42f5278214815c09000a88470450822900ff10a187f81180b1805e44f00290ace414816718a40b3485e05422302283114816280bc0b0c05344ee02952865209d27a104c93cc82a4f044102cc21f015b89048a08450059204702b4020816200b80b2d07974ae6400aca310992b91000b2884261fe24002c9110914080840a8088005908473a58320856398a0c960882058e42802c6120816288c00b10450056c04102c331c056100b80b0804ca476a403a3b4200160a0a10ae4c81823c64032b9220588f110088ec450147622012b910c888f08600ae4422023c21002ae01b10eb80a0275c040256a01910fe00c015a804403f802065808463a39320191c91000b0044814722180239108015580d80afc04813ac01801d60082921b120e8e1490647084832b7324291f91200af888c44862300a38114011c08800adc430447e21002aa01f10ee00c0275405003aa02002b400c10ec004148dd480746e8403237320195d9102c368880057a43e82bc21f111b88a028dc440046e21802bb108806d08400aa406c43a802809d401000ea00600ae802201aa01052445205d1d21002ae5052647464002b9314815c11000adc85243b622902b6017911f80a54909481156a82902b5314815a10a48908452056602f21d80148d5818864abc842055e41912b2113895888864ab0442056421f02b110cc15608640ac1059155e62c0aae310815790b00ab8842055a22c82ac1160155889c0aa8443055222102a8317911a08a408bc42044602300a2d110011688600470420a4c8a393a6441c8153a0a104a0c726250439222b1140515888044684300234210029d01f815308d028a843004542100a29114011488800a8843014502280228110015088600a9507e74a8639325421c81520890289c430044e210029c01fa925a8e4e92d072649663930dc21c911308a02898440044c21800d9108014d80fc0a8c02874b6839325b31c815110e40a84860053423f02a001cc14f80fc0a7802c153a621029d210814e089c0a6c442444a0210a2400c011200400a680120232008022210c1d0fa0e0c87cc7062304380a1f110010f88600460420643c638021e10c014b00f8ca5802c14384283a6a41c850d90800a64440052e03f029601f014c98802a5447e052a03f129841a414c18d24a5c842052e419221a110850d08640a58070252a021029500c850c88800a5007e0526016321d220013510800a480396446438029151f191899000a4007c942ea40ca67414893318a408d8870242c429119d114814780bc0a3803c051a016028c0071d1ac120c848c90048a4480235220050910a00a2c84804682300a1110c2d17290128b9080923a6403232220093210a009908400496418221011405080880645c4302330028a12801400cc008224a0040027e01880dc00c014510f0498884004c4418028911e11058880282c430051003c828701e08cb00828490040032c018892400c19399120498486004c2428028621019381060091049044142300a0a11401420880090843063b60482123018049180a00a0004c04f002001d800c093010c00980850050a4202209118050488a00a0c440232a030a12101800ca80a2248405004f202082770102d28a9052945082050c641028531819381104090c48244102280a081100141086007e008e03b8041119401440ca0083696948294b48410284320814198c009cc88204dc430125f214012f90800a088300502247024212080fb811c076c082232602881930106d34290529a10820500641027f223893f10b809f884c04f441e02721208120810569a548294d28410271320813698c0090088203d6241027d023813e007809ec02c04f400e027941c013618e04978c6004bc6282207218050390a16935482949a8410278320813b98c009c0882047e241027602380ec010449d405d24e802e0275013413a0098c8c9c80a41ca403a0e420193999032458c80831e428d12621418c79082e49884064e441f327120e59381064c4f483161b6418023e120011908e08838450141c220027310c8c8b0860463c051424c028018f0104493008009c803e04e201c827000c809e8062036c03004de41f0230118110688a0283444004dc219191510c08c700a2063804104da01c826c00cc09e006209ac84e045e228121111088c6808748cd0717458638026a31881321884096c8716236438025421381259084087c4602420221020610c08dc009c46300432250021523372025079900098cc50b32e6214927310012d1102c45088004a2428924a2140134909c09a0849a27c421024d210586d908008f4480045c238120e11428f608848744440040a21801ea02060e801004628051224c028026701381330093455404222a802090fe0100132909208b4460241a228020410c1d1630e1283d071936e627498b310e4939884094884e04a0421824a210811e08e008b0460241e22139e910c84e7886007a4071639e03811b701388c58086449c04204c8c39026341c813118fc0984c73924e6390260314412e10fc0964873724c4390256214411d88e408ac4602418220025f10c8c89886007d407e03d003981d701c88c48082449404004bc019825d31a412e106408a84502416219020310808da807c46200332248019025b720012d29020965052049e6290258217812690a408e84800452238120a11481010880095c428236802f1123014812b20a40938c5204aa42f0228118090488a40804440236602f1187014c89080a4095187204a663f025221c811c88e4089c460040021001f401f80f380e6075807204a2a410250420812799040938c60049a441024c21f011c0904482045003fe22001f302380ea8104092d8722494839024a31c812490fc092087361b6439024721b412310a208dc472044c23011fe11000ff086007c807e03cc03981d401ca51ea0a526c8c5e930c629c920314891e90a408f0840730a419311f20c011088e0874c452236402f1186014c89000a40614041123e020024500ced1ea90128f50800488640c920320011f110048ec8500476420024320c811b9060874045013a0220024210c8c7e88604610051423c0280184010448f0080090403e048001c823f00c809d80620368030047c621c1b0213a0c19087047c842636041f318320cd88f9064088046043a422109d210c88d8009c460c043223e02101b000f80c18066047c032047a838823c31c011d988408e8871623e4380239213811c108608dc842043e23021d111084e7886046bc04e2304021911e010a50c28e208cd052938862f499e314e49998a4c854870245c429022c2101cce1064c4b4830044223801e501c48d700bc4604053223a029017f010448d808008d8039046a019815300c411a18bc48b4852235a02f1180014c88e00a448cd4720466839493331c811910e408c08602456428022b21001131060089447e03c8039917e014508d00a005f80411234020013a00c406c80610855061642a6308232310e0dd909d0648843825a42131bb20f98c91066c4b483204462308220118090e88860874433046221191ab01388be8086446c042035601f017d00cc08d806408c0c43245e427022f20f890e0886087043322f8021817c00cc11720c608b50510458631022b310811510dc08a4863625a43102282144113909c08988420448237021f118810d8862078c0632354027117b010c88d008408948332448219022410888d4807c45e8033223201901a900b80bd004604640220446638022210f0910a0c20884c610440430121f210810f9064087842d23500271179010c88c008406a003e02f2019811800c810e98e40870c600436620021a11f810c8878078807304308388a1531c0508188408548700420421020620c0cd3889c65e0443322e22111a701388bc0086445c0420430e400a14320050798a1666cc4292586200214220010790a1466c8428258420020520c04f08902274c48032ea228a914114050b889c2858449b2ac22119521104c7e8880078408103a60401175014508a00a0085c04e042c024d15601088a9008243f40400408418021561c010a20e2084cc70141c62141ba213a0c8908704b08426320418b12b20c04f008e22748470334c2271977110cc8b0884084842323460271173010c88a00842834c42042242719a51138cbb0886645444222e4021821061c8107a0e40838c72041a628020c310010590fc0828873825843902092144104106207f883013e023f09df11cc4e888e465d044152262200207108c0f780fc077807303a00390206518810298c60810c4104064370202218d89590c40804841040041f01ff20cc0ff106427b846e13ba23189cf1188cd1087c65c4433322621901ee01b80ee80c6073c062234401f117100cc889806407ecc4203fa42701fc210c0fc908447d844223e202111fb41e00fd98f007e887903f243c11f511000fa886007e042203e421011f001000f8006007dc022322401001f631a40fa906407d043e03e621981f210c88f7806407b802003e263481f020c80f7886407b8420334201f197000ccc89006407b14629384837493141888f518c407a4c50733262101e522008f090c4078085003da421116e11880b688a0455806223d8c4801ec5242498a12047a0c6003d062801e631000f21100477c86003be428191121008b608c005b045003d6224013911008aa80c00554050925c02001ea52040f4a10007a105203ce62f01e631480f190e0477885203ba420116b11488aa00a4479547103ca83881e4414c8f198a4078cc4223c442981e2210c8b508a405a844222a6029015301080f0a902078108003be82901de31480ee9880668085e3222429116911488a900a5074548063a284031db32064881900475c85003ae42001dc20c80ea1060474445003a222001db10c8c880860472c05141fc02801cb010447f0080076803e03b201c81d800c80e30062035403083a0838b1cf31c00eb9884075884e03aa42181d421088e80884073c430239a02711ca010c87f0084074d07103a463801d131080e81084073c830333e227196f110cc880884473004e239202190fd01098e620e2073884e039a22101cc01098e4a902072d052039462901c921480e408a4c71408d02b404601c701780e300a4071402d62b401601c441c40e0109c06ec470037022101a801800d380840711c80038244601bf21700e1909c06f084c037424001b711428cd088504a8440036404001ae01c00d300a00708042033e02001ad01800d280a00704c71037863081b610c80d200640701872037e83901be31f80de98e606f0c72037223901b101c80d600c006ed870037483881b9213a095088406c0070035603001a301080dc30e406dd072036c43f01b511f80da08e704a8472036622881af01c80d500c00688040036483881b121380d808e006bc4420350030019f01080d720c606b5051035842701ab11880d5088406a406e035003101a761c80d320e40695050034843f01a311c80d10880068407e0340039819f01c80cf290206710800330829019232000c618a405e487002f0429016811480a680bc04fc052033d048019b42400cba0c124c90500322648018b318209498a006188900302440017721800b790a005b849022ce230019d11608a888a00558090227c030492e01400c010e005d88600338e40019b52040cd20bd24c90520320640018a31480c2910005fc87002ea429019921080b68900059c452029602f013e01480cc3904065d482032c847493242080caa0c2063cc82031c630018931400ca1884061088202fc438017421400c9908405b048202cc228016002380aa81040649c800322a40819042000c7a0a504a4c520306440017d21c00b990a4059445202be046014a017809e80a40639052031a62f017c21800b910a40590452029202f0143014c09e00a40631c820316a41018a42080c4a0a00620c8e8252641018731840c1110405ec87002e2428016b12080af011c0550082029002e018652040c2a10006110520306640018231480bc90e005bc85202c6229015d02300a380bc04ec0520302a39818051840bfa0e405f905202fa639017c31800bd98a405e887e02f2439016a11c80b108a4057007e02b0039815301c80a300bc05080530274029017872080bba90405d946002ea841017441400b9990405c8c6002e2628017022380b7910405a448202b6047015202080a280b805b948102da840016c41480b598a405a887002d2429115111480ad0118051005e0272029016872088b3a904059d08202cc828016532080b218c0058c88202c4438115912388a88904237444c02b20470151020906e80b8058507902c0621015f22000af1084057448002b8230015b11080ad0100056404202b0640015700f00ab2902055505202a8629015321c00a910a4054445202a002f492e01480a7805a053802c029ae41014c42380a5990405288820292430014821400a389040518470028a2280144020906e80a0050d0700284640014102300a0009804fdc82227ca41013e420809e990404f0c600276441013a21c009c890404e008e925c041013701f409b00f804d403d026801e013341c449698e024a0c42025a4380128210808c08c0045c44201f002780f00138074808603700420266e40092c320049398a024c8c421244620012c220009390a004c884202444200120120008e88e004584500262221011011000828102c3f408001d0028a0db0140098009c03b404c025e024812e010807080820354040023823001151140096b0e004b1071025663809263108095109c04a48430244421011f11c008d88c00450442021c03e80f6013c076009c039c04301b6021012861c8093a0e40498c72024a620012421f809190e604888720242428811e11c808d08c0044c440021a03f810701f808200e603f807201ea026812041c448f98e02478c42023e438011e210808c08c00440442021803e80f4013c075809c039804301b4021011d418c08e20a2246cc621234621011b218808d1084046446e0230231010b01bc08180c603cc04f01d402700e5010c06c8084045d872022c8390115414048a18e4244cc4002284390113210008908fc04444730220239010a01fc08300fc040807301fa03900f20134087a0f22438c80121a621010e2200086908404304800216230010a110987c8100039004261f2c3e810931ac08418d203b4c61120e419010710c80830064041548112088290104314808190e0040885261f224600f1117807188a4040405e01c2029010000b407f8058c3f507111fc62100fe210807e8884c3e407d01f802780fb013807d0086035404201f200e80f8720807ba11c23d8c8211ea62800f6220807a90a003d048201e623800f211400788104834805001e0c3900ef31fc07718fc03b4c7241a462688ec21c807608e403ac07201d403000e972080742904239d08201ce64100e6220807290e0039048e01c624120d21170071011c038408201c003e80df01f046f009a237404c01bc01e80dd00f006e30e4836d07211b663900db21c806d08e4036446001b003f80d701f806b00e6035407201a803680d301b1069009a234803d01a4016b0ad518a84820c6034484e610623100ad01450480086020c0116158c39508451c9c4018e4c200872618423f30be11cd81a88e40340449019022080ac018504200a22200031010001080c2006405f002600d40116156c39507e41c9c3f18e4033cc40818243f40bd21ce01990e44338851618223f30bd11cd81988e40338451016a03980ab018503f008221f8031218201490bd008c81980420304019017a0098033004585430e5423147370f683908ce414983d98e40338c52617643900ca214806688bc03204520150030a08c014c43d808201ec031017601080cc1139853b0e4c32cc7e70f4439307a11c805a00e6029c061019601c887a008403d0023422d48270f28413079320985d11040328860a10c24100c911f006408c002cc08341160288879010403c806202e8021410c008b0a661ca83c20e4e1e0c7260f043930c411f986188e6c0a0472018e23680c611b006288a202c8073014c030a078010443c006201e0021018800c80c3004c0140022c2a9872a11c83980c24145c3e98e42304c4260fa43900c1210806000fc02fc04e6152e41508d520c05f28c2e1f1082117a829307c320805e98a402f0882017643000ba214805889040294470411422900b9023805c010602c0082016e02f00b6014d04300a541d948170e884008b5414983a190002d4c526162440b032220005a10bc02cc85301644292076114843a088001d043001622110032108005080e002b806c40b20290858010002c006002c0022005801020af3124457909262b8833015e22490ae10cc057084662b1053215a42f00ad213903908a421c844200de218209e014c44f0087423d4730158a30b88241c8455a0a4c208c72015662900aa21f805490e6c0dc872015043080a7217805310a481c445210dc220006e10c0052884400c4420014603f00a101c844e80820274031014801480980084c519066428c4330146211a06d00c8436804401b4012a12ca38b89641c584b18e281b085210d8421006c20c904e08a42270442013821920a2017a84980a4228804e712602100a200f9849806541ad06170d663098a1310d83590c242848430142419a06b1108435886401ac4224140027a09f010c450007e227c0330140017809f008e84ba8e64279461712e839809e418484e98a40274c4240d4429086a210804e08e4426c4520136221009a01f984980e4426405e21300290099013804c008541cd071212e831b87331c404b98c6023cc4360e0438108221080411064025846200d6230106911080348864025406e01280318093018882a009c4128043206e021005400f8025006600dc03270e6e4048685206440a0a5214cc5e9092629c83631498331100420485200fe420384720c981a106001dc48000e6238106811484330880e17843210ae218005e020582b8100414c05e209202990360148023808220d0040712401f009200e40488066e0ec0320076018802c00c004818bc420085200e4230106711484328880414805e209002990350148047b90562054829102841008e3238046990720d8c8201186308085220804210c041f885000fc420008b20c803c106001d848200e2238206411404320880022843230602180061023802e81060164082208c028a0330140023008220cc040011201f008800e4043806602180320070018802800c183830e1019907160cc6388085310e027909d01148438068421304f20f98229066c0d083200ea2380070118083308840198432209e0271045010c81a0084013c03e008a019803400c80421886420c84e010641f006f1140832888401944322088021804400cc04130e402050730100828807f31c803f188401f487e00f8439b03421c803d90a201e884e00f24218078210803a08e401b846020c8221006310c003000fc017007300b0039104e0138821808640cc04220ee838807731c403b188601d487020e8421007420c803588c0815c44210ae219104d0138821008640c8042009a01f004200cc019006441cd06320e48288073318c03918a201c4c4300e0431006f2140837108401b883200da237006c118c03588c441a844300d4219805b018c826009c41040432062021004c00f8020806600c403200d2c39006841cc033a0a22198c7210ca6280864310803310e4019485000c8421006320c042f88fc216847310ae239184b1138c20088660c044200be03f005a01cc02b80e4412c04e20800219030010883118d2018886900c2419906010c80300844417c03200be011105e520402f2102017505320b8629005c310802d90e0416885200b4421103f114801f888440ec0520076021405741c582b98e20164c4320b0421005820c882b8884015c43220ac0271055010c8160084015803e00aa019802c00c802a30e4014d07300a4828805121f8028109c013c472009c221004d01c802600c0012c0420094e410049520c02428c2011d082008c8290045320802218c0010cc520084441004121c002010a400fc482007c229003d023801e010600ec082007402f0039014c01c00a400dd872006c8398035414441a18e420ccc4200684390033210801908e400c44600060221002f01fc01700fc00b40730058039002b013c015009c00a40430050021301b518a809a0c6e04cc63304c621b0102188813889c408c442004e21f002310c800d80a2804c04310260198010008580d30e54049073004c828b80f31c84129884c03c872004a421301f11f980f08e6c018472004822880231140011089c00844430040221001d01cc00d00c28048043101e018800f008400f80320078013000c008d00e41c5c0718e26074c43601c438901d210c00e90668038442101c219000e108800b80c0007005c4012021080900c8004804540550634036828b815318c40d98a26068c43602a431801b214480d10860068833401a221080d10c80068844006406e00300318017018900b00862058033002c011801561c880a20e6404d051002863980133144009188600448720020428100f210800790640038472001a230100c11080060864002c07e0014039800901c8804009c401c043200c021000800f8003806600180326004a315001318d0029882e004863100a420980420cd80088c6001444120082198004108c00180c6000805140020198801008c0008026000007f 19 6 14 11 4
def q46D : Forest := fun i => decodeNode 11 25 0x51835498c1a2843cd0221e68031032d18c1915060c72a3062f51830e20c17ad060bb60265d50132e9805973547cb90c3e5b411b6d9803b6c587cb5e8285ac61f2d590a16a4c40b4062e59f10f2cf085967846cb3a22e59d2132cd9883669050b304285973102cb10a165446cb2621e5935192c690b1634458b1a21e58c5192c510b1629056b1282a58921b2c4087962045db0e216d8721c2b9805957801cabc83855641c2a888d1538468a9043854021329c00794dc02ca6e02653631729a90994d083ca6862852f213294b0f94a0c70a5043852821329330f9494c70a4a438525213a91807948404ca3e01e51f01268f30e144044ca1621650b61c28318f941844ca0a43e50221328090993d887c9e24264f120f27830e13bc87c9de4264ef00f27700593b801c9dc8304e641c27228dd3848629c24204e151826f909937546e9b86314dc218a6e18b936c84c9b622e4cd11366618e1328c70992a384c131c26020e12fd07096c6384af41c25518e12a8c619508384a421b25218c128c85d946c3848f41824308791c442c8e221e46d10b236a0a117843c8aa22c45411622920bd14147089ea3844b31022430e10ecc4e874c38438414218a0e10c105e850a3842751c21320e109905084c83842241420d988106d870830627417210a0ba0a1051470826838411414208a0a1040c4081e62040941a6031885018c4080a6204033101ff9880ff88407fc6203fc3101fd9880fe88707f4a383f551c1fa20a0fd14707dc8283ee2141f620e0fa50707d06203e861c1f098e0f74c707b48373d83189ec0880f5d8707a8c383d331c1e998e0f40c7079e4283cf31c1e728e0f110707860323c141c1df90e0ef04687724383b661c1d8a0e0ec4c7075e6313ae21b9d708dceb9870758c383aa61c1d3b0e0e84c4073ec3839961c1cc1880e6044272cc383953101c71884e2cc417148283883101c39880e1803c70a6213842181c120e0e04c4270083037f3105bf9880df48306f8c383793101bc9884ddd8706ea8383755181b9a0e0dc54606e063037041c1b618c0da8c406ca834b6331c1b11880d88c706c0a383584141ac10a0d510706a262035141c1a39880d1d87068063833d31c19da0dcce8c6267422033961c19b18e0cd885066843032e51c192a0e0c9406464843832151c18f90e0c7046063223431731c18b10e0c54460620c3830e61c186a0e0c3507061663830b41898518c4c2886e61423730a01958418c0c1405560843830111817f08d0be4c705f04382f751f17b00c8bcd8705e48382f231c17818c4bbc86e5de2372ef11817690c0b9807e5cc01eae601f972007ab9187e5c4a342e201f97100deb8406e5c2031ae101657010d8b7c44c5bec3f2db11b16c90f8b608605b00262d820c16a28dcb4d0505a08282cf21416730fcb34c405962362ca41f96410a0b1d07e58a4302c311e15f80f0afc47857c03c2be11a95e88d0af406a57a0342bd22015e10f8af087c5768282ba31495c90f8ae085056e2402b711415ba0a0ad887c56a4282b411415a109cacc85256422f2b2210958889cac44495622212b12139581086ac0c5855e6202af31495708bcab884255a227aad1139568886ab4c5455822c2ac51a15598d0aac86855623e2ab11a15590b0aa846d5542362aa11655508b0aa846354a0372a4118d4f9880a7803853a41829600f149909ca3c04e51a21028231f93f90e49fc47e4f803f27b31813b00b89d8c7e4ea64027432013990989cc08c4e401e27200b13919009c404c4e241e26f00b13718989b4c8c4d462e26a21313490789a44284d201426932313418b89a004c4ce01e26700b133803899c0494c823426331c93018a098047e4c0a4025a31412ca0e2960c424b022725831412b28e09514804a021c250213127085093987e49a63924d21c92690a093484c49221424961f92418e49208724906362472131239900910830486640242213121011890403c482016241007120990090004c48021923f00f91f80728fc03247e42723e21251f20e08f0c7147821923c41491d90bc8ecc7c47443823a52011ca1008e4c8047244023921f11c98e08e0871470436a3801791b80788dc84846a024a3421391800928bd06245863722821891418c489c83244a21f22510c9128066888c6044021f21e20c10d80d286dc8043064621831710c009885c03c42e01621700710b8892855c8042684021320e10930e084044e420224a1061c107a0e083c83e41e41ca0f20e50728c483486841841820c420105a0a082d05041483920931c90498a082487241283020841410418c082187040c41f20620e503007c81803940c41ca0521650230e080d07140642720321390128c480486e40283920031c90018a08008724004362005188ff98c47fc86e3fe4319ff2174ff90827fc87c3fa4369fa1080fc18d07d80223ec2361f41174f998d07c44223e24181f01084f810b27bc42e3de2119ef1088f7a1007b043c3d82161ec2108f529007a4c803d08401e75200f2a8e27910703c88291e43178f218a47910503c64261e35200f0290077d0803be8281df41c4ef189c778c423bc6401dc20c0ee109876c03c3b40161da0130ec886476087c3ac4369d541c0e918e27488323a46381d13100e89062744c613a041f1d020cce8106474107039a2201cd4140e5a9007290503946281ca4140e490a072045039003e1c700f0e38118719c80388e401c361c0e000846ed8703748381ba61c0dc00846e0c7036e8381b22138d8a0e06c04713608311ad318cd6a0c26b084e3588311ab10f8d500646a8460352c381a731c0d2b0e0691070348a311a321b8d188dc68c4633462209a300c0d111006848503422381a01100d0087867842c33c22c19c7200cdb900669c8033022c1984180ca188065105e3224211917200c82900640c4e31e42118f7200c6390062d480316c3918a41f8c520a26288423146201895180c420bc61948030a8291845200c1a10060d05030622c18251c4c020bc6014722fea3897e41c0bf20a45f90522fa62f17d51c8be20e45f10502f862117b2108bda0e05e8c702f4e401787200bb29005d98722ea83f1754144ba98845d5c802e8a401744200ba20a05d10502e6c3917241c8b918fc5c8c512e46201712100b8a1005c10502e06401703140b820bc5b88422dca4016d5200b621005b10502d8a3896b41c0b5a0a45acc522d6a4016a4200b520a05a8c502d4e401685200b430e459d07e2ce8289673108b3908459dc802cc8401664140b320a05950802c88281643200b220e458d0502c66391633180b190fc58d0792c06211603100afa0f2578c422bc42115e41a4ae98845748702ba42115d3100ae11005708402b883c95b3108ad908456c4422b662015a2200ad09005684602b4a401565200aaa0a05554712a88291543148aa290054d0502a66281535200a920a05488702a442815111c0a888a054507129e62114f2108a7889c53dc80298e4014b3200a5b0e452507e2926391492144a4990052088029042814841f8a398e451c87228e4301472140a388fc51d87228c83f14631c8a310e451885028c6401452140a288e051445028a8381433180a110e0505c8027ea4013f72009f21004f908027864013c41c89d98e44ecc6027643f13b42009d10e04e888027224013911809c81004e4c60270c3f13721c89b90a04dc47226e03913721c09b00f84d987226a63913521f89a88e44d446026ae40133310099b9004c8840264e4013132309898b84c403c26001613000709839004bc08c25e02e12f31089688844b587025643812b72009521004a987025062112811089430e049d07024e6209275188931060495080248828124310091a0a0488842242427120210c9020e047cc7023e62011f21c48f90e047c84223c02491e41848e18c047084e23842191c41888d98c446cc4023643111b10c88d10c046587022e42111761c08aa0e0454c7022a42091551888a18c445086e22843191421888a108245043022664011231408910e044484022283c90f320087188043907921a42110d41a48610e043084221844010b21008598d8428c6d21241810810c083a90041505020aa38904314882290040cc5020642810211c08108a040907120042110011388018803fd0701fc4200fe21407e88a03f407c1f601e0fb41c47d10843e844e1f403e8fa72007b99003dd8721ec83f0f631c87b10a23d88801ea4280f541f87a10e43d08501e823f0f461c879a0fc3cc8721e64280f211c07908a03c98701da4380ed11c07618de3ac4621d60370eb720074b9003a14801d08400e8520073990039d4721cc6390e621f87311003944801ca2300e552007210e03908801c62400e3118071810038c8701c401e0e200b07130fc3808721c02390e001f87000e43808701be03e0df01306fb0e43790721bc6390de21f86f08e43784601bc0328dd61c06e18e03708701b64310da11b86d11003644801b22300d951886c10e035c03c1ae0160d701b46b005a35801d1acc3f0d521c86a88e435407e1aa0390d551b86a30e434cc721a643f0d311c86988c034c06d1a601e8d310f068a0a033c85019c03f0cc01cc6608a032806919421e0c901a46420b431c05b18e02c8c721b063087a31843c18c03f0c522086210f83108601880470c400f4621880308c691826318c110c86098d830085817e8280be31485e98a42f085e17843e0bb41e45d10842e84421748470b821405c09042e04601702280b831c05b80982dd05016c2240b501205a91182d087d16643e0b310885980442ccc521644400b221485900bc2c8c521624290b1017858887c2c043316082c8af21605790842bc45915e22c0af11385788862bc44215e62f0ae41405608d02ad07e1502240a800a05390e429886014c0398a601f85280582948421482270a41108520024290c4013863489b20c84d80e026c03213603f09900b04c807226147c12c03e094017849807824c02c12600e09321204890f023c47811e03c88f01e0479904230c6011864108b318045906022c48e11664108a223845109822808e11201e08900b0448038225070110641087318043811c21c04d10e02608710c843007c21803910c01908620f842886421403910a01988521384218c420c84e1044248820138410092208849102c3907f41c83f98fc1fcc730fe62887f10c83f80661fcc690fc41907e72003ea9021f50520fa42f07d10a03ea0a41f085e0f8c3907b31f83d90e41ed4820f484107a32083d18c01e88820f443e07a61c83c98e41e487e0f243987921b43c90a21e40330f064087720c83b88641dc03e0ee01c87700c83b98861d90710ea63807531083a90e21d484e0ea42187521083a80721d00330e862f07341c83918861c44230e262187020f83820c61bd0510de63106f31083790dc1bc8630de42886f21383790841bc8330dc21106e31c03688781b4c610d843006c20c836085a1b0c720d663006b31003588fc1ac43c0d6e4006901383480921a58700ce83886731c033884619c84e0ccc3906541c83298e4194c500ca62006521f83290e61948510ca418865108c32a8c4190c630c862086421b83210c61908410c841f06420cc32106419084e0c642186331e03110f21888780c421106200883118d21848320c221f06110cc308864184c690c041906010c83008401808420bea4805e11202f29021750800ba82905d31782e98a41750710b882985c31082e10861714810b684005b41482d98a416cc400b641905a10c82d007c1680390b401905a31082c909c1648430b242105941c42c18e0160c420b042105820c02c109c15c4420ae02105741482b18a41588520ac22905601782b00a415802d0ace4005421382a0084150c710a4c3905141c82898fc144c730a263905161c02820e214084e0a0c3904f41c82790fc13c47e09e23984f114427a0e213884e09c23804e11082720c613505109a42704d118826888413406e09a03104d61c82620e413105009843f04c11c826088013007e09803984c01c8264120128458094e4004852042420bc120842090e41047520823a11c11d06108e621047210823b90011948108c84004641482320a4114c5e08ae410445208222104111050088647044318422290210d08008682904332002198a410d473084a3084241c82120a4108c7208463004231482110fc108872084e41041520820a8c010508208282804132082098c0104c50082447041220820a90210108008082904031482010e0100852080e4103f42081fa0a00fcc8207e63003f22081f90e00fd07907c62103e22001f10840f848007c23003e11081f01000f804207c64003d00f01ea9020f105207862903c21c01e10a40f045207802f03c00b41e00580f1c8207684703b32081d91040ec86007642803b12081d88e00ec45007604103b41c01d19000e808c07402603a72081ca1040e4c8207263003922081c90e00e448207204703901f41c80f80e403d07201e03972001b90840dc44206e02703701241b80840dd87006a83883531c01a909c0d484306ac3903441c81a18e40d0c4006843f03421cc1a10e40d085106883883321c01990840cd06306482883221881910840c846e06423103261c818a0e40c505006243903121001888fc0c447306223903141e41811000c084206024003011801808840c0c6b05e63482f10c81780640bd48105c62902e21c01710a40b805e05c01682e00b01710840b444205a02782d01381680860b401d05ae4102c42381611040b085005824102c11c01608a00b0082058c3902b31fc1598fc0acc7205623902b01c81580c00adc82054a4102a32081511040a887005424702a120815011c0a808205403e82a01f015007a0a803c054c3902921c81488e40a446005203f82901f81480e60a407205203682901b014805a0a484e05022482731001318a409445e04a22702400e41190c008847c04423002211b41088d808445104200c821004c10a0a208084204003f02001381028c207cc5203e44101f21800f90a407c08e03e04181f01780f80a607cc5203c42f01e214c0f10a407842203c01101e11240e884607484e038a3081b31480d90fc06c87303643081b21780d90a406c42203601481b108c0d007c064833030017818008c0c20c205cc4202e23901711080b80fc05c04e02e021017318c0b08c405806e02c03181601880b007205403302a62f014720809991c04cc8302663081320c809886404c03e02601c81300cc09806404cc4302462181120f808b0e404107302082881031c808188404087e020439810214408109c04084302042101031c407988603c87001e41900f318c0718a2038c4301c43100e214007106403846e01c23180e118807086603987201a83980d41440690e403485001a42100d20c00690d203083301821100c008806210202d05301662100b21c005908402cc4301441900a10c805007c028033014c3900941cc04a0a202487e01242700911c8048884024072012030009010804b904021483010a3080842080420a4020c82010630008314804110402087001042900812080408a402008e01004180802080400bc02005301002900861c803a0e601d05100e43900721080388e401c46000e22100701fc0380fc01c07300e039007013c03809c01c04300e02100710f80320a201484200a228805114002889c01444300a221005006402802601483300802e004214401906600c06e006031803018801804600d872004639802314401188600887200442800220c80108e400846000421900201f80100e600807200401f00200cc010064008441002211801018c0080a200401300203f800 i
def q46T := dagTraceTagsBin q46M 128 (dagTagBases q46N 0x7f01feed429ff1ec3cbf389befe46ee7efff0d7ffdfeacfbbedf6a6471f9fddefe7ffe7bffff8b425535d02efbef1fffafe2b5dea987fc07c3efff479e7be1ff97bfe2f41f7b67fe8350fff81f9ffe1fd1dd039fefb0ff19fea0e7ffe01ffff0781ed903f24d1ef7ff5f07fffff49329 0xcbff7effff9ff5fdbefffebffffc6ee7efff0f7ff5ef34fdbedf08a679fcfddebe7ffffbffff8b024120d16679efdffff4fffdffebfffbc7f3efff5fdf7bf7ff7fffffbbffffeffe4f7cfff9bfdfff7fbfefffe4ffffdf3bfdb3f7ffe6bffffbfff7ff5f3fff7effffdf2ffffff7b99c 128) 12 q46D
def q46St := dagTraceBin q46M q46N 12 q46D
def q46Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 5, 4, 6, 7] 0 i.val)
def q46Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 5, 4, 6, 7] 0 i.val)
def q46Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 4, 3, 5, 6, 7] 0 i.val)
def q46Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 4, 3, 5, 6, 7] 0 i.val)
def q46Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 3, 4, 6, 7] 0 i.val)
def q46Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 4, 5, 3, 6, 7] 0 i.val)
def q46Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 4, 5, 3, 6, 7] 0 i.val)
def q46Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 3, 4, 6, 7] 0 i.val)
def q46Mp4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 3, 6, 7] 0 i.val)
def q46Mi4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 3, 6, 7] 0 i.val)
def q46Mp5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 4, 5, 0, 7] 0 i.val)
def q46Mi5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 4, 5, 0, 7] 0 i.val)
def q46Mp6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 5, 4, 0, 7] 0 i.val)
def q46Mi6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 5, 4, 0, 7] 0 i.val)
def q46Mp7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 4, 3, 5, 0, 7] 0 i.val)
def q46Mi7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 4, 3, 5, 0, 7] 0 i.val)
def q46Mp8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 5, 3, 4, 0, 7] 0 i.val)
def q46Mi8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 4, 5, 3, 0, 7] 0 i.val)
def q46Mp9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 4, 5, 3, 0, 7] 0 i.val)
def q46Mi9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 5, 3, 4, 0, 7] 0 i.val)
def q46Mp10 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 5, 4, 3, 0, 7] 0 i.val)
def q46Mi10 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 5, 4, 3, 0, 7] 0 i.val)
def q46Mv := dagMoves ([([qS1], q46Mp0, q46Mi0), ([qS2], q46Mp1, q46Mi1), ([qS8, qS1], q46Mp2, q46Mi2), ([qS2, qS1], q46Mp3, q46Mi3), ([qS8], q46Mp4, q46Mi4), ([qS20], q46Mp5, q46Mi5), ([qS20, qS1], q46Mp6, q46Mi6), ([qS20, qS2], q46Mp7, q46Mi7), ([qS20, qS8, qS1], q46Mp8, q46Mi8), ([qS20, qS2, qS1], q46Mp9, q46Mi9), ([qS20, qS8], q46Mp10, q46Mi10)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46A : DagMovesOK q46M q46G 256 q46Mv := dagMovesOfCheck (by decide +kernel)
def q46NB : Nat → List Bound := dagNodeBounds q46C.toArray 0xbe985f486fa417d20be905f482fa417d20be905f482fa417d11be885f442fa217d01be805f3c6f9c37cc2be605f2c6f9437ca0be505f282f9417ca0be505f20af8a77c41be025efc6f7e17bf0bdf0def82f7c17be0bdf05ef82f7c17be0bde8def06f7817bb1bdd0dee82f7237b81bdb8ded86f6a37b32bd90dec0af6017af1bd695eacaf5257a81bd38de986f4677a12bd00de7c6f3a579b2bcd85e6c2f36179b0bcd85e686f34179a0bcc8de606f3017980bcb8de586f2a37932bc90de446f2037900bc805e3c6f1c378d1bc595e24af1037862bc215e0c6f02577f2bbf0ddf0aef457791bbc0dddc6eec37760bba8ddd06ee637730bb81ddbc6ed8776a2bb415d94eec837640bb115d882ec417611bb00dd7c6ebe175f0baf85d786eba375c1bad15d60aeae37552baa0dd4c6ea437502ba78dd386e96774a1ba415d18ae8a37432ba095cf8ee78573a2b9c8dcd8ee6857340b998dccc2e6437320b9905cc46e6037300b978dcb86e5a372a3b9415c9c6e4c37242b9205c8c6e4437220b908dc806e3e371f0b8f0dc782e38571c0b8e05c702e36371b0b8d0dc646e3037171b8b0dc546e2837122b888dc442e20370f1b870dc382e18570a2b8505c246e1037053b820dc102e0637012b7f95bf4adf656f74b792dbc0ade016ee2b759dba86dd236e72b730db8cedbe96dd2b6e85b706db816dc0b6d15b60adaa76d32b6985b3d2d9c36cb3b650db246d9036c62b60adb006d8016c00b6005b002d7e36bd2b5e0daec6d7256b81b5b8dad86d6c16b51b5a0dabd6d5e16ae1b568daacad5616ab0b550daa0ad5016a71b530da982d4a36a41b518da84ad4216a10b500da6d6d3616983b4b8da586d2a36932b4985a486d2236910b480da38ad1c168e0b4705a30ad1276881b429da106d0636812b3f959f4acf0b6762b3a159c8ace0566e2b36159ac6cd256681b3315990acc2765d4b2ca59642cac76560b2a15944eca216501b269d928ec8e76452b211d8f1ac7456382b1b158ccec60762a6b1415898ac4856213b100d86d6c3256172b0b0d850ac2636112b071d8382c1a360c1b049d818ec02b5fc5afc9d7d52bded5ec3af3ad7986bc675de5aed9d760ebaa75d32ae8957352b9655c74ae2957016b7c55bc2add156d56b6655b03ad78d6bc2b5a55ab2ad50d6a0ab4e35a52ad1956886b42359f2acf0d6746b38359a2acc8d658eb2a35914ac795634ab1655892ac395614ab0835831ac10d6082b0235801abf8d5f86afc157c2abc9d5d52ae4756e4ab6155a8aad055653ab11d57ceaba555b2aac1d554eaa655503aa715530aa9455464aa215508aa80553e2a9d9d4dd2a6875322a988d4bcaa5a552c1a951549cea4c35215a8ea5468ea2ab5132a8895438ea12b5054a802d3f129eeb4f34a77a53a969ce74e43a711537569b474d82a6b1534ce9a254d01a6715330a99454c73a629530ca97e94bb4a5c1d2d4e96294b01a569d2aca95434a91a540d29c694c34a42a5115284693a949b2a4c1d254e92834931a481d238a918548a2a43252092900547d3a3d1d1d928e4946f3a361d1a8a8ce74634a301d17128b454582a2b1515468a654503a27151292888d4404a1e9d0e8e86c94333a181d0b4e850b4262a1215084e83e541a5a0c15054e82a14141a0915039281494082a038d00d27fe93fb49fc1cfd4e7e293ed49f42cf9c67cc33e519f20cf8c67c253df29ef0cf7467b293d639e99cf44a79a93cb29e50cf24679033c449e114ef9277673b839da9ced0676633b219d88ceb5275653aa19d2ace816738939849c9ace40e718938669c124df1a6f2737549b8a4da9e6cab35f69ae1cd64e6ac735429a98cd4866a0534f19a694d2ca692534639a19cd04a67a933a399b24cc5665c732b399494c9ca6487322299014c74e6365318398a9cc4ca620730e298524c20a6089302297f24bf465f292f54977b4bb865da32ed097594ba4a5cc72e519711cb80a5bc52dd196d94b64a5ac72d3396894b38e59852ca296414b18a58a32c419609caf8e57492b649599cac0e55a72ac19549ca98e544929f394d2ca5ce52692912946a4a252508b280493e9c9e524ee52743938249b8a4d492673931a4984a4be525d292d94960e4a892513926a492ca48e9244392114900a47a723b291c948e0646c523429189c8c0645a722a3912ac888e43e721c390d1485ce4269211290794834a4165208390314814640832022900147f123f091f448f8247b4e3d0b1e628f0ac77ca3bc31dd18ee0c768a3b051d628e92473ce39691c928e31c710a38451c118e00c6f8a37851ba28dc8c6d8e36671b038d7146b4635471a738d1a4680e33a719858cb14650a324519028c69c62ca314318918c394614a304718118c00c5fc62fa517c18bd8c5e0e2ea717328b81c5b4e2d6516838b31458ce2c2515f28ae9457062b2715818ab1454ce2a2514d48a60c528a290514628a214508a280513c489d144d56260b12e28968c4aca2543128289224488a240511f188e9446ca23251172889a44486222311108880c438a216710748829440ca2025100187f8c3f861fa30fc187c9c3d8e1e850f318781c3b4e1d650e748721c388a1bc90db386c1c354e1a0b0ce28652431ce18690bf485d2c2d92162b0ac58549c289e138d09758492c22a210e70870841a41f5a0f47078283a241c120d6b06748312c17920b49057382a1c1412096b04a182324101a07890384819340b92052b028181224075e02cf013380894038e016700928022bffd5ff86ff937fb1bfd81fea2ff237f6abfac9fccafe247eeabf68dfa8cfd137e71bf309f962fca17e48bf115f7aefb767d9a3ec0df5c4fad17d593ea85f540faa07d413e94df464fa037cf13e709f308f9537c91be3cdf186f8937c393e10df044f8027bf13df45ef46f7557b82bdb89ed66f6927b40bd989ec84f5e67ae13d5d5ea86f5047a78bd385e984f4937a40bd189e884f41379ea3cf05e726f38179b8bcdc1e6a4f33279983cc49e5c6f2d179683cb05e580f2b179583ca49e4a8f24179113c719e2ccf1247879bc30de108f0267808bbf8ddfa2efc177d13be45df02ef6277a13bc89de22eee377613bac5dd42eea077413b94ddc82ee4077113b719db08ed4476823b311d8ccec3375fa3af0dd726eb277579bab0dd526ea637519ba795d366e95674993a3d1d186e8937431ba0cdcfcae78673a9b9c15cd4ce64672f339691caaae4f6725a39195c866e40371e238e11c62ee2c5713338855c3a8e1677099b840dc14ce0376ffa37e1dbe4cdee46f433794dbc0adda66ea33735db8cedbf76dda36d59b5b0dab26d32b6909b444d9e46cd9b6559b20ad8b56c4936151b00ad7d36bd1b5d19ae26d6e36b59b5a49acc6d6426b1135809abc4d5c26ad135591aa66d4d66a51b5209a8a6d41469ea34e51a6e4d334696b349d9a42cd1f268e1b4611a2c4d124687234219a088cff567da33d599e46cef3674b339519c46cdd566b3b33dd9968cc476609b2f159744cb8265b132d099608cad36551b29cd944ac9e464bbb245991e4c8d26442b20998f8cc775639a31bd18d4ac673630b317518b28c5456289b138d8948c464622130fd587a4c39461b1b0ccd85e8c278610b306d982e8c143607ab0259806cbfd65fbb2fc1d7d4cbe555eec2f6517aa8bd235e79af29578aabc055ddaaee0d76a6baf65d5a2ea49748aba045ce22e611726ab8e55c59ae20d7088b7e65bd9addd16e0eb6c45b422d9116c08b5c45ad12d6096a2eb4c55a332d019676ab3745992acb5564ceb1f758da2c559620ab097581b2bf1d5e72aee5574aab8d95bcaad86569aab2e158e8ac4355faaae59566caad65533aa819534ca964548aaa261504ea7c653baa9c594de4a6c35351299cd4c0ea5a652aaa9451496ca465520328ed54706a326516aa8a51446ca1d650b3a84cd4224a0c5502427f5d3f0a9ef94f4b2789d3b509d464e6ba7251386c9bf44dd2a6d5535ec9ab44d2b2688d33c899b34cc1a654d322898f24c5a261d1308697f54bd2a5d552e0a96e24b4aa58d92c2495d44ad1a55552a0a94c44a3325109284493e449d224dcd26689312497924a9524c8922448f2246192288910448532419120a2900547e223e4d1ec68f24477223a911caa8e234701236d51ae88d16466a231d9184a8bf345da22dd1162c8ae3454aa28d913ac8985448ba231510cc882443e321d990dd086864313217550b288554428a2126108a883e741caa0c9d056e8274411a207d1034a81644092202dd00e8805240119ff18ff267f273f721f9dcfc687df43ed29f5ccfa687cd63e519f1ccf8687bf43dda1ee0cf6a67b143d539e918f40879b53cba1e50cf22678c53c421e14cf00a77d33bc29dcd4ede876a53b2a9d7d8eb8675933ab19d508e9ea74873a221cf98e766737439a91cc50e5a872a3392a9c814e36a71a138d01c590e1ee708738131bf54df466f64377b9ba58dc4e6de436ca9b49cd9aa6c4935eb9ad9cd62a6ad435339a854d34e696434921a264d01267a6339419aa0ccc865ca32b319454c9c66495321b18fd0c7866366318318a5cc48a61f530bc18458c1a86085301317f18be905ed72f429794cbc0a5dd32ec29754cba285cd42e3b17094b7aa5bb22dc196c98b5c85a862d1316790b38459932ca296410b14c58642c1995f94af4857822b9315b90ad2a56632b0315698aae655162a5b1520ca84c53e429d994e0ca6885304294b9489ca36e5165288314298a0aa501427ea13d9c9e664ef4275a13a0c9c6a4de526d21355499b04c4925e412d2095ae4a5824ec1259c91d04886240411da88db2464922f3116188a884504225a9120c884c43d521ca10d5085ce42b3212b1085083a8419420b1904cc81e840c320499018c80483ff31fcb0fd507e643ed61f518f9907bee3db41eba0f50c79723c561dec0ed2475cc3aa41d050e65c723038a71c2a8dfd86f0e37261b630d95c6c0a35971a9b0d35868ce33d919b38cbdc652c323618dc0c558620a3097181b0bf585eec2f25175b8b9585bb02d6716740b1dc582c2ba7159b8ab5854ec2a1614db0a51c5190284813f309ddc4dd2266812f4096544a6c24d61242890d447ca238611a208b984548224610f3085dc420e2097101387edc3e521eb70f1c076a43a501c990e0c06de8362c1ac50d2b867d8332c19180c4c05fe82ef017070b44058202b1014f90a438509827321327095b8491c23541137087a0421c1ff20f78079a03b581cb00dab06aa8332418ae0c0505d302ca015aa0a6704fb825e0120e0897041b01ea40e5006c6032b817d80b0e051702628115c07b003850184009e4042c01a700a30035c00ce0006 0x400802010430c51433031431800c47020811000000030410c10400430430410402000400410000400400000410000410000410400400410400010400400410400010000000000020400020010800010420000c10410431c00c10c10450410001c02492800c900100104304004504300104e0430010010410000001c500100104000100004104114000000300004000104104000114000000134134304004134304d0800413450800011401c30430470410050450c004134d1410800cd04d14200d0473870471c70c12850c00430430470c11c30c704748e2810070ce04100104104105204148e08004e1c108104004104148104010200108100100100200100b1840802800400400403c03c10420410010010c00452400490405820070c13470411020040800810000820402c61010800020800013c005c5800850c100c4c10010c110004114308019600304210310518d0c410a0860cd0c43021460031821001433041460c40850c01850c628b10018a18030608300c8045d728c10a00400d11730200f00b1840020cb1840805800013c084b00a0400403c10400c40010c100f0420410440010410c104400104d14100100f04004004304304004004100400174004d1400421400850010510c001178005600144004005101e0c17800400480010010407817910010010010010408c00481010040010c10410000400c11000413440850040030430401020c10010000410802021400421400420c100c0810c004318c00118c0170810083000810810020400013011820020400010013c314d04504500100100904004004328004a3c004a0011430050c00410e10610000000000010010050032450c150d0c004000314100200100184900114300100114004200308078114300108005e04000108100a00704a1c138a00100104004000911b00100109100118214300108101118058d0010861c008004200128005e74200100100108004005e74108000108004f1000880400850010010021480070810010880070800870061c20011c200804708000000969101a00024014225b00358300a0000833cf00024920a0031891d600920a0040011000410000421400400400432c200b0850013020400021892010c200c0800801893071830803000813080460801010c40010c21400d11c21460031821400d10051822450034470471400800000c924304d00304110334304e3400440c11030011030013440c00433830400c904e0c10c10c13c304304d0c10440c904d1030c10040430c17400c124104438300e3400cd10224e3440400c10450401450010450010010c10c30470450c11400490452410010c10c12410410030430451c50011460480472450491412011410030451c50401c124a1400431412081c00410c00472450012452802011400c11412431400430450031400491401400c11400c50012400490470c12461480c60011490450012452452460471401c91401400412412400c01c01c02490c06c700914a0010c00db2802470030090c06ca18024004400004004900100104110e1431080403840401400431811033810154c00c10433870c004004104148014000748f0011400400431c01c71400070070001c01c01401cd1c01c004004500118504014004f1412450010051913c51890010068c04411400c500001100004500104c0510410400450441c11c50031400411c10071c11400450050050070401c01c328300700e1cf0412070010017010c104048f0400404883c100e1c20403c000200148048f0012803c100004100100a00e1c204104048148004334004034d00034000104104908108004000534010d0030470460c13433430c034100135510d14004d1c20400c114300114004200304200d0423450401430011000c134700118304d0c704308d1000850c11800850c100d0800c11813440850c00030470090421432810070c10c11c300114300114328004014304a1430011430011433411013430013470c41430401811430010850c60401430010803410cd1411001490011d50c200054a00d1833411020150833440403870411c004748e1c31d23873c10830401c30470031c30473c204008d1010031c52830061400c72850c00450c74452830064430450c11490110450c21804471430021911430801911c30471490800510110c10c11c30510c70470c11430470431c50c70c11c31c11430450c71490c73472801c02411821430060c11002801c004004160104748e18a04004748628100704048a0403c73471ca04708038148e0d238f04224108104004004a00708104149205220704100148e18108048610108048200128004e1c148e1c348e1c22813c10020810020823c000100109c28000105248148204104509931400150005618200744758065400111500240124088009004200101004b18440200108004204002204200108101000a08108101238704200205008005100145605100140005b1490014004c80811400472450011052560014c841600148404e0800830072c70810041430801830870432cd1c11c00421c11075812070814140461020070463004471823004040800500800500811842c00810010020850c100c04414308c00b08100610214304014318200c2c10801050c20060840c518408334b0861003060c40805cc0c21840061050c200c1431842c200608030a2e05cc0205cc2c61020011541100010010011d60014000441c50c004414900110214300004700a04518028128004a0011050ca00110a0403c13c004f0403c10015810010c13c10062c20c50431511c60850c164d0014800523c00520800447410000447400523441400554c408004b3440850010040800872010400802012024813870d008148a00110a0c101208004e1011c201208108e04d1021410040010c30401020c100d1050d400110b20d1400480c004e2c42870011941586430010400011c92446c90010c00420400c004215d00164900134b2004c204b3442870400400424430011821430010850cc0010830110400894460c00542560010c005108318c00c18101708004830008108004a00174200120040100130218100005d08004040108004114300b20d10214101710204c00d10214b0040c10030401020c10010c60840010831840063052020013080860061410c23000422063005c130201720604430200128314714301900114004810300101c3c30541030011140403c300124004a0850c100a20004004214300150900158800120a00110f2800440c12800ca0407011430010182820430c004029c05984f2830013d90010082810c084100f8411430011c00040801581012400461090041850c22c70031490c41805050c00420c40404c30860042424c60401064c80010850c00440800de0541490014cc21008004e40b2870446021430403071024c818100b28604030708100614308c0071823005403061c231008004c4c84060010860801cf3871c220600e1000470813881c200e1021c100408834504018e1c21001811c200818200738700204e2060441c200638508810004214600808420600718520200025a18008068624668c14408968828600344758025a20a0002850842442810030403c210964100a0c600918400214320a18300828024818010225710204c00b3440850401020020040430026880433060804470c608c01730008169730804610200b0831840041802c31422010cb14218020308418020614c0c20000840c20011060c11062420031460051822511460802460c01111c214018100208500334904e0c938d24218424304e0440c310238e0033800840dc10004334608424e0461030c100d1010c20011060c305d0010c324104d18424e1811030021030400861032412413800c10040432030493c40c304904e3411033c404904610918408904320438208438938d00318e3440891430011181400431850010c11470051400c11c50011400c16450090470014c10181010c11872463000850c50462022071810045060431490400472450012450060812052411431890450011872460421400c50060483051801020c11462093450c70010050491ca1400432874c02012071052800431c420f0401472880011050403c01430401412451c00c45401462812450402550131820481411882481c43c11804c00441822050072450012460c700c0801436460032860091c50402840ca18024004e1005530840481840ce1c31811001811005533870030523c10011850010020c70401c50070c50c12801c50070070c13401c70050c71400c614000518f1462441c504a00344f0051891430064430051871400c20111400510c01460460050461cf1810070811c500118714a0070455421c72801433843c70533881cf0532010481dc0010404883c100e1c610204020f0403881c00818820123c100f04a00804e1c20410921433400440400cd54b10d0001c10801050980c10073430441803061430801c40460c13431430011c20cd1010050830460132101800421430010800cd04d1431811005052400470450cd10b1800450c61020041420c11801c50c004524004a10508304020528004b1050ca0401430011430011d514334110b0061492842d50401431011805484c01840422c41c50c254054a34054614334b10108048e3c70400400c21c80470850c01c508f0401c50c01ca04704b1070801c11021801cd10b0860061401c314a0c01842c70450c201114a0c01911431870850c01c50030911050c20064442c50c200644714308018b1021801800850c20111430511850c73031c30811c11431c50ca0070450c10872873460000472801cb1021801800871c31811001c110b1801ca0016011c005218a04018a0404c81c008128d1c018201238f0400493423c14d020008118708120708149c0014861010802c61010800020523870420012c610200108004610b0024000810800410921061541006c151f1901010990963140011191940015842c65801d000608c65458200111f40205b10005f40204b1847d008108005008004040205b00118240005108c04040200110524005320700c40204444714304c0801071490423001132070024011050c60801d13041c21430050c418008704b5531c22010505cc1821000501823002d081730204081740c2c61010801841c50c108c0111071431823001840c22c030610b0801010146c400164601004a00110214300164450004240004a4000441d320200100a0461012c029828004428005828004b00150005410a04b00110a04100f50a3c100a05864394004a0180430643c07030580011820c544b10714300b1806440c004300174b34408520005b1192400445cc0080900442122d54c200124400220100220148e40b1871022011122004020576880c608401420608404018311401808310100c08818110008910604018520c08030020640204308c0404460c508c01418908c00021018231720c0024015cc20010605008620510b0800481822c40141840c20063081020021482842c10092c428100420200120218428300218420a00a20010204610f2ca01828b0012826032c100b0193ca0421436042c10132021842c014428918b0402061430840051880840004c12061024c610030808710620200118408020630420200614408020668014210968818a10100368c20600210908610028320518008425a2010cb18210068c2060c210020518b0c21000401020c51800840dc00f1010cd1840892841812410021033860c40880021030c61010880021030ca1020480d51840883c01581010cd1460011c900510a1812461cc0801430074c10862081cc1460040833071881020074c004408620c2071460040834ca1c40020485474c004408620c1c51800840d54ce1c10c62021011850801cc1c01431c41850020c50010861d338f20704e1c00461022050c26042c10073050cd10b0860042c524a18100c1431840804c80404041820450c610b0804c828010b08155320100b1060811431820071842c708030b1071850c20050c62c40801430400861d010b0071824c840710b00118240418b00108610051b10608b0015cc51f4011840845995060803022c40007d018230b81731f40204081731f1842d00421804023044c81c640008c40c1842c200b18408008610a2c018a0042c24012c610a0182c610004a60a18210b00f1845002c12820c61182c09881842c200918b0840202002c611004268850610308050610808018c2004040861082c200828610008b4c81802c40861020086881840020da2031842c20060040884cc1c60040883132060042d008610b09400c7d018b10240b1840802c218440a00818400b4027d02c6102 17 4 6
def q46Ck := dagCheckNodeV4 q46M q46G q46NB 1796 q46St q46Mv q46L q46S q46T
def q46RA (token : Nat) : Bool :=
  let s := rootState q46N 12 token
  !dagAllowedRootBin q46M q46E s.2.1 || dagLocalBin q46M q46G (dagKnownClosesBin q46G q46C) s ||
  dagRefBin q46M 1796 q46St q46Mv (fun p tok => dagFindLink (q46L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46RB0 : treeBlock 0 64 q46RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46RB64 : treeBlock 64 64 q46RA = true := by decide +kernel
theorem q46R : dagCheckRootsBin q46M q46G (dagKnownClosesBin q46G q46C) q46E (dagRefBin q46M 1796 q46St q46Mv (fun p tok => dagFindLink (q46L p) tok) 0) q46N 12 = true := (@treeBlock_merge 0 64 64 q46RA q46RB0 q46RB64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B0 : treeBlock 0 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B16 : treeBlock 16 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B32 : treeBlock 32 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B48 : treeBlock 48 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B64 : treeBlock 64 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B80 : treeBlock 80 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B96 : treeBlock 96 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B112 : treeBlock 112 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B128 : treeBlock 128 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B144 : treeBlock 144 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B160 : treeBlock 160 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B176 : treeBlock 176 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B192 : treeBlock 192 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B208 : treeBlock 208 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B224 : treeBlock 224 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B240 : treeBlock 240 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B256 : treeBlock 256 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B272 : treeBlock 272 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B288 : treeBlock 288 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B304 : treeBlock 304 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B320 : treeBlock 320 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B336 : treeBlock 336 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B352 : treeBlock 352 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B368 : treeBlock 368 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B384 : treeBlock 384 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B400 : treeBlock 400 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B416 : treeBlock 416 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B432 : treeBlock 432 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B448 : treeBlock 448 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B464 : treeBlock 464 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B480 : treeBlock 480 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B496 : treeBlock 496 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B512 : treeBlock 512 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B528 : treeBlock 528 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B544 : treeBlock 544 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B560 : treeBlock 560 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B576 : treeBlock 576 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B592 : treeBlock 592 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B608 : treeBlock 608 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B624 : treeBlock 624 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B640 : treeBlock 640 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B656 : treeBlock 656 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B672 : treeBlock 672 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B688 : treeBlock 688 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B704 : treeBlock 704 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B720 : treeBlock 720 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B736 : treeBlock 736 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B752 : treeBlock 752 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B768 : treeBlock 768 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B784 : treeBlock 784 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B800 : treeBlock 800 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B816 : treeBlock 816 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B832 : treeBlock 832 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B848 : treeBlock 848 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B864 : treeBlock 864 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B880 : treeBlock 880 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B896 : treeBlock 896 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B912 : treeBlock 912 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B928 : treeBlock 928 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B944 : treeBlock 944 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B960 : treeBlock 960 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B976 : treeBlock 976 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B992 : treeBlock 992 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1008 : treeBlock 1008 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1024 : treeBlock 1024 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1040 : treeBlock 1040 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1056 : treeBlock 1056 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1072 : treeBlock 1072 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1088 : treeBlock 1088 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1104 : treeBlock 1104 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1120 : treeBlock 1120 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1136 : treeBlock 1136 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1152 : treeBlock 1152 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1168 : treeBlock 1168 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1184 : treeBlock 1184 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1200 : treeBlock 1200 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1216 : treeBlock 1216 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1232 : treeBlock 1232 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1248 : treeBlock 1248 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1264 : treeBlock 1264 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1280 : treeBlock 1280 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1296 : treeBlock 1296 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1312 : treeBlock 1312 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1328 : treeBlock 1328 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1344 : treeBlock 1344 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1360 : treeBlock 1360 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1376 : treeBlock 1376 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1392 : treeBlock 1392 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1408 : treeBlock 1408 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1424 : treeBlock 1424 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1440 : treeBlock 1440 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1456 : treeBlock 1456 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1472 : treeBlock 1472 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1488 : treeBlock 1488 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1504 : treeBlock 1504 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1520 : treeBlock 1520 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1536 : treeBlock 1536 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1552 : treeBlock 1552 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1568 : treeBlock 1568 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1584 : treeBlock 1584 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1600 : treeBlock 1600 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1616 : treeBlock 1616 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1632 : treeBlock 1632 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1648 : treeBlock 1648 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1664 : treeBlock 1664 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1680 : treeBlock 1680 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1696 : treeBlock 1696 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1712 : treeBlock 1712 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1728 : treeBlock 1728 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1744 : treeBlock 1744 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1760 : treeBlock 1760 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1776 : treeBlock 1776 16 q46Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46B1792 : treeBlock 1792 4 q46Ck = true := by decide +kernel
theorem q46Bk : treeBlock 0 1796 q46Ck = true := (@treeBlock_merge 0 912 884 q46Ck (@treeBlock_merge 0 464 448 q46Ck (@treeBlock_merge 0 240 224 q46Ck (@treeBlock_merge 0 128 112 q46Ck (@treeBlock_merge 0 64 64 q46Ck (@treeBlock_merge 0 32 32 q46Ck (@treeBlock_merge 0 16 16 q46Ck q46B0 q46B16) (@treeBlock_merge 32 16 16 q46Ck q46B32 q46B48)) (@treeBlock_merge 64 32 32 q46Ck (@treeBlock_merge 64 16 16 q46Ck q46B64 q46B80) (@treeBlock_merge 96 16 16 q46Ck q46B96 q46B112))) (@treeBlock_merge 128 64 48 q46Ck (@treeBlock_merge 128 32 32 q46Ck (@treeBlock_merge 128 16 16 q46Ck q46B128 q46B144) (@treeBlock_merge 160 16 16 q46Ck q46B160 q46B176)) (@treeBlock_merge 192 32 16 q46Ck (@treeBlock_merge 192 16 16 q46Ck q46B192 q46B208) q46B224))) (@treeBlock_merge 240 112 112 q46Ck (@treeBlock_merge 240 64 48 q46Ck (@treeBlock_merge 240 32 32 q46Ck (@treeBlock_merge 240 16 16 q46Ck q46B240 q46B256) (@treeBlock_merge 272 16 16 q46Ck q46B272 q46B288)) (@treeBlock_merge 304 32 16 q46Ck (@treeBlock_merge 304 16 16 q46Ck q46B304 q46B320) q46B336)) (@treeBlock_merge 352 64 48 q46Ck (@treeBlock_merge 352 32 32 q46Ck (@treeBlock_merge 352 16 16 q46Ck q46B352 q46B368) (@treeBlock_merge 384 16 16 q46Ck q46B384 q46B400)) (@treeBlock_merge 416 32 16 q46Ck (@treeBlock_merge 416 16 16 q46Ck q46B416 q46B432) q46B448)))) (@treeBlock_merge 464 224 224 q46Ck (@treeBlock_merge 464 112 112 q46Ck (@treeBlock_merge 464 64 48 q46Ck (@treeBlock_merge 464 32 32 q46Ck (@treeBlock_merge 464 16 16 q46Ck q46B464 q46B480) (@treeBlock_merge 496 16 16 q46Ck q46B496 q46B512)) (@treeBlock_merge 528 32 16 q46Ck (@treeBlock_merge 528 16 16 q46Ck q46B528 q46B544) q46B560)) (@treeBlock_merge 576 64 48 q46Ck (@treeBlock_merge 576 32 32 q46Ck (@treeBlock_merge 576 16 16 q46Ck q46B576 q46B592) (@treeBlock_merge 608 16 16 q46Ck q46B608 q46B624)) (@treeBlock_merge 640 32 16 q46Ck (@treeBlock_merge 640 16 16 q46Ck q46B640 q46B656) q46B672))) (@treeBlock_merge 688 112 112 q46Ck (@treeBlock_merge 688 64 48 q46Ck (@treeBlock_merge 688 32 32 q46Ck (@treeBlock_merge 688 16 16 q46Ck q46B688 q46B704) (@treeBlock_merge 720 16 16 q46Ck q46B720 q46B736)) (@treeBlock_merge 752 32 16 q46Ck (@treeBlock_merge 752 16 16 q46Ck q46B752 q46B768) q46B784)) (@treeBlock_merge 800 64 48 q46Ck (@treeBlock_merge 800 32 32 q46Ck (@treeBlock_merge 800 16 16 q46Ck q46B800 q46B816) (@treeBlock_merge 832 16 16 q46Ck q46B832 q46B848)) (@treeBlock_merge 864 32 16 q46Ck (@treeBlock_merge 864 16 16 q46Ck q46B864 q46B880) q46B896))))) (@treeBlock_merge 912 448 436 q46Ck (@treeBlock_merge 912 224 224 q46Ck (@treeBlock_merge 912 112 112 q46Ck (@treeBlock_merge 912 64 48 q46Ck (@treeBlock_merge 912 32 32 q46Ck (@treeBlock_merge 912 16 16 q46Ck q46B912 q46B928) (@treeBlock_merge 944 16 16 q46Ck q46B944 q46B960)) (@treeBlock_merge 976 32 16 q46Ck (@treeBlock_merge 976 16 16 q46Ck q46B976 q46B992) q46B1008)) (@treeBlock_merge 1024 64 48 q46Ck (@treeBlock_merge 1024 32 32 q46Ck (@treeBlock_merge 1024 16 16 q46Ck q46B1024 q46B1040) (@treeBlock_merge 1056 16 16 q46Ck q46B1056 q46B1072)) (@treeBlock_merge 1088 32 16 q46Ck (@treeBlock_merge 1088 16 16 q46Ck q46B1088 q46B1104) q46B1120))) (@treeBlock_merge 1136 112 112 q46Ck (@treeBlock_merge 1136 64 48 q46Ck (@treeBlock_merge 1136 32 32 q46Ck (@treeBlock_merge 1136 16 16 q46Ck q46B1136 q46B1152) (@treeBlock_merge 1168 16 16 q46Ck q46B1168 q46B1184)) (@treeBlock_merge 1200 32 16 q46Ck (@treeBlock_merge 1200 16 16 q46Ck q46B1200 q46B1216) q46B1232)) (@treeBlock_merge 1248 64 48 q46Ck (@treeBlock_merge 1248 32 32 q46Ck (@treeBlock_merge 1248 16 16 q46Ck q46B1248 q46B1264) (@treeBlock_merge 1280 16 16 q46Ck q46B1280 q46B1296)) (@treeBlock_merge 1312 32 16 q46Ck (@treeBlock_merge 1312 16 16 q46Ck q46B1312 q46B1328) q46B1344)))) (@treeBlock_merge 1360 224 212 q46Ck (@treeBlock_merge 1360 112 112 q46Ck (@treeBlock_merge 1360 64 48 q46Ck (@treeBlock_merge 1360 32 32 q46Ck (@treeBlock_merge 1360 16 16 q46Ck q46B1360 q46B1376) (@treeBlock_merge 1392 16 16 q46Ck q46B1392 q46B1408)) (@treeBlock_merge 1424 32 16 q46Ck (@treeBlock_merge 1424 16 16 q46Ck q46B1424 q46B1440) q46B1456)) (@treeBlock_merge 1472 64 48 q46Ck (@treeBlock_merge 1472 32 32 q46Ck (@treeBlock_merge 1472 16 16 q46Ck q46B1472 q46B1488) (@treeBlock_merge 1504 16 16 q46Ck q46B1504 q46B1520)) (@treeBlock_merge 1536 32 16 q46Ck (@treeBlock_merge 1536 16 16 q46Ck q46B1536 q46B1552) q46B1568))) (@treeBlock_merge 1584 112 100 q46Ck (@treeBlock_merge 1584 64 48 q46Ck (@treeBlock_merge 1584 32 32 q46Ck (@treeBlock_merge 1584 16 16 q46Ck q46B1584 q46B1600) (@treeBlock_merge 1616 16 16 q46Ck q46B1616 q46B1632)) (@treeBlock_merge 1648 32 16 q46Ck (@treeBlock_merge 1648 16 16 q46Ck q46B1648 q46B1664) q46B1680)) (@treeBlock_merge 1696 64 36 q46Ck (@treeBlock_merge 1696 32 32 q46Ck (@treeBlock_merge 1696 16 16 q46Ck q46B1696 q46B1712) (@treeBlock_merge 1728 16 16 q46Ck q46B1728 q46B1744)) (@treeBlock_merge 1760 32 4 q46Ck (@treeBlock_merge 1760 16 16 q46Ck q46B1760 q46B1776) q46B1792))))))
theorem q46K : KnownBin q46C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q34Bin) q9Bin) q7Bin) q6Bin) q8Bin) q2Bin) q33Bin) q44Bin) q19Bin) q20Bin) q4Bin) q24Bin) q32Bin) q23Bin) q25Bin) q31Bin) q5Bin) q29Bin) q22Bin) q28Bin) q17Bin) q18Bin) q40Bin) q0Bin) q16Bin) q13Bin) q30Bin) q41Bin) q21Bin) q11Bin) q27Bin) q15Bin) q43Bin) q12Bin) q42Bin) q1Bin) q35Bin) q14Bin) q26Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46Bin : BinLower q46M q46W q46G 13 := by
  apply lowerDagV4 _ _ _ _ q46A _ _ _ q46K _ (fun _ b hb => dagNodeBounds_mem b hb) q46R q46Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q46C.all (fun b => q46M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q47M : Word := 0xffffffffffffffff0000000000000000ffffffffffffffff
abbrev q47G : Word := qGoal &&& q47M
abbrev q47W : List Word := projectDAGStock q47M qBase [0, 1, 2, 3, 4, 5, 7]
def q47F : Bound := (q47M, q47W, 13, q47G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q47Bin : BinLower q47M q47W q47G 13 := dagShiftLowerBin (width := 256) [qS18] q46Bin (by decide +kernel)
def q48M : Word := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
abbrev q48G : Word := qGoal &&& q48M
abbrev q48W : List Word := projectDAGStock q48M qBase [0, 1, 2, 3, 4, 6, 7]
def q48F : Bound := (q48M, q48W, 13, q48G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q48Bin : BinLower q48M q48W q48G 13 := dagShiftLowerBin (width := 256) [qS3, qS15, qS6, qS21] q46Bin (by decide +kernel)
def q49M : Word := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
abbrev q49G : Word := qGoal &&& q49M
abbrev q49W : List Word := projectDAGStock q49M qBase [0, 1, 2, 3, 5, 6, 7]
def q49F : Bound := (q49M, q49W, 13, q49G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q49Bin : BinLower q49M q49W q49G 13 := dagShiftLowerBin (width := 256) [qS3, qS15, qS6, qS21, qS18] q46Bin (by decide +kernel)
def q50M : Word := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
abbrev q50G : Word := qGoal &&& q50M
abbrev q50W : List Word := projectDAGStock q50M qBase [0, 1, 2, 4, 5, 6, 7]
def q50F : Bound := (q50M, q50W, 13, q50G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50Bin : BinLower q50M q50W q50G 13 := dagShiftLowerBin (width := 256) [qS9, qS15, qS2, qS6, qS21, qS18] q46Bin (by decide +kernel)
def q51M : Word := 0x5555555555555555555555555555555555555555555555555555555555555555
abbrev q51G : Word := qGoal &&& q51M
abbrev q51W : List Word := projectDAGStock q51M qBase [1, 2, 3, 4, 5, 6, 7]
def q51F : Bound := (q51M, q51W, 13, q51G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q51Bin : BinLower q51M q51W q51G 13 := dagShiftLowerBin (width := 256) [qS20, qS18] q46Bin (by decide +kernel)
def q52M : Word := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev q52G : Word := qGoal &&& q52M
abbrev q52W : List Word := projectDAGStock q52M qBase [0, 1, 2, 3, 4, 5, 6, 7]
def q52E := unpackWitnesses q52W [67202, 281636, 593026, 857218, 1123458, 1393794, 1672322, 1934402]
abbrev q52N : List Word := normStock q52M q52W
def q52C : List Bound := [q45F, q46F, q47F, q48F, q49F, q50F, q51F]
def q52S : DagSample := (0x301c0c050181c180e018141009030380c0a080442012030580c12080601018100844022030980c22100a01028100c0203020104064301904804402110104820120840a08140805021048406020180842202015008104028068301a04020540210088400824108840221040a0084420904024104120088440a040281042200a0402414030080c0, 60)
def q52L : DagLinkList := dagExtractLinks 0x9 0xff 2 1 8 1 1
def q52D : Forest := fun i => decodeNode 1 9 0x1fe i
def q52T := dagTraceTagsBin q52M 60 (dagTagBases q52N 0x137dfc7ff2377734c8e3efb6cfeeef05df7f9ff78ffffe8f3cfe3fdf0fffff03f3fc7fff0fffffc03ff8ffff0ffffffc049fffff8fffffffffa49994 0xd7fffe7ffe3777314cf3e7b6e7eeef2ccf3fdff7effffebfbefeffdfbfffff37fbfdffffbfffffcd7ffbffffbffffffdb24fffffefffffffffbdcccd 60) 14 q52D
def q52St := dagTraceBin q52M q52N 14 q52D
def q52Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q52A : DagMovesOK q52M q52G 256 q52Mv := dagMovesOfCheck (by decide +kernel)
def q52NB : Nat → List Bound := dagNodeBounds q52C.toArray 0x7 0x1ac688 6 3 3
def q52Ck := dagCheckNodeV4 q52M q52G q52NB 1 q52St q52Mv q52L q52S q52T
def q52RA (token : Nat) : Bool :=
  let s := rootState q52N 14 token
  !dagAllowedRootBin q52M q52E s.2.1 || dagLocalBin q52M q52G (dagKnownClosesBin q52G q52C) s ||
  dagRefBin q52M 1 q52St q52Mv (fun p tok => dagFindLink (q52L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q52RB0 : treeBlock 0 64 q52RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q52RB64 : treeBlock 64 64 q52RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q52RB128 : treeBlock 128 64 q52RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q52RB192 : treeBlock 192 64 q52RA = true := by decide +kernel
theorem q52R : dagCheckRootsBin q52M q52G (dagKnownClosesBin q52G q52C) q52E (dagRefBin q52M 1 q52St q52Mv (fun p tok => dagFindLink (q52L p) tok) 0) q52N 14 = true := (@treeBlock_merge 0 128 128 q52RA (@treeBlock_merge 0 64 64 q52RA q52RB0 q52RB64) (@treeBlock_merge 128 64 64 q52RA q52RB128 q52RB192))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q52B0 : treeBlock 0 1 q52Ck = true := by decide +kernel
theorem q52Bk : treeBlock 0 1 q52Ck = true := q52B0
theorem q52K : KnownBin q52C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q51Bin) q50Bin) q49Bin) q48Bin) q47Bin) q46Bin) q45Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q52Bin : BinLower q52M q52W q52G 15 := by
  apply lowerDagV4 _ _ _ _ q52A _ _ _ q52K _ (fun _ b hb => dagNodeBounds_mem b hb) q52R q52Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q52C.all (fun b => q52M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
theorem binLowerEq {m m2 : Word} {s s2 : List Word} {t t2 : Word} {k : Nat}
    (hm : m = m2) (hs : s = s2) (ht : t = t2) (h : BinLower m s t k) : BinLower m2 s2 t2 k := by
  subst hm; subst hs; subst ht; exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootLower : BinLower (fullMask 256) qBase qGoal 15 :=
  binLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) q52Bin

end PEqualNP.Outside.L_meta_57206.Cert

namespace PEqualNP.Outside.L_meta_57206

open PEqualNP.CircuitLowerBounds

def upperGates : List Gate :=
  [⟨.and, [4, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [3, 17]⟩, ⟨.or, [16, 18]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [20, 22]⟩]

def graphList : List Nat := [0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7]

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

end PEqualNP.Outside.L_meta_57206

namespace PEqualNP.Outside.L_meta_57206
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_57206.Contraction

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

end PEqualNP.Outside.L_meta_57206

theorem PEqualNP.Outside.L_meta_57206 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hg _ hu
  apply PEqualNP.Outside.L_meta_57206.finish _ gates o hg hu
  exact PEqualNP.Outside.L_meta_57206.Cert.rootLower
