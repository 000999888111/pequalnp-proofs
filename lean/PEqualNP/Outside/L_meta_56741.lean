import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_56741.Contraction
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

end PEqualNP.Outside.L_meta_56741.Contraction

namespace PEqualNP.Outside.L_meta_56741.Cert
open PEqualNP.Outside.L_meta_56741.Contraction

def qS0 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 0)], [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 8)])
def qS1 : WordMoveStep := ([(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff, 0)], [(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 32)])
def qS2 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0), (0x5555555555555555555555555555555555555555555555555555555555555555, 16)], [])
def qS3 : WordMoveStep := ([(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0), (0x3333333333333333333333333333333333333333333333333333333333333333, 8)], [])
def qS4 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff, 0)], [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 16)])
def qS5 : WordMoveStep := ([(0x5555555555555555555555555555555555555555555555555555555555555555, 1)], [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 1)])
def qS6 : WordMoveStep := ([(0xcc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33, 0), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x3300330033003300330033003300330033003300330033003300330033003300, 6)])
def qS7 : WordMoveStep := ([(0xf00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f, 0), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f00, 4)])
def qS8 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 0)], [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 4)])
def qS9 : WordMoveStep := ([(0xffffffffffffffff0000000000000000ffffffffffffffff, 0)], [(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 64)])
def qS10 : WordMoveStep := ([(0xcccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333, 0), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x3333000033330000333300003333000033330000333300003333000033330000, 14)])
def qS11 : WordMoveStep := ([(0xf0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f, 0), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000, 12)])
def qS12 : WordMoveStep := ([(0xff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff, 0), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff0000, 8)])
def qS13 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4)], [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 4)])
def qS14 : WordMoveStep := ([(0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5, 0), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0x5050505050505050505050505050505050505050505050505050505050505050, 3)])
def qS15 : WordMoveStep := ([(0xaa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55, 0), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0x5500550055005500550055005500550055005500550055005500550055005500, 7)])
def qS16 : WordMoveStep := ([(0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x3030303030303030303030303030303030303030303030303030303030303030, 2)])
def qS17 : WordMoveStep := ([(0x9999999999999999999999999999999999999999999999999999999999999999, 0), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x4444444444444444444444444444444444444444444444444444444444444444, 1)])
def qS18 : WordMoveStep := ([(0xffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff, 0), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffffffff000000000000000000000000ffffffff0000000000000000, 32)])
def qS19 : WordMoveStep := ([(0xffffffff00000000ffffffff0000000000000000ffffffff00000000ffffffff, 0), (0xffffffff00000000ffffffff00000000, 96)], [(0xffffffff00000000ffffffff00000000000000000000000000000000, 96)])
def qS20 : WordMoveStep := ([(0xffffffffffffffff00000000000000000000000000000000ffffffffffffffff, 0), (0xffffffffffffffff0000000000000000, 64)], [(0xffffffffffffffff00000000000000000000000000000000, 64)])
def qS21 : WordMoveStep := ([(0xffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff, 0), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff000000000000ffff000000000000ffff000000000000ffff00000000, 16)])
def qS22 : WordMoveStep := ([(0xffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff, 0), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000000000000000, 48)])
def qS23 : WordMoveStep := ([], [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 8)])
def qS24 : WordMoveStep := ([], [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 4)])
def qS25 : WordMoveStep := ([(0xff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ff, 0), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00000000, 24)])
def qS26 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff, 16)], [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 16)])
def qS27 : WordMoveStep := ([(0xffffffffffffffffffffffffffffffff, 0)], [(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000, 128)])
def qS28 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8)], [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 8)])
def qS29 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff, 0), (0xffff0000ffff0000ffff0000ffff0000, 112)], [(0xffff0000ffff0000ffff0000ffff00000000000000000000000000000000, 112)])
def qS30 : WordMoveStep := ([(0xcccccccc33333333cccccccc33333333cccccccc33333333cccccccc33333333, 0), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0x3333333300000000333333330000000033333333000000003333333300000000, 30)])
def qS31 : WordMoveStep := ([(0xff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff, 0), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff0000000000000000, 56)])
def qS32 : WordMoveStep := ([(0xaaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555, 0), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0x5555000055550000555500005555000055550000555500005555000055550000, 15)])
def qS33 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0), (0x5555555555555555555555555555555555555555555555555555555555555555, 32)], [])
def qS34 : WordMoveStep := ([(0xaaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555, 0), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0x5555555500000000555555550000000055555555000000005555555500000000, 31)])
def qS35 : WordMoveStep := ([(0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f, 0), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f00000000, 28)])
def qS36 : WordMoveStep := ([(0xcccccccccccccccccccccccccccccccc33333333333333333333333333333333, 0), (0xcccccccccccccccccccccccccccccccc, 126)], [(0x3333333333333333333333333333333300000000000000000000000000000000, 126)])
def qS37 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555, 0), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)], [(0x5555555555555555000000000000000055555555555555550000000000000000, 63)])
def qS38 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f, 0), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0000000000000000, 60)])
def qS39 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 0), (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 64)], [])
def qS40 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ff, 0), (0xff00ff00ff00ff00ff00ff00ff00ff00, 120)], [(0xff00ff00ff00ff00ff00ff00ff00ff00000000000000000000000000000000, 120)])
def qS41 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0), (0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff, 64)], [])
def qS42 : WordMoveStep := ([(0xcccccccccccccccc3333333333333333cccccccccccccccc3333333333333333, 0), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0x3333333333333333000000000000000033333333333333330000000000000000, 62)])
def qBase : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def qGoal : Word := 0xffffffffffffffffffffffffffffffeefffffffeffffffeefffffefefefcaa00
def q0M : Word := 0x1040208
abbrev q0G : Word := qGoal &&& q0M
abbrev q0W : List Word := projectDAGStock q0M qBase [0, 1]
def q0E := unpackWitnesses q0W [4632, 271384]
abbrev q0N : List Word := normStock q0M q0W
def q0C : List Bound := []
def q0S : DagSample := (0x184806090c0483009, 4)
def q0L : DagLinkList := dagExtractLinks 0x9 0x3 2 1 2 1 1
def q0D : Forest := fun i => decodeNode 1 3 0x6 i
def q0T := dagTraceTagsBin q0M 4 (dagTagBases q0N 0xa5 0xcc 4) 2 q0D
def q0St := dagTraceBin q0M q0N 2 q0D
def q0Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q0A : DagMovesOK q0M q0G 256 q0Mv := dagMovesOfCheck (by decide +kernel)
def q0NB : Nat → List Bound := dagNodeBounds q0C.toArray 0x0 0x0 2 1 1
def q0Ck := dagCheckNodeFast q0M q0G q0NB 1 q0St q0Mv q0L q0S q0T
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
theorem q0Bf : treeBlock 0 1 q0Ck = true := q0B0
theorem q0Bk : treeBlock 0 1 (dagCheckNodeBin q0M q0G q0NB 1 q0St q0Mv q0L q0S q0T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q0Bf
theorem q0K : KnownBin q0C := (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q0Bin : BinLower q0M q0W q0G 3 := by
  apply lowerDagBin _ _ _ _ q0A _ _ _ q0K _ (fun _ b hb => dagNodeBounds_mem b hb) q0R q0Bk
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
def q1M : Word := 0x10400000208
abbrev q1G : Word := qGoal &&& q1M
abbrev q1W : List Word := projectDAGStock q1M qBase [0, 1]
def q1F : Bound := (q1M, q1W, 3, q1G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1Bin : BinLower q1M q1W q1G 3 := dagShiftLowerBin (width := 256) [qS0, qS1, qS2, qS3] q0Bin (by decide +kernel)
def q2M : Word := 0x1010000020200
abbrev q2G : Word := qGoal &&& q2M
abbrev q2W : List Word := projectDAGStock q2M qBase [0, 3]
def q2F : Bound := (q2M, q2W, 3, q2G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2Bin : BinLower q2M q2W q2G 3 := dagShiftLowerBin (width := 256) [qS4, qS1, qS5, qS6, qS7, qS2, qS3] q0Bin (by decide +kernel)
def q3M : Word := 0x120000000000120000
abbrev q3G : Word := qGoal &&& q3M
abbrev q3W : List Word := projectDAGStock q3M qBase [0, 4]
def q3F : Bound := (q3M, q3W, 3, q3G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3Bin : BinLower q3M q3W q3G 3 := dagShiftLowerBin (width := 256) [qS8, qS9, qS10, qS11, qS12, qS2, qS3] q0Bin (by decide +kernel)
def q4M : Word := 0x1000000020001000000020000
abbrev q4G : Word := qGoal &&& q4M
abbrev q4W : List Word := projectDAGStock q4M qBase [0, 4]
def q4F : Bound := (q4M, q4W, 3, q4G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4Bin : BinLower q4M q4W q4G 3 := dagShiftLowerBin (width := 256) [qS1, qS9, qS10, qS11, qS12, qS2, qS3] q0Bin (by decide +kernel)
def q5M : Word := 0x1100000000001100000
abbrev q5G : Word := qGoal &&& q5M
abbrev q5W : List Word := projectDAGStock q5M qBase [2, 4]
def q5F : Bound := (q5M, q5W, 3, q5G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5Bin : BinLower q5M q5W q5G 3 := dagShiftLowerBin (width := 256) [qS0, qS9, qS13, qS14, qS10, qS12, qS2, qS3] q0Bin (by decide +kernel)
def q6M : Word := 0x1000001000001000001000000
abbrev q6G : Word := qGoal &&& q6M
abbrev q6W : List Word := projectDAGStock q6M qBase [3, 4]
def q6F : Bound := (q6M, q6W, 3, q6G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6Bin : BinLower q6M q6W q6G 3 := dagShiftLowerBin (width := 256) [qS1, qS9, qS15, qS10, qS7, qS12, qS2, qS3] q0Bin (by decide +kernel)
def q7M : Word := 0x5000500050005
abbrev q7G : Word := qGoal &&& q7M
abbrev q7W : List Word := projectDAGStock q7M qBase [1, 4, 5]
def q7F : Bound := (q7M, q7W, 4, q7G)
def q7E := unpackWitnesses q7W [17440, 286752, 548880]
abbrev q7N : List Word := normStock q7M q7W
def q7C : List Bound := []
def q7S : DagSample := (0x80484022010880412100c02030, 6)
def q7L : DagLinkList := dagExtractLinks 0x9 0x7 2 1 3 1 1
def q7D : Forest := fun i => decodeNode 1 4 0xe i
def q7T := dagTraceTagsBin q7M 6 (dagTagBases q7N 0x3624 0x337ad 6) 3 q7D
def q7St := dagTraceBin q7M q7N 3 q7D
def q7Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7A : DagMovesOK q7M q7G 256 q7Mv := dagMovesOfCheck (by decide +kernel)
def q7NB : Nat → List Bound := dagNodeBounds q7C.toArray 0x0 0x0 2 1 1
def q7Ck := dagCheckNodeFast q7M q7G q7NB 1 q7St q7Mv q7L q7S q7T
def q7RA (token : Nat) : Bool :=
  let s := rootState q7N 3 token
  !dagAllowedRootBin q7M q7E s.2.1 || dagLocalBin q7M q7G (dagKnownClosesBin q7G q7C) s ||
  dagRefBin q7M 1 q7St q7Mv (fun p tok => dagFindLink (q7L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7RB0 : treeBlock 0 8 q7RA = true := by decide +kernel
theorem q7R : dagCheckRootsBin q7M q7G (dagKnownClosesBin q7G q7C) q7E (dagRefBin q7M 1 q7St q7Mv (fun p tok => dagFindLink (q7L p) tok) 0) q7N 3 = true := q7RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7B0 : treeBlock 0 1 q7Ck = true := by decide +kernel
theorem q7Bf : treeBlock 0 1 q7Ck = true := q7B0
theorem q7Bk : treeBlock 0 1 (dagCheckNodeBin q7M q7G q7NB 1 q7St q7Mv q7L q7S q7T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q7Bf
theorem q7K : KnownBin q7C := (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7Bin : BinLower q7M q7W q7G 4 := by
  apply lowerDagBin _ _ _ _ q7A _ _ _ q7K _ (fun _ b hb => dagNodeBounds_mem b hb) q7R q7Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q7C.all (fun b => q7M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q8M : Word := 0x11001100110011
abbrev q8G : Word := qGoal &&& q8M
abbrev q8W : List Word := projectDAGStock q8M qBase [2, 4, 5]
def q8F : Bound := (q8M, q8W, 4, q8G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8Bin : BinLower q8M q8W q8G 4 := dagShiftLowerBin (width := 256) [qS16] q7Bin (by decide +kernel)
def q9M : Word := 0x3030000000000000303
abbrev q9G : Word := qGoal &&& q9M
abbrev q9W : List Word := projectDAGStock q9M qBase [0, 3, 6]
def q9F : Bound := (q9M, q9W, 4, q9G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9Bin : BinLower q9M q9W q9G 4 := dagShiftLowerBin (width := 256) [qS17, qS12, qS18] q7Bin (by decide +kernel)
def q10M : Word := 0x500050000000000050005
abbrev q10G : Word := qGoal &&& q10M
abbrev q10W : List Word := projectDAGStock q10M qBase [1, 4, 6]
def q10F : Bound := (q10M, q10W, 4, q10G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10Bin : BinLower q10M q10W q10G 4 := dagShiftLowerBin (width := 256) [qS18] q7Bin (by decide +kernel)
def q11M : Word := 0x30300000000000000000000000000000303
abbrev q11G : Word := qGoal &&& q11M
abbrev q11W : List Word := projectDAGStock q11M qBase [0, 3, 7]
def q11F : Bound := (q11M, q11W, 4, q11G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11Bin : BinLower q11M q11W q11G 4 := dagShiftLowerBin (width := 256) [qS17, qS12, qS19, qS20] q7Bin (by decide +kernel)
def q12M : Word := 0x5000500000000000000000000000000050005
abbrev q12G : Word := qGoal &&& q12M
abbrev q12W : List Word := projectDAGStock q12M qBase [1, 4, 7]
def q12F : Bound := (q12M, q12W, 4, q12G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12Bin : BinLower q12M q12W q12G 4 := dagShiftLowerBin (width := 256) [qS19, qS20] q7Bin (by decide +kernel)
def q13M : Word := 0x30000000300000000000000000000000300000003
abbrev q13G : Word := qGoal &&& q13M
abbrev q13W : List Word := projectDAGStock q13M qBase [0, 5, 7]
def q13F : Bound := (q13M, q13W, 4, q13G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13Bin : BinLower q13M q13W q13G 4 := dagShiftLowerBin (width := 256) [qS17, qS21, qS19, qS20] q7Bin (by decide +kernel)
def q14M : Word := 0x50000000500000000000000000000000500000005
abbrev q14G : Word := qGoal &&& q14M
abbrev q14W : List Word := projectDAGStock q14M qBase [1, 5, 7]
def q14F : Bound := (q14M, q14W, 4, q14G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14Bin : BinLower q14M q14W q14G 4 := dagShiftLowerBin (width := 256) [qS21, qS19, qS20] q7Bin (by decide +kernel)
def q15M : Word := 0x100010001000100000000000000000001000100010001
abbrev q15G : Word := qGoal &&& q15M
abbrev q15W : List Word := projectDAGStock q15M qBase [4, 5, 7]
def q15F : Bound := (q15M, q15W, 4, q15G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15Bin : BinLower q15M q15W q15G 4 := dagShiftLowerBin (width := 256) [qS10, qS11, qS12, qS21, qS19, qS20] q7Bin (by decide +kernel)
def q16M : Word := 0x3000000000000000300000000000000030000000000000003
abbrev q16G : Word := qGoal &&& q16M
abbrev q16W : List Word := projectDAGStock q16M qBase [0, 6, 7]
def q16F : Bound := (q16M, q16W, 4, q16G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16Bin : BinLower q16M q16W q16G 4 := dagShiftLowerBin (width := 256) [qS17, qS22, qS19] q7Bin (by decide +kernel)
def q17M : Word := 0x10001000000000001000100000000000100010000000000010001
abbrev q17G : Word := qGoal &&& q17M
abbrev q17W : List Word := projectDAGStock q17M qBase [4, 6, 7]
def q17F : Bound := (q17M, q17W, 4, q17G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17Bin : BinLower q17M q17W q17G 4 := dagShiftLowerBin (width := 256) [qS10, qS11, qS12, qS22, qS19] q7Bin (by decide +kernel)
def q18M : Word := 0x500050005000500
abbrev q18G : Word := qGoal &&& q18M
abbrev q18W : List Word := projectDAGStock q18M qBase [1, 4, 5]
def q18F : Bound := (q18M, q18W, 4, q18G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18Bin : BinLower q18M q18W q18G 4 := dagShiftLowerBin (width := 256) [qS23] q7Bin (by decide +kernel)
def q19M : Word := 0x1100110011001100
abbrev q19G : Word := qGoal &&& q19M
abbrev q19W : List Word := projectDAGStock q19M qBase [2, 4, 5]
def q19F : Bound := (q19M, q19W, 4, q19G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19Bin : BinLower q19M q19W q19G 4 := dagShiftLowerBin (width := 256) [qS23, qS16] q7Bin (by decide +kernel)
def q20M : Word := 0x303000000000000000000000000000003030
abbrev q20G : Word := qGoal &&& q20M
abbrev q20W : List Word := projectDAGStock q20M qBase [0, 3, 7]
def q20F : Bound := (q20M, q20W, 4, q20G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20Bin : BinLower q20M q20W q20G 4 := dagShiftLowerBin (width := 256) [qS24, qS17, qS12, qS19, qS20] q7Bin (by decide +kernel)
def q21M : Word := 0x30000000000000003000000000000000300000000000000030
abbrev q21G : Word := qGoal &&& q21M
abbrev q21W : List Word := projectDAGStock q21M qBase [0, 6, 7]
def q21F : Bound := (q21M, q21W, 4, q21G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21Bin : BinLower q21M q21W q21G 4 := dagShiftLowerBin (width := 256) [qS24, qS17, qS22, qS19] q7Bin (by decide +kernel)
def q22M : Word := 0x50000000000000005000000000000000500000000000000050
abbrev q22G : Word := qGoal &&& q22M
abbrev q22W : List Word := projectDAGStock q22M qBase [1, 6, 7]
def q22F : Bound := (q22M, q22W, 4, q22G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q22Bin : BinLower q22M q22W q22G 4 := dagShiftLowerBin (width := 256) [qS24, qS22, qS19] q7Bin (by decide +kernel)
def q23M : Word := 0x5000500000000000050005
abbrev q23G : Word := qGoal &&& q23M
abbrev q23W : List Word := projectDAGStock q23M qBase [1, 2, 4]
def q23F : Bound := (q23M, q23W, 4, q23G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23Bin : BinLower q23M q23W q23G 4 := dagShiftLowerBin (width := 256) [qS9, qS7, qS25, qS21] q7Bin (by decide +kernel)
def q24M : Word := 0xc0300000c03
abbrev q24G : Word := qGoal &&& q24M
abbrev q24W : List Word := projectDAGStock q24M qBase [0, 1, 5]
def q24F : Bound := (q24M, q24W, 4, q24G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24Bin : BinLower q24M q24W q24G 4 := dagShiftLowerBin (width := 256) [qS0, qS14, qS16, qS7, qS12] q7Bin (by decide +kernel)
def q25M : Word := 0x300300003003
abbrev q25G : Word := qGoal &&& q25M
abbrev q25W : List Word := projectDAGStock q25M qBase [0, 2, 5]
def q25F : Bound := (q25M, q25W, 4, q25G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25Bin : BinLower q25M q25W q25G 4 := dagShiftLowerBin (width := 256) [qS0, qS17, qS7, qS12] q7Bin (by decide +kernel)
def q26M : Word := 0x50000000500000000500000005
abbrev q26G : Word := qGoal &&& q26M
abbrev q26W : List Word := projectDAGStock q26M qBase [1, 2, 5]
def q26F : Bound := (q26M, q26W, 4, q26G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26Bin : BinLower q26M q26W q26G 4 := dagShiftLowerBin (width := 256) [qS9, qS7, qS12] q7Bin (by decide +kernel)
def q27M : Word := 0x300000303000003
abbrev q27G : Word := qGoal &&& q27M
abbrev q27W : List Word := projectDAGStock q27M qBase [0, 3, 5]
def q27F : Bound := (q27M, q27W, 4, q27G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27Bin : BinLower q27M q27W q27G 4 := dagShiftLowerBin (width := 256) [qS4, qS17, qS12] q7Bin (by decide +kernel)
def q28M : Word := 0x100010001000100001000100010001
abbrev q28G : Word := qGoal &&& q28M
abbrev q28W : List Word := projectDAGStock q28M qBase [2, 4, 5]
def q28F : Bound := (q28M, q28W, 4, q28G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28Bin : BinLower q28M q28W q28G 4 := dagShiftLowerBin (width := 256) [qS9, qS16] q7Bin (by decide +kernel)
def q29M : Word := 0xc030000000000000c03
abbrev q29G : Word := qGoal &&& q29M
abbrev q29W : List Word := projectDAGStock q29M qBase [0, 1, 6]
def q29F : Bound := (q29M, q29W, 4, q29G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29Bin : BinLower q29M q29W q29G 4 := dagShiftLowerBin (width := 256) [qS0, qS14, qS16, qS7, qS12, qS18] q7Bin (by decide +kernel)
def q30M : Word := 0xa000500000000000a0005
abbrev q30G : Word := qGoal &&& q30M
abbrev q30W : List Word := projectDAGStock q30M qBase [0, 1, 6]
def q30F : Bound := (q30M, q30W, 4, q30G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30Bin : BinLower q30M q30W q30G 4 := dagShiftLowerBin (width := 256) [qS4, qS14, qS16, qS7, qS12, qS18] q7Bin (by decide +kernel)
def q31M : Word := 0x2100210000000000210021
abbrev q31G : Word := qGoal &&& q31M
abbrev q31W : List Word := projectDAGStock q31M qBase [0, 4, 6]
def q31F : Bound := (q31M, q31W, 4, q31G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q31Bin : BinLower q31M q31W q31G 4 := dagShiftLowerBin (width := 256) [qS8, qS17, qS18] q7Bin (by decide +kernel)
def q32M : Word := 0x100110010000000010011001
abbrev q32G : Word := qGoal &&& q32M
abbrev q32W : List Word := projectDAGStock q32M qBase [2, 4, 6]
def q32F : Bound := (q32M, q32W, 4, q32G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q32Bin : BinLower q32M q32W q32G 4 := dagShiftLowerBin (width := 256) [qS0, qS16, qS18] q7Bin (by decide +kernel)
def q33M : Word := 0x50000000000000000500000000000000500000000000000005
abbrev q33G : Word := qGoal &&& q33M
abbrev q33W : List Word := projectDAGStock q33M qBase [1, 2, 7]
def q33F : Bound := (q33M, q33W, 4, q33G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q33Bin : BinLower q33M q33W q33G 4 := dagShiftLowerBin (width := 256) [qS9, qS7, qS12, qS19, qS20] q7Bin (by decide +kernel)
def q34M : Word := 0x21002100000000000000000000000000210021
abbrev q34G : Word := qGoal &&& q34M
abbrev q34W : List Word := projectDAGStock q34M qBase [0, 4, 7]
def q34F : Bound := (q34M, q34W, 4, q34G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q34Bin : BinLower q34M q34W q34G 4 := dagShiftLowerBin (width := 256) [qS8, qS17, qS19, qS20] q7Bin (by decide +kernel)
def q35M : Word := 0x1001100100000000000000000000000010011001
abbrev q35G : Word := qGoal &&& q35M
abbrev q35W : List Word := projectDAGStock q35M qBase [2, 4, 7]
def q35F : Bound := (q35M, q35W, 4, q35G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35Bin : BinLower q35M q35W q35G 4 := dagShiftLowerBin (width := 256) [qS0, qS16, qS19, qS20] q7Bin (by decide +kernel)
def q36M : Word := 0x100010000000000001000100000000001000100000000000010001
abbrev q36G : Word := qGoal &&& q36M
abbrev q36W : List Word := projectDAGStock q36M qBase [2, 4, 7]
def q36F : Bound := (q36M, q36W, 4, q36G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q36Bin : BinLower q36M q36W q36G 4 := dagShiftLowerBin (width := 256) [qS9, qS16, qS19, qS20] q7Bin (by decide +kernel)
def q37M : Word := 0x10010000100100000000000000000000100100001001
abbrev q37G : Word := qGoal &&& q37M
abbrev q37W : List Word := projectDAGStock q37M qBase [2, 5, 7]
def q37F : Bound := (q37M, q37W, 4, q37G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q37Bin : BinLower q37M q37W q37G 4 := dagShiftLowerBin (width := 256) [qS0, qS16, qS21, qS19, qS20] q7Bin (by decide +kernel)
def q38M : Word := 0x1000000010000000010000000100000010000000100000000100000001
abbrev q38G : Word := qGoal &&& q38M
abbrev q38W : List Word := projectDAGStock q38M qBase [2, 5, 7]
def q38F : Bound := (q38M, q38W, 4, q38G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q38Bin : BinLower q38M q38W q38G 4 := dagShiftLowerBin (width := 256) [qS9, qS16, qS21, qS19, qS20] q7Bin (by decide +kernel)
def q39M : Word := 0x50005000a000a
abbrev q39G : Word := qGoal &&& q39M
abbrev q39W : List Word := projectDAGStock q39M qBase [0, 1, 4]
def q39F : Bound := (q39M, q39W, 4, q39G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q39Bin : BinLower q39M q39W q39G 4 := dagShiftLowerBin (width := 256) [qS1, qS5, qS14, qS16, qS7, qS25, qS21] q7Bin (by decide +kernel)
def q40M : Word := 0x3030000000003030000
abbrev q40G : Word := qGoal &&& q40M
abbrev q40W : List Word := projectDAGStock q40M qBase [0, 3, 4]
def q40F : Bound := (q40M, q40W, 4, q40G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q40Bin : BinLower q40M q40W q40G 4 := dagShiftLowerBin (width := 256) [qS9, qS26, qS17, qS25, qS21] q7Bin (by decide +kernel)
def q41M : Word := 0x30300000000000000000000000003030000
abbrev q41G : Word := qGoal &&& q41M
abbrev q41W : List Word := projectDAGStock q41M qBase [0, 3, 4]
def q41F : Bound := (q41M, q41W, 4, q41G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41Bin : BinLower q41M q41W q41G 4 := dagShiftLowerBin (width := 256) [qS27, qS26, qS17, qS25, qS21] q7Bin (by decide +kernel)
def q42M : Word := 0x500050000000005000500
abbrev q42G : Word := qGoal &&& q42M
abbrev q42W : List Word := projectDAGStock q42M qBase [1, 3, 4]
def q42F : Bound := (q42M, q42W, 4, q42G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q42Bin : BinLower q42M q42W q42G 4 := dagShiftLowerBin (width := 256) [qS9, qS28, qS25, qS21] q7Bin (by decide +kernel)
def q43M : Word := 0x5000500000000000000000000000005000500
abbrev q43G : Word := qGoal &&& q43M
abbrev q43W : List Word := projectDAGStock q43M qBase [1, 3, 4]
def q43F : Bound := (q43M, q43W, 4, q43G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q43Bin : BinLower q43M q43W q43G 4 := dagShiftLowerBin (width := 256) [qS27, qS28, qS25, qS21] q7Bin (by decide +kernel)
def q44M : Word := 0x11000000110011000000110000
abbrev q44G : Word := qGoal &&& q44M
abbrev q44W : List Word := projectDAGStock q44M qBase [2, 4, 5]
def q44F : Bound := (q44M, q44W, 4, q44G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q44Bin : BinLower q44M q44W q44G 4 := dagShiftLowerBin (width := 256) [qS9, qS16] q7Bin (by decide +kernel)
def q45M : Word := 0x30300000000003030000
abbrev q45G : Word := qGoal &&& q45M
abbrev q45W : List Word := projectDAGStock q45M qBase [0, 2, 3]
def q45F : Bound := (q45M, q45W, 4, q45G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q45Bin : BinLower q45M q45W q45G 4 := dagShiftLowerBin (width := 256) [qS4, qS9, qS17, qS11, qS25] q7Bin (by decide +kernel)
def q46M : Word := 0x11000000110022000000220000
abbrev q46G : Word := qGoal &&& q46M
abbrev q46W : List Word := projectDAGStock q46M qBase [0, 2, 5]
def q46F : Bound := (q46M, q46W, 4, q46G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46Bin : BinLower q46M q46W q46G 4 := dagShiftLowerBin (width := 256) [qS4, qS9, qS17, qS7, qS12] q7Bin (by decide +kernel)
def q47M : Word := 0x11000000111100000011000000
abbrev q47G : Word := qGoal &&& q47M
abbrev q47W : List Word := projectDAGStock q47M qBase [2, 3, 5]
def q47F : Bound := (q47M, q47W, 4, q47G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q47Bin : BinLower q47M q47W q47G 4 := dagShiftLowerBin (width := 256) [qS4, qS9, qS16, qS12] q7Bin (by decide +kernel)
def q48M : Word := 0x303000000000000000003030000
abbrev q48G : Word := qGoal &&& q48M
abbrev q48W : List Word := projectDAGStock q48M qBase [0, 3, 4]
def q48F : Bound := (q48M, q48W, 4, q48G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q48Bin : BinLower q48M q48W q48G 4 := dagShiftLowerBin (width := 256) [qS1, qS9, qS26, qS17, qS25, qS21] q7Bin (by decide +kernel)
def q49M : Word := 0x500050005000500000000000000000005000500050005
abbrev q49G : Word := qGoal &&& q49M
abbrev q49W : List Word := projectDAGStock q49M qBase [1, 4, 5, 7]
def q49F : Bound := (q49M, q49W, 7, q49G)
def q49E := unpackWitnesses q49W [66688, 336000, 606336, 868384]
abbrev q49N : List Word := normStock q49M q49W
def q49C : List Bound := [q12F, q7F, q14F, q15F]
def q49S : DagSample := (0x100884030080c020124020804124024020900120804224028040a0, 12)
def q49L : DagLinkList := dagExtractLinks 0x884420300789e02c01 0x68300a098b2108641924442088648c13910210303e04065060cdca1999423620664408c08098000f 9 4 12 3 4
def q49D : Forest := fun i => decodeNode 3 15 0x10614131a19203e4064804c8078 i
def q49T := dagTraceTagsBin q49M 12 (dagTagBases q49N 0x63388f1f8f44 0xfb3cef3fef5d 12) 6 q49D
def q49St := dagTraceBin q49M q49N 6 q49D
def q49Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 7, 6, 5] 0 i.val)
def q49Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 7, 6, 5] 0 i.val)
def q49Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 5, 4, 6, 7] 0 i.val)
def q49Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 5, 4, 6, 7] 0 i.val)
def q49Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 7, 4, 6, 5] 0 i.val)
def q49Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 5, 7, 6, 4] 0 i.val)
def q49Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 5, 6, 7] 0 i.val)
def q49Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 5, 6, 7] 0 i.val)
def q49Mp4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 7, 6, 5] 0 i.val)
def q49Mi4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 7, 6, 5] 0 i.val)
def q49Mp5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 5, 1, 6, 7] 0 i.val)
def q49Mi5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 3, 1, 4, 6, 7] 0 i.val)
def q49Mp6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 7, 1, 6, 5] 0 i.val)
def q49Mi6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 3, 1, 7, 6, 4] 0 i.val)
def q49Mp7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 3, 7, 1, 6, 4] 0 i.val)
def q49Mi7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 3, 7, 1, 6, 4] 0 i.val)
def q49Mv := dagMoves ([([qS19], q49Mp0, q49Mi0), ([qS21], q49Mp1, q49Mi1), ([qS29, qS19], q49Mp2, q49Mi2), ([qS10], q49Mp3, q49Mi3), ([qS10, qS19], q49Mp4, q49Mi4), ([qS10, qS21], q49Mp5, q49Mi5), ([qS10, qS29, qS19], q49Mp6, q49Mi6), ([qS30, qS29], q49Mp7, q49Mi7)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q49A : DagMovesOK q49M q49G 256 q49Mv := dagMovesOfCheck (by decide +kernel)
def q49NB : Nat → List Bound := dagNodeBounds q49C.toArray 0x16ac4a9105204 0x63e1e1 7 3 2
def q49Ck := dagCheckNodeFast q49M q49G q49NB 7 q49St q49Mv q49L q49S q49T
def q49RA (token : Nat) : Bool :=
  let s := rootState q49N 6 token
  !dagAllowedRootBin q49M q49E s.2.1 || dagLocalBin q49M q49G (dagKnownClosesBin q49G q49C) s ||
  dagRefBin q49M 7 q49St q49Mv (fun p tok => dagFindLink (q49L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q49RB0 : treeBlock 0 16 q49RA = true := by decide +kernel
theorem q49R : dagCheckRootsBin q49M q49G (dagKnownClosesBin q49G q49C) q49E (dagRefBin q49M 7 q49St q49Mv (fun p tok => dagFindLink (q49L p) tok) 0) q49N 6 = true := q49RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q49B0 : treeBlock 0 7 q49Ck = true := by decide +kernel
theorem q49Bf : treeBlock 0 7 q49Ck = true := q49B0
theorem q49Bk : treeBlock 0 7 (dagCheckNodeBin q49M q49G q49NB 7 q49St q49Mv q49L q49S q49T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q49Bf
theorem q49K : KnownBin q49C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q15Bin) q14Bin) q7Bin) q12Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q49Bin : BinLower q49M q49W q49G 7 := by
  apply lowerDagBin _ _ _ _ q49A _ _ _ q49K _ (fun _ b hb => dagNodeBounds_mem b hb) q49R q49Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q49C.all (fun b => q49M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q50M : Word := 0x50505050a0a0a0a
abbrev q50G : Word := qGoal &&& q50M
abbrev q50W : List Word := projectDAGStock q50M qBase [0, 1, 3, 4]
def q50E := unpackWitnesses q50W [24593, 283688, 537105, 815144]
abbrev q50N : List Word := normStock q50M q50W
def q50C : List Bound := [q2F, q39F, q1F]
def q50S : DagSample := (0x8c050190182c502a0182450380886422090884c40220188802090184c5009100c02230, 16)
def q50L : DagLinkList := dagExtractLinks 0x808079717054493a0e01 0x403c4020bc3eb4323c2e342238303430284c2433903f88331821101f0813000f 8 3 11 4 1
def q50D : Forest := fun i => decodeNode 4 15 0x20606070c082614331042207c409880f0 i
def q50T := dagTraceTagsBin q50M 16 (dagTagBases q50N 0xcf1780eb39746b9c 0xd7d7abfbfc7eabb9 16) 5 q50D
def q50St := dagTraceBin q50M q50N 5 q50D
def q50Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 5, 6, 7] 0 i.val)
def q50Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 5, 6, 7] 0 i.val)
def q50Mv := dagMoves ([([qS10], q50Mp0, q50Mi0)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50A : DagMovesOK q50M q50G 256 q50Mv := dagMovesOfCheck (by decide +kernel)
def q50NB : Nat → List Bound := dagNodeBounds q50C.toArray 0x2082081d652343 0x9109 6 2 2
def q50Ck := dagCheckNodeFast q50M q50G q50NB 9 q50St q50Mv q50L q50S q50T
def q50RA (token : Nat) : Bool :=
  let s := rootState q50N 5 token
  !dagAllowedRootBin q50M q50E s.2.1 || dagLocalBin q50M q50G (dagKnownClosesBin q50G q50C) s ||
  dagRefBin q50M 9 q50St q50Mv (fun p tok => dagFindLink (q50L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50RB0 : treeBlock 0 16 q50RA = true := by decide +kernel
theorem q50R : dagCheckRootsBin q50M q50G (dagKnownClosesBin q50G q50C) q50E (dagRefBin q50M 9 q50St q50Mv (fun p tok => dagFindLink (q50L p) tok) 0) q50N 5 = true := q50RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50B0 : treeBlock 0 9 q50Ck = true := by decide +kernel
theorem q50Bf : treeBlock 0 9 q50Ck = true := q50B0
theorem q50Bk : treeBlock 0 9 (dagCheckNodeBin q50M q50G q50NB 9 q50St q50Mv q50L q50S q50T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q50Bf
theorem q50K : KnownBin q50C := (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q1Bin) q39Bin) q2Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50Bin : BinLower q50M q50W q50G 6 := by
  apply lowerDagBin _ _ _ _ q50A _ _ _ q50K _ (fun _ b hb => dagNodeBounds_mem b hb) q50R q50Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q50C.all (fun b => q50M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q51M : Word := 0x303000000000000030300000000000003030000000000000303
abbrev q51G : Word := qGoal &&& q51M
abbrev q51W : List Word := projectDAGStock q51M qBase [0, 3, 6, 7]
def q51F : Bound := (q51M, q51W, 7, q51G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q51Bin : BinLower q51M q51W q51G 7 := dagShiftLowerBin (width := 256) [qS17, qS12, qS18] q49Bin (by decide +kernel)
def q52M : Word := 0x50005000000000005000500000000000500050000000000050005
abbrev q52G : Word := qGoal &&& q52M
abbrev q52W : List Word := projectDAGStock q52M qBase [1, 4, 6, 7]
def q52F : Bound := (q52M, q52W, 7, q52G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q52Bin : BinLower q52M q52W q52G 7 := dagShiftLowerBin (width := 256) [qS18] q49Bin (by decide +kernel)
def q53M : Word := 0x3030000000000000303000000000000030300000000000003030
abbrev q53G : Word := qGoal &&& q53M
abbrev q53W : List Word := projectDAGStock q53M qBase [0, 3, 6, 7]
def q53F : Bound := (q53M, q53W, 7, q53G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q53Bin : BinLower q53M q53W q53G 7 := dagShiftLowerBin (width := 256) [qS24, qS17, qS12, qS18] q49Bin (by decide +kernel)
def q54M : Word := 0x500050005000500005000500050005
abbrev q54G : Word := qGoal &&& q54M
abbrev q54W : List Word := projectDAGStock q54M qBase [1, 2, 4, 5]
def q54F : Bound := (q54M, q54W, 7, q54G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q54Bin : BinLower q54M q54W q54G 7 := dagShiftLowerBin (width := 256) [qS9, qS7, qS31, qS22, qS18, qS20] q49Bin (by decide +kernel)
def q55M : Word := 0x5000500000500050500050000050005
abbrev q55G : Word := qGoal &&& q55M
abbrev q55W : List Word := projectDAGStock q55M qBase [1, 3, 4, 6]
def q55F : Bound := (q55M, q55W, 7, q55G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q55Bin : BinLower q55M q55W q55G 7 := dagShiftLowerBin (width := 256) [qS1, qS25, qS21, qS20] q49Bin (by decide +kernel)
def q56M : Word := 0x500050000000000005000500000000005000500000000000050005
abbrev q56G : Word := qGoal &&& q56M
abbrev q56W : List Word := projectDAGStock q56M qBase [1, 2, 4, 7]
def q56F : Bound := (q56M, q56W, 7, q56G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q56Bin : BinLower q56M q56W q56G 7 := dagShiftLowerBin (width := 256) [qS9, qS7, qS25, qS21] q49Bin (by decide +kernel)
def q57M : Word := 0xc0300000c03000000000000000000000c0300000c03
abbrev q57G : Word := qGoal &&& q57M
abbrev q57W : List Word := projectDAGStock q57M qBase [0, 1, 5, 7]
def q57F : Bound := (q57M, q57W, 7, q57G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q57Bin : BinLower q57M q57W q57G 7 := dagShiftLowerBin (width := 256) [qS0, qS14, qS16, qS7, qS12] q49Bin (by decide +kernel)
def q58M : Word := 0x30030000300300000000000000000000300300003003
abbrev q58G : Word := qGoal &&& q58M
abbrev q58W : List Word := projectDAGStock q58M qBase [0, 2, 5, 7]
def q58F : Bound := (q58M, q58W, 7, q58G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58Bin : BinLower q58M q58W q58G 7 := dagShiftLowerBin (width := 256) [qS0, qS17, qS7, qS12] q49Bin (by decide +kernel)
def q59M : Word := 0x3000000030000000030000000300000030000000300000000300000003
abbrev q59G : Word := qGoal &&& q59M
abbrev q59W : List Word := projectDAGStock q59M qBase [0, 2, 5, 7]
def q59F : Bound := (q59M, q59W, 7, q59G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q59Bin : BinLower q59M q59W q59G 7 := dagShiftLowerBin (width := 256) [qS9, qS17, qS7, qS12] q49Bin (by decide +kernel)
def q60M : Word := 0x5000000050000000050000000500000050000000500000000500000005
abbrev q60G : Word := qGoal &&& q60M
abbrev q60W : List Word := projectDAGStock q60M qBase [1, 2, 5, 7]
def q60F : Bound := (q60M, q60W, 7, q60G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q60Bin : BinLower q60M q60W q60G 7 := dagShiftLowerBin (width := 256) [qS9, qS7, qS12] q49Bin (by decide +kernel)
def q61M : Word := 0x30000030300000300000000000000000300000303000003
abbrev q61G : Word := qGoal &&& q61M
abbrev q61W : List Word := projectDAGStock q61M qBase [0, 3, 5, 7]
def q61F : Bound := (q61M, q61W, 7, q61G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q61Bin : BinLower q61M q61W q61G 7 := dagShiftLowerBin (width := 256) [qS4, qS17, qS12] q49Bin (by decide +kernel)
def q62M : Word := 0x2100210021002100000000000000000021002100210021
abbrev q62G : Word := qGoal &&& q62M
abbrev q62W : List Word := projectDAGStock q62M qBase [0, 4, 5, 7]
def q62F : Bound := (q62M, q62W, 7, q62G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q62Bin : BinLower q62M q62W q62G 7 := dagShiftLowerBin (width := 256) [qS8, qS17] q49Bin (by decide +kernel)
def q63M : Word := 0x5000500000000000000000005000500050005000000000000000000050005
abbrev q63G : Word := qGoal &&& q63M
abbrev q63W : List Word := projectDAGStock q63M qBase [1, 4, 5, 7]
def q63F : Bound := (q63M, q63W, 7, q63G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63Bin : BinLower q63M q63W q63G 7 := dagShiftLowerBin (width := 256) [qS9] q49Bin (by decide +kernel)
def q64M : Word := 0x100110011001100100000000000000001001100110011001
abbrev q64G : Word := qGoal &&& q64M
abbrev q64W : List Word := projectDAGStock q64M qBase [2, 4, 5, 7]
def q64F : Bound := (q64M, q64W, 7, q64G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64Bin : BinLower q64M q64W q64G 7 := dagShiftLowerBin (width := 256) [qS0, qS16] q49Bin (by decide +kernel)
def q65M : Word := 0x10001000100010000100010001000100100010001000100001000100010001
abbrev q65G : Word := qGoal &&& q65M
abbrev q65W : List Word := projectDAGStock q65M qBase [2, 4, 5, 7]
def q65F : Bound := (q65M, q65W, 7, q65G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65Bin : BinLower q65M q65W q65G 7 := dagShiftLowerBin (width := 256) [qS9, qS16] q49Bin (by decide +kernel)
def q66M : Word := 0xc030000000000000c030000000000000c030000000000000c03
abbrev q66G : Word := qGoal &&& q66M
abbrev q66W : List Word := projectDAGStock q66M qBase [0, 1, 6, 7]
def q66F : Bound := (q66M, q66W, 7, q66G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q66Bin : BinLower q66M q66W q66G 7 := dagShiftLowerBin (width := 256) [qS0, qS14, qS16, qS7, qS12, qS18] q49Bin (by decide +kernel)
def q67M : Word := 0xa000500000000000a000500000000000a000500000000000a0005
abbrev q67G : Word := qGoal &&& q67M
abbrev q67W : List Word := projectDAGStock q67M qBase [0, 1, 6, 7]
def q67F : Bound := (q67M, q67W, 7, q67G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67Bin : BinLower q67M q67W q67G 7 := dagShiftLowerBin (width := 256) [qS4, qS14, qS16, qS7, qS12, qS18] q49Bin (by decide +kernel)
def q68M : Word := 0x3000003000000000300000300000000030000030000000003000003
abbrev q68G : Word := qGoal &&& q68M
abbrev q68W : List Word := projectDAGStock q68M qBase [0, 3, 6, 7]
def q68F : Bound := (q68M, q68W, 7, q68G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q68Bin : BinLower q68M q68W q68G 7 := dagShiftLowerBin (width := 256) [qS4, qS17, qS12, qS18] q49Bin (by decide +kernel)
def q69M : Word := 0x50000000005000005000000000500000500000000050000050000000005
abbrev q69G : Word := qGoal &&& q69M
abbrev q69W : List Word := projectDAGStock q69M qBase [1, 3, 6, 7]
def q69F : Bound := (q69M, q69W, 7, q69G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q69Bin : BinLower q69M q69W q69G 7 := dagShiftLowerBin (width := 256) [qS1, qS12, qS18] q49Bin (by decide +kernel)
def q70M : Word := 0x210021000000000021002100000000002100210000000000210021
abbrev q70G : Word := qGoal &&& q70M
abbrev q70W : List Word := projectDAGStock q70M qBase [0, 4, 6, 7]
def q70F : Bound := (q70M, q70W, 7, q70G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q70Bin : BinLower q70M q70W q70G 7 := dagShiftLowerBin (width := 256) [qS8, qS17, qS18] q49Bin (by decide +kernel)
def q71M : Word := 0x10011001000000001001100100000000100110010000000010011001
abbrev q71G : Word := qGoal &&& q71M
abbrev q71W : List Word := projectDAGStock q71M qBase [2, 4, 6, 7]
def q71F : Bound := (q71M, q71W, 7, q71G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q71Bin : BinLower q71M q71W q71G 7 := dagShiftLowerBin (width := 256) [qS0, qS16, qS18] q49Bin (by decide +kernel)
def q72M : Word := 0x33330000000033330000
abbrev q72G : Word := qGoal &&& q72M
abbrev q72W : List Word := projectDAGStock q72M qBase [0, 2, 3, 4]
def q72F : Bound := (q72M, q72W, 6, q72G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q72Bin : BinLower q72M q72W q72G 6 := dagShiftLowerBin (width := 256) [qS9, qS32, qS10, qS11, qS12, qS33] q50Bin (by decide +kernel)
def q73M : Word := 0x333300000000000000000000000033330000
abbrev q73G : Word := qGoal &&& q73M
abbrev q73W : List Word := projectDAGStock q73M qBase [0, 2, 3, 4]
def q73F : Bound := (q73M, q73W, 6, q73G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q73Bin : BinLower q73M q73W q73G 6 := dagShiftLowerBin (width := 256) [qS27, qS32, qS10, qS11, qS12, qS33] q50Bin (by decide +kernel)
def q74M : Word := 0x1111111122222222
abbrev q74G : Word := qGoal &&& q74M
abbrev q74W : List Word := projectDAGStock q74M qBase [0, 2, 3, 4]
def q74F : Bound := (q74M, q74W, 6, q74G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q74Bin : BinLower q74M q74W q74G 6 := dagShiftLowerBin (width := 256) [qS1, qS16, qS33] q50Bin (by decide +kernel)
def q75M : Word := 0x33000000330033000000330000
abbrev q75G : Word := qGoal &&& q75M
abbrev q75W : List Word := projectDAGStock q75M qBase [0, 2, 4, 5]
def q75F : Bound := (q75M, q75W, 6, q75G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q75Bin : BinLower q75M q75W q75G 6 := dagShiftLowerBin (width := 256) [qS9, qS26, qS32, qS16, qS12, qS21, qS33] q50Bin (by decide +kernel)
def q76M : Word := 0x303000003030303000003030000
abbrev q76G : Word := qGoal &&& q76M
abbrev q76W : List Word := projectDAGStock q76M qBase [0, 3, 4, 5]
def q76F : Bound := (q76M, q76W, 6, q76G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q76Bin : BinLower q76M q76W q76G 6 := dagShiftLowerBin (width := 256) [qS9, qS32, qS10, qS11, qS25, qS21, qS33] q50Bin (by decide +kernel)
def q77M : Word := 0x500050005000500000000000000000500050005000500
abbrev q77G : Word := qGoal &&& q77M
abbrev q77W : List Word := projectDAGStock q77M qBase [1, 3, 4, 5]
def q77F : Bound := (q77M, q77W, 7, q77G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q77Bin : BinLower q77M q77W q77G 7 := dagShiftLowerBin (width := 256) [qS27, qS28, qS31, qS22, qS18, qS20] q49Bin (by decide +kernel)
def q78M : Word := 0x1111000011111111000011110000
abbrev q78G : Word := qGoal &&& q78M
abbrev q78W : List Word := projectDAGStock q78M qBase [2, 3, 4, 5]
def q78F : Bound := (q78M, q78W, 6, q78G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q78Bin : BinLower q78M q78W q78G 6 := dagShiftLowerBin (width := 256) [qS9, qS26, qS32, qS16, qS11, qS21, qS33] q50Bin (by decide +kernel)
def q79M : Word := 0x1111000000000000111100001111000000000000111100000000
abbrev q79G : Word := qGoal &&& q79M
abbrev q79W : List Word := projectDAGStock q79M qBase [2, 3, 5, 6]
def q79F : Bound := (q79M, q79W, 6, q79G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q79Bin : BinLower q79M q79W q79G 6 := dagShiftLowerBin (width := 256) [qS27, qS34, qS6, qS35, qS25, qS22, qS33] q50Bin (by decide +kernel)
def q80M : Word := 0x50050000000000005005000000000000500500000000000050050
abbrev q80G : Word := qGoal &&& q80M
abbrev q80W : List Word := projectDAGStock q80M qBase [1, 2, 6, 7]
def q80F : Bound := (q80M, q80W, 7, q80G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q80Bin : BinLower q80M q80W q80G 7 := dagShiftLowerBin (width := 256) [qS4, qS13, qS7, qS12, qS18] q49Bin (by decide +kernel)
def q81M : Word := 0xf0f0f0f0f0f0f0f
abbrev q81G : Word := qGoal &&& q81M
abbrev q81W : List Word := projectDAGStock q81M qBase [0, 1, 3, 4, 5]
def q81F : Bound := (q81M, q81W, 7, q81G)
def q81E := unpackWitnesses q81W [21032, 283688, 537105, 815144, 1077272]
abbrev q81N : List Word := normStock q81M q81W
def q81C : List Bound := [q7F, q18F, q24F, q27F]
def q81S : DagSample := (0xc030300884c140b05024060b0c06806090184c30190c024141a08864220904024402108048402200824142a050880221010482030100c02221, 26)
def q81L : DagLinkList := dagExtractLinks 0xe38e31341 0x8130e19d03f9066407c409801f 6 3 11 3 1
def q81D : Forest := fun i => decodeNode 3 14 0x26286640f902640f8 i
def q81T := dagTraceTagsBin q81M 26 (dagTagBases q81N 0x308436ec96f25f82073f1d277c4fffa88 0x369cf6ee26fe5e96379f9d937ebfffafd 26) 6 q81D
def q81St := dagTraceBin q81M q81N 6 q81D
def q81Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 5, 6, 7] 0 i.val)
def q81Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 5, 6, 7] 0 i.val)
def q81Mv := dagMoves ([([qS10], q81Mp0, q81Mi0)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q81A : DagMovesOK q81M q81G 256 q81Mv := dagMovesOfCheck (by decide +kernel)
def q81NB : Nat → List Bound := dagNodeBounds q81C.toArray 0x4072a9084 0x9378 7 3 2
def q81Ck := dagCheckNodeFast q81M q81G q81NB 5 q81St q81Mv q81L q81S q81T
def q81RA (token : Nat) : Bool :=
  let s := rootState q81N 6 token
  !dagAllowedRootBin q81M q81E s.2.1 || dagLocalBin q81M q81G (dagKnownClosesBin q81G q81C) s ||
  dagRefBin q81M 5 q81St q81Mv (fun p tok => dagFindLink (q81L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q81RB0 : treeBlock 0 32 q81RA = true := by decide +kernel
theorem q81R : dagCheckRootsBin q81M q81G (dagKnownClosesBin q81G q81C) q81E (dagRefBin q81M 5 q81St q81Mv (fun p tok => dagFindLink (q81L p) tok) 0) q81N 6 = true := q81RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q81B0 : treeBlock 0 5 q81Ck = true := by decide +kernel
theorem q81Bf : treeBlock 0 5 q81Ck = true := q81B0
theorem q81Bk : treeBlock 0 5 (dagCheckNodeBin q81M q81G q81NB 5 q81St q81Mv q81L q81S q81T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q81Bf
theorem q81K : KnownBin q81C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q27Bin) q24Bin) q18Bin) q7Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q81Bin : BinLower q81M q81W q81G 7 := by
  apply lowerDagBin _ _ _ _ q81A _ _ _ q81K _ (fun _ b hb => dagNodeBounds_mem b hb) q81R q81Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q81C.all (fun b => q81M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q82M : Word := 0xf0f0f0f000000000f0f0f0f
abbrev q82G : Word := qGoal &&& q82M
abbrev q82W : List Word := projectDAGStock q82M qBase [0, 1, 3, 4, 6]
def q82F : Bound := (q82M, q82W, 8, q82G)
def q82E := unpackWitnesses q82W [33344, 296000, 561216, 827456, 1093656]
abbrev q82N : List Word := normStock q82M q82W
def q82C : List Bound := [q10F, q9F, q40F, q29F, q30F]
def q82S : DagSample := (0x14022510c16022130502c14090182c301a0182406130c0643009050682219088241009201042012011088042019040209041208048051080241010482050201402241, 30)
def q82L : DagLinkList := dagExtractLinks 0x1c0e070363b0d86c36165923543801 0x170b8980c430108701d1403224055c22f374521087c1d0c9b42906832680bc14130201f43c4327066cd10c1a11d204fa2086480fc8819a202f420460807c08098001f 9 4 12 4 3
def q82D : Forest := fun i => decodeNode 4 16 0x85c90194015443e34323832204c203e2423101f1013101f0 i
def q82T := dagTraceTagsBin q82M 30 (dagTagBases q82N 0x28421ceee4b78f5f4103e3f0e93bfc47ffd108 0x2b4e7ceef137d75f4b1bf5f8ec9bfebfffdbbd 30) 7 q82D
def q82St := dagTraceBin q82M q82N 7 q82D
def q82Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 5, 6, 7] 0 i.val)
def q82Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 5, 6, 7] 0 i.val)
def q82Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 2, 4, 3, 5, 6, 7] 0 i.val)
def q82Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 2, 4, 3, 5, 6, 7] 0 i.val)
def q82Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 5, 6, 7] 0 i.val)
def q82Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 5, 6, 7] 0 i.val)
def q82Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 4, 2, 0, 1, 5, 6, 7] 0 i.val)
def q82Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 4, 2, 0, 1, 5, 6, 7] 0 i.val)
def q82Mp4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 3, 2, 4, 0, 5, 6, 7] 0 i.val)
def q82Mi4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 0, 2, 1, 3, 5, 6, 7] 0 i.val)
def q82Mv := dagMoves ([([qS10], q82Mp0, q82Mi0), ([qS17, qS12], q82Mp1, q82Mi1), ([qS15], q82Mp2, q82Mi2), ([qS15, qS10], q82Mp3, q82Mi3), ([qS17, qS6, qS12], q82Mp4, q82Mi4)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q82A : DagMovesOK q82M q82G 256 q82Mv := dagMovesOfCheck (by decide +kernel)
def q82NB : Nat → List Bound := dagNodeBounds q82C.toArray 0x90907469685a5858432b1302 0x2304028140a041 8 3 3
def q82Ck := dagCheckNodeFast q82M q82G q82NB 12 q82St q82Mv q82L q82S q82T
def q82RA (token : Nat) : Bool :=
  let s := rootState q82N 7 token
  !dagAllowedRootBin q82M q82E s.2.1 || dagLocalBin q82M q82G (dagKnownClosesBin q82G q82C) s ||
  dagRefBin q82M 12 q82St q82Mv (fun p tok => dagFindLink (q82L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q82RB0 : treeBlock 0 32 q82RA = true := by decide +kernel
theorem q82R : dagCheckRootsBin q82M q82G (dagKnownClosesBin q82G q82C) q82E (dagRefBin q82M 12 q82St q82Mv (fun p tok => dagFindLink (q82L p) tok) 0) q82N 7 = true := q82RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q82B0 : treeBlock 0 12 q82Ck = true := by decide +kernel
theorem q82Bf : treeBlock 0 12 q82Ck = true := q82B0
theorem q82Bk : treeBlock 0 12 (dagCheckNodeBin q82M q82G q82NB 12 q82St q82Mv q82L q82S q82T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q82Bf
theorem q82K : KnownBin q82C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q30Bin) q29Bin) q40Bin) q9Bin) q10Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q82Bin : BinLower q82M q82W q82G 8 := by
  apply lowerDagBin _ _ _ _ q82A _ _ _ q82K _ (fun _ b hb => dagNodeBounds_mem b hb) q82R q82Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q82C.all (fun b => q82M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q83M : Word := 0x50005000500050000500050005000500500050005000500005000500050005
abbrev q83G : Word := qGoal &&& q83M
abbrev q83W : List Word := projectDAGStock q83M qBase [1, 2, 4, 5, 7]
def q83F : Bound := (q83M, q83W, 10, q83G)
def q83E := unpackWitnesses q83W [66688, 362624, 598144, 868480, 1148996]
abbrev q83N : List Word := normStock q83M q83W
def q83C : List Bound := [q7F, q23F, q60F, q56F, q49F, q15F, q65F, q12F, q54F, q33F, q26F, q28F, q36F, q38F, q14F]
def q83S : DagSample := (0x119020a00128088a0010c804924004800120008800821019804c6101d100460815820921031100544028804660128900b0220c10030100c800540019000900028000c4100884030080c088460815088541019088640804900820104900900824004224028040a00111804824031088c4, 50)
def q83L : DagLinkList := dagExtractLinks 0xa2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2a1a2a0a2a0a262a241a240a240a240a240a240a221a201a200a200a200a200a1c2a1a1a1a0a181a161a122a120a101a0e1a0e0a0c1a0a1a0a0a062a041a002a000a0009fe19fe09fc19fc09fa19fa09fa09fa09fa09fa09f819f619f229ee29ee09ec19ec09ec09ea19e819e809e809e809e809e809e809e809e809e809e429d679d609d229ca49c629c609c609c419be39b459b029b009ac29ac09ac09ac09ac09a829a809a429a409a2199e29964994198c49863986098609860982297e297e097e097e097e097e097e097e096e89626950994659460942293859342934093219285920491c291c091c091c091c091c091c091c090e7904590409040904090408fe38fc18fc08fc08fc08f258f018f008f008ec28ec08e258de28de08dc18d448ce38c458c028be18ba28ba08ba08ba08ba08ba08ba08ba08a8989c6892588e288a2888187e587648760876087608760876087418740874086a585e6856484c584c0840683468248812980e2808380047f657f607f607f607ec57e257d477d027ca37ca07c057bc27bc07ba17b247ae27ac17a447a0279a3790578e178a278a078a078a078a078a078a078a078a078a0784377a5776276e4764575a574c7742573477302728472807280728072807242720272007200720071a3714371407140714070a570056fe16fc16e2d6cea6c266bc36b066a4669a5694368e36883682367c3668a6623648d634a61ad614360e35faa5f435ee35e835ced5a9358ed5845570a566555a6554354e35483542353c3536351cd508a50044f464ea54d0d4c844bc64b2549ea49454886482347c34763470346a3450d43ca422d41c34163410340a340433ead3d0d3b6d39cd377336a63643350a33ca3325326631a6314330e3308330232fc32f632dcd2c8a2b4a2ac42a06296527cd259224a7232c20191cf91ab219c7184c166f1587140c10f90eb20c720b870a0c082f05f203b20172002a0001 0x76c22626d4c4045a88601b6908016f62002de84805b88806b710c076e2202ad40402db90805b7310076b4181ada44c05b88800b6913016d22042d48406da90610b52101b6a42032d404035b00800b6110016c62402d68403da98807b53100d6a22002d684005a88800b5b100d6a42002d4c407ca88600b4908074b62102d284e1cd50842b3113834f22102d004e44bc0840b3a14194401002cec5c5cf88982b0014112d0080abe05005980400b2a0c13496280ebcc405cc10a00b2b13875e621267084e4cc10842b20138b6162802c845005920a05b1310036382802c64506d5d8a0cab814012501606c2c500d890606a4a14016241c02bc450051489849201301616241e9283005700b8698008016041802be43034b40401af20c015e210368083065000410aaa126134420b6aa8396cd10622aa90b853421102aa02e04d00443aec14154a628426885014cc860e941080f310180ebb0501cc9880994210055d2280a6443044a08400ae81401320181a5002005760a04a6b141b41620129885044ac8601a3a0c01470101248c440d710a01a2908015c028028a0100d698a00ad014092422602b64396d48852d97108595200f325c01205690901a320c015c22e365c430056d8a00ad2140943420b6a28396cb1062ca890b992c21102ae02e04a00444a1314034262042588506cb108009380c213f628367ec4064fc8600ac809015902e12b004c0d6007809280b015800e02b0024155e0a00abb140f5662806acc4004948486ab01401560201ea885035500a009290e015562806a2c4005590900aa117015582806a2c4035440a01a9313835162102a644e054809c0a8810815462802a683005490606a8b14015162002a0850154108099920c11432281a86440050c8610940141b280200e5003005410a08a51141941220028443024cc0a019380c1748428265e83074d08a0c9610c21280280a9c4400538860ba3a101347418024c05c15348a00a6910193f2182a560503cac0802a7a14014f4200a9845005308800930171348628029ec405cbd0a0e9911419312181a948500521080398a0c0d43228326805044a00800a72121746418327805c24b80600a6a141742420264e83005300a0496010014a6282e84c401cc5060ca1114053f2200296050052a0a0ba13100d48428264e8301504880c9901417466272e84c42052509c0a42108d462271a8444264e809cc998109b314280e628404c9d0606a09140141220027e43064c40a02988101127018028e45005108400a31141b2d210325c050051d8b80a32140145226365a420051109cd9b9139b2d221326e04e64b40840a1c1401424280a828406cad060c9601405428280284c5084ad080d95a0c193f2280282c426cd909cd95a108140227027e44264d809cc958108540218028042064fd0a029fa10013f418064883434f88a009f1100d3c028027804034f48a069d814032441c027cc4804f50b869d0140136020027ac5004e406009c00c013c624027685c04e88a1098110013b628027243004ea0a10981100d36028027284e04e089d0981108137027026c04204dc06069b11401362203650c5004d50a0c941140f336280656c4034cc8a00959100135028066083004c0860797b14032f6201a5e45004bc88009a314032c620026685004bd080c9401401348280658c403cc50a0098a100d2c228065cc4e0cb1884099210812e227025844234a809c69401081338281e62c5004c9880097a100d2b2280262c4204c109c097a10812d227025644234a409c693810812e418025a43034b18a00963100d2b42802568400ca50a0094814012a4280252450249e0a0193b1401272280a5105004a18a0093a14012602e124404c0c8807809180b012200e024c05c249009819200f0125016024801c048c0a809101512ae8291630c5e2acd8a494ca17928642905844523ab08807481088c7f2100a3a05e0af40a408d8105aa10203d050521acd8a4090a17868742905824526a0488009010c011f2150a3805e0af00a408f317811d429123245e04708a428301498a70100237050629508008d01307078290232c5e1c098a428c21481174200a2c05e04620a208bb140709621252e84e4a1508428a01381168288e14c42045509c38421081142210226c5004148a0089017011383002084400444098081910187421434e804c044a0c0088a101a742201a2046004408a10751101ae56284160851043d09245e2105aa3418b1ca450628c844087017410d017010e0220c3009808600b010b00e0df10601bda0a1055b180eae620350484013e08c027b1140cae218310442023900c006f8140c86018010e0200c1d8c01853120309418020e4600428890084908010203001e605c042009064280802f88291184c523ab1880083a1788c1429060a8416a0508008311784f622901dc05e03900a406500c4c7f018020b0600411880081a100ea6828194c840032488017b41488bd6293542c4004090bc45e21480f6229314243004040bc06f814810001e81fe46c03f887865b10b02fd02601fa02c32d803807e01b00fb02e01f403c03e60a0f7631052e562001f085122c9082d6820e5a83418a1d845173948a026810b8483211019e02e0208044977b1392eb621a5cac4203dd08636720e46c84198d0283143bc89c875910d0e5221099c42e13208462409088cef02719d6043339408406700b80c8011810202213e28c007c41800f7828295ac503ab5881041a141a8342009ec460120086083910800f6030010003031c804007a11440f522481e04410aa884205500480f483605dcc6003c909015420c00f322e01e044869f886007701800a801030fc0100bb58a407921480f122f01e045203b40a4077a1400ee22881da4390aa4842c66007987e00905d906003b10c007511800eca3001d706003a40d807551808e022e01d006c0ba58c007491800e803005cc04c039c07807300b02a4620014843001d406047251802e48301144c500a8988103ea141a7d42001c84600288860c3e90800df03000e6030035c05803680804e582801cac5003910a2451a1042a3418b19642e61f484407181740d601700e4022238e0c0171b1800e323001bc060037a0ba07111240d722091404310a8084205000480de23611c005c0b8009807080f00e001601be851227d08214fa0c409f21101bc05d236409a16c80f40dd01701b802d036c05806d009406d01101b201d22798a014f310009e21800d8030235a0a416b31480d822f01ae45201b085a06b014806c21e01aa06c03100b826201306c40161da0c600b418a0165b1000d442419a646c034c8b80689130cd003001a0050032c080069c1480d262f01a2c523b350a466681480d0829019ec52033988006691780cc02f01960520b2a0c006521800c9230019105022bd8a006281708ba62800ea43c03100b806381702c6026018c02c0b158a006291400c4028018746003090c0556a141e80420250083062c88c02591140ca3220014643003040c04418140e7202004e403003010b0b5421012a8418017e45812c488005890c189d036017c05821f808013f00c00bd4302d448504a89080939a0c18b0230096045002c088004f90c00bc03010fa05009f408005d80e006d018095e45002bc88005d10c0aa64280d4c84002e906025ca1700b9426016c83c02e007805b80b00b600e016a06c12d00b805a0131aad6300d5ac504a89880159a180eb342824e684062b48c025691410a2220015643002cc0c0a4001410730201964c6002c98a00583100cae430015c8508219080055a0c18a32300946450027c880c41018048202820e404002ca0a4058b1780b0629195a85202b1080057a0c867f418195245e328c8a4c4b0179883029091e041120408005741480ad6290158c4082650bd0432148a904188cfe83032a08bc65111480a6220894244062500bcc4001480ab621b52684e6a39086d3fa10869341f0d1c83319fd0646539138ca52219942442029c87c05290cc0a1219312604e6238086c3f810849301f091c03311fc06405531780a94290150452029c840c49017987e029014cc50029588005210f04a38290146c5202890a4250a1000a1418014045e027c8a404f10b589102f30fa052027589064e21b009c42e013484c32648c004c9142085220192c06002580a0048810009c8290136c5e02698a464c1148c95029013305202610bc04b917a0852291928052024c08004b414809542f0128452024c88004901780910290120c50023d0a00469140090828011c85002300b8047c14008e628011605c02360a013a113087402e0118850022c8a043a014008a036011203c0220058741b18028362804fac4032190c004321400844201906460020c8a003e910008703010e405001e409803681000868291d00c5209fd880042a178084429190045201fc88063c0178c7302900f804d020e0a40413148081620010085201fd08003f117807d22918ee05e31c80a403d813427b62800f885001ec8a0435814007a62f00f2c5221ad89a13ba14807822900ee05221ac8b803b01b027402600ea03c01d0058439414827262900e685201c88a4038817807002e80de05c01b80aa036814886b02684d603d01b005a035807465c82988d4c5201a9884433217886342988d2852099909c131a10c06942108b44520168884c1490c046802f08ce053115c0a4034013806702180ae042119a0a2033314465b62188ca8420195064232013806401f08c7461018e0c2231314806262108c2852018508422c914805922108c005e11500a4030013805402134a6c60194d8a002fb10924562000b886131710a301ea12601b4208458831614c8c0229914204c221208a44000b0844626018405e030009805121140a102e813805d024c0900420120082020810003d017003602201728c212d4180251829405ac5238a988002da17a01b42904b2841686508002d118005122918544300164844c0c908005803080ae060013c0bc023014803a0189834030015805c02a80a4054011006e0213054040229c14805362900a4c4001450a6415a10422b418a09a45e412c8a6822914843b217087242310648446268178c4b029988a05200ec05c01c808c01901100a0c5e09350a4027914c04e21c845042101340a4014004804ca31049706220c58a2113b10404b431004e83201288c401c10c80490370090062011c07c41700c8845829048ac5201190a64132104226418808a4520098844022017c04302f008405301040a402000bc03f017007c023005404401ec14ce3b6290476c4230f08bc01e1138c3b029007604238e60c411cc14803a6311064c5230e50c401ca148c38231007045230d80dc01b818803602f105c05210d68c401ac1880346370066c6260b50c4515214062a42000648321869060c16118842b228005644000c486401310c1825037303606210840a240c8140021020843204000c007c01780e402e01900380310054060016c14da2a6290c54c42688d0bcd10214da1a4290c4684e188108630d210982a229085444200a4860c118179820029b034052108c09c210010c41a021005905330ad8a4015b108c2a429005484200a50606141178c27229984c45200a089c013910c026221304405e607c0a6c0c8148422027083e0431064084012c14cc2442f004884e308c8a40119108c22029004404230860c4010c148c206310040c52307d0c400fa148c1e231003c45230740dc60e018801d02f0038052006e0a670cb1482196211834852006908460c9148019221183005f305c0bc60b014cc15029003004f005c09c00b010c015021102905108518a2308310e0084213410832204c89c409110e004221042643e0848866d0210c801402888200430040066c04008401300c80240136010022008c14ce0f629041ec4200410a6404a10c207418981e452003c8840039088c0e02f181a05330300a4007013800d0218018042002c05c005008c004011201305330258a6004b10d80842908108420021064c039148407221000e43260180bcc02814d804029080c04e1014086202010800601f000a0330010065001310da024218c04833000c88640090cc201211b0040431008066001008c001009800001f 16 5 13 9 5
def q83D : Forest := fun i => decodeNode 9 22 0x424558881492205198913b6204c18812c42748409d2162e4780411d6274620a1152284410710a6244210610721841c841038283dc8b8ef6283b90a0ee02e36c048da62835d090d18283418a0ce418339060cd6203310a0c36202d1090b24282c40a0b10282be0a0ae4272b5084ad62e2a50a0a92262a509ca88282918a0a3621288840a14182818909a6282658909762825a0a09542725089c9401824c8809202821e0a0838282058808162120109c804212010607f2181fd8807e4201f90a0782281e18a0734281cc0b86e0161b80386e02a1b40a86c42f1a88606a2151a98bc694291a48a4698281a00986862f19e0a26662819a0a2654271948846583018e0c0614201848a06042497c0ba5f01717c0585e00e1788905c2101700905c42f16c8bc5b8301698805a4201690bc5802f16007a5823615c878570161580d85502e154078558281520c0528281480c0522249460d85022e1410a44f22f13c8a44f4281388a24e21c93a8c04c8301328c04b2301280c04a01e124058496281190a2462301148924401e10c058434289080ba4201710805a4201610804a4200e9088bc402291000a4400360fd0903e8290f58bc3d6290f60a43c6290f18803c22f0f00bc3c0290f10c03b2300ee0a03a02e0e0058382280dc0a037a300d90c0360300d90b03522c0d40b0354300d00c03401c0d1060324260c4078300160c0038300360bc0982f0300ba0a42c62f0b18a42c4190b20a42b6290ad8802b6218a98bc294290a48a4292100a58a0286200a08782862909d0a42741809c8bc2722909c85a2762409a0a42562f0958a4258290910bc2422f0920a42342f08c8a42322008c0bc2302908e0a0218280818a02082807d0a01e2280780d81d01e0740581d0300720a41b42f06d0a41b8290698a41a6200690a41a4200688bc1a2290690a0192280658bc186290608a4180290600d81701e05c058174290588a41602f0580ba1602e0580aa1602905805a1600e8598841542105409c150218558a21441905007c1483084d8841342104c09c136210480c01202484a8c21142f0448c0112110440c21103004405c1101484404411629041880104298418bc0f22983c8720f02903e8c40e4310388c40e0370380c40e01f0390a60d2290340be0d02f0340a60d02903405e0d0170340460d82983089c0c0210318c40b42902c8a40b03102c0bc0b8310298dc0a6310290640a21902807c0a01c8280640a8298260a6086210210840841802089c082218208840882981d09c0722101c084078290198a4064290188a40602f0180a4068298150840522101409e05027014086050210140a20400c8100260482980d0a60322100c09c0302180c0840301700c046036218090640221900807c02019808064022218040460100980403e00 i
def q83T := dagTraceTagsBin q83M 50 (dagTagBases q83N 0x3c0231df6f1b3f0f4b82e4d1fc1d5f0151cf8f7fc12f9b83fd22eb94f8ffa48 0x14fbf9ffffdb3bffcffff5ddffff5dfdf3dfefeffffdffabffbf7ee6bfffadd 50) 9 q83D
def q83St := dagTraceBin q83M q83N 9 q83D
def q83Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 7, 6, 5] 0 i.val)
def q83Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 7, 6, 5] 0 i.val)
def q83Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 5, 4, 6, 7] 0 i.val)
def q83Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 5, 4, 6, 7] 0 i.val)
def q83Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 7, 4, 6, 5] 0 i.val)
def q83Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 5, 7, 6, 4] 0 i.val)
def q83Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 5, 7, 6, 4] 0 i.val)
def q83Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 7, 4, 6, 5] 0 i.val)
def q83Mp4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 7, 5, 6, 4] 0 i.val)
def q83Mi4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 7, 5, 6, 4] 0 i.val)
def q83Mp5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 5, 6, 7] 0 i.val)
def q83Mi5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 5, 6, 7] 0 i.val)
def q83Mp6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 7, 6, 5] 0 i.val)
def q83Mi6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 7, 6, 5] 0 i.val)
def q83Mp7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 3, 1, 4, 6, 7] 0 i.val)
def q83Mi7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 5, 1, 6, 7] 0 i.val)
def q83Mp8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 7, 2, 3, 1, 4, 6, 5] 0 i.val)
def q83Mi8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 5, 7, 6, 1] 0 i.val)
def q83Mp9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 3, 1, 7, 6, 4] 0 i.val)
def q83Mi9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 7, 1, 6, 5] 0 i.val)
def q83Mp10 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 7, 2, 3, 1, 5, 6, 4] 0 i.val)
def q83Mi10 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 7, 5, 6, 1] 0 i.val)
def q83Mp11 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 5, 1, 6, 7] 0 i.val)
def q83Mi11 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 3, 1, 4, 6, 7] 0 i.val)
def q83Mp12 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 7, 1, 6, 5] 0 i.val)
def q83Mi12 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 3, 1, 7, 6, 4] 0 i.val)
def q83Mp13 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 3, 4, 1, 6, 7] 0 i.val)
def q83Mi13 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 3, 4, 1, 6, 7] 0 i.val)
def q83Mp14 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 7, 2, 3, 4, 1, 6, 5] 0 i.val)
def q83Mi14 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 3, 4, 7, 6, 1] 0 i.val)
def q83Mp15 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 3, 7, 1, 6, 4] 0 i.val)
def q83Mi15 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 3, 7, 1, 6, 4] 0 i.val)
def q83Mv := dagMoves ([([qS19], q83Mp0, q83Mi0), ([qS21], q83Mp1, q83Mi1), ([qS29, qS19], q83Mp2, q83Mi2), ([qS21, qS19], q83Mp3, q83Mi3), ([qS29], q83Mp4, q83Mi4), ([qS10], q83Mp5, q83Mi5), ([qS10, qS19], q83Mp6, q83Mi6), ([qS30, qS21], q83Mp7, q83Mi7), ([qS36, qS29, qS19], q83Mp8, q83Mi8), ([qS30, qS21, qS19], q83Mp9, q83Mi9), ([qS36, qS29], q83Mp10, q83Mi10), ([qS10, qS21], q83Mp11, q83Mi11), ([qS10, qS29, qS19], q83Mp12, q83Mi12), ([qS30], q83Mp13, q83Mi13), ([qS36, qS19], q83Mp14, q83Mi14), ([qS30, qS29], q83Mp15, q83Mi15)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83A : DagMovesOK q83M q83G 256 q83Mv := dagMovesOfCheck (by decide +kernel)
def q83NB : Nat → List Bound := dagNodeBounds q83C.toArray 0xbf02fb1bec2fb0be86f91be42f90be06f80be02f80be02f71bd86f51bd42f50bd42f50bd42f41bd02f40bd02f40bcc6f21bc82f20bc82f20bc46f01bbc6ee1bb82ee0bb46ec1bac6ea1ba82ea0ba82e91ba42e90ba06e80b9c6e70b986e51b942e50b942e50b906e31b886e20b882e20b846e10b842e01b7c6df0b7c2de1b746dd0b742dd0b742dd0b706d75b50ed31b486d20b3cecd2b342cd0b28ec91b242c81b14ec32b04abe3af82bb3ae86b91ae06b71ad86b60ad46b50ac8eaf3ab0eac0aac6a83a9c6a61a946a41a8c6a21a7929e0a61a980a602971a5c2961a582960a4ce921a4468e3a2ce883a18a851a1068319f967d19e8e7919e427819dc67619d827519d427509d067319c867119c427109c067009c026f19bc26c39ac66b09ac2683994e6239846601978a5d195da5709586551950654094c652194464e393464c192c64a19246481920248091c646190ce43090c23f48e5a3818e023718d0e3138b522b28ac22a1895624188c620388021f187c21f087861d187421c186c61b0860e1808602153848e0f3830e0a2820a0718186051810603180c202180460107f15fc07dd5f707d85f337c0def17b85ed17b05ec07ac5ea17a45e817a01e7179c1e7079c1e617945e057699d647491ce47291c647091be46ecdb746c95ac66ac5a6568919d5661593563598c162c588360d57c75dd57345bd16b459d162557915b355d154354114c451994244f553b24d953244b552b249d123447d11a54591133440d0c441d50343fd0fa53d54f413cc4f033ad4e653854dc5355cd143350c7630d0bf42ed0b742c94ae42a90a7328d0a03271096624188c421d485220147a61d906f71a1c61716d8574141c48811103d70d9c3060a9826407dc17804580b60158005 0x117000711100001101500002dd177558c3758c500ecb0c085122b05b110d98cb2200111b057054504cb0000040dca19a74100521d156a19a1231a10309a2165a514000006465141e270131070130100dc9451900004341100531009719e102371050121ea109a01a059a21440a105020230971071071041070104002d1d7401237102727021062660055500b8375c37458354bc10b813581352835b705b075403b403dc298c318b23d352423513541bb4503c31b4c318b443241c6a2193648a1a4123602124512541b261931a69a6136293a6d3093a424159a23169a162834646628309a14628346420d12541e4213710620713242353702c9462649064909e3789a31434630287032301492401e2310632471020419a019a231421d02530e320a32074012271021704237412945210d831702374102710268342622834523b5842385b402385d416823162583464a12364219a364219a836421624137062419602834627083621034623074162308471623062834562834162834062834 14 4 4
def q83Ck := dagCheckNodeFast q83M q83G q83NB 368 q83St q83Mv q83L q83S q83T
def q83RA (token : Nat) : Bool :=
  let s := rootState q83N 9 token
  !dagAllowedRootBin q83M q83E s.2.1 || dagLocalBin q83M q83G (dagKnownClosesBin q83G q83C) s ||
  dagRefBin q83M 368 q83St q83Mv (fun p tok => dagFindLink (q83L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83RB0 : treeBlock 0 32 q83RA = true := by decide +kernel
theorem q83R : dagCheckRootsBin q83M q83G (dagKnownClosesBin q83G q83C) q83E (dagRefBin q83M 368 q83St q83Mv (fun p tok => dagFindLink (q83L p) tok) 0) q83N 9 = true := q83RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B0 : treeBlock 0 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B16 : treeBlock 16 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B32 : treeBlock 32 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B48 : treeBlock 48 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B64 : treeBlock 64 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B80 : treeBlock 80 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B96 : treeBlock 96 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B112 : treeBlock 112 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B128 : treeBlock 128 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B144 : treeBlock 144 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B160 : treeBlock 160 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B176 : treeBlock 176 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B192 : treeBlock 192 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B208 : treeBlock 208 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B224 : treeBlock 224 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B240 : treeBlock 240 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B256 : treeBlock 256 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B272 : treeBlock 272 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B288 : treeBlock 288 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B304 : treeBlock 304 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B320 : treeBlock 320 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B336 : treeBlock 336 16 q83Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B352 : treeBlock 352 16 q83Ck = true := by decide +kernel
theorem q83Bf : treeBlock 0 368 q83Ck = true := (@treeBlock_merge 0 192 176 q83Ck (@treeBlock_merge 0 96 96 q83Ck (@treeBlock_merge 0 48 48 q83Ck (@treeBlock_merge 0 32 16 q83Ck (@treeBlock_merge 0 16 16 q83Ck q83B0 q83B16) q83B32) (@treeBlock_merge 48 32 16 q83Ck (@treeBlock_merge 48 16 16 q83Ck q83B48 q83B64) q83B80)) (@treeBlock_merge 96 48 48 q83Ck (@treeBlock_merge 96 32 16 q83Ck (@treeBlock_merge 96 16 16 q83Ck q83B96 q83B112) q83B128) (@treeBlock_merge 144 32 16 q83Ck (@treeBlock_merge 144 16 16 q83Ck q83B144 q83B160) q83B176))) (@treeBlock_merge 192 96 80 q83Ck (@treeBlock_merge 192 48 48 q83Ck (@treeBlock_merge 192 32 16 q83Ck (@treeBlock_merge 192 16 16 q83Ck q83B192 q83B208) q83B224) (@treeBlock_merge 240 32 16 q83Ck (@treeBlock_merge 240 16 16 q83Ck q83B240 q83B256) q83B272)) (@treeBlock_merge 288 48 32 q83Ck (@treeBlock_merge 288 32 16 q83Ck (@treeBlock_merge 288 16 16 q83Ck q83B288 q83B304) q83B320) (@treeBlock_merge 336 16 16 q83Ck q83B336 q83B352))))
theorem q83Bk : treeBlock 0 368 (dagCheckNodeBin q83M q83G q83NB 368 q83St q83Mv q83L q83S q83T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q83Bf
theorem q83K : KnownBin q83C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q14Bin) q38Bin) q36Bin) q28Bin) q26Bin) q33Bin) q54Bin) q12Bin) q65Bin) q15Bin) q49Bin) q56Bin) q60Bin) q23Bin) q7Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83Bin : BinLower q83M q83W q83G 10 := by
  apply lowerDagBin _ _ _ _ q83A _ _ _ q83K _ (fun _ b hb => dagNodeBounds_mem b hb) q83R q83Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q83C.all (fun b => q83M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q84M : Word := 0x3333000033333333000033330000
abbrev q84G : Word := qGoal &&& q84M
abbrev q84W : List Word := projectDAGStock q84M qBase [0, 2, 3, 4, 5]
def q84F : Bound := (q84M, q84W, 9, q84G)
def q84E := unpackWitnesses q84W [49760, 313440, 577632, 811104, 1099844]
abbrev q84N : List Word := normStock q84M q84W
def q84C : List Bound := [q40F, q72F, q75F, q6F, q44F, q4F, q76F, q3F, q5F, q47F, q48F, q78F, q45F, q46F]
def q84S : DagSample := (0x8019301042064201a08848080e0804930120224908104304922054306808914c034220d08014300e0203408120881c08984803008854884508850884c0c0703014088c4c061088c03038301a030300c0648041089042014301902219201203048080c0881422190c030, 47)
def q84L : DagLinkList := dagExtractLinks 0x19a8335066a0cd419a8335066a0cd419a8335066a0cd419a8335066a0cd419a8335066a0cd419a83340e661ccc199833306660ccc1998331165e2cb45958b2a0e540ca4394072806500ca0194032806500ca0194032806500ca0194032806500ca0194032806500ca0194032806500c947910f2206440c8819103210e401c80190031f0e3c1c7818f031e063a1c7038d0b18162c2c5438a8315062a0c50389871306260c4c1888b100e1e1c3c187830f06164c28384870526024c0417e92fc0df80bec37d06fa05f40be817c86f80dee1bd837912f10dda4bb417492e80dd00b9c37382e705cc1b9817302e225c21b8036f86dd15b81b6c36d82da0db40b6816c86d80da84b485680ace15982b285640ac6158a1b1036186bc3d723ad875a86b40d5a7aa87538ea60d482a8c3508a9f153c1a7814f029e053c0a7054e029a15321a5c54b0694151c6a34346068b0d122a203438683250229fc53f827d14f629e833c86780cec29d0539867304e609cc139067204e409c4338067004e009bc337066e04da19b4136066b0cd419a813296602cb65958b2a0a511c9e293072396422c8408f0d1e02325458689110abe1314168820704020043eca7c88f521ea03c8678c2ef15d833a4671d6dfa1b7436076b08d1299a432c46314c3198032eab5b50b2a16122aea5582aa85502a9844f5e9c91298242846cc863d0c020c641807f20fb19dcd3a886dbcdb01aa6354065a8c9118282f865e84b73150f265e43c868f897d0bba07fc0170001 0x24a44ce4804ca4803c24a01ca4803ce4801ca4804c24602ca4804c24802c24803c24604424603c24003da440292440196420351e4021242015244850244c50242840242c401fc0101fa0202408501f8020240c5023e05c63604c1e20205fe0405f604023c05c23e450a3c44823c4501f4430e3a44ea3a42e63a04e23a02e1f20201f002061804c21802c20e01c1e001060803e5ee03220801e1ee01260203e5ec03220201e1ec0121ea02023a05060604c23ac501da02023604c23403ca2205022203022e02c20a02023203ca2c44ea2044222c42e220422a2a04ea1e04222a02e21e02222803ca2405023804ce38c4e638839a3844e23842e2380402040301d801023644023404c23003c22e04c236c4023484022803c23283223044e22e44220442d62a04c22c01c62a04c22a01c22804c1d801c20443c22605c22644c1d602022445c22244c21805c20604c22485021605c21405c22284221c04e21a04d21204c20c04520a04220402d61e44c22042c21005c61e44c21e42c20e05c21c03c21a44c21843221603e21403d21203c21003520e0321d601d20c44ca0805c20203c20a44ca0805c20803c20644020444c2020541fe43c9f44501f843c2004401e40409fc45c200c405dc43c1fe4285e20401fa4209f84501f84301f64209f88501fc43c1fa84e1f88421f683e9de04e1e803e1e20321d843c1d642c1f48501f4c501f245c1f24501ea42c1f04421e603e1e00321d601d9ee45c1ec43c9ee45c1ee43c1ec4541da42c1ea45c1da43c1e802c1e80201e605c1e4c401e243c5e2c401e24301e045c1dc0401de05c1de0501dcc401da02c1da43c1d843c1d843c1d645c1d48509960511b203d10a0211c80191d28405080415c00351080211c00151d4c509b005d1b003d9c60291c60191d2c4056e04d1ae03d0ce0211be0159b605d1060111040211d00191ce01550c0411ac02d1aa03d1cc0191ca0151c8c521c68521a843d1c405e1c204e1c0c421be8421bc4521ba4421020215b48321b442154603e4f603214601e0f6012db30515b2c425b884e9b24511b24311b842954404e4f404214401e0f40129b2c601b08401a28381b644c99a06c0f00205af0501ae8401aa44019e43854005c14002c13201c0cc0101b4c5e1b2c525a4c4e1b08521ae8421a683a1ac44e1aa44219a05e99405254804e4f80420fa0210ee0201a80191a684013e02c1a4c421a28521a045e19e44219805e99205254204e4f204219c45c14a44c0ec020d9ac51d98c4959a83259843e99a05199804919a02119801959705119685119045118e45052a44e4e844212a42e0e842257c04e17c02e19706019446c0e643018c06c52845c12843c11c42c0ca42018806c57a05c17a03c17602c594c51592c4919445119244957403e17401e19106018ec50d7244e97242e57204e17202e58cc5118c45151a03e4e403211a01e0e401251844e4e244211842e0e242258004e18002e58ac4318a44318843352c03f51603e4ea0334e003212c01f11601e0ea0130e001251444e4de44211442e0de42298605c57e04e18203c17e02e51244e4dc44211242e0dc42298605c58404e18603c18402e50e44e4d844210e42e0d842218205457004e17002e0d643018006c17e06417004c17cc5217a84217845e17644217405e17205251004e4da04217003d0ae02195c46c16a45c15c44c15a43c92a06012a04014403c11203016e85016c45c4fe05014804c96f05216ec4195685e15683e94005e92805215204d15004c14003e12803296d05216c84193a05e92405213a02e12402296045e16043e93805e92205213803e122032968c4316a84316883394c04f93604e92e04392004214c02f13602e12e02312002295e45e56244c15e43e16642c93405e91e05213403e11e03296445e56244c16443e16242c93205e91c05213203e11c03216045c15e4540aa42c13004c15cc5215a85215884e15644293c05e92605214e04e50004214a03d0aa01115444c152850d4ec5e54e83915044094e05e14e02e14c45c14a44c10e0400a8020148c4214685e14485214284e10e83d14044213e42a13c05e13a04e13804d13604c13404513204213003d0a801d12e85c10e44c0a643012c06c12ac5212884212645e12444e12244d12044c11e44511c4420a642d11a05e11805d11605c11405511205211004e10e03d90a86010a8401048308e84600e84400f443c0dc4300c003c10884010c8384fc4500f844c4ce0500c204c10ac52108c4210685e1048528f045e8e64520fe44e0fc4420fa43d0ee43c1024258bc05e0d404e0ce0420c603d900c5e1008398fe4520fe4228b605e0b602ecfd0524fcc418fc8520fc832cb445e4b443e8b405e0b403e0fa8400d84400a842c0f8c420f685e0f48520f284e0d883d0f04520ee4300ec4228ba05e0d204e0cc0420b20310a801d0d884c0a683c0ea46c0ae43c0e8c520e68520e445e0e245d0e045c0de4550dc4520da44e0d843d0d642d8b805e0d004e0ca0420c403d0a602d8d44520d44228d205e8d00520d202e0d0022ccf0524cec418ce8520ce8328cc45e8ca4520cc43e0ca4328c805e0c803e0c68400c44400c2c420c08520be84e0bc4520ba05e0b80520b604e0b40420b284c0b006c0ae03c0ac05c8aa85e0aa83e8a845e8a64520a843e0a6432ca30514a2c424988428a24510a44430a243109842187605145804f43604307603108802d06002105801f036013c9d0520a4c5349cc4189c85209c83289445209443288405f87205345404d08403f07203305402d04a01d01a0110a2c520a0c4209e85209c84209a45e09845209644e09444288605f87405345604f43404308203d03202104401d092019090015012011487053482c4208e85f08c85e08a85308885248084f47e84e47c84344484205e83d08645308444308243108042b07e42907c42304442107a05f07805e87005386e05243e04f43c04e42804342604205e03103e01f03c01e028013026012475053076c5207485307284307045f06e45e06c45306a45243a44f43844e42444342244205e43d03a42f03842e02442302242206805e06605d06405c06205506005245c04f45a04e41204205e03d05c02f05a02e012022857053058c53056c4305484284845f84645e84445205244e05044d04e44c04c44504a44204843f04643e04443201042d83e05f83c05e83a05383805204204f04004e43004342e04203e03f03c03e03a033038032010021835053036c53034c4383285203283282845f82645e82445382245203044f02e44e02c44302a44202843f02643e02443302243201042d81805f81605e81405381205202004f01e04e01c04301a04201803f01603e01403301203201002dc0ac4300e84340a83380a44300c43300a42380804f80604340403f40203300802f00602300401f00201300001f 15 5 13 9 2
def q84D : Forest := fun i => decodeNode 9 22 0xe4240790501e4098a0e46203818a0d92283388a0cd6282e8080a86202850809e41927089c9c2212700389b00e2680989922625d0a0944212448589021623c0788e2262348648c01f23007a8c01e23006a8c0192308988b2262280788a2202248988802a2218807f2141f4878794271e10847841f1e18a0742281cc8847121e1bc8a86d22e1b00406a02e1a58806821819c8b8660281798805b21e1608785522e1518a05062013c0324d00a9340324b00a92d8a44a4291280bc4a027129884494211248a449221124852452261118bc426291090a44242110889c4222110803242420105884404291008bc402211008b83f0108f40323d8300ec8a2382248e20c0376280d88a2352218cc8663301e0c405c3102a0c00d82f0320bd8a42e4210b88bc2e2210b80bc2e0290b807a2e6208ad0822a4218a10662821609c87c262160988b82522a0958a42442909109c2422109089823428088880210170848b8202260818841f42f07d0a41f42707c8841f21507c0bc1f02707c09a1f02607c08a1f02107c07a1f42e0780d81e6290750841d22f07489c1d2268748981d2228748841d02f0740ba1d02e0740aa1d02907409c1d01e8750701b6290698841a42f0690a41a21286907218211061064164200558841442f0510a4144270508a4142180508441423604d8a4124290488bc1222e8488b81222a8488a41222704887a12216848844100170400441041903887c0e21903807c0e4200348800d6210310a40c4270308a40c02f0300a40c0270300840c42602c0d80b01e02c0b80a41f02487c092190258a607629019884064290190840622f0188a4062270188840600c81802a0642f8150bc054298150a40522981488605218814856052148148460502f8140bc056290110a6044218108be0422f0108a6042290100bc0402e8100b80402a8100a40401e81005e040170118a60362180d0840322700c89a0322600c88a0322100c87e0321f00c8640302780c09c0301f80c07c0301980c064036298098860241900889e022270088860222100887e0221f0088660221900809e020270080860202100807e0201f0080660201900805a024218048660121180405e0101180403e0100980403e00 i
def q84T := dagTraceTagsBin q84M 47 (dagTagBases q84N 0x1e85fd3cf1bfdfe85607fcf2c0af4f9e5e3f2fd267e07ba4209f5aed94d 0x7fbdfd5d7dbff7eef75ffff3ffafffce9fbefbf6fff6fbf12761aaedb58 47) 8 q84D
def q84St := dagTraceBin q84M q84N 8 q84D
def q84Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 5, 3, 4, 2, 6, 7] 0 i.val)
def q84Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 5, 3, 4, 2, 6, 7] 0 i.val)
def q84Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 5, 6, 7] 0 i.val)
def q84Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 5, 6, 7] 0 i.val)
def q84Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 5, 0, 4, 2, 6, 7] 0 i.val)
def q84Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 5, 0, 4, 2, 6, 7] 0 i.val)
def q84Mv := dagMoves ([([qS35], q84Mp0, q84Mi0), ([qS15], q84Mp1, q84Mi1), ([qS15, qS35], q84Mp2, q84Mi2)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84A : DagMovesOK q84M q84G 256 q84Mv := dagMovesOfCheck (by decide +kernel)
def q84NB : Nat → List Bound := dagNodeBounds q84C.toArray 0x3f01f80fc07dc7ec3f51fa0fd03e81f40fa07d03e81f31f90fc83e41f20f907c83e41f20f907c83e41f20f907c83e41f20f907c83e41f20f907c83e41f11f887c43e21f10f887c43e21f10f887c43e21f10f80fbc7de1ee1f707b83dc1ee0f68fa8fce7e70f30f947ca1e41f18f8c3c43e11f00f7c7be1df0ef0f783ba3db2ed0f683b23d81eb8f587aa3d50ea0f503a63d30e81f38b9c1cc2e49f207901c71e3871c38c3c51e287107863c30e18704b821c10df1ef47783bc0dd8eec3761ba1dd06e47721b90dc0edc76a5b23d906c47603b00d78eb4b583ab1d586a4b503a71d21e8c7443a20d08e807401a00d0068034019f1cf867c33e19f0cf0e7833c19e0cf067473839a2cd06647303962ca164c7243911c80e3c71c38d1c51e20b0e3861c306147083813c00dfc6fa57d0be85f42f837b1bd0de46ee5770bb0dd82ea3741ba05cc6e43711b885c42de56f0b70db46da16c1b58d8e2c075d3ad1d5ceaa5523a81534e947473a1a4f5a7293279724a5648b2138db45d22690b8849418e048fe47c33d4de46e99722b811b88d936b9350d9eacb4641b1897d0b955aa2c515c6ab3532a8193a69a34b224551c6895422a010f6a77438b1b50cb06052cb9550a0a4c4233109078c39319b0bd052c263112079030c1440730218088004 0x4044b206016345803404805075959809134343588394d94014140248357201403a0ca020b2018b722b1200b621358a4a6087076b21b857671511621406066a117105333b00566281534071430834352033714537203037437db949830bdd924d925704b4858143098741391a285136137d924d928357449358b130d924d25794d944d9d621570946214961921349409943718513262543850acb2187a0b210ab2a1350a40a30228531a27013ca00ca6a02b8512b6728157230546085a5702c6a06a35c0ca10ca813570a9721b685721b94162851c6a0a3546cca10ca13703a2928513b2379147236a026141b20270413b612b926146a1b20b621b621 13 4 4
def q84Ck := dagCheckNodeFast q84M q84G q84NB 294 q84St q84Mv q84L q84S q84T
def q84RA (token : Nat) : Bool :=
  let s := rootState q84N 8 token
  !dagAllowedRootBin q84M q84E s.2.1 || dagLocalBin q84M q84G (dagKnownClosesBin q84G q84C) s ||
  dagRefBin q84M 294 q84St q84Mv (fun p tok => dagFindLink (q84L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84RB0 : treeBlock 0 32 q84RA = true := by decide +kernel
theorem q84R : dagCheckRootsBin q84M q84G (dagKnownClosesBin q84G q84C) q84E (dagRefBin q84M 294 q84St q84Mv (fun p tok => dagFindLink (q84L p) tok) 0) q84N 8 = true := q84RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B0 : treeBlock 0 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B16 : treeBlock 16 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B32 : treeBlock 32 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B48 : treeBlock 48 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B64 : treeBlock 64 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B80 : treeBlock 80 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B96 : treeBlock 96 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B112 : treeBlock 112 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B128 : treeBlock 128 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B144 : treeBlock 144 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B160 : treeBlock 160 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B176 : treeBlock 176 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B192 : treeBlock 192 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B208 : treeBlock 208 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B224 : treeBlock 224 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B240 : treeBlock 240 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B256 : treeBlock 256 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B272 : treeBlock 272 16 q84Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84B288 : treeBlock 288 6 q84Ck = true := by decide +kernel
theorem q84Bf : treeBlock 0 294 q84Ck = true := (@treeBlock_merge 0 160 134 q84Ck (@treeBlock_merge 0 80 80 q84Ck (@treeBlock_merge 0 48 32 q84Ck (@treeBlock_merge 0 32 16 q84Ck (@treeBlock_merge 0 16 16 q84Ck q84B0 q84B16) q84B32) (@treeBlock_merge 48 16 16 q84Ck q84B48 q84B64)) (@treeBlock_merge 80 48 32 q84Ck (@treeBlock_merge 80 32 16 q84Ck (@treeBlock_merge 80 16 16 q84Ck q84B80 q84B96) q84B112) (@treeBlock_merge 128 16 16 q84Ck q84B128 q84B144))) (@treeBlock_merge 160 80 54 q84Ck (@treeBlock_merge 160 48 32 q84Ck (@treeBlock_merge 160 32 16 q84Ck (@treeBlock_merge 160 16 16 q84Ck q84B160 q84B176) q84B192) (@treeBlock_merge 208 16 16 q84Ck q84B208 q84B224)) (@treeBlock_merge 240 32 22 q84Ck (@treeBlock_merge 240 16 16 q84Ck q84B240 q84B256) (@treeBlock_merge 272 16 6 q84Ck q84B272 q84B288))))
theorem q84Bk : treeBlock 0 294 (dagCheckNodeBin q84M q84G q84NB 294 q84St q84Mv q84L q84S q84T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q84Bf
theorem q84K : KnownBin q84C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q46Bin) q45Bin) q78Bin) q48Bin) q47Bin) q5Bin) q3Bin) q76Bin) q4Bin) q44Bin) q6Bin) q75Bin) q72Bin) q40Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84Bin : BinLower q84M q84W q84G 9 := by
  apply lowerDagBin _ _ _ _ q84A _ _ _ q84K _ (fun _ b hb => dagNodeBounds_mem b hb) q84R q84Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q84C.all (fun b => q84M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q85M : Word := 0x3333333333333333
abbrev q85G : Word := qGoal &&& q85M
abbrev q85W : List Word := projectDAGStock q85M qBase [0, 2, 3, 4, 5]
def q85F : Bound := (q85M, q85W, 7, q85G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q85Bin : BinLower q85M q85W q85G 7 := dagShiftLowerBin (width := 256) [qS16] q81Bin (by decide +kernel)
def q86M : Word := 0x333333330000000033333333
abbrev q86G : Word := qGoal &&& q86M
abbrev q86W : List Word := projectDAGStock q86M qBase [0, 2, 3, 4, 6]
def q86F : Bound := (q86M, q86W, 7, q86G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q86Bin : BinLower q86M q86W q86G 7 := dagShiftLowerBin (width := 256) [qS32, qS10, qS11, qS12, qS18] q81Bin (by decide +kernel)
def q87M : Word := 0x3333000033330000333300003333
abbrev q87G : Word := qGoal &&& q87M
abbrev q87W : List Word := projectDAGStock q87M qBase [0, 2, 3, 5, 6]
def q87F : Bound := (q87M, q87W, 7, q87G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q87Bin : BinLower q87M q87W q87G 7 := dagShiftLowerBin (width := 256) [qS34, qS6, qS7, qS22] q81Bin (by decide +kernel)
def q88M : Word := 0x11111111111111111111111111111111
abbrev q88G : Word := qGoal &&& q88M
abbrev q88W : List Word := projectDAGStock q88M qBase [2, 3, 4, 5, 6]
def q88F : Bound := (q88M, q88W, 7, q88G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q88Bin : BinLower q88M q88W q88G 7 := dagShiftLowerBin (width := 256) [qS37, qS16, qS38, qS21] q81Bin (by decide +kernel)
def q89M : Word := 0xf0f0f0f0000000000000000000000000f0f0f0f
abbrev q89G : Word := qGoal &&& q89M
abbrev q89W : List Word := projectDAGStock q89M qBase [0, 1, 3, 4, 7]
def q89F : Bound := (q89M, q89W, 8, q89G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q89Bin : BinLower q89M q89W q89G 8 := dagShiftLowerBin (width := 256) [qS20] q82Bin (by decide +kernel)
def q90M : Word := 0x3333333300000000000000000000000033333333
abbrev q90G : Word := qGoal &&& q90M
abbrev q90W : List Word := projectDAGStock q90M qBase [0, 2, 3, 4, 7]
def q90F : Bound := (q90M, q90W, 7, q90G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q90Bin : BinLower q90M q90W q90G 7 := dagShiftLowerBin (width := 256) [qS32, qS10, qS11, qS12, qS19, qS20] q81Bin (by decide +kernel)
def q91M : Word := 0x500050000050005050005000005000505000500000500050500050000050005
abbrev q91G : Word := qGoal &&& q91M
abbrev q91W : List Word := projectDAGStock q91M qBase [1, 3, 4, 6, 7]
def q91F : Bound := (q91M, q91W, 10, q91G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q91Bin : BinLower q91M q91W q91G 10 := dagShiftLowerBin (width := 256) [qS1, qS7, qS18, qS39] q83Bin (by decide +kernel)
def q92M : Word := 0x33003300330033000000000000000000330033003300330
abbrev q92G : Word := qGoal &&& q92M
abbrev q92W : List Word := projectDAGStock q92M qBase [0, 2, 4, 5, 7]
def q92F : Bound := (q92M, q92W, 9, q92G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92Bin : BinLower q92M q92W q92G 9 := dagShiftLowerBin (width := 256) [qS0, qS11, qS40, qS20, qS41] q84Bin (by decide +kernel)
def q93M : Word := 0x55555555555555555555555555555555
abbrev q93G : Word := qGoal &&& q93M
abbrev q93W : List Word := projectDAGStock q93M qBase [1, 2, 3, 4, 5, 6]
def q93F : Bound := (q93M, q93W, 9, q93G)
def q93E := unpackWitnesses q93W [50272, 313440, 577632, 843872, 1099844, 1364008]
abbrev q93N : List Word := normStock q93M q93W
def q93C : List Bound := [q10F, q18F, q88F, q26F, q55F, q78F, q54F]
def q93S : DagSample := (0x4024030580c26140901814000c05038140c0303830140144a061303058041208854301c000502211888420c068301222130301c0c050081405068141210088142a301a01422100c02030080488042080500c4630190c024201200412081408050220500442010885068221908824, 49)
def q93L : DagLinkList := dagExtractLinks 0xb0b0b0b0b0a9a8a19991909082644b41390e01 0x400f5144441170f45c28134e01935174c45c2413470212e0e4a42b2508c802e1e0c86831150ac44230c0f4202b0404c003f 8 3 12 5 1
def q93D : Forest := fun i => decodeNode 5 17 0x111168b8a45c480c99174a8b8583922159108c805c38321418850ac2846103d08158404c207e0 i
def q93T := dagTraceTagsBin q93M 49 (dagTagBases q93N 0x27f7e1e165dce0fdb70ffc3dcfd43e9b3fefdd81a320f1787d21fbff81e7e1ff0037f7a529 0x27f7ffe57ddcf2fdb36ffefdce443e495fffdffbbf27f97dfdb2fbffabe7f7ff7937f7b19c 49) 8 q93D
def q93St := dagTraceBin q93M q93N 8 q93D
def q93Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93A : DagMovesOK q93M q93G 256 q93Mv := dagMovesOfCheck (by decide +kernel)
def q93NB : Nat → List Bound := dagNodeBounds q93C.toArray 0x2e170b858ab343994a643198539588963d9706a06 0x81104480c46116508d1a022832cd434a42 9 3 3
def q93Ck := dagCheckNodeFast q93M q93G q93NB 18 q93St q93Mv q93L q93S q93T
def q93RA (token : Nat) : Bool :=
  let s := rootState q93N 8 token
  !dagAllowedRootBin q93M q93E s.2.1 || dagLocalBin q93M q93G (dagKnownClosesBin q93G q93C) s ||
  dagRefBin q93M 18 q93St q93Mv (fun p tok => dagFindLink (q93L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93RB0 : treeBlock 0 64 q93RA = true := by decide +kernel
theorem q93R : dagCheckRootsBin q93M q93G (dagKnownClosesBin q93G q93C) q93E (dagRefBin q93M 18 q93St q93Mv (fun p tok => dagFindLink (q93L p) tok) 0) q93N 8 = true := q93RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93B0 : treeBlock 0 16 q93Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93B16 : treeBlock 16 2 q93Ck = true := by decide +kernel
theorem q93Bf : treeBlock 0 18 q93Ck = true := (@treeBlock_merge 0 16 2 q93Ck q93B0 q93B16)
theorem q93Bk : treeBlock 0 18 (dagCheckNodeBin q93M q93G q93NB 18 q93St q93Mv q93L q93S q93T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q93Bf
theorem q93K : KnownBin q93C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q54Bin) q78Bin) q55Bin) q26Bin) q88Bin) q18Bin) q10Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93Bin : BinLower q93M q93W q93G 9 := by
  apply lowerDagBin _ _ _ _ q93A _ _ _ q93K _ (fun _ b hb => dagNodeBounds_mem b hb) q93R q93Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q93C.all (fun b => q93M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q94M : Word := 0x333333333333333300000000000000003333333333333333
abbrev q94G : Word := qGoal &&& q94M
abbrev q94W : List Word := projectDAGStock q94M qBase [0, 2, 3, 4, 5, 7]
def q94F : Bound := (q94M, q94W, 10, q94G)
def q94E := unpackWitnesses q94W [68228, 284712, 596100, 862340, 1132676, 1396776]
abbrev q94N : List Word := normStock q94M q94W
def q94C : List Bound := [q8F, q20F, q19F, q73F, q74F, q61F, q13F, q11F, q58F, q85F, q90F, q37F, q64F, q25F, q62F, q92F]
def q94S : DagSample := (0x22a0040c05029040340a21140b00824088c430380c0c10890140e1088508a41088c0623018880c241089408a4430984229050a808854180d060240a0d0c0700a090285430190c024181c088642209100844024060b01824080c0403008884100940204201402a140a810082500880422008140824100904205002810088440a0402810824, 59)
def q94L : DagLinkList := dagExtractLinks 0xbe0be0bc1bc0bc0ba1ba0ba0b81b61b60b60b60b60b60b60b60b22b01a84a04a00a00a009e19e09c19c09c09a19819619609038a38628227e264d6216205665034e14263e2383269032001 0x5e4306045c5e8405ec605c841504225a05c5d070d686c4e4305605c5a843d44435843956423524404c4305486c5245052c52d0840504704403c50c614e832c806d4c840ca05f4a850488404686e44862a4461b6449b0441be431c2429c04233e06136059300512403142029400231e0133c0633ec613cc53a68533a8331c4223804c36c5334849ae8413206e30c532e8492c841224321a4222a05f288532683324c62224502006e1ec639a8409c8321c4621a4509806f9606e1803f1603e9105392c5314853128431083384453864438c4398a433884318e4230e0530c0490a043080410603304023020130003f 12 5 13 6 1
def q94D : Forest := fun i => decodeNode 6 19 0x1172c6305107079086e90e5d211ba86c518a493184f4191e840390a06a100d43718862300525808cb63090c53210664013086298e8491c0dc3314c54248a841140be2a14c441988c620c8a0181b8363184462088a0100fc201f04853050860a0cc102982049040860810410198202304026080fc0 i
def q94T := dagTraceTagsBin q94M 59 (dagTagBases q94N 0x31bdfb8423e23f3f4fa6d25b8f9edecb6c75041bde3ff7c170dd27cef87c40bfe7ff80fff83fe800fffff4929 0x1dbefbb4e7ee3f3faea2d89bcfcede8b2e352c79dfbfefc774dd93d6fdff6fbff7ff9dfffdffeaedfffff7b9c 59) 9 q94D
def q94St := dagTraceBin q94M q94N 9 q94D
def q94Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 3, 2, 0, 7, 6, 5] 0 i.val)
def q94Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 3, 2, 0, 7, 6, 5] 0 i.val)
def q94Mv := dagMoves ([([qS32, qS7, qS19], q94Mp0, q94Mi0)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94A : DagMovesOK q94M q94G 256 q94Mv := dagMovesOfCheck (by decide +kernel)
def q94NB : Nat → List Bound := dagNodeBounds q94C.toArray 0xa50a50a32a30a21a11a109e39b39929729529419229208d58948187f27a57647427227026e26c26a26826626335f45c35755254d54944634153893443222992361f41961540f6078007 0x5605301b424321311201703bd320b45621801653640a580707010101021100f62017303211703db4123431a2420130127301cb4538126c91626ea43215809425702501945210a2609812369423a107feca958 12 4 4
def q94Ck := dagCheckNodeFast q94M q94G q94NB 49 q94St q94Mv q94L q94S q94T
def q94RA (token : Nat) : Bool :=
  let s := rootState q94N 9 token
  !dagAllowedRootBin q94M q94E s.2.1 || dagLocalBin q94M q94G (dagKnownClosesBin q94G q94C) s ||
  dagRefBin q94M 49 q94St q94Mv (fun p tok => dagFindLink (q94L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94RB0 : treeBlock 0 64 q94RA = true := by decide +kernel
theorem q94R : dagCheckRootsBin q94M q94G (dagKnownClosesBin q94G q94C) q94E (dagRefBin q94M 49 q94St q94Mv (fun p tok => dagFindLink (q94L p) tok) 0) q94N 9 = true := q94RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94B0 : treeBlock 0 16 q94Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94B16 : treeBlock 16 16 q94Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94B32 : treeBlock 32 16 q94Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94B48 : treeBlock 48 1 q94Ck = true := by decide +kernel
theorem q94Bf : treeBlock 0 49 q94Ck = true := (@treeBlock_merge 0 32 17 q94Ck (@treeBlock_merge 0 16 16 q94Ck q94B0 q94B16) (@treeBlock_merge 32 16 1 q94Ck q94B32 q94B48))
theorem q94Bk : treeBlock 0 49 (dagCheckNodeBin q94M q94G q94NB 49 q94St q94Mv q94L q94S q94T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q94Bf
theorem q94K : KnownBin q94C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q92Bin) q62Bin) q25Bin) q64Bin) q37Bin) q90Bin) q85Bin) q58Bin) q11Bin) q13Bin) q61Bin) q74Bin) q73Bin) q19Bin) q20Bin) q8Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94Bin : BinLower q94M q94W q94G 10 := by
  apply lowerDagBin _ _ _ _ q94A _ _ _ q94K _ (fun _ b hb => dagNodeBounds_mem b hb) q94R q94Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q94C.all (fun b => q94M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q95M : Word := 0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f
abbrev q95G : Word := qGoal &&& q95M
abbrev q95W : List Word := projectDAGStock q95M qBase [0, 1, 3, 4, 6, 7]
def q95F : Bound := (q95M, q95W, 11, q95G)
def q95E := unpackWitnesses q95W [66176, 328832, 594048, 860288, 1147008, 1409088]
abbrev q95N : List Word := normStock q95M q95W
def q95C : List Bound := [q52F, q9F, q51F, q82F, q89F, q11F, q41F, q16F, q10F, q12F, q40F, q42F, q66F, q67F, q43F, q68F]
def q95S : DagSample := (0x20c02016030500504830120c12010980c240308800140009005128148a08944305808a4430980884c140b05024060b0c06806090184c30190c024141a08864220920104044220108064104120804805108205020140224104025008108048048240208068100824108840220148201048209040240228100a0402414030080c0, 57)
def q95L : DagLinkList := dagExtractLinks 0xb682da0b682da0b682da0b682da0b682da0b682da0b606d80b602d80b602d80b602d80b50ad02b402d00b28eca0b206c61b106c21b082c20b082c20af0eba1ae06b80ad86b60ad06b40ad02b40ad02b40ad02b40ac86b20ac82b01ab0aac0aa0aa61a982a41a886a20a882a20a70e982a50a8c4a18e822a0827479a965e695163cc8e863628b16206868e0e6828a0437f8df837d09ea5790de02768dda072a1ca07091c206f0db446c09aa36a81a62679198363197c85c95609568d5a054154844f191543e38d7131249f3222c72b153c1dc00b4001 0xf0c6c0ee8404e60400ea03d0ee0351ec8300ec4300e00300ecc6c0ea8400eac400e083c1e68400e64400e803c0e64440e405c0e48400e206c0e0c6c0d44305de8501de8400ca4300de4280c64300c40200c24300dc06c0da05c0d604c6dcc620dcc420dac500d6c406d8c6e6d6c620d8c4e0d6c425ca8501ca8400d48304d285c0d284c5c88501c88404c84500c84404ac0500ac0400cc03c4d007c0d006c4ce05c0ce04c0cc03c0c68400ca8321c28304aa0410ba03d0c80350c6c401c28304c24405b804d0b803d7c485e7c28521c483e1c28326c445e6c24520c443e0c24329be05f9a80534be03f4a80330c44204c28400c28300c107c1bc8300bc4304b005c0900305ba8501ba8404ba4500ba44048e05008e0404bac500be8501b88406bcc6e6bac620bcc4e0bac426b88620b88420b0c484b085c0b707c4ae85009083c0b4c6d0b2c6c4aec4d4aec5c08ec4c0b084c4ae84d0ae83d1aac500aa8500a645008e44c0ac4440ab0500a8c500a406c08ec400a206c0a70504a047c0a006c7a48621a48426a44620a44426a206e6a00620a204e0a004249e07c09e06c19c03c09c02c09a05d09604d08e03d69ac6209ac4269406e09404e699053098c43096c5008ec4009406c49206c09205c690c6e68ec62090c4e08ec4258684118683108c02e58485118484108a83106c42208802e06402208284108683908483317c83106242207802e07402303402208305017c84006043047c05002a02077e86e77c86217e84e17c84205e43067e06e67c06207e04e07c04208043907e42105c01247c84107c83105a42207a02e02a022678c62078c4267646e07644e67507207505267007e07206c07005e06e04c56285016284016c83215a83046245006244006c43205a43044605143405004604103404006a03e05603d04803c06803906603506403203803102a030662c62062c4266086206084205e83065c46e65a46205c44e05a44295406f94406345404f44404305203d658c7e656c72058c5e056c52036c4d75487215485215284065447205445205244065007e94207205005e44205203604102804064e86f64c86e64a86364886204e84f04c84e04a84304884202883d647072047052744c72144c5264487204485264247e64047204245e04045203644d02844c63a07e63807203e06d03c06c03a05e03805203604d634c62034c4262e06f62c06e62a06203205d03005c02e04f02c04e02a04202803d522441122431126429124423118421422041022031026029024023018021012013622c62022c4262086302084301e83101042261c06e61a06361806201c04e01a04301804201602e014023008022813463213053612c63012c43a1086231085251084211083291046221045241044201043290e06f90c06e90a06390806220e05f20c05e20a05320805240e04f40c04e40a04340804200e03f00c03e00a033008032807053206c43606853006833a0445330444350443310442390405320404340403300402300201300003f 14 5 13 7 4
def q95D : Forest := fun i => decodeNode 7 20 0x6366d01ae46365f6205d01e5722256420530365163649214436213a6283962738621384183742636036330263301e334193201ab2620312102f4182e83e2d4282b6272a6212a4212a83e28636a7636274262641ea5222248282362823828212211f0271f0211f0361d0161d6211a62199628180361802e16627156211501714418930171341c92419928281121c8f2108f4188d0170d6210c2270c8290b0360b02f0b0260b2190a01f0a01c8a01a8a0190a621094210941809227092210962f0862908229082200802f0842787427074218742107829064290622f0622906036860360602f0602906026866210502e8502e0502785027050210501e8501484011846210342183418830270302183021030170301183621822190201f8201f02019820190241981011810098101f80 i
def q95T := dagTraceTagsBin q95M 57 (dagTagBases q95N 0x3ffea108df1cfc7cfcf25b9df1e7fb96541079ef8ffc24c1d27f9dfc7c6ea7ffe007fff0f8acfffffe8884 0x3ffead39df7cfc7dfcf89badfae7fc0654b1faefd7fa93c1d93fadfebeffffffeb6ffffdfffffffffedddd 57) 10 q95D
def q95St := dagTraceBin q95M q95N 10 q95D
def q95Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 5, 7, 6] 0 i.val)
def q95Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 5, 7, 6] 0 i.val)
def q95Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 5, 6, 7] 0 i.val)
def q95Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 5, 6, 7] 0 i.val)
def q95Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 5, 7, 6] 0 i.val)
def q95Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 4, 2, 3, 1, 5, 7, 6] 0 i.val)
def q95Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 2, 4, 3, 5, 6, 7] 0 i.val)
def q95Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 2, 4, 3, 5, 6, 7] 0 i.val)
def q95Mp4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 2, 4, 3, 5, 7, 6] 0 i.val)
def q95Mi4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 2, 4, 3, 5, 7, 6] 0 i.val)
def q95Mp5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 5, 6, 7] 0 i.val)
def q95Mi5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 5, 6, 7] 0 i.val)
def q95Mp6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 5, 7, 6] 0 i.val)
def q95Mi6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 5, 7, 6] 0 i.val)
def q95Mp7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 4, 2, 0, 1, 5, 6, 7] 0 i.val)
def q95Mi7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 4, 2, 0, 1, 5, 6, 7] 0 i.val)
def q95Mp8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 3, 2, 4, 0, 5, 6, 7] 0 i.val)
def q95Mi8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 0, 2, 1, 3, 5, 6, 7] 0 i.val)
def q95Mp9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 3, 2, 4, 0, 5, 7, 6] 0 i.val)
def q95Mi9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 0, 2, 1, 3, 5, 7, 6] 0 i.val)
def q95Mv := dagMoves ([([qS20], q95Mp0, q95Mi0), ([qS10], q95Mp1, q95Mi1), ([qS10, qS20], q95Mp2, q95Mi2), ([qS17, qS12], q95Mp3, q95Mi3), ([qS17, qS12, qS20], q95Mp4, q95Mi4), ([qS15], q95Mp5, q95Mi5), ([qS15, qS20], q95Mp6, q95Mi6), ([qS15, qS10], q95Mp7, q95Mi7), ([qS17, qS6, qS12], q95Mp8, q95Mi8), ([qS17, qS6, qS12, qS20], q95Mp9, q95Mi9)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q95A : DagMovesOK q95M q95G 256 q95Mv := dagMovesOfCheck (by decide +kernel)
def q95NB : Nat → List Bound := dagNodeBounds q95C.toArray 0x1680b315982cc1660b19d886c41611b085806c01600af8d74ab835c0ad8d6c2b07553a82d34e947482a315146883431a1850867e73e19e8ce8e7053539994c86641311980cbc65a52d0960cb025812b194949ca4691f48d2c5921ef0d284a4116008fc47d13dcdea4f327893b51d82e9371b3849b8ad57673b2918aac055daae496e4b525a0ac115e2ab4532a8553e49b44c1a4991c88a44322018f887753a19c10d8869332a17d8b2c51824c118c82a3981b18c905aa27611a07d032c12706a8214088004 0xdcdc212115111751dc1971029015063251811043212dc21f2510f5061012202b7a653a8144a037951794132070145010351632064701e150116602184176a36dc2401014702196b5102a3605129401152069380275023841602043020402335201e021572b6025614015323eb06701652143510250264603262032b032065265307814307714320b96143024a6230515017806175816302401501674302360142402340325140326514032437024310243024302 13 4 4
def q95Ck := dagCheckNodeFast q95M q95G q95NB 121 q95St q95Mv q95L q95S q95T
def q95RA (token : Nat) : Bool :=
  let s := rootState q95N 10 token
  !dagAllowedRootBin q95M q95E s.2.1 || dagLocalBin q95M q95G (dagKnownClosesBin q95G q95C) s ||
  dagRefBin q95M 121 q95St q95Mv (fun p tok => dagFindLink (q95L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q95RB0 : treeBlock 0 64 q95RA = true := by decide +kernel
theorem q95R : dagCheckRootsBin q95M q95G (dagKnownClosesBin q95G q95C) q95E (dagRefBin q95M 121 q95St q95Mv (fun p tok => dagFindLink (q95L p) tok) 0) q95N 10 = true := q95RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q95B0 : treeBlock 0 16 q95Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q95B16 : treeBlock 16 16 q95Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q95B32 : treeBlock 32 16 q95Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q95B48 : treeBlock 48 16 q95Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q95B64 : treeBlock 64 16 q95Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q95B80 : treeBlock 80 16 q95Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q95B96 : treeBlock 96 16 q95Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q95B112 : treeBlock 112 9 q95Ck = true := by decide +kernel
theorem q95Bf : treeBlock 0 121 q95Ck = true := (@treeBlock_merge 0 64 57 q95Ck (@treeBlock_merge 0 32 32 q95Ck (@treeBlock_merge 0 16 16 q95Ck q95B0 q95B16) (@treeBlock_merge 32 16 16 q95Ck q95B32 q95B48)) (@treeBlock_merge 64 32 25 q95Ck (@treeBlock_merge 64 16 16 q95Ck q95B64 q95B80) (@treeBlock_merge 96 16 9 q95Ck q95B96 q95B112)))
theorem q95Bk : treeBlock 0 121 (dagCheckNodeBin q95M q95G q95NB 121 q95St q95Mv q95L q95S q95T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q95Bf
theorem q95K : KnownBin q95C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q68Bin) q43Bin) q67Bin) q66Bin) q42Bin) q40Bin) q12Bin) q10Bin) q16Bin) q41Bin) q11Bin) q89Bin) q82Bin) q51Bin) q9Bin) q52Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q95Bin : BinLower q95M q95W q95G 11 := by
  apply lowerDagBin _ _ _ _ q95A _ _ _ q95K _ (fun _ b hb => dagNodeBounds_mem b hb) q95R q95Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q95C.all (fun b => q95M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q96M : Word := 0x33333333000000003333333300000000333333330000000033333333
abbrev q96G : Word := qGoal &&& q96M
abbrev q96W : List Word := projectDAGStock q96M qBase [0, 2, 3, 4, 6, 7]
def q96F : Bound := (q96M, q96W, 10, q96G)
def q96E := unpackWitnesses q96W [68228, 276504, 596100, 862340, 1149060, 1411140]
abbrev q96N : List Word := normStock q96M q96W
def q96C : List Bound := [q53F, q17F, q31F, q90F, q51F, q86F, q70F, q9F, q11F, q71F, q34F, q32F, q35F]
def q96S : DagSample := (0x104920124004800220225006130184822130305042214229008a4488450c161088c0623018880c24030984231108c02231088c008854180d060240a0d0c0700a090285430190c024181c088642209201040a45029048048041202050201408814040250081080500a8502a04020940220108802050209040241081400a0402414030080c0, 59)
def q96L : DagLinkList := dagExtractLinks 0x9e09e09e09e09e09e09e09e09e09e09e09b39659339309219029008f18f08e18e08e08b38838268117f27f07f07f07e17e07c27a27a07a07a07827627516f66695f75875535505054d34b241a3983633152f22691f714b07d016001 0xe086168420740183d2106e485d68422390171a0088ed8c0f4860b32181b8080e98c06c430390301cc180e10c0ec840b40301c4181d90816c4607742f3b2148dc8bc6c452b502f598148dc8616c860364201a9181d10c0684603483019a182c80d86204cb2036190130c40c8608616b420979180908445202e1a0111851c1b98a0d6850ae2381190c26484156070590180a0081b98c4d886e6b431171188888605806e2b03117c182b90c25c841a72174c90889c05c320222d22c9610c484025568612b420901088a805c28022298311411b89c0c44c07c2502e7221c1910a0c0840a423812114080881340701a0280e8130500804906223431112100848dc404629c0374c81887c09abe8501f228098140798dc3ac6213626ae1188700c42645c1b03e0d4189650c432462180370b81b4580d82a06514031098137488c2a44414c218c90184480821803109009894188450c6208410f231041088380dc1a0630c0310580b8280460802209831e421892108510462082214381be180dd0a0638403103813c1809c0a0430402101b14f088a684433820298100cc040260003f 12 4 13 6 2
def q96D : Forest := fun i => decodeNode 6 19 0x6305ec60b20c144182421844840848c0ec181a4303404c540c8a51c1283020841408b2790c4f4209a02e360c4611b8c0311807c2c0b85c188943112840248dc49188922810c6e1d8c438188703e0d062148c4281b850368a06c140ca2818850268b0620d0c61a10432310606e0c0c6181883017060230e0c61110820278404e080861010826298203304026080fc0 i
def q96T := dagTraceTagsBin q96M 59 (dagTagBases q96N 0xfe9ff8420f91f9fd5a7525bbecf6f08f85f041cef1ffee973dd27e37c3c41cf87ff80fffc77c600fffffa494 0x3df3ffb4e4ff1f9fc5a3089b9ee76f797a1f2c7eefdffee973dd93ef7efefbdfe7ffb67fff7fdef3fffffbdcd 59) 9 q96D
def q96St := dagTraceBin q96M q96N 9 q96D
def q96Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 5, 7, 6] 0 i.val)
def q96Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 5, 7, 6] 0 i.val)
def q96Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 5, 6, 7] 0 i.val)
def q96Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 5, 6, 7] 0 i.val)
def q96Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 5, 7, 6] 0 i.val)
def q96Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 5, 7, 6] 0 i.val)
def q96Mv := dagMoves ([([qS20], q96Mp0, q96Mi0), ([qS15], q96Mp1, q96Mi1), ([qS15, qS20], q96Mp2, q96Mi2)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96A : DagMovesOK q96M q96G 256 q96Mv := dagMovesOfCheck (by decide +kernel)
def q96NB : Nat → List Bound := dagNodeBounds q96C.toArray 0x8410821041983104608409811022044017d6fa1f0bd97a2f25e0bc0780f01dcbb8762e35c0b796e2da5ad351676cc594b28642c4988310612bb16d2ae50a99125a1e3f878cde98e2ca4d87f8c713a19c1b006 0x281270133801720864538790695041110475201c2a21435b20713021b21b5280113421a26085160274343076390645a956042a621354635016023514096354903564 11 3 4
def q96Ck := dagCheckNodeFast q96M q96G q96NB 60 q96St q96Mv q96L q96S q96T
def q96RA (token : Nat) : Bool :=
  let s := rootState q96N 9 token
  !dagAllowedRootBin q96M q96E s.2.1 || dagLocalBin q96M q96G (dagKnownClosesBin q96G q96C) s ||
  dagRefBin q96M 60 q96St q96Mv (fun p tok => dagFindLink (q96L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96RB0 : treeBlock 0 64 q96RA = true := by decide +kernel
theorem q96R : dagCheckRootsBin q96M q96G (dagKnownClosesBin q96G q96C) q96E (dagRefBin q96M 60 q96St q96Mv (fun p tok => dagFindLink (q96L p) tok) 0) q96N 9 = true := q96RB0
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
theorem q96B48 : treeBlock 48 12 q96Ck = true := by decide +kernel
theorem q96Bf : treeBlock 0 60 q96Ck = true := (@treeBlock_merge 0 32 28 q96Ck (@treeBlock_merge 0 16 16 q96Ck q96B0 q96B16) (@treeBlock_merge 32 16 12 q96Ck q96B32 q96B48))
theorem q96Bk : treeBlock 0 60 (dagCheckNodeBin q96M q96G q96NB 60 q96St q96Mv q96L q96S q96T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q96Bf
theorem q96K : KnownBin q96C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q35Bin) q32Bin) q34Bin) q71Bin) q11Bin) q9Bin) q70Bin) q86Bin) q51Bin) q90Bin) q31Bin) q17Bin) q53Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96Bin : BinLower q96M q96W q96G 10 := by
  apply lowerDagBin _ _ _ _ q96A _ _ _ q96K _ (fun _ b hb => dagNodeBounds_mem b hb) q96R q96Bk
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
def q97M : Word := 0x33003300330033003300330033003300330033003300330033003300330033
abbrev q97G : Word := qGoal &&& q97M
abbrev q97W : List Word := projectDAGStock q97M qBase [0, 2, 4, 5, 6, 7]
def q97F : Bound := (q97M, q97W, 9, q97G)
def q97E := unpackWitnesses q97W [68228, 313440, 600196, 870532, 1149060, 1425504]
abbrev q97N : List Word := normStock q97M q97W
def q97C : List Bound := [q8F, q16F, q21F, q13F, q59F, q62F, q70F]
def q97S : DagSample := (0x223002215221142214028540a14080c0403008884804102914c064300902050201408814221908824100850081080500a8502a0408140824100904205002211028100a04209002810090480c040300c0a0, 36)
def q97L : DagLinkList := dagExtractLinks 0xcc61 0x1493043f 4 2 7 2 1
def q97D : Forest := fun i => decodeNode 2 9 0x4960afc i
def q97T := dagTraceTagsBin q97M 36 (dagTagBases q97N 0x971fc9ee783c632ddfa0f8f61fffc671fe1e5f897fff17fffe9328 0xa35ff9ee753de38ddfad7bf77fffee7dff7e5fa43fffaffffef99d 36) 8 q97D
def q97St := dagTraceBin q97M q97N 8 q97D
def q97Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q97A : DagMovesOK q97M q97G 256 q97Mv := dagMovesOfCheck (by decide +kernel)
def q97NB : Nat → List Bound := dagNodeBounds q97C.toArray 0x10d906 0x43422d48 7 3 3
def q97Ck := dagCheckNodeFast q97M q97G q97NB 3 q97St q97Mv q97L q97S q97T
def q97RA (token : Nat) : Bool :=
  let s := rootState q97N 8 token
  !dagAllowedRootBin q97M q97E s.2.1 || dagLocalBin q97M q97G (dagKnownClosesBin q97G q97C) s ||
  dagRefBin q97M 3 q97St q97Mv (fun p tok => dagFindLink (q97L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q97RB0 : treeBlock 0 64 q97RA = true := by decide +kernel
theorem q97R : dagCheckRootsBin q97M q97G (dagKnownClosesBin q97G q97C) q97E (dagRefBin q97M 3 q97St q97Mv (fun p tok => dagFindLink (q97L p) tok) 0) q97N 8 = true := q97RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q97B0 : treeBlock 0 3 q97Ck = true := by decide +kernel
theorem q97Bf : treeBlock 0 3 q97Ck = true := q97B0
theorem q97Bk : treeBlock 0 3 (dagCheckNodeBin q97M q97G q97NB 3 q97St q97Mv q97L q97S q97T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q97Bf
theorem q97K : KnownBin q97C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q70Bin) q62Bin) q59Bin) q13Bin) q21Bin) q16Bin) q8Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q97Bin : BinLower q97M q97W q97G 9 := by
  apply lowerDagBin _ _ _ _ q97A _ _ _ q97K _ (fun _ b hb => dagNodeBounds_mem b hb) q97R q97Bk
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
def q98M : Word := 0x333300003333000033330000333300003333000033330000333300003333
abbrev q98G : Word := qGoal &&& q98M
abbrev q98W : List Word := projectDAGStock q98M qBase [0, 2, 3, 5, 6, 7]
def q98F : Bound := (q98M, q98W, 10, q98G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q98Bin : BinLower q98M q98W q98G 10 := dagShiftLowerBin (width := 256) [qS15, qS31, qS21] q96Bin (by decide +kernel)
def q99M : Word := 0x555500005555000055550000555500005555000055550000555500005555
abbrev q99G : Word := qGoal &&& q99M
abbrev q99W : List Word := projectDAGStock q99M qBase [1, 2, 3, 5, 6, 7]
def q99F : Bound := (q99M, q99W, 9, q99G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q99Bin : BinLower q99M q99W q99G 9 := dagShiftLowerBin (width := 256) [qS7, qS29, qS18] q93Bin (by decide +kernel)
def q100M : Word := 0x1111111111111111111111111111111111111111111111111111111111111111
abbrev q100G : Word := qGoal &&& q100M
abbrev q100W : List Word := projectDAGStock q100M qBase [2, 3, 4, 5, 6, 7]
def q100F : Bound := (q100M, q100W, 10, q100G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q100Bin : BinLower q100M q100W q100G 10 := dagShiftLowerBin (width := 256) [qS37, qS42, qS21] q94Bin (by decide +kernel)
def q101M : Word := 0xffffffffffffffffffffffffffffffff
abbrev q101G : Word := qGoal &&& q101M
abbrev q101W : List Word := projectDAGStock q101M qBase [0, 1, 2, 3, 4, 5, 6]
def q101F : Bound := (q101M, q101W, 11, q101G)
def q101E := unpackWitnesses q101W [49760, 312416, 575584, 839776, 1106016, 1361988, 1626152]
abbrev q101N : List Word := normStock q101M q101W
def q101C : List Bound := [q82F, q87F, q18F, q54F, q84F, q81F, q93F]
def q101S : DagSample := (0x6070503822130144a0613014420c16010480884c140b0502422150603418092211888420182c301a018240a0d0c0700a090184c30190c024081405068221908824402110088142a301a01422080c0403008884100920104201201108804230088201402914c064300900209201200412081408050220500241008845068221908824, 58)
def q101L : DagLinkList := dagExtractLinks 0xcc61 0xa0cc819807f 4 2 12 2 1
def q101D : Forest := fun i => decodeNode 2 14 0x20cd03341fc i
def q101T := dagTraceTagsBin q101M 58 (dagTagBases q101N 0x3fc0d218fc7dbe7eb3c3ddcbe1fbfd5f979effff87dc049302467bfe7ecf5bed23f3bbe1fbffffff807d9fc303f3fffdf4cd29 0x3fdbd279fdfdbe7eb9f5ddebf7fbfd5fc3aeffffdfdc2093b65ebbfffeff5bed99f5bbf7fbffffff96fd9fef7ff3fffdf6659c 58) 10 q101D
def q101St := dagTraceBin q101M q101N 10 q101D
def q101Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q101A : DagMovesOK q101M q101G 256 q101Mv := dagMovesOfCheck (by decide +kernel)
def q101NB : Nat → List Bound := dagNodeBounds q101C.toArray 0x16da86 0x14588a9d18 7 3 3
def q101Ck := dagCheckNodeFast q101M q101G q101NB 3 q101St q101Mv q101L q101S q101T
def q101RA (token : Nat) : Bool :=
  let s := rootState q101N 10 token
  !dagAllowedRootBin q101M q101E s.2.1 || dagLocalBin q101M q101G (dagKnownClosesBin q101G q101C) s ||
  dagRefBin q101M 3 q101St q101Mv (fun p tok => dagFindLink (q101L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q101RB0 : treeBlock 0 64 q101RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q101RB64 : treeBlock 64 64 q101RA = true := by decide +kernel
theorem q101R : dagCheckRootsBin q101M q101G (dagKnownClosesBin q101G q101C) q101E (dagRefBin q101M 3 q101St q101Mv (fun p tok => dagFindLink (q101L p) tok) 0) q101N 10 = true := (@treeBlock_merge 0 64 64 q101RA q101RB0 q101RB64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q101B0 : treeBlock 0 3 q101Ck = true := by decide +kernel
theorem q101Bf : treeBlock 0 3 q101Ck = true := q101B0
theorem q101Bk : treeBlock 0 3 (dagCheckNodeBin q101M q101G q101NB 3 q101St q101Mv q101L q101S q101T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q101Bf
theorem q101K : KnownBin q101C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q93Bin) q81Bin) q84Bin) q54Bin) q18Bin) q87Bin) q82Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q101Bin : BinLower q101M q101W q101G 11 := by
  apply lowerDagBin _ _ _ _ q101A _ _ _ q101K _ (fun _ b hb => dagNodeBounds_mem b hb) q101R q101Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q101C.all (fun b => q101M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q102M : Word := 0x3333333333333333333333333333333333333333333333333333333333333333
abbrev q102G : Word := qGoal &&& q102M
abbrev q102W : List Word := projectDAGStock q102M qBase [0, 2, 3, 4, 5, 6, 7]
def q102F : Bound := (q102M, q102W, 12, q102G)
def q102E := unpackWitnesses q102W [68228, 313440, 596100, 862340, 1132676, 1411204, 1687648]
abbrev q102N : List Word := normStock q102M q102W
def q102C : List Bound := [q84F, q94F, q100F, q51F, q53F, q96F, q98F, q97F]
def q102S : DagSample := (0x22301088c0623018880c2403098142a0221506034180902834301c028240a150c0643009060702219088244021060b0c068060902030100c02221201040a4530190c024201202050201408814141a0886422090100940204201402a140a810082500880422008140824100904205002211028100a04209002810090480c040300c0a0, 58)
def q102L : DagLinkList := dagExtractLinks 0x10840e1 0x7655130c7f 5 2 7 2 1
def q102D : Forest := fun i => decodeNode 3 10 0xb2689867f8 i
def q102T := dagTraceTagsBin q102M 58 (dagTagBases q102N 0x3f8423e3fe47ee79e4b75e3a67b77e24104ff76f1ffff2e93e7e3ef87fff7ff80cf1ffe1e7ffffbc44ffffc407fffffff49328 0x3fb4e7ebffc7ee70f1375efa73b77f04b1d7ff6fdffff2ec9ebefefdffff7ffadcf7fff7e7ffffbd127fffeafffffffff7b99d 58) 11 q102D
def q102St := dagTraceBin q102M q102N 11 q102D
def q102Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q102A : DagMovesOK q102M q102G 256 q102Mv := dagMovesOfCheck (by decide +kernel)
def q102NB : Nat → List Bound := dagNodeBounds q102C.toArray 0xa24111008 0x443444ba143bba708b 9 4 3
def q102Ck := dagCheckNodeFast q102M q102G q102NB 4 q102St q102Mv q102L q102S q102T
def q102RA (token : Nat) : Bool :=
  let s := rootState q102N 11 token
  !dagAllowedRootBin q102M q102E s.2.1 || dagLocalBin q102M q102G (dagKnownClosesBin q102G q102C) s ||
  dagRefBin q102M 4 q102St q102Mv (fun p tok => dagFindLink (q102L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q102RB0 : treeBlock 0 64 q102RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q102RB64 : treeBlock 64 64 q102RA = true := by decide +kernel
theorem q102R : dagCheckRootsBin q102M q102G (dagKnownClosesBin q102G q102C) q102E (dagRefBin q102M 4 q102St q102Mv (fun p tok => dagFindLink (q102L p) tok) 0) q102N 11 = true := (@treeBlock_merge 0 64 64 q102RA q102RB0 q102RB64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q102B0 : treeBlock 0 4 q102Ck = true := by decide +kernel
theorem q102Bf : treeBlock 0 4 q102Ck = true := q102B0
theorem q102Bk : treeBlock 0 4 (dagCheckNodeBin q102M q102G q102NB 4 q102St q102Mv q102L q102S q102T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q102Bf
theorem q102K : KnownBin q102C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q97Bin) q98Bin) q96Bin) q53Bin) q51Bin) q100Bin) q94Bin) q84Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q102Bin : BinLower q102M q102W q102G 12 := by
  apply lowerDagBin _ _ _ _ q102A _ _ _ q102K _ (fun _ b hb => dagNodeBounds_mem b hb) q102R q102Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q102C.all (fun b => q102M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q103M : Word := 0x5555555555555555555555555555555555555555555555555555555555555555
abbrev q103G : Word := qGoal &&& q103M
abbrev q103W : List Word := projectDAGStock q103M qBase [1, 2, 3, 4, 5, 6, 7]
def q103F : Bound := (q103M, q103W, 12, q103G)
def q103E := unpackWitnesses q103W [68740, 313440, 596100, 862340, 1132676, 1411204, 1687648]
abbrev q103N : List Word := normStock q103M q103W
def q103C : List Bound := [q18F, q78F, q10F, q49F, q52F, q100F, q79F, q22F, q14F, q99F, q12F, q26F, q93F, q44F, q55F, q77F, q80F, q83F, q69F, q91F, q54F, q60F, q63F]
def q103S : DagSample := (0x7228103010240c0902024108643012100300414008c01038080e030300304814120308820160806800140c03003058181c030480c26060b0502c030881814140e050300c0e0c05022150144a05228c0700c16040240209018884225030984229050a84231088c422300c0e02211888420c068301222130301c0c050081405068141210088142a301a01422100c02030201080c4630190c024081408050220505068221908824080490082080500c860320880480422100880520804120824100904205004221028100a04209004820110880c040300c0a0, 96)
def q103L : DagLinkList := dagExtractLinks 0x11182230446088c11106220442188031002200440088011002200440088011002200440088011002200440088011002200440088010e8e1d0438186850c0a170c2c185430a82121c1c482c7050608140c280c7000dff0bfa27f02fd09f90bf017dc2fb81f703ec17d80fb01f603ea17d02f985f303e607cc0f981f20be217bc4f781ef03de07b06f585ea0bd0279c2f305e603ca17940f281e40bc8078c2f181e113be27782ef01de03bc07780ef01de03bc07780ee85dd03ba07740ee81dd03ba07740ee05db0bb607682ec85d713ae075c0eb05d603aa17486e885cf139e072c8e489c7138836fcadba1b22b5e36ac8d505a8134e169c0d0999c2b2a76486c695882b0a36086bf8d7e0af825e84bc097232dc45b42b4916712c645882b085600ac005784ae095c02b425604aa8d540aa425388a39d41327854e469a1530225a34a0a928d202a36546068b8513221c5438087010c1214242048385060a0a141408281040a06140447f88fb21ec53d807a08f119d2839486f1cdd09ba0336061a8bc397042bd25514a6213c8260c489c8f11164218a3e287630da918d42e1c5728aa2140a268c4a1888611001bb42f4040f059404b40140001 0x1d244074b101d3050f28105ca0317400a5d1460739181ae42073a13bc804273d181ccc6c734141ca8606e2103c444072b109c844e719109bc04e72d183b7050711101c8460725181c206cf14141c486071d181c4c407001b3b4c417080f9c0032708181c04606f81b1bc4606f5183b10506eb101bac506ec141b84316e3101b9050ecb101ac04d6d90c7aac5d6a8135b6c406d11b1b043c6c91b1b70506d4141b28406c4141ae83e6bc141ac4406a9101aa840698101ac83e6900c9aac406a21f1a645c691171a6440691101a6c40692101a2450d4b1436ec606691816e4405a90c1984605a114399460d2c14362c5068a143a044c6810f39746065a1c19e08ce701319c03c66a0cf9203fe180cd9202f61808d9b460d3c14366c5066214788041c18101840316580a59484e649181604424e90c380042655181904704d908193460d241459084ee081098e43f63d1818cc7c62a1b588c4261a1815e84260913b7c4425d013989460d04141848705721017e44061d183450516131098044e5f11097a06c5c8139834606011c17806cdf51817ec405f21c37647c5d81b33ec415e91815a4325e00f9760325d51833d0505c91c36cc505b918166450db41416c4605911016a4605a11c1624505c21456e8315c51816cc405bc1456cc425aa1396884356013b0604259a0c56042f57908d5602e59310167050593101628415710c561460d1c1415f460d0c1415cc405681b1580605610855605055c14350c404c91b15402c5411013005d53914106050cb31b54c4404b01752a05d5291415242853a0c94843f5110cd3a42dca31b54c840c0a0cb3844d4e10b52805d4081055083e5190fd424334981350403e4000cd4f0505331014a8415010c52405d5251833905051a1414546050b14140c404f91f13c43c4ec14138c414da0f92205d4d21292e8323f80cb16c7c4b2101284503f0101320384c20f9264403e80c92f0594b31092a84e4911090e0424a3105268404920c92242d3e00c91c8594820e51283147a0ed1d0594631091a84e44a10918c5a45a1b51486c44a169108564391b10c04c43a0c90a03e4321010a06c4220f90683241c14104040411101028503f11b1008503e91b103050403140f846c3d8170ff0593f3108fa8423e1108f404e3d9140f406cbac14690c42ae210ae9461a3c14ab6c523ca148e44523c01b4ee05e37814ab48513b20ccdc4502d10c8ed461a5414abcc523aa178e8853369148b04403980fadb460a1c142aac50b92144da4702a91008643039108ac8041978100c80311780c0e202e3300b0e0029378088dd050a33106ae84136a0ced803fb480faca0339800c8d402f31808cd9460a14144d684e3511c0a84422010c2c404234c140d043f3390f8cc43232d18283051323108c687029a108c444e309108c006c2f813ab28512f20c4b44602b9140a002eacd180bac402c91c0ac4502f4144bac422e2138b68432c1180aa44229013a5e0422d414698c422ca10cb083128813a600422bc14288c402b2104aa8312a10bca64232700b8a4421288180a1051a5b1089e44e270108988502520c88c4501801406c04c9f31f66ec7c24a102548322291407c06d1b81b054041a680f89a0392641409683e2211007a05d1600f85203325414492c422421388e8432191087805d1a8138680431781088d05022b1048884021a0c88443f2090cc8042d1d81745603e1400cc7f0591f310c7a8421e20c8764421981084e0321d312c72c491b31047084b1ba0cc6cc501a908868c421991b04c4421901386203c1841405e8321700f85a84e1611085604215414852c521421484e46c1311484a05e90c1461ec428ba10a4844e91910e0c4421081843c0430b80c41e021120064460130300444505189310e3284310a0cc3a4420b10c8400430f80ce3b0508731062a8410f20cc3a4600a90c81c4228e00fe3603e8d00ce120320e00bc3602e0d008c120220cc14620c420c210c2e8310b11802a4420a013a120420980b80c02209414422c430821081e8320711081a05d0601701604e05010c120420400f80e0330300ca08c4180a0ce0443302908c080510180cc0402300804c0007f 15 5 13 8 1
def q103D : Forest := fun i => decodeNode 8 21 0x20a1c7460cca3064c1431e8c187460c1a305fb102fc0c17a460bc0365e5182ea0a16f050af82850c14281081410509f8284e20fa518812687c8a6203ea101f50a0e643c720463800f1c28c0dc8516e014b75181b28c0d684e6ba3034b1f1a50dad146065a30323109928c0c6470636203121c1888c0c203e6101930d181808e0c14605a828acb1096509cb2843598282b310159082ad46055a302a3101500d8a8421528282780b1388509083e4582822310111082894604342821d181098a084c404223e2110f10a0a082c414141f20a129000707e83e3e82c9eb108f509c7ac413c4201e20c8f085a788393b41d9d4164e509c72c5a384369c21b0e10b470856384191a2100cc0d86683e32828181100b20a052c502982c943108a108450442282281301b0990a44806d2402f125184890bc448532201f1090887c05c3e0291f0110fc140790663d4601d4270e91c0760a03843f1c21f0e10c8728c036c421b4380d91386c8843606c1b0270dc144618843084e184218c41445d0862e831178280b2104590622c42f162118b1084540c02b051142270a010850072250501141f08c144418842084e104218841403d8821e8400f4190790fc3c8661e42d0f82c87310c390841c8320e22107312c358921a84b0d41986b1403084418c420b2360581382c078170500a4190500f82909c124420902104c148218a41085208236041148200bc1001906009834144150660a0430501982a0cc108c00802f0401702008c120a206843034188191800c8840604e0301701c144098860484202419011108080ba0405c0202701010c080840403e020198100c808846020510101980808c040260207f00 i
def q103T := dagTraceTagsBin q103M 96 (dagTagBases q103N 0x7ffff4df9fff0f0b3fc9cee7fbfff22f795370ff8d33fddf7df83b3596afd367fefe3fff867f41e0673fc83cf1d7e1ffbacfae11e9ceffc0ce3ffe1ef9011ffe27f037f7127efff14786ffffde00ffffffe91328 0x7ffff4df9fffff2bbff9cee77bbff04f7c5136ffbd39fddf3f78fb2196afc92bfeff5ffffffafffdf7bfc9fef7d7f7ffcdd5efb2ebeeffd5ceffff7ee5e72ffe6ff837f7493efffafaffffffff57ffffffefb99d 96) 11 q103D
def q103St := dagTraceBin q103M q103N 11 q103D
def q103Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 3, 2, 7, 6, 5, 4] 0 i.val)
def q103Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 3, 2, 7, 6, 5, 4] 0 i.val)
def q103Mv := dagMoves ([([qS7, qS29, qS18], q103Mp0, q103Mi0)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103A : DagMovesOK q103M q103G 256 q103Mv := dagMovesOfCheck (by decide +kernel)
def q103NB : Nat → List Bound := dagNodeBounds q103C.toArray 0xbc06f00bb8aee0bb46ec1bac6ea1ba82e91ba42e90b9cae61b946e50b942e50b942e50b942e50b906e40b8c6e21b882e11b716da2b646d54b452cd4b2cacb0b286c73b10ec13b006bf1af86bc2ae4eb90ae06b71ad4ab14ab8eab3aa0ea53a8529d4a6ca9a1a5ce952a4ca912a3528c1a2c6883a1127e69f0a7b19e867829d8a7429cc67219bce6e19b466b29a866a09a4668199c6661990a61398065f197c25d296ca5a1964656394ce530940e4f193c24f0930e48491124048f4e3c18e8a3828d8a3428b9a2b389d2243884e1d4868e164854613283960b38159ff67e95f467bd5ec37999e247791da47555d3273d1cb47249c6370cdc036ed5b926d51ae76a91a6468199d3668d9826589933640d8c4624d86360cd7e55ddd7435bd56b458a55d5559d542544d4e3525546350cd3e54ecd3744c1d2c4499923347951a4455512343cd0c34211053408cff33ed0f653c54ec5395ce053710d75341cca630a0bd52e50b092a98a46275c97624948d5219c7f71ed07921d506f619a4606165c527139048610d43e50e543450b5c28508981b7051c0d701d8007 0x33884218c01008085084b284e03a02409c022ac0b09c412082821c205804b1d8c30a400300c6384023004139cca508eb1180b5082752c0620048018454004210448590a0594ea00d0a5ace0080401896502c4803403104200a8004344d0204c49601120021880131c201a040185006a05200900009a483cc14094010041494e03854a408e13acc0128260aca7008a702ca208ce429c2b0044b38ca01046b5848502c2462ce928c851ad040810b011270046a5982219029000c2300c1184ca81cc2518e3304e60a8a710d0031086185615086618560310c231c06118221a0c2004660804141caa480a70312a1a42a81d02510c5018a13810220c860046b285490118b3886502c882a401201210142a200a9020850140c225a3410a061469011250154920168200681002b3102b00c204802408cc4300e6010e602868101430a00a189002a902090060a004500612858653c024958a624a3380815140c38e402b8e429c4b31541231238a4a371c853846b62ca920468011211b10401868098850894c30cae19c4620c462184828c5531ca9018e50058920c8602461484aa0308c218a048d2520125610603112501103081e248474414800a8492900f030c32a98920e292158e1ce25231234944c198850248c1ce2c490a3 14 4 5
def q103Ck := dagCheckNodeFast q103M q103G q103NB 234 q103St q103Mv q103L q103S q103T
def q103RA (token : Nat) : Bool :=
  let s := rootState q103N 11 token
  !dagAllowedRootBin q103M q103E s.2.1 || dagLocalBin q103M q103G (dagKnownClosesBin q103G q103C) s ||
  dagRefBin q103M 234 q103St q103Mv (fun p tok => dagFindLink (q103L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103RB0 : treeBlock 0 64 q103RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103RB64 : treeBlock 64 64 q103RA = true := by decide +kernel
theorem q103R : dagCheckRootsBin q103M q103G (dagKnownClosesBin q103G q103C) q103E (dagRefBin q103M 234 q103St q103Mv (fun p tok => dagFindLink (q103L p) tok) 0) q103N 11 = true := (@treeBlock_merge 0 64 64 q103RA q103RB0 q103RB64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103B0 : treeBlock 0 16 q103Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103B16 : treeBlock 16 16 q103Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103B32 : treeBlock 32 16 q103Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103B48 : treeBlock 48 16 q103Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103B64 : treeBlock 64 16 q103Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103B80 : treeBlock 80 16 q103Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103B96 : treeBlock 96 16 q103Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103B112 : treeBlock 112 16 q103Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103B128 : treeBlock 128 16 q103Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103B144 : treeBlock 144 16 q103Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103B160 : treeBlock 160 16 q103Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103B176 : treeBlock 176 16 q103Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103B192 : treeBlock 192 16 q103Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103B208 : treeBlock 208 16 q103Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103B224 : treeBlock 224 10 q103Ck = true := by decide +kernel
theorem q103Bf : treeBlock 0 234 q103Ck = true := (@treeBlock_merge 0 128 106 q103Ck (@treeBlock_merge 0 64 64 q103Ck (@treeBlock_merge 0 32 32 q103Ck (@treeBlock_merge 0 16 16 q103Ck q103B0 q103B16) (@treeBlock_merge 32 16 16 q103Ck q103B32 q103B48)) (@treeBlock_merge 64 32 32 q103Ck (@treeBlock_merge 64 16 16 q103Ck q103B64 q103B80) (@treeBlock_merge 96 16 16 q103Ck q103B96 q103B112))) (@treeBlock_merge 128 64 42 q103Ck (@treeBlock_merge 128 32 32 q103Ck (@treeBlock_merge 128 16 16 q103Ck q103B128 q103B144) (@treeBlock_merge 160 16 16 q103Ck q103B160 q103B176)) (@treeBlock_merge 192 32 10 q103Ck (@treeBlock_merge 192 16 16 q103Ck q103B192 q103B208) q103B224)))
theorem q103Bk : treeBlock 0 234 (dagCheckNodeBin q103M q103G q103NB 234 q103St q103Mv q103L q103S q103T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q103Bf
theorem q103K : KnownBin q103C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q63Bin) q60Bin) q54Bin) q91Bin) q69Bin) q83Bin) q80Bin) q77Bin) q55Bin) q44Bin) q93Bin) q26Bin) q12Bin) q99Bin) q14Bin) q22Bin) q79Bin) q100Bin) q52Bin) q49Bin) q10Bin) q78Bin) q18Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103Bin : BinLower q103M q103W q103G 12 := by
  apply lowerDagBin _ _ _ _ q103A _ _ _ q103K _ (fun _ b hb => dagNodeBounds_mem b hb) q103R q103Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q103C.all (fun b => q103M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q104M : Word := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev q104G : Word := qGoal &&& q104M
abbrev q104W : List Word := projectDAGStock q104M qBase [0, 1, 2, 3, 4, 5, 6, 7]
def q104E := unpackWitnesses q104W [68228, 330884, 575584, 858244, 1124484, 1394820, 1673348, 1949792]
abbrev q104N : List Word := normStock q104M q104W
def q104C : List Bound := [q95F, q49F, q84F, q98F, q18F, q94F, q87F, q101F, q77F, q83F, q53F, q54F, q81F, q103F, q59F, q73F, q102F, q57F, q82F]
def q104S : DagSample := (0x72281c820c2403088140b0181c140e0884c05128184c051088854301c022510c160402403209088c05228188c0622050a84225022910c26108c42231088c03038022130502c140908854180d06024884622108060b0c068060902834301c0282406130c064300902050141a088642209100844022050a8c068050882030100c0222120104044220108c02202914c064300908048081408050220505068221908824040250081080480482402080681080500a8502a0402090422100880520804120824100904205002211028100a04209002810090480c040300c0a0, 98)
def q104L : DagLinkList := dagExtractLinks 0x720e41c8390711e03c03716d1d83b03606c0d63ac350e91d039c738670ce19c338670ce198730615c21842f95d2b4760ab1551a2938e59c9290320238c34806f4dca3816e2d85a8aab48c888f99872102200b801 0x764607402076460724307685177460724507444e744507285073050708516e06168051700495c0214a0116e861664506f461644525a4226a02e4a022584306c05e6c451560126b0516885166460544225e02e6946064470524306705264853600536244950012608705f0525c8605a460544504a0605d05158450524425b051588505644e55052528525045e4c0534ec494c8524b05148c5e3e4513c441464394443338061340512c0414203940033220311e0133f05136061320512a0431c021120113d0523a45e39053368532844235051328511a4223004e220422e02e120222d0522a85328460184222605e24053220522002e1f0531c8521a452184421605e14053120521004e0ec430c4430a43308051060430403302013000ff 11 4 13 6 1
def q104D : Forest := fun i => decodeNode 6 19 0xa3066450b20a1501260a30b8451660a2c518168292a85354892a21c13829230513e0a272140e2271d052350a469178d624988522e0a253178921c9043320072400cc88288f052188bc3414c54298b051110a2201384017090520d0a619180302f060530c0a4180b8382984852088a411108202f04053080a410138262182443048660814410218203304026083fc0 i
def q104T := dagTraceTagsBin q104M 98 (dagTagBases q104N 0xfffbfef81a431f9dff3a3fb9cfd7d7fe787bb978fff1fcffff2aead9f2f3dfffc74fcff77d80f60df26048cffeedfe3fffd9e1fc7b7da47e7fc7ddf87ffd7dbefdfffff00e9e3fffe1efe01ff87e7fffbc489fffffc43ffc001ffffffffffe891328 0xfffbfefb7a4f3fbdfffa3fb9cfd7d7ff3ebbbd7bfffafcfff3aaf258f875dfffdf4fe7f77c04770df276cbd7ffedff5fffcff9fe7b7db33ebfdfddfdfffd7dbefdfffff2de9efffff7efee7ffc7e7fffbd224fffffebfffef6fffffffffffedfb99d 98) 13 q104D
def q104St := dagTraceBin q104M q104N 13 q104D
def q104Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q104A : DagMovesOK q104M q104G 256 q104Mv := dagMovesOfCheck (by decide +kernel)
def q104NB : Nat → List Bound := dagNodeBounds q104C.toArray 0xa39d0d27e93c39d14d926672f4952c9564471e48d9c5d22690c783ac095f50f647923b19d26e63719b795aeed256633211888be65bbabe152ca4550225e51f089642a1fd8f4a74636b999cbee55a282922082e3c51ab8bd852c2090bc83e00f0007 0x2a210030942f204645100b1840320460218444a8cf128203116a4bc26220232080320c442810122c03088a60110678980184403100c184cb0086400c80190020c401710e912004719607110e010615004118041104e922962280ea0b9623a403208e8014220806b2810b7184700d2a21d06788030b4c22a542024ce581267a4e01a1a8280264300110c8311c0c28464114080a186789a1180aa2818162c4518404128e00950d0806c708e900c2229c030b460504509080d2a4ea81d021aca04b446395201b44c08ce02c1a718125 13 4 5
def q104Ck := dagCheckNodeFast q104M q104G q104NB 60 q104St q104Mv q104L q104S q104T
def q104RA (token : Nat) : Bool :=
  let s := rootState q104N 13 token
  !dagAllowedRootBin q104M q104E s.2.1 || dagLocalBin q104M q104G (dagKnownClosesBin q104G q104C) s ||
  dagRefBin q104M 60 q104St q104Mv (fun p tok => dagFindLink (q104L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q104RB0 : treeBlock 0 64 q104RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q104RB64 : treeBlock 64 64 q104RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q104RB128 : treeBlock 128 64 q104RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q104RB192 : treeBlock 192 64 q104RA = true := by decide +kernel
theorem q104R : dagCheckRootsBin q104M q104G (dagKnownClosesBin q104G q104C) q104E (dagRefBin q104M 60 q104St q104Mv (fun p tok => dagFindLink (q104L p) tok) 0) q104N 13 = true := (@treeBlock_merge 0 128 128 q104RA (@treeBlock_merge 0 64 64 q104RA q104RB0 q104RB64) (@treeBlock_merge 128 64 64 q104RA q104RB128 q104RB192))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q104B0 : treeBlock 0 16 q104Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q104B16 : treeBlock 16 16 q104Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q104B32 : treeBlock 32 16 q104Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q104B48 : treeBlock 48 12 q104Ck = true := by decide +kernel
theorem q104Bf : treeBlock 0 60 q104Ck = true := (@treeBlock_merge 0 32 28 q104Ck (@treeBlock_merge 0 16 16 q104Ck q104B0 q104B16) (@treeBlock_merge 32 16 12 q104Ck q104B32 q104B48))
theorem q104Bk : treeBlock 0 60 (dagCheckNodeBin q104M q104G q104NB 60 q104St q104Mv q104L q104S q104T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q104Bf
theorem q104K : KnownBin q104C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q82Bin) q57Bin) q102Bin) q73Bin) q59Bin) q103Bin) q81Bin) q54Bin) q53Bin) q83Bin) q77Bin) q101Bin) q87Bin) q94Bin) q18Bin) q98Bin) q84Bin) q49Bin) q95Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q104Bin : BinLower q104M q104W q104G 14 := by
  apply lowerDagBin _ _ _ _ q104A _ _ _ q104K _ (fun _ b hb => dagNodeBounds_mem b hb) q104R q104Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q104C.all (fun b => q104M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
theorem binLowerEq {m m2 : Word} {s s2 : List Word} {t t2 : Word} {k : Nat}
    (hm : m = m2) (hs : s = s2) (ht : t = t2) (h : BinLower m s t k) : BinLower m2 s2 t2 k := by
  subst hm; subst hs; subst ht; exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootLower : BinLower (fullMask 256) qBase qGoal 14 :=
  binLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) q104Bin

end PEqualNP.Outside.L_meta_56741.Cert

namespace PEqualNP.Outside.L_meta_56741

open PEqualNP.CircuitLowerBounds

def upperGates : List Gate :=
  [⟨.or, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [15, 7]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [6, 16]⟩, ⟨.and, [13, 19]⟩, ⟨.and, [18, 17]⟩, ⟨.or, [20, 21]⟩]

def graphList : List Nat := [0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7]

def edgeValue (s : List Bool) : Bool := decide (∃ i < graphList.length / 2,
  s.getD (graphList.getD (2*i) 0) false = true ∧ s.getD (graphList.getD (2*i+1) 0) false = true)

theorem upper_shape : ∀ g ∈ upperGates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g h
  simp only [upperGates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr rfl, by decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem upper_sem (x : Fin 8 → Bool) :
    Circuit.eval ⟨upperGates, 22⟩ (List.ofFn x) = edgeValue (List.ofFn x) := by
  have h : ∀ a b c d e f g h : Bool,
      Circuit.eval ⟨upperGates, 22⟩ [a,b,c,d,e,f,g,h] = edgeValue [a,b,c,d,e,f,g,h] := by decide
  simp only [List.ofFn_succ, List.ofFn_zero]
  apply h

end PEqualNP.Outside.L_meta_56741

namespace PEqualNP.Outside.L_meta_56741
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_56741.Contraction

def truthInputs : List (BitVec 256) := Cert.qBase.map (BitVec.ofNat 256)
def truthGoal : BitVec 256 := BitVec.ofNat 256 Cert.qGoal

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem countBinary (lb : BinLower (fullMask 256) Cert.qBase Cert.qGoal 14)
    (gates : List Gate) (o : Nat) (hfan : FanInTwo ⟨gates, o⟩)
    (he : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates,o⟩ (List.ofFn x) = edgeValue (List.ofFn x)) :
    14 ≤ countNonNot gates := by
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

theorem finish (lb : BinLower (fullMask 256) Cert.qBase Cert.qGoal 14)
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
    refine ⟨upperGates,22,upper_shape,?_,upper_sem⟩
    change 15 ≤ gates.length
    omega
  · refine ⟨gates,o,?_,Nat.le_refl _,he⟩
    intro g h
    obtain ⟨hop, len⟩ := hg g h
    refine ⟨?_,len⟩
    rcases hop with h₁ | h₂ | h₃
    · exact Or.inl h₁
    · exact Or.inr h₂
    · exact (hn ⟨g,h,h₃⟩).elim

end PEqualNP.Outside.L_meta_56741

theorem PEqualNP.Outside.L_meta_56741 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hg _ hu
  apply PEqualNP.Outside.L_meta_56741.finish _ gates o hg hu
  exact PEqualNP.Outside.L_meta_56741.Cert.rootLower
