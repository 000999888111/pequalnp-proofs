import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_56807.Contraction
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
def dagCheckChildrenV3 (mask goal : Word) (cut : CutCheck) (pre : List EntryV3)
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
                                    else if earlyV3 pre (state.1 - 1) ka kb x y out then true
                                    else match dagDirectChildFast mask state a b op keep x y out with
                                    | none => true
                                    | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                                      let child := (fuel, forced, history)
                                      let token := gateTokenBin a b op keep
                                      reference token child || dagLocalFast mask goal ngoal negGoal cut child))))))))))))))))))))))
theorem dagChildAtV3 {mask goal : Word} {cut : CutCheck} {pre : List EntryV3} {ref : Nat → RowState → Bool}
    {state child : RowState} {sample : DagSample} {tags : List DagSignals} {a b op keep : Nat}
    (checked : dagCheckChildrenV3 mask goal cut pre ref state sample tags = true)
    (svalid : dagSampleValid mask goal sample = true)
    (ha : a < state.2.1.length) (hab : a < b) (hb : b < state.2.1.length) (hop : op < 4) (hk : keep < 4)
    (eval : childStateBin mask (gateTokenBin a b op keep) state = some child)
    (masked : Masked mask goal) (viable : BinViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocalBin mask goal cut child = false)
    (noEarly : earlyV3 pre (state.1 - 1) (keep.testBit 0) (keep.testBit 1) (state.2.1.getD a 0)
      (state.2.1.getD b 0) (normBinOp4 mask op (state.2.1.getD a 0) (state.2.1.getD b 0)) = false) :
    ref (gateTokenBin a b op keep) child = true := by
  simp only [dagCheckChildrenV3, memBEq, natBeqEq, skFEq, dagDirectChildFastEq, dagLocalFastEq] at checked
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
  simp only [dagForceCacheEq, dagForceWordEq, dagCountSignsEq, normWordFast_eq, normBinOp4Fast_eq,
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
  simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, dagForceWordsEq, early, noEarly,
    dagLocalBinFast_eq, openChild, Bool.or_false] using atKeep
def dagCheckNodeV3 (mask goal : Word) (nodeBounds : Nat → List Bound)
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
              dagStateOK mask forced && dagCheckChildrenV3 mask goal' (knownClosesFast activeBounds) pre
                (dagRefBin mask count states moves (fun _ tok => dagFindLink nlinks tok) 0)
                (fuel, forced, history) sample (tags i))))))
theorem dagAllNodesV3 {mask goal : Word} {width fuel count : Nat}
    {nstock : List Word} {nodeBounds : Nat → List Bound} {forest : Forest} {moves : Array WordMove}
    {linkList : DagLinkList} {sample : DagSample} {tags : Nat → List DagSignals}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (svalid : dagSampleValid mask goal sample = true)
    (known : ∀ i b, b ∈ nodeBounds i → BinLower b.1 b.2.1 b.2.2.2 b.2.2.1)
    (submask : ∀ i b, b ∈ nodeBounds i → mask &&& b.1 = b.1)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNodeV3 mask goal nodeBounds count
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
    change dagCheckNodeV3 mask goal nodeBounds count states moves linkList sample tags i = true at checked
    simp only [dagCheckNodeV3, stateEq, dagForceWordEq, dagFilterForceBoundsBinEq, dagForceLinkListEq,
      dagForceWordsEq, cutPrepForceV3Eq, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : BinViable mask goal s := ⟨nd, k, sFuel ▸ kBound, live⟩
    have scanned := ok
    simp only [dagCheckChildrenV3, memBEq, dagForceWordEq, normWordFast_eq, Bool.and_eq_true, decide_eq_true_eq] at scanned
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
    have r := dagChildAtV3 ok svalid ha hab hb hop hk eval goalMask cv nd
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
theorem lowerDagV3 {mask goal : Word} {width fuel count : Nat}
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
    (nodeCheck : treeBlock 0 count (dagCheckNodeV3 mask goal nodeBounds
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
  have finish := dagAllNodesV3 maskBounds goalMask svalid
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

end PEqualNP.Outside.L_meta_56807.Contraction

namespace PEqualNP.Outside.L_meta_56807.Cert
open PEqualNP.Outside.L_meta_56807.Contraction

def qS0 : WordMoveStep := ([(0xffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff, 0), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff000000000000ffff000000000000ffff000000000000ffff00000000, 16)])
def qS1 : WordMoveStep := ([(0xffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff, 0), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000000000000000, 48)])
def qS2 : WordMoveStep := ([(0xffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff, 0), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffffffff000000000000000000000000ffffffff0000000000000000, 32)])
def qS3 : WordMoveStep := ([(0xff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ff, 0), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00000000, 24)])
def qS4 : WordMoveStep := ([(0xaa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55, 0), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0x5500550055005500550055005500550055005500550055005500550055005500, 7)])
def qS5 : WordMoveStep := ([(0xcc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33, 0), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x3300330033003300330033003300330033003300330033003300330033003300, 6)])
def qS6 : WordMoveStep := ([(0xf00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f, 0), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f00, 4)])
def qS7 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff, 0), (0xffff0000ffff0000ffff0000ffff0000, 112)], [(0xffff0000ffff0000ffff0000ffff00000000000000000000000000000000, 112)])
def qS8 : WordMoveStep := ([(0xffffffff00000000ffffffff0000000000000000ffffffff00000000ffffffff, 0), (0xffffffff00000000ffffffff00000000, 96)], [(0xffffffff00000000ffffffff00000000000000000000000000000000, 96)])
def qS9 : WordMoveStep := ([(0xffffffffffffffff00000000000000000000000000000000ffffffffffffffff, 0), (0xffffffffffffffff0000000000000000, 64)], [(0xffffffffffffffff00000000000000000000000000000000, 64)])
def qS10 : WordMoveStep := ([(0xff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff, 0), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff0000000000000000, 56)])
def qS11 : WordMoveStep := ([(0xaaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555, 0), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0x5555555500000000555555550000000055555555000000005555555500000000, 31)])
def qS12 : WordMoveStep := ([(0xcccccccc33333333cccccccc33333333cccccccc33333333cccccccc33333333, 0), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0x3333333300000000333333330000000033333333000000003333333300000000, 30)])
def qS13 : WordMoveStep := ([(0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f, 0), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f00000000, 28)])
def qS14 : WordMoveStep := ([], [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 4)])
def qS15 : WordMoveStep := ([], [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 16)])
def qS16 : WordMoveStep := ([(0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5, 0), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0x5050505050505050505050505050505050505050505050505050505050505050, 3)])
def qS17 : WordMoveStep := ([(0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x3030303030303030303030303030303030303030303030303030303030303030, 2)])
def qS18 : WordMoveStep := ([(0xff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff, 0), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff0000, 8)])
def qS19 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff, 0)], [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 16)])
def qS20 : WordMoveStep := ([(0xf0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f, 0), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000, 12)])
def qS21 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ff, 0), (0xff00ff00ff00ff00ff00ff00ff00ff00, 120)], [(0xff00ff00ff00ff00ff00ff00ff00ff00000000000000000000000000000000, 120)])
def qS22 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa55555555555555555555555555555555, 0), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 127)], [(0x5555555555555555555555555555555500000000000000000000000000000000, 127)])
def qBase : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def qGoal : Word := 0xffffffffffffffffffffffffffffffeefffffffffffefffefffefffeffaaaa00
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
def q0Ck := dagCheckNodeV3 q0M q0G q0NB 1 q0St q0Mv q0L q0S q0T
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
  apply lowerDagV3 _ _ _ _ q0A _ _ _ q0K _ (fun _ b hb => dagNodeBounds_mem b hb) q0R q0Bk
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
def q1M : Word := 0x30300000303
abbrev q1G : Word := qGoal &&& q1M
abbrev q1W : List Word := projectDAGStock q1M qBase [0, 3, 5]
def q1F : Bound := (q1M, q1W, 4, q1G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1Bin : BinLower q1M q1W q1G 4 := dagShiftLowerBin (width := 256) [qS0] q0Bin (by decide +kernel)
def q2M : Word := 0x3030000000000000303
abbrev q2G : Word := qGoal &&& q2M
abbrev q2W : List Word := projectDAGStock q2M qBase [0, 3, 6]
def q2F : Bound := (q2M, q2W, 4, q2G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2Bin : BinLower q2M q2W q2G 4 := dagShiftLowerBin (width := 256) [qS1, qS2] q0Bin (by decide +kernel)
def q3M : Word := 0x3000000030000000300000003
abbrev q3G : Word := qGoal &&& q3M
abbrev q3W : List Word := projectDAGStock q3M qBase [0, 5, 6]
def q3F : Bound := (q3M, q3W, 4, q3G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3Bin : BinLower q3M q3W q3G 4 := dagShiftLowerBin (width := 256) [qS3, qS1] q0Bin (by decide +kernel)
def q4M : Word := 0x101000001010000010100000101
abbrev q4G : Word := qGoal &&& q4M
abbrev q4W : List Word := projectDAGStock q4M qBase [3, 5, 6]
def q4F : Bound := (q4M, q4W, 4, q4G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4Bin : BinLower q4M q4W q4G 4 := dagShiftLowerBin (width := 256) [qS4, qS5, qS6, qS3, qS1] q0Bin (by decide +kernel)
def q5M : Word := 0x30300000000000000000000000000000303
abbrev q5G : Word := qGoal &&& q5M
abbrev q5W : List Word := projectDAGStock q5M qBase [0, 3, 7]
def q5F : Bound := (q5M, q5W, 4, q5G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5Bin : BinLower q5M q5W q5G 4 := dagShiftLowerBin (width := 256) [qS7, qS8, qS9] q0Bin (by decide +kernel)
def q6M : Word := 0x30000000300000000000000000000000300000003
abbrev q6G : Word := qGoal &&& q6M
abbrev q6W : List Word := projectDAGStock q6M qBase [0, 5, 7]
def q6F : Bound := (q6M, q6W, 4, q6G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6Bin : BinLower q6M q6W q6G 4 := dagShiftLowerBin (width := 256) [qS3, qS7, qS9] q0Bin (by decide +kernel)
def q7M : Word := 0x1010000010100000000000000000000010100000101
abbrev q7G : Word := qGoal &&& q7M
abbrev q7W : List Word := projectDAGStock q7M qBase [3, 5, 7]
def q7F : Bound := (q7M, q7W, 4, q7G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7Bin : BinLower q7M q7W q7G 4 := dagShiftLowerBin (width := 256) [qS4, qS5, qS6, qS3, qS7, qS9] q0Bin (by decide +kernel)
def q8M : Word := 0x3000000000000000300000000000000030000000000000003
abbrev q8G : Word := qGoal &&& q8M
abbrev q8W : List Word := projectDAGStock q8M qBase [0, 6, 7]
def q8F : Bound := (q8M, q8W, 4, q8G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8Bin : BinLower q8M q8W q8G 4 := dagShiftLowerBin (width := 256) [qS10, qS7, qS2, qS9] q0Bin (by decide +kernel)
def q9M : Word := 0x101000000000000010100000000000001010000000000000101
abbrev q9G : Word := qGoal &&& q9M
abbrev q9W : List Word := projectDAGStock q9M qBase [3, 6, 7]
def q9F : Bound := (q9M, q9W, 4, q9G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9Bin : BinLower q9M q9W q9G 4 := dagShiftLowerBin (width := 256) [qS4, qS5, qS6, qS10, qS7, qS2, qS9] q0Bin (by decide +kernel)
def q10M : Word := 0x100000001000000010000000100000001000000010000000100000001
abbrev q10G : Word := qGoal &&& q10M
abbrev q10W : List Word := projectDAGStock q10M qBase [5, 6, 7]
def q10F : Bound := (q10M, q10W, 4, q10G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10Bin : BinLower q10M q10W q10G 4 := dagShiftLowerBin (width := 256) [qS11, qS12, qS13, qS10, qS7] q0Bin (by decide +kernel)
def q11M : Word := 0x30303030
abbrev q11G : Word := qGoal &&& q11M
abbrev q11W : List Word := projectDAGStock q11M qBase [0, 3, 4]
def q11F : Bound := (q11M, q11W, 4, q11G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11Bin : BinLower q11M q11W q11G 4 := dagShiftLowerBin (width := 256) [qS14] q0Bin (by decide +kernel)
def q12M : Word := 0x110000001100000011000000110000
abbrev q12G : Word := qGoal &&& q12M
abbrev q12W : List Word := projectDAGStock q12M qBase [2, 5, 6]
def q12F : Bound := (q12M, q12W, 4, q12G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12Bin : BinLower q12M q12W q12G 4 := dagShiftLowerBin (width := 256) [qS15, qS16, qS17, qS3, qS1] q0Bin (by decide +kernel)
def q13M : Word := 0x30003000000000000000000000000000300030
abbrev q13G : Word := qGoal &&& q13M
abbrev q13W : List Word := projectDAGStock q13M qBase [0, 4, 7]
def q13F : Bound := (q13M, q13W, 4, q13G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13Bin : BinLower q13M q13W q13G 4 := dagShiftLowerBin (width := 256) [qS14, qS18, qS7, qS8, qS9] q0Bin (by decide +kernel)
def q14M : Word := 0x1010101000000000000000000000000010101010
abbrev q14G : Word := qGoal &&& q14M
abbrev q14W : List Word := projectDAGStock q14M qBase [3, 4, 7]
def q14F : Bound := (q14M, q14W, 4, q14G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14Bin : BinLower q14M q14W q14G 4 := dagShiftLowerBin (width := 256) [qS14, qS4, qS5, qS6, qS18, qS7, qS8, qS9] q0Bin (by decide +kernel)
def q15M : Word := 0x30000300300003
abbrev q15G : Word := qGoal &&& q15M
abbrev q15W : List Word := projectDAGStock q15M qBase [0, 2, 5]
def q15F : Bound := (q15M, q15W, 4, q15G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15Bin : BinLower q15M q15W q15G 4 := dagShiftLowerBin (width := 256) [qS19, qS6, qS0] q0Bin (by decide +kernel)
def q16M : Word := 0x1010010110100101
abbrev q16G : Word := qGoal &&& q16M
abbrev q16W : List Word := projectDAGStock q16M qBase [2, 3, 5]
def q16F : Bound := (q16M, q16W, 4, q16G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16Bin : BinLower q16M q16W q16G 4 := dagShiftLowerBin (width := 256) [qS19, qS16, qS17, qS0] q0Bin (by decide +kernel)
def q17M : Word := 0x3000030000000000300003
abbrev q17G : Word := qGoal &&& q17M
abbrev q17W : List Word := projectDAGStock q17M qBase [0, 2, 6]
def q17F : Bound := (q17M, q17W, 4, q17G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17Bin : BinLower q17M q17W q17G 4 := dagShiftLowerBin (width := 256) [qS19, qS6, qS1, qS2] q0Bin (by decide +kernel)
def q18M : Word := 0x101001010000000010100101
abbrev q18G : Word := qGoal &&& q18M
abbrev q18W : List Word := projectDAGStock q18M qBase [2, 3, 6]
def q18F : Bound := (q18M, q18W, 4, q18G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18Bin : BinLower q18M q18W q18G 4 := dagShiftLowerBin (width := 256) [qS19, qS16, qS17, qS1, qS2] q0Bin (by decide +kernel)
def q19M : Word := 0x1000010010000100000000000000000010000100100001
abbrev q19G : Word := qGoal &&& q19M
abbrev q19W : List Word := projectDAGStock q19M qBase [2, 5, 7]
def q19F : Bound := (q19M, q19W, 4, q19G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19Bin : BinLower q19M q19W q19G 4 := dagShiftLowerBin (width := 256) [qS19, qS16, qS17, qS3, qS7, qS9] q0Bin (by decide +kernel)
def q20M : Word := 0x100001000000000010000100000000001000010000000000100001
abbrev q20G : Word := qGoal &&& q20M
abbrev q20W : List Word := projectDAGStock q20M qBase [2, 6, 7]
def q20F : Bound := (q20M, q20W, 4, q20G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20Bin : BinLower q20M q20W q20G 4 := dagShiftLowerBin (width := 256) [qS19, qS16, qS17, qS10, qS7, qS2, qS9] q0Bin (by decide +kernel)
def q21M : Word := 0x303000003030000030300000303
abbrev q21G : Word := qGoal &&& q21M
abbrev q21W : List Word := projectDAGStock q21M qBase [0, 3, 5, 6]
def q21F : Bound := (q21M, q21W, 7, q21G)
def q21E := unpackWitnesses q21W [33344, 299072, 573504, 835616]
abbrev q21N : List Word := normStock q21M q21W
def q21C : List Bound := [q2F, q1F, q3F, q4F]
def q21S : DagSample := (0x100844028040a01009201040209201201048009040221201804060, 12)
def q21L : DagLinkList := dagExtractLinks 0x884420300789e02c01 0x68300a098b2108641924442088648c13910210303e04065060cdca1999423620664408c08098000f 9 4 12 3 4
def q21D : Forest := fun i => decodeNode 3 15 0x10614131a19203e4064804c8078 i
def q21T := dagTraceTagsBin q21M 12 (dagTagBases q21N 0x63388f1f8f44 0xfb3cef3fef5d 12) 6 q21D
def q21St := dagTraceBin q21M q21N 6 q21D
def q21Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 6, 5, 7] 0 i.val)
def q21Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 6, 5, 7] 0 i.val)
def q21Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 3, 6, 7] 0 i.val)
def q21Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 3, 6, 7] 0 i.val)
def q21Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 6, 4, 3, 5, 7] 0 i.val)
def q21Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 6, 3, 7] 0 i.val)
def q21Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 5, 6, 7] 0 i.val)
def q21Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 5, 6, 7] 0 i.val)
def q21Mp4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 6, 5, 7] 0 i.val)
def q21Mi4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 6, 5, 7] 0 i.val)
def q21Mp5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 5, 4, 0, 6, 7] 0 i.val)
def q21Mi5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 1, 2, 0, 4, 3, 6, 7] 0 i.val)
def q21Mp6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 6, 4, 0, 5, 7] 0 i.val)
def q21Mi6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 1, 2, 0, 4, 6, 3, 7] 0 i.val)
def q21Mp7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 1, 2, 6, 4, 0, 3, 7] 0 i.val)
def q21Mi7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 1, 2, 6, 4, 0, 3, 7] 0 i.val)
def q21Mv := dagMoves ([([qS2], q21Mp0, q21Mi0), ([qS3], q21Mp1, q21Mi1), ([qS10, qS2], q21Mp2, q21Mi2), ([qS4], q21Mp3, q21Mi3), ([qS4, qS2], q21Mp4, q21Mi4), ([qS4, qS3], q21Mp5, q21Mi5), ([qS4, qS10, qS2], q21Mp6, q21Mi6), ([qS11, qS10], q21Mp7, q21Mi7)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21A : DagMovesOK q21M q21G 256 q21Mv := dagMovesOfCheck (by decide +kernel)
def q21NB : Nat → List Bound := dagNodeBounds q21C.toArray 0x16ac4a9105204 0x63e1e1 7 3 2
def q21Ck := dagCheckNodeV3 q21M q21G q21NB 7 q21St q21Mv q21L q21S q21T
def q21RA (token : Nat) : Bool :=
  let s := rootState q21N 6 token
  !dagAllowedRootBin q21M q21E s.2.1 || dagLocalBin q21M q21G (dagKnownClosesBin q21G q21C) s ||
  dagRefBin q21M 7 q21St q21Mv (fun p tok => dagFindLink (q21L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21RB0 : treeBlock 0 16 q21RA = true := by decide +kernel
theorem q21R : dagCheckRootsBin q21M q21G (dagKnownClosesBin q21G q21C) q21E (dagRefBin q21M 7 q21St q21Mv (fun p tok => dagFindLink (q21L p) tok) 0) q21N 6 = true := q21RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21B0 : treeBlock 0 7 q21Ck = true := by decide +kernel
theorem q21Bk : treeBlock 0 7 q21Ck = true := q21B0
theorem q21K : KnownBin q21C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q4Bin) q3Bin) q1Bin) q2Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21Bin : BinLower q21M q21W q21G 7 := by
  apply lowerDagV3 _ _ _ _ q21A _ _ _ q21K _ (fun _ b hb => dagNodeBounds_mem b hb) q21R q21Bk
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
def q22M : Word := 0x3030000030300000000000000000000030300000303
abbrev q22G : Word := qGoal &&& q22M
abbrev q22W : List Word := projectDAGStock q22M qBase [0, 3, 5, 7]
def q22F : Bound := (q22M, q22W, 7, q22G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q22Bin : BinLower q22M q22W q22G 7 := dagShiftLowerBin (width := 256) [qS9] q21Bin (by decide +kernel)
def q23M : Word := 0x303000000000000030300000000000003030000000000000303
abbrev q23G : Word := qGoal &&& q23M
abbrev q23W : List Word := projectDAGStock q23M qBase [0, 3, 6, 7]
def q23F : Bound := (q23M, q23W, 7, q23G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23Bin : BinLower q23M q23W q23G 7 := dagShiftLowerBin (width := 256) [qS2, qS9] q21Bin (by decide +kernel)
def q24M : Word := 0x300000003000000030000000300000003000000030000000300000003
abbrev q24G : Word := qGoal &&& q24M
abbrev q24W : List Word := projectDAGStock q24M qBase [0, 5, 6, 7]
def q24F : Bound := (q24M, q24W, 7, q24G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24Bin : BinLower q24M q24W q24G 7 := dagShiftLowerBin (width := 256) [qS3, qS0, qS2, qS9] q21Bin (by decide +kernel)
def q25M : Word := 0x10100000101000001010000010100000101000001010000010100000101
abbrev q25G : Word := qGoal &&& q25M
abbrev q25W : List Word := projectDAGStock q25M qBase [3, 5, 6, 7]
def q25F : Bound := (q25M, q25W, 7, q25G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25Bin : BinLower q25M q25W q25G 7 := dagShiftLowerBin (width := 256) [qS4, qS5, qS6, qS3, qS0, qS2, qS9] q21Bin (by decide +kernel)
def q26M : Word := 0x3030303000000000000000000000000030303030
abbrev q26G : Word := qGoal &&& q26M
abbrev q26W : List Word := projectDAGStock q26M qBase [0, 3, 4, 7]
def q26F : Bound := (q26M, q26W, 7, q26G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26Bin : BinLower q26M q26W q26G 7 := dagShiftLowerBin (width := 256) [qS14, qS0, qS9] q21Bin (by decide +kernel)
def q27M : Word := 0x3030030330300303
abbrev q27G : Word := qGoal &&& q27M
abbrev q27W : List Word := projectDAGStock q27M qBase [0, 2, 3, 5]
def q27F : Bound := (q27M, q27W, 7, q27G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27Bin : BinLower q27M q27W q27G 7 := dagShiftLowerBin (width := 256) [qS19, qS20, qS18, qS1, qS2] q21Bin (by decide +kernel)
def q28M : Word := 0x303003030000000030300303
abbrev q28G : Word := qGoal &&& q28M
abbrev q28W : List Word := projectDAGStock q28M qBase [0, 2, 3, 6]
def q28F : Bound := (q28M, q28W, 7, q28G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28Bin : BinLower q28M q28W q28G 7 := dagShiftLowerBin (width := 256) [qS19, qS20, qS18, qS0] q21Bin (by decide +kernel)
def q29M : Word := 0x300003003000030030000300300003
abbrev q29G : Word := qGoal &&& q29M
abbrev q29W : List Word := projectDAGStock q29M qBase [0, 2, 5, 6]
def q29F : Bound := (q29M, q29W, 7, q29G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29Bin : BinLower q29M q29W q29G 7 := dagShiftLowerBin (width := 256) [qS19, qS6] q21Bin (by decide +kernel)
def q30M : Word := 0x10100101101001011010010110100101
abbrev q30G : Word := qGoal &&& q30M
abbrev q30W : List Word := projectDAGStock q30M qBase [2, 3, 5, 6]
def q30F : Bound := (q30M, q30W, 7, q30G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30Bin : BinLower q30M q30W q30G 7 := dagShiftLowerBin (width := 256) [qS19, qS16, qS17] q21Bin (by decide +kernel)
def q31M : Word := 0x3000030030000300000000000000000030000300300003
abbrev q31G : Word := qGoal &&& q31M
abbrev q31W : List Word := projectDAGStock q31M qBase [0, 2, 5, 7]
def q31F : Bound := (q31M, q31W, 7, q31G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q31Bin : BinLower q31M q31W q31G 7 := dagShiftLowerBin (width := 256) [qS19, qS6, qS9] q21Bin (by decide +kernel)
def q32M : Word := 0x101001011010010100000000000000001010010110100101
abbrev q32G : Word := qGoal &&& q32M
abbrev q32W : List Word := projectDAGStock q32M qBase [2, 3, 5, 7]
def q32F : Bound := (q32M, q32W, 7, q32G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q32Bin : BinLower q32M q32W q32G 7 := dagShiftLowerBin (width := 256) [qS19, qS16, qS17, qS9] q21Bin (by decide +kernel)
def q33M : Word := 0x300003000000000030000300000000003000030000000000300003
abbrev q33G : Word := qGoal &&& q33M
abbrev q33W : List Word := projectDAGStock q33M qBase [0, 2, 6, 7]
def q33F : Bound := (q33M, q33W, 7, q33G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q33Bin : BinLower q33M q33W q33G 7 := dagShiftLowerBin (width := 256) [qS19, qS6, qS2, qS9] q21Bin (by decide +kernel)
def q34M : Word := 0x10000100100001001000010010000100100001001000010010000100100001
abbrev q34G : Word := qGoal &&& q34M
abbrev q34W : List Word := projectDAGStock q34M qBase [2, 5, 6, 7]
def q34F : Bound := (q34M, q34W, 7, q34G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q34Bin : BinLower q34M q34W q34G 7 := dagShiftLowerBin (width := 256) [qS19, qS16, qS17, qS3, qS0, qS2, qS9] q21Bin (by decide +kernel)
def q35M : Word := 0x30300000303000003030000030300000303000003030000030300000303
abbrev q35G : Word := qGoal &&& q35M
abbrev q35W : List Word := projectDAGStock q35M qBase [0, 3, 5, 6, 7]
def q35F : Bound := (q35M, q35W, 10, q35G)
def q35E := unpackWitnesses q35W [66176, 331904, 606336, 884864, 1146944]
abbrev q35N : List Word := normStock q35M q35W
def q35C : List Bound := [q1F, q23F, q4F, q2F, q21F, q22F, q24F, q25F, q3F, q10F, q7F, q5F, q9F, q6F, q8F]
def q35S : DagSample := (0x106100b04024900a20104100a2440c000b0080a020124104904224026100a848061201a10021400a00021001040081100a400280012000880028000c0100844028040a080412012010482018040600402500810082500880422002214028040a000a0402414030080c0, 47)
def q35L : DagLinkList := dagExtractLinks 0x8f608f608f608f608f608f608f608f418f408f218f208f208f208f208f208f208f208f208f208f018f008ec28ea18e818e428e408e408e218e208e208e208e018de18de08de08de08dc18da18d628d418d028d008d008ce18ce08ce08ce08cc18cc08ca18ca08ca08ca08ca08ca08c818c428c028c008be18bc18bc08bc08bc08bc08bc08bc08bc08bc08bc08bc08bc08bc08b448b408aa58a62898788e588e08864882287e287e087e087e087a2874386a586818642860285c285c085c085c085c085a185628560856084c58482846184608460846084608441844084408440844083a5836282e482a282a082a0828182048200814680a57f897f237ee27e457e407e407d867c887c047c007b467a487929792078e27845782177e277647703766576607660766076227585750474a374057327728571e571077100710070c270c070c07082708070806fe56fa26fa06f626f606f416ec46e826de56dc16d446d026ca36c056be16ba26ba06ba06ba06ba06ba06ba06ba06ba06ba06ba06ba06ba06ba06ba06b056a2769e2694568a567c7678267046700670066c266c066c06663660365e165e065e065e06545652165206520652064e264e064e064836423642064206420638562e562c162a1610d5fca5f065ea35d6a5ca65be65b455ae35a835a2359c359065865580357a3574355ad546a540353a3534352e3514d50e34faa4f434dad4c0d49b348e6488346ed454d43ad415340a53f6a3ea63e433de33d833c4a3aad396a38e438263785364a35a5350534463386332332c33263320331a3314330e3308330232fc32e2d2cea2baa2b242a6629c5282d27a426e6264524ad22722187200c1dd21ce71b6c1859153912f210b20fc70e4c0c6f0b870a0c082f05f203b20172002a0001 0x1a000c194101806888401d090805a220c1b4042002888406d01080ca011011412260286420050d0989a020c01424200284c4075008800a1310134042022804400d048800a091001416241280c4025018801a02100340420028044015018800a0310073321c1a5242014ec098d870081f1e628027a450447c880d8e10c092d028027e4507c68840397b10813f4270e4484204f889c88f910853a0270a5a04204f60a0f8eb10013c420223e0500c2006009da0e01382263226040644006009d01401390200270c50645c0a0d8111419020283e52c504c8588029b2141f2a6272642c4204dd09c09b2108535027026e85014da0a009b31401358282e6084004d60a009a210052a0180266c5064ac0a0d86a101b09418321a440642486108081003304280e5083003fc09807f813032e428361084004b88a0c841100122028066483004c8860196a140331420025a45004c4880d8390c1907018020005c04c1090394a0c0d1902e121c0306c9d0a038f210130d418025e45004b80a028080c012e828025ac5004b10a0d85a101908220363c8501c7908098320c191e2280a3c4404418860096014090c02002020303ca48a0d90910190e02802564503ca0880095a13812a2273642442345809c68701085276284240c401c71060e8691411062201a1805014a589d09031081294273640842444c89c8869108d130271a1a04204a50a009420e0521228222a44c049e0a108eb101b20428260a830742c88008f0142124627423ac426c9109cd8ea1085242270a3a442049009c08e810871c42826168404c1506028e114110b220220a43004700a06858100d050181e4c44034980800804150f25218064a4203494060092808010042e024c840048c840093312012542e02484304c2884009220c130a2103a14030048d07298890b930a211222202e4428044190a0c01212181e408504c25060690114110921802440503c7d0a018fa100d1f228023e440048a0a0d82a1019052200240c50047d88078f214011c4183a12450048589c08fb10811e421222044e442488468d8138d060210241050047d8a008ea101308418320a0403c7a0a008f314011d6202610830742088008e310530f41f2610832443c87c88410c8d1a01f1a0a0320c6c8a008d814011b828023444023f906818c91403152200232050045408018a1100114020063045004600a047f20e0119624023085c0c4c8a01881100118828022e450045d09c18b1138310221022c04e044008408b0140115624022885c044c8a018791001146280224430044e0a01879100110028022484e0c4489c1879108111027021e0420444060088114010f220121ac502425880186a140309420320205024318841872138309421021c44e042488408101381010210a1c85004388a0286b140908620021a8500c21080083014010d8280218c50142d88018421001092280216c420c2909c184210810a2270210442041c09c082810850a418021443014258a028431001094280210840141d06008390c0906628060c85004188a00834140505620020a840041008808201700ff026120603c0c0c05808180701030220a0485004088a1080b141b01428320245064060a0280b140101428020005c03f409847e00f02fc01601f801c04000b807f81308fe01e05fc02c03f803807e81500fc02a11db05913e60a296531080fb427255e842730888466090c00fa211195642013d009c26f81080f1018b50003003e60a2f54b1080f84270d5a84203dc8a007b1109aa821801ea42a13cc09c26881080f462891d6c4903cd88207910f9897028312603203c58c0c4721800f003601bec5123a9892068b105a8042834fa83262008a0c3e90c80ef02e81dc03e0198064276c1440ec6282598c424b8d09c95821084e902701db05103b18a0f6031080eb42701d484213a009c074b1440e8620a5bc832039c87c96e90c80e66301d9643003940780733181abf21801c803c3370860c5010a1aa001e01ca86003910a0d5021020cc82901c6c5e82c18a467111798c7029098a040038a0a306f31080e142741ba8426318084565b1404c442801c005c1b7188015010f08a002601c1060130c88045001020c883035848606ab10a036121006ac418318446062b08a026111004ac21801be06031d00a0440810007401805988600b7909036020c00cc23001bc44813008600580180c9f02e01ba04821fc060165a1806bf42001b8830036d0d806d21300d841e05b203c036405806c00700d703601ac05c03540990644180eca43035528505af9080f3ea0c0cca230315245052f8880e3e90c0caf030015a05021f808003300c0cd422801a84408228860069c1480d262f01a2c520b250a4d3e21000c922930f844003400bc05681480cf026859c03c033805806680700ca8290198c5e82bd8a476121482c142001968321aad06066391798ac229193205e32040a404781044800201995460032a0c1057b1800c8430357c8501af908093f20c18a9228095244041cc860064814087d02000ca0300321886762a138ec4421b5568420b1507c16220cc6ab419198a44e3310886c5591080c521f018843312ac86464b8138c8e0219900042025c07c04700cc080019018f051031909c0629140ec0221192c04e31fc08406231802bf620018643c13098c0a5f31420aa62001848603af90a0d5521000bc418095846071f48a083991000ac03030fa05031cc08006141440c1628097cc42030109cd5521080bf4188d5083012cc8a2255914109522720fc442324c09c63e8108ebe829017cc5202f5880d5b2179aaa4293d1a83149f106025b11784aa229211a44171f088005a81780a90290178c431ad109c359210c6a8421252483e4a3106693e20c84b4227096444312a088484910f908c219a0f843202d009c059010c0a8021192403e323006663e00c80ba621017684e02e108475b9108cb7021197505802e98b005ca1b00b842c1d6c4400ad886093d9080cb6020016c03041ec04005bb1240b6419016a43202d084084880f907b0190566c5002cd0a004591400b38300164c4002c4098158a1000b122010ea04002be0a405831780ae6291d588520aad08065611480ab220194a05e31d00a40538134cafa30015f06002b98c075521402aa42024f483032a88a0055110107a218015a05021cc08005180f0060018015905102ad8a005531080a94210150830424089c83d1108ca202718e6042029807a053c1802a6420014c44021b4080052c1440a4427014684221b507a15111080a202110da44c02200d805081702a001e014002c027d89004f21b009c42e013484c0a648c014a9140290220013206002540a0048010009e628813ac49026988214a10c80940190139052026d8bc04d3148298229013005202660a204c21380972280526442025809c0480108095829012885e024c8a4049110009102f01200520a3d8c0047a18008b230051ac5002350a0045114008f830011cc6002240d8046c14008c628010a05c022e0c043a91300880360115050219c8980420170289430011246002200c0043817028601e010c02c0a150a00429140084028010606c0a0807804100b088163010fcc5021e9880140a18027e42804f484002048c003f114007a22000e806001980a00350130060020010305112018a043eb10808042804fa84201fc89c03d110807902e80d204e019408403f414847d62908f8c4001f50a403e210007b22f00f445201dc0bc039814806c02690f2c6009e50c003c918007203000e505d01e1892035310487741904ee43201dc06403911b007602e10ea04c09d407803a80b007482890e6c4209cd084039910807202e80e204e01c009a037813006e02280c004221b407a13680b406d00e90d8c5009b10a0036114005f02800d6c5e01a98a402fb13486942904d245201a40a402f917006803610ce04c099c07803380b006682910cac5209950a4032914806402f00c605d01880b8030815406002900be04d217807a12f00b405e00e88bac51215d89242a310c45c62080ba851095d09212a210c05c4208c8c83361008a0e1e10c983c21108b603e116806622c80c805b01700b4023016404422c314445762080b0851015d082925a0cc45601f00ac02e11558c222a314445362080aa86101510a2029a10504a2191894422114807c82380c8052017188e02281320a6d21314864262134a285e693d0a6d19a1486514270c9e84318cd084c211148442221008043061440bcc27814d83302908a204e113c0862198108c5182880a2c51812d886628113805021f307e04210fc064627d18404f830b494c521929884c1f214843e421189c45201388846268179a47029009a04e191c0840265184c468290096c5e80c98a41212180e3d4290c788400929064318a0c0042230187a45210f088002510c8431218006c06100cc0c06168178c1e0290050041207408002480f804801c808e032008406200c00c0046a31408306280e18dd0193188241431347685018ed080022a0c921c418008246260ec8a021d9102027219203843000e00dc0190188c270288088050009c08240e010204301f0086039807c06400f80c4014018188505101098a2020b10c0404281c7884208f106461f9138c3e221b06244200fc87c01f10cc431219185404e309808660e810802a01f004c033007406401ec14c43c6290876c4200f10a401da10803a418086e45e10d48a62189149029227204a443407088401b8178035029806205230a409c612810cc1c0211872c4900e509201c20cce37219046e42230dc06401b8088c36a30806d06138d58a411ab108c35429006a84230908a40121108c3402f184205200d009c0108108c338288066c5100c9886718a108231419186244200c4864618013cc2f027185c043306008401800fc02f01f005c0330060064016c14c02c42f005684e08a88a4114910802a029005204200a20c4013c148226631044ac5200990c4012a148024231004645200880dc010818802002f003e052007a0a640eb14881c621043a852087108400e914801c221003605f00680bc00c814c018029002e04f005809c00a810c0140214020851204d08240920e4811419c00e83168408a2109910421221c8422433681c862906908d8100288026041004807200880cd807018a01a0233034026c084144410628c01ac4300410a2d06a10c60d419b016442102c864005908980f027301c043601c08420780f840e019880e032003c05c007008c007011181b05300358a6006310c20b4291c1484208290640059148c0a221001443200240bc004014c007029180c04e3014086602010800601f000a0330010064001b10c802421c0028330808886d0090cc60121180040436004066200808c001009800001f 16 5 13 9 5
def q35D : Forest := fun i => decodeNode 9 22 0x10812e4264958811e624451881094273e089cf88283dd080f741c3d40a0f40203d18a0f34283b18a0eb8283a5080e962838c860d3220349090cd22832e0a0ca6283280a0c942731889cc6428305070c18282fd890b742e2dd060b641cad60a0ae6272b20a0ab6282ad8a0aa6202a9882a982828c880a362426a0a0994272600a0976242598a09582825109c930182488a0912202448a0808281f98a07e6211f48607c4281ed0807b2181e20a0744201d00b86f0221b88a06a4281980b8610261840386102a1800a85f4271788445e82897509c5d2281748845d2151758a25c62097087c5c63016c0d85b02e96807c5a8289618a0584271610845862895d8825721f15d8c05543014d0a05362f14a0a2514271460c04e0301348904c0241310604b4361290984a016124038490361200b848026120880468291158bc456291140bc450269140584400e1118bc4341910e0c0420281098864182890109c402281018c03f21e0fe0a23d6280f509c3d4188f58a43c6200f18863b4270e98b0394360e50b0396248e1064382190e0840388300d9880362200d58bc348300cd8c0330280ce0a2326280c9884324210c9060328300c4880318288c109c304210c00843002e0bc0582f6240b98a22d6248b60a42c62f0b18a42c8288ad09c2b2280ac09c2b8290a90bc2a2290a88802a02f0a80a42a83009d8c0278280998a0268300960a02423008c0c02302e088058222280840a021036080058208288790a01e22707a0a41d4290750801d22f0748a41d2300718921b01906c0b81a01606a0a2192210640ba1902706409a1902606408a1900e8648a01862f05d8a41702905c0d81601605a0a4152290540bc1502e8540b81502a8540a41502685403a1542885108214017050046140110510a21342084c05c134308490a21242084805c1262884087c1083083c8840f02703e8c20e62f0388640e01f0380720e01903a8c40d4190340a00d01c8358a20c6218310a00c21f0308660c82982d0a40b42102d0600b4248290660a01102a0c20942102409c096288218860821902007e0801f0200660882981d0bc0742701c0a40702101e0c4068290190c4064290188c4062290180dc060310180bc0602901a0a6052290148840502f8140bc050298140a40502781409c0502181408405020810072040198110a20301700c04603629809886022290088640202f0080a60202900807c02019808064026218040860100980403e00 i
def q35T := dagTraceTagsBin q35M 47 (dagTagBases q35N 0x9c0a1f6f1b3cb8eb87268fefee033473e3c5253bb707fc5435fb8ffa44 0x4579fffffdb377cffffb6efffbfff7cfbfbffcf3fff2fff7fff9ffffadd 47) 9 q35D
def q35St := dagTraceBin q35M q35N 9 q35D
def q35Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 5, 7, 6] 0 i.val)
def q35Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 5, 7, 6] 0 i.val)
def q35Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 6, 5, 7] 0 i.val)
def q35Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 6, 5, 7] 0 i.val)
def q35Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 7, 5, 6] 0 i.val)
def q35Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 6, 7, 5] 0 i.val)
def q35Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 6, 7, 5] 0 i.val)
def q35Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 7, 5, 6] 0 i.val)
def q35Mp4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 7, 6, 5] 0 i.val)
def q35Mi4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 7, 6, 5] 0 i.val)
def q35Mp5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 3, 6, 7] 0 i.val)
def q35Mi5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 3, 6, 7] 0 i.val)
def q35Mp6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 3, 7, 6] 0 i.val)
def q35Mi6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 3, 7, 6] 0 i.val)
def q35Mp7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 6, 4, 3, 5, 7] 0 i.val)
def q35Mi7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 6, 3, 7] 0 i.val)
def q35Mp8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 7, 4, 3, 5, 6] 0 i.val)
def q35Mi8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 6, 7, 3] 0 i.val)
def q35Mp9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 6, 4, 3, 7, 5] 0 i.val)
def q35Mi9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 7, 3, 6] 0 i.val)
def q35Mp10 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 7, 4, 3, 6, 5] 0 i.val)
def q35Mi10 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 7, 6, 3] 0 i.val)
def q35Mp11 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 6, 3, 7] 0 i.val)
def q35Mi11 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 6, 4, 3, 5, 7] 0 i.val)
def q35Mp12 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 5, 4, 7, 3, 6] 0 i.val)
def q35Mi12 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 6, 4, 3, 7, 5] 0 i.val)
def q35Mp13 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 6, 4, 5, 3, 7] 0 i.val)
def q35Mi13 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 6, 4, 5, 3, 7] 0 i.val)
def q35Mp14 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 7, 4, 5, 3, 6] 0 i.val)
def q35Mi14 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 6, 4, 5, 7, 3] 0 i.val)
def q35Mp15 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 6, 4, 7, 3, 5] 0 i.val)
def q35Mi15 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 6, 4, 7, 3, 5] 0 i.val)
def q35Mv := dagMoves ([([qS9], q35Mp0, q35Mi0), ([qS2], q35Mp1, q35Mi1), ([qS8, qS9], q35Mp2, q35Mi2), ([qS2, qS9], q35Mp3, q35Mi3), ([qS8], q35Mp4, q35Mi4), ([qS3], q35Mp5, q35Mi5), ([qS3, qS9], q35Mp6, q35Mi6), ([qS10, qS2], q35Mp7, q35Mi7), ([qS21, qS8, qS9], q35Mp8, q35Mi8), ([qS10, qS2, qS9], q35Mp9, q35Mi9), ([qS21, qS8], q35Mp10, q35Mi10), ([qS3, qS2], q35Mp11, q35Mi11), ([qS3, qS8, qS9], q35Mp12, q35Mi12), ([qS10], q35Mp13, q35Mi13), ([qS21, qS9], q35Mp14, q35Mi14), ([qS10, qS8], q35Mp15, q35Mi15)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35A : DagMovesOK q35M q35G 256 q35Mv := dagMovesOfCheck (by decide +kernel)
def q35NB : Nat → List Bound := dagNodeBounds q35C.toArray 0x2a61a982a51a942a41a902a40a8c6a21a882a20a882a11a842a10a842a01a7c69f0a7869d1a7429c1a6c69b0a6c29b0a686991a642981a602971a5c2961a582951a506940a4c6930a4c2930a4c2921a482920a482911a406900a402900a402900a3c68f0a3c28f0a3868d1a3428c1a2c68b0a2c28b0a2868a0a2828a0a2828a0a246863a182851a0167f19f0e7b19ec27a19dce7529c8e7119c426e39b826e09b466c19b0269399ca65299426419902622984660198025d397065b196865919606571958653394865209446501934e4c192c64a191ce47091c241690424018f4e3948dca3708cd23218bce2f08ad22568942241890224088c622188821f3870e19385ca1708586151850614083d60e18382095818e03380860118005ff17fc1fe17f81fd17f41fc17f01fc07ec5fa17dcdf707d85f517d41f237c81f207bcdeb47a0de53788ddf37749dc176c5da17609d717585d517505cf573c1ce17381c957241c81714dc4170c5c307085c117005bf16fc1be16f81be06f45ba36e45b816dc5b706d85b516d05b406cc5b306cc1b306c85b116b15a6668919e4661994464118c46211844604d7d45e517545c516e35a9165558515c556c55a155cd525535547651854154f153574c512d44a15235479517744d10f442d10654090fe43e18f443b98ea43954e3237d0db435d0d3433d0ca53154c142f50ba32dccb342c0cac42a4ca5427d89962550905238889521508051f887951cd86f41a1c6261790577141c49710d83d60e503270aa026407dc17804580b60158005 0x93023200c030003e0e0009998828a294da9543d9082d82d2d8279403382920808a2c05122208212eb3c01d83020ca2a51203012bc30230ca303ba0ed30b6130283070c320a2020e03a5021ea7201a3232066160820210c0810e320b320830b3042043030040300409b13079b1306932066088080830767022200a5849da57949578d208d50487405940595349528958296546825b5125812a302401a401c849194c0c132514910e4291ed1b4d504814c510291025a5614201052c30265301a7130d6130b176430781012e07310a4021a230a421a50421120ea75201a201765416163907810621012701860b4037b4036b320b380421481b437c84b436e426309b51307b51306b307651476775184b3067514676651425198745149682514961a2546152a406152c607514e7065146120757630516170a426170a54261707610b437610b543761076514976514276514076514 14 4 4
def q35Ck := dagCheckNodeV3 q35M q35G q35NB 325 q35St q35Mv q35L q35S q35T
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
theorem q35K : KnownBin q35C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q8Bin) q6Bin) q9Bin) q5Bin) q7Bin) q10Bin) q3Bin) q25Bin) q24Bin) q22Bin) q21Bin) q2Bin) q4Bin) q23Bin) q1Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35Bin : BinLower q35M q35W q35G 10 := by
  apply lowerDagV3 _ _ _ _ q35A _ _ _ q35K _ (fun _ b hb => dagNodeBounds_mem b hb) q35R q35Bk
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
def q36M : Word := 0x30300303303003033030030330300303
abbrev q36G : Word := qGoal &&& q36M
abbrev q36W : List Word := projectDAGStock q36M qBase [0, 2, 3, 5, 6]
def q36F : Bound := (q36M, q36W, 10, q36G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q36Bin : BinLower q36M q36W q36G 10 := dagShiftLowerBin (width := 256) [qS19, qS20, qS18, qS7, qS8, qS9] q35Bin (by decide +kernel)
def q37M : Word := 0x303003033030030300000000000000003030030330300303
abbrev q37G : Word := qGoal &&& q37M
abbrev q37W : List Word := projectDAGStock q37M qBase [0, 2, 3, 5, 7]
def q37F : Bound := (q37M, q37W, 10, q37G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q37Bin : BinLower q37M q37W q37G 10 := dagShiftLowerBin (width := 256) [qS19, qS20, qS18, qS1, qS2] q35Bin (by decide +kernel)
def q38M : Word := 0x30300303000000003030030300000000303003030000000030300303
abbrev q38G : Word := qGoal &&& q38M
abbrev q38W : List Word := projectDAGStock q38M qBase [0, 2, 3, 6, 7]
def q38F : Bound := (q38M, q38W, 10, q38G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q38Bin : BinLower q38M q38W q38G 10 := dagShiftLowerBin (width := 256) [qS19, qS20, qS18, qS0] q35Bin (by decide +kernel)
def q39M : Word := 0x30000300300003003000030030000300300003003000030030000300300003
abbrev q39G : Word := qGoal &&& q39M
abbrev q39W : List Word := projectDAGStock q39M qBase [0, 2, 5, 6, 7]
def q39F : Bound := (q39M, q39W, 10, q39G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q39Bin : BinLower q39M q39W q39G 10 := dagShiftLowerBin (width := 256) [qS19, qS6] q35Bin (by decide +kernel)
def q40M : Word := 0x1010010110100101101001011010010110100101101001011010010110100101
abbrev q40G : Word := qGoal &&& q40M
abbrev q40W : List Word := projectDAGStock q40M qBase [2, 3, 5, 6, 7]
def q40F : Bound := (q40M, q40W, 10, q40G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q40Bin : BinLower q40M q40W q40G 10 := dagShiftLowerBin (width := 256) [qS19, qS16, qS17] q35Bin (by decide +kernel)
def q41M : Word := 0x3333333333333333333333333333333333333333333333333333333333333333
abbrev q41G : Word := qGoal &&& q41M
abbrev q41W : List Word := projectDAGStock q41M qBase [0, 2, 3, 4, 5, 6, 7]
def q41E := unpackWitnesses q41W [68228, 305232, 596100, 862340, 1132676, 1411204, 1679440]
abbrev q41N : List Word := normStock q41M q41W
def q41C : List Bound := [q26F, q12F, q35F, q0F, q13F, q39F, q40F, q15F, q27F, q21F, q11F, q29F, q36F, q14F, q16F, q37F, q17F, q22F, q19F, q1F, q3F, q31F, q25F, q30F, q24F, q32F, q23F, q28F, q5F, q20F, q38F, q34F, q18F, q6F, q2F, q8F, q33F]
def q41S : DagSample := (0x609002c01030002880291040880289060900022400c8082442098083400021200850021041800041002800864001a000e0100b002512815010c040104a0900611100602030480094002420411018440a10209000810022002610818002a1200a1002800120006000300009028120281c060706028180c4601128044a051422502894182800a250291508854220428150a0442818180e0182c0613060b02816108a4281c0a060181c060600a241088c42220188c0622108c428340180d060240a0d028242011028546034028442018040604021040a040281806028340a090804120110104820120a0180a1502844201804060040250081100900a8502a0402094022010880084500900824002211028100a04209002810090480c0403010844, 128)
def q41L : DagLinkList := dagExtractLinks 0x64300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064300c860190c03218064282c850190a03214064280c840590803210064200c84019070720e0641c0c83819070320c0e4180c83019060320c064180c83019060320c064180c83019060320c064180c8205904032060e40c0c8181903032060640c0c8181903032060640c0c8181903032060640c0c8181903032060640c0c8181903032060640c0c8181903032060640c0c8181903032060640c0c8103902032020e4001c7f058fd071fa063f40c7e818fd031fa063f40c7e818fd031fa063f40c7e818fd031fa063f40c7e818fd031f41e3e02c7c018f8031f0063e00c7b838f7031ee063dc0c7b818f6071ea0e3d40c7a818f5031ea063d40c7a038f4031e60e3cc0c79818f3031e6063cc0c79818f2071e4063c41c78818f0071de0e3b81c77018ed071d80e3b00c76018ec031d60e3ac0c75818eb031d6063ac0c75818eb031d6063ac0c75818eb031d6063ac0c75818eb031d6063ac0c75818eb031d6063ac0c75818eb031d6063ac0c75818ea071d4063a41c74818e8071ce0e39c0c73818e7031ce0639c0c73038e6031cc063941c72038e4031c8063900c72018e4031c80638c1c71818e3031c60638c0c71818e2071c4063880c70838e1031c2063840c70818e1031c2063840c70818e1031c2063840c70818e1031c2063840c70818e1031c2063840c70818e1031c2063840c70818e1031c2063801c70018e0031c0063800c70018e0031be0e3781c6f018dd071b80e3682c6d018d9071b00e35c1c6b818d7031ae0635c0c6b818d7031ae0635c0c6b818d7031ae0635c0c6b818d7031ae0635c0c6b818d7031ae0635c0c6b818d6071aa0e3540c6a818d5031aa063540c6a818d20f1a0163400c68018ce0b198163243c63858c70318a163083c5f878be07174262dc3c588d8af0b15a162ac2c55818ab03156062ac0c55818aa07150162982c51878a20713e1e26c4c4d8189a0712c262484c490188e13118162204c418b883031060620c0c41818800f0fe0e1f42c3e0387a0b0f20e1e01c3b05876030e8161d00c388786d130da061b01c360186c030d8061b00c360186c030d8061a43c33858640f0c8061900c308785d130ba0616c2c2d818590b0ae161581c2b01855070aa061540c2a81855030aa0614c2c29818510b0a2061440c2881851030a2061401c280185003098261243c2403847070881e1043c208183d130741e0d45c1a818350306a060c83c180582f0705c0e0ac3c14078280304c160980c13018260304c060980c13018260304a0e08c2c108581e0f0361e0603c0b83816070242603c3c060780a0b00e1e0142c01077fe12ffa0dfe83bfc057f60afec05fd80bfb017f30efe01dfb04bf4877de2efb425f584be88b7d102f9e15f381be7017ce02f9815f282be5017c906f900df1c1be3817c606f8c05f180be3017c40af821df001bdf057bb0ef701dec47bd6897a71af4a15e8c2bd1817a10af3e15e685bcb0978e22f1035e182bc3017840af021ddf83bbf0177e02efc05df80bbe0577b06ef605de81bbc8377902ef205de40bbb0777506ee41ddc80bb78776c0eed60dda03bb2877630aec40dd841baf8575d0aeba05d701bad0575a02eb20dd5c2bab8175606eac05d4c3ba88575006e9a1dd301ba48774902e8e15d181ba2057420ae820dd040b9f8573f02e7235ce40b9c8173902e6c1dccc3b988573102e6205cc40b978572f02e5c0dcb80b970172e02e5a0dcb40b960372c02e5805cb00b960172c02e5805cb00b958372b02e5605ca81b948372806e5005ca00b930572506e441dc802b8e8771a0ee320dc640b8c8171902e3205c601b8b057140ae221dc2c6b83897011adfe15bf42b7e036fc02df805bec1b7d816fa06df015bd82b7a836f20eddc25bb02b730d6e212dba2db6c2b6c076d706da81db500b6a016d402da805b4c1b68856d006d9e0db3c0b66856cc06d921db144b62036c10ed7c1dae45b5a896af1ad581dab00b55836ab02d501da9c1b53036a40ad4415a688b4a8b6920ed1c25a302b448768806d04359fc3b3e076751ece41d9bc3b378166c0ecd4159a02b32096620acc01597c1b2d8965a06cac259541b2a8165502caa059483b280564e0ac981592c1b258164b02c96059242b240364412c84159041b208164006c80058f43b1e0363c02c760d8e81b1d0163906c700d8e00b1b8363702c6e058cc4b188562d12c56158a81b14056250ec480d8882b110161f0ec3c0d8741b0e036190ec300d85c1b0a076110ec1e158381b060560812c0e0d81c0b038160606c04258041aff075fa12bee1d7d42af9855ef12bda157a83af4055e316bbe257742aec0b5d60abac057580aeb015d602baa0d7501ae9835d206b9e1d7303ae4095c21ab80156ec5adb895b11ab582d688aacf0959e02b3a0d6740ace0359c02b321d65c2aca855930ab22156401ac68758b0ab12156201ac4015860ab061d6003abf8357e06af4255e41abc815760eae61d5c03ab70556b0ead2155a01ab3835650aac80d5882ab08355f0aab42d5584aaa055520aa9e1d5342aa38d5440ea860d5042a9f8553d0aa7a054f01a9d0553906a72054d44a988952f0aa56254a42a94035221aa3c2546c3a8c0751316a201d4382a85875080ea10054143a828150406a060d4081a7f874ff029fe053ec4a7c074f21a9e0153bc1a77034ee029d8153b00a74874e70a9ca153901a71054e1069c00d3743a6d854db029b40d3680a6d014da029b20d3601a6c014d50e9a41d3402a67834cb12996053242a64034c70698a153140a62814c20e9820d3001a5f054be02978152f00a5d054ba02974052e80a5d014ba02974052e80a5d014ba02974052e80a5d014ba02974052e80a5c834b80696e0d2d42a59854b10a95e152b81a57014ac0a958052b00a55834a616948152804a50014a00293c152741a4d0749a029320d25c2a4a854920e924052441a4689489129063520c0a4103482029020d1fc2a3f0347c0a8f60d1e81a3b87477028ea151d01a388746d128d22518c6a300745e0a8b4251602a2a094510e8a00d1382a260544b06892151240a23854470288e051103a208743f0a87a150f40a1d07439068700d0d43a1a814330a8640d0c41a18034300285e0d0b42a158542b028521509c2a12854250284a050940a128142502846150842a0f8541f0283c0d0741a0e0341a0a830150504a098340f1281e050381a068340d028180d0282a04054060a804250080a01014010680204ffc29ff033fe027fc04ff809ff013fe027fc04ff809fe053fa0a7f404fe029fc013f60a7ea0cfd409fa813f5027ea04fd409fa813f5027ea04fcc29f9813f10a7e204fc409f8033ee0a7d22cfa409f3853e7027ca14f8c29f1813e2067c404f8809ea9b3ce1e7922cf0c69de0f3b7167489ce7479ce8139c0673414e5849c9873910a72204e3839c40d37f266e46cdb849b38f3640e6b25cd25099f1733c0a66e2ccc859958f32a0665404c88898f873152a6241cc34598489305125fe34be4697a892f1125e204bc01978012f0025e004bb43975852ea065d404b8c796e0f2d51e59e34b3c0966072ca0a59404b0c795d912b80e56434ab84955092aa0254e1ca942952032a10e53a24a64494c812951252224a3839460528a0a51404a280943092801a4f4349e029398b26a264c834978692c0d2521a4963c91859200d23e0a478148e4391b85233124601c8b829138f222164363c854690985213024260482c89020f203063e87c7b868f6051ea0a3d20c78098f0011d8223a82473478e30f1bf1e372346e018d90d1b20235e1c6a468d4031a50e3441c68808d00519f0633a1466c28cb891931231a3461098c183173422d83c59478ae911552229c3c504d8a08113e0e25a8c478f88b8f1140e2260c3ddc876170ec021ca3c360d866970cb0a18a342eca8571b0a32e14214274484b0f0930e1164421c48420707e1a0f0341bc98331305f1e0ae44134a8240b03b3606c2c0bc78150b0202a03c1405c78090b00d1600a44014080088ffe0dff423fe027fa08fed1dfda03f9877ef8efde05fb033f3c97e780fc81df823bef447dc0afb411f5843e9477cf0ef9819f127bdece7b69cf6b09eb87bd3cd7a702f4e01e9c03ce1679618f2c01e560bc9c479302f2409e4803c88278d8ef1b01e2c2bc50278886f1101e1a23c20578304f0409e0023bfc177c8cef709de81bbac977406ee411dc60bb88177004edc11dae2bb4c47670aeca11d8c23b08475f86eba15d6e1bab4a7530ee9d25d302ba4867458ee8225d04039d8c7378ee6721cc233984072b94e4a35c80538ec571a0ee2e19c4c43890270b9ae0f21c0c4b80066fb14ded25bcc3b78c36f084ddc15bb41375066e982dca25b863b6e896d98edab21b444b66c76c69cd8521afe335ccc6b590d6909abe5356c46a990d4e15a9033500869e08d351da66134b4669584d2909a500b49c16900ed1c11a2453430668486d021da00133ec567b88cf5099de333a0767208ce0119b62b35c46690accd1599223324066480cc12197a232e0565618cac019464b274664e80c903591433208864004c713d8ce53184662a1ac4c2188843104361f84c3b118605b09c960d98c112980e52fecc5f894bed117ce32f8465ee0abd6197a22af2485e20abbd1d76c3aed025da00bb10d7582aea435d20ab9c2172c32e24d5c012b76296e61adb465b40ab64116bc32d5c75a712b462167a4accca59902b2b1d65212c88758c92b141561e2ac24658288aff195f42abd4557984af2055e402bbc357606ae6195c032b64756890acd115902ab0c555f88abe0557422ae8055b86ab40d56412ac8055882ab00555822aa8255482aa70954a12a84454f84a9a155263aa48154786a8c0d50c329f4953c88a721d4de1a9b035330ca60194b042958252908a463147a4a8ec251a0ea2d1d4484a87c550c0ea102141a1a82055008e9fb193e44a7b064f28e9de1d3b42275454e78c9c91938a226fc64dc8c9b511362226b834d7009aa113483267864cd869971132a1263484c30e97c292f4125d844b90896a212c63a564a4ab849521529a2a53404a58494909286324f8549c0c9350d262224b4449602928112462a474648c0a917052223242c64830a905052041a4041480028f7251dc4a3b02475048e9051c632380346b148d2111924a3144461848c10916e522c4644cb088f290f6a21cc84360e862290a28a11ca41e9482b490387a040c4041080314fe879fc433f3947dd28fa849f4823e9007d200f9e19f2853e18e7be14f7811ee433d98c7a928f3c59e50a3c61077f34eec49dcc33b59076a04ec639d5cc3a59873b40e5879c7cd38b1270c28e0c31be8c37b866ed28dd029b61036a866d404da609b481368826d004d68e1aa0c34c2069314cfea19e463381266e08cb0b1921031e186312cc563189073100861c10c0ea97a9d2ec245ca38b6ca168162c7a258138af0495b4b2af1e55524a9a41500d291ba511489faa13b50275844e3209aa7134442658c4c224976392d46255944a41c94411245123fa4471388ce51164e2242243d2c85e7109c820d9840d3880458ff841f81c3e7247ca10f8c21e5b03c02c76278e8ce1cb98387406f078db4b1b2123534468878ce8a1998e3273063660c5461870e3071c5ec88ba4d170122d52c59650b04a15b942a25452e58a30b1440827d2c4e6509b4612f1e24d4448e308e0f118102291c4328080970f62c1d65839a486fce0d6a419e3c33a0865090c0a6161802b2404ede0932a110581f6a83b0f072100ce58174a02c0a04ea608b48108381e0c0359a05948096700f8d013ae0105c002780001 0x7e070604e02060be04c400e064400e06c400e06c6c2df28400df20408df28600e048400e028400e0442c0e050600e02c400e0242c7dfd0504dfe44c0dfe04c7dfd0608dfa06c0df40408dfa0600e0002c0e008500e010600dfe0600dfe4400dfe8400dff0600dfc8600dfd0500dfd050bdf68508df80608df905d2dfa05c8df846c0dfa8500dfb0500dfb0608df805d0df88500df90604df64600df68600df6c500df70500df70500df70600df446c0df44600df48400df4c400df244d0df2c606df18702de046c8de007c4de44708de00706ddf4700df14600def47c0deb46c2dec06c0dec02c0dea01c0de807c0de604c2ddf8700de446c2ddb4700dda4708dca0702dd74700dd64708dc60708dc746d8dc647c2de006c0de205c0de002c6cac8504cac4200cac0206ddd4696dd94684ddc4694dd84680ddc0690dd80680ddf4616dd94600ddd8700dda07c0dd94600dd606d0dce05c8dca47c0dcc05c2dd406c0dd402c3d790501d784401c6e0400dd285c3d730501d724401dac0402dcf4680dd10640dce4680dcc0680dc004d0dbe45c8dca07c2dca06c0dca02c8dc606d2dc605d0dc804d0dc601d9d6f0703d6f0501d6e4401c4c0404dc487c0dc485c9d670703d670501d664401db00408dc187c2dc14680dc30640dc04680dbe0680dba8400dbc8381dbc44c1dbcc480db88401db24401db283d1db284c0dbc43c0dbac480db883d0db6c550db4c541db243d0db242d0db08400c4c8380dae04c9d60c703d60c500db0c481d604300daec487ca90605ca88400daa4400dac8400c6e8383d56c500dacc481d564300daac400c1a43c1c1a04c0dab4708bc8c701da847c0da807c3d54c500da80303d50c501d504302da90700da84700da88301c1a040bd4ac707d4ac500da24300d480300da44307d3ec509da6c40bd288500d920506d9b470bd2a8500d900500d8c4500d8e4506d994702d3ec500d8c450ad8b4702d3cc500d8a4507d894704d808704d224700da602c4d844704d824608cb40707d9d0620da6c620da446e4d824624d24062bd7c8700da28400d3a0204da307c0da305c0d364300d38430bd7ec707d7ec500d364308d34c702d34c500d34430bd4e8700d320204d200617c1884c0bc8040bd4cc707c18c500d964500d7e4309c104208d444700d944509c124208d468700d8e8500d7c8300d8e8502d8e8503d98c500d9cc40bd2c8500d92450bda1470bd2e8500d904500d86c500da003c0d9e01c0d8e8500d848400da14703d9ac500d8e8500d8c8500d828400d9f4701d8ac500d8a850bd87470bd270500d9cc7c0d88450ad18c613d810500d9a84c2d8a83c0d9887c2d8a83cbca10501ca04400d9687c0d9484c0d4283c0d8e43c0d4242c2d8e0180d890500d9287c0d9084c0d8a83c0d8e03c0d8c02c0d8a01c6d1e861aca28602d8884ebbe28429d704609ce84421c4e4404d1e0618ca20600d8804e9be20421ca24400c0a0410d860394be00310d874700d810500d8405c0d8202c0d704604d1c0618ca00600d800494bde0414d1a0614cac0608ca80700d7e87c1d3483c0d7c45c1d3442c0d7a4400d7ac400d7ac580c040318bcac501bbe0502bbec500d5a8500bbe0502bbec608bcac700d7445c0d748402bbc8301bbc0400d768500d728400d788380d76c492c1683e2bbc8320d5e4500d584320c1603e0bbc0320d74c500d72c482bbc8500d564309d710502c028412bba8400d6c45d0c020410bba0409d710601c4e4400d710600c000418bba8600d6844d0d6485c0d5c46c7d6d0704d6c8700d688402bb88301bb80404d6a8700d6a8500d668400d6e8380d6cc610d6ac492c1483e2bb88320d644500d624320c1403e0bb80324d68c700d68c500d66c488bb88702bb88500d604304d648600d648500d6285c0d5247c0d6084c0d5047c4d5045c4d628700d628500d608300d5e85c0d5c46c0d5e8500d5c4600d5c850aca6c60abc6c400d4c43cabc6c40aca6c700d5a8708ca6070abc6c700d5447c4ca80700d5ac608bccc400d4a43c8bccc400d5b0700d5885c0d5247c8bccc700d5684c0d5047c0d588500d568300d548300d524700d550700d504700d528500d508300d4e45c8d408700d4e8300d4cc700d4d4700d4a4700d4ac705d468700d488400d3a4204d4907c0d4905c0d388305d44c701d44c500d388300d368305d42c701d42c500d348305d408700d324204ca60700d4707c0d4305c0d4444c0d4242c0d4047c0d3e85c0d3c83c5d164615ca24604d140614ca00600ce40410c4e0404d3ac7c0d3ac5c0d34c4c0d3803c0d3602c0d3401c4d3207c0d3205c9d120325c9c0300d300309c084325c9c0300d304305c9c0600d308600d30c6c0d208700d104700d0e4700d26c500d2e43c0d2c42c0d2f4700d2ac500d2d4700d28c500d248400d22c500d2a43c0d2842c5c948505c98850bc9f4600d16850bc9f4605c92850bc9f4700d1e8700cfa07c0d148505c9a8400bfc4500d264484bdc4400be20500d274700d230502cb445c0d2442c0d1c8705c968500d0c4700d224584bda4500ce80700d128400bfa4400d1a8700d0a4705c908400d20c700d218700d1cc608bc2c50bcaf4605c94850bcaf460bcaf4700d1ec700cf807c0d1f4608bc2c505c988500bf44500d1f4605c92850bcb10510d1ac4e5c9a8420bf24420cd004e0be00420d1d460bcb10600bf04500bde0500d1d470bcb10705c968500bee4500cf407c0d1b4700cf207cbcab0605c908400cce04cbcab060bcab0708bc2c700cf007c0d084700d188700d064700d1886e0d044600d14c50abc4c400d12c400d16c705c948700d02470bca50600d17050abc4c400ccc04cbca5060bca50705c988700cee07c0d174705c928700cec07c0d150707cb90505c9a8700d004700cca04c0d154707cb90504cfe4704ce40700d1306e7cb90625c968620cfe4620cea06e0ce4062abc4c705c908700cfc4700d10c700d118700d088700d0e8600d0ec600d0cc607cb74600d028507cb74708c6207c7cbf0510d0ac4e0d048600d008424cc644e4bdc4420cc604e0bdc0420d0d4707cbf0700cfe8504bda4508c5e07c0d0b4702c5a45c8c5a07c7cb30600cfc8404cc444c0cc404c7cb30708c5807c0d08c620d04c500d0686e0d054607cbb0600d030500d00c500cfcc404cc244c0cc204c7cbb0700cfec508c6407c0d034702c6045c8c6007c0d014704cff0700cff0502c5c45c4cc044c8c5c07c0cc004c0cfd4702c5645c8c5607c0cfa8700cf84708c620700cfb0500cee4400bec0400cfb0500cec4400cf64708c540700cf44700cea4408c5e0700bea0400cf24708c5a0700cf04708c580700cf68500cf90500cf48500cf08400be80400cf90500cf6c690cf4c410cf283e0be60320cf0c500cee8700cea8408c640700cec8708c600700ceec500cecc400ceac408c5c0708c560700ce8c600cdc02c0cda02c0ce94700ce48500be44500cd802c0ce60340cd602c0cd402c0ce4c504ce50700ce50500cde04c0ce004c0ce28380ce04300ce08300cde4400cde8400cdd0700cdb0500cd88500cd48404cdb0700cdb0504cd8c610cd8c410cd683e0cd243e4cd4c700cd4c500cd24400ccc4401bb60400cd04700cca4400cc60700cc84300cce4700cc40700cd08500cce8401bb40401bb20400cd14700ccf4700ccc8700cca8400cc20700cc88300ccd4700ccb0620cc8c6e0cc00620cc68500cc48400cc24400cc74700cc04400cc54700cc34700cc08400cbf0500cba8700cb68500cb28400cbcc400cb48402cb14700cbf0500cb88709bf88400cbcc7c2ca50600cb90500cbac602cb90517c8b0500cb84425c8a4402caf4702c9f0500cb6c502cb405c0cb402c2cab4700cb2c500cb14600cae8600caa850bbf68407c8d0505c8c4400cb10517c8d0509c068422ca30505c8a4402c8cc410cac83e0c8c4320c3203f0c260332ca10500caec512c8cc500c240410cad0600c8406d2ca8c522c88c500ca84310c884300c3003d0caac512c88c500ca8c402ca70600ca94700ca68700ca0840bc0e832abc08300ca48700c9e850bbfe8400ca28600c9a4615c8c4600c8206d0ca6c522c8ec500ca2c40ac0c831abc08300c2e03d0ca4c512c8ec502c98c612c8ec600c984610c8e4600c8006d0ca30600c964615c8a4600c7e06d0ca0c602c8ac400c944610c8c4600c7c06d0c2c03d0ca10600c9ec412c8ac400c720614c4e0602c9cc5e2c92c532c8ac520c9c45e0c924530c8a4520c7a05f0c7605e0c700530c4e052abc08600c904610c884600c7806d0c9c4300c9c8300c9b0500c94c500c90c400c98c700c92c500c9b4700c96c700c990600c970500c954700c930500c914705c8cc400c8c8400c888300c8ec505c8ac400c8d0600c8ac400c890602c7f0500c7e4402c874700c864708c360702c850700c844708c3a0700c868502c830500c86c692c7cc410c8483e0c220322c78c500c82c400c7c8400c788300c808700c7a8408c420700c830700c7e8708c400700c80c500c7ec400c7d0700c7ac408c3c0700c790708c380708c3787c8c3b46d8c4346d0c764308c4146d8c3d46d0c768308c3946d2c6206c0c6202c2c734600c728500c204502c5e06c0c5e02c8c3a47c2c5a05c0c740340c5a02c2c5806c0c5802c0c72c502c6406c0c70c508c4247c0c6c05c8c4047c2c6005c0c730700c710508c3c47c0c2844c2c5c05c0c6804c8c3847c2c5605c0c6a04c0c6e8382c6ac500c6a4300c6cc500c6a8302c690500c684400c688404c3447c0c6605c0c668400c650600c630500c5e8500c588400c650700c610500c5c8500c568400c630700c610500c5ec610c5cc410c5a83e0c5443e0c58c700c56c500c544408c510702c510500c504408c3e07c2c3e05c0c3e01c8c3a06d2c3a04d0c520250c3a01d0c4e8408c4206d0c4a04d8c4006d2c4004d0c500354c4ec600c4ec408c3c06d2c3c04d0c4603d8c3806d2c3804d0c4803d0c4c8380c4404c8c48c702c48c500c484304c4ac700c4ac500c488308c470702c470500c464400c468400c44c480c4484c0c1c07c4c1c05c6c1c02c0c430700c410500c3c8500c388404c410700c410500c3e0344c3cc610c3cc410c3a83e0c3643e4c3406d0c3404d4c38c700c38c500c364400c348402c2ac400c2a4300c328500c308401bb00402c2f0601bae0400c334702c2d0500c314700c2e8700c2c8400c2a8300c2f4700c2d0620c2ac6e0c280622c290500c284400c288401bb083d1bae83d2c254700c248700c204700c26c501bb044c0c1a03c0c24c500c1803c1bae44c0c274700c250700c2247c0c1e07c2c230700c224700c228400c20c500c210700c1c07c2c1f0700c1e4700c1c0700c1e8400c1c8404bd605c6bd602c2c194700c184700c1b4700c18c700c1605c0c164500c1404d4c144700c144504c12c700c12c504c10c700c10c500c1243c0c1042c0c028604c0e8704bfe4704c0c8704c0a8700c008504bfc4700be44504be20700c088400bfa4404c068700c068504bf84700bf84500c0cc600c0ac500c08c400c0ec700c06c504bf64700c0f0600c0f0600c0cc600c0f0704c028700c0cc700c028704bf44700c0d0700c0b0700c070504bf24704be00700c0b4700c070504c008704bee4700c0906e0c070620c0486e0c008624bf04624bde0620c048400c04c404c02c700c00c500c030704c010700c010500bfcc500bfac400bfec700bf8c500bf68700bff0601bb644c0bff0600bff0700bf48700bec47c0bfd0700bf90500bf28704bdc0700bfd4700bf90500bf08704be44700bfb06e0bf90620bee8620bea46e0be44624bda0620bf70600bf2c501bb444c0bf70600bf0c500bf70700bf4c700beec500be847c0bf50601bb244c0bf34700bf10700bef0500be647c0bec8700bea8400be84700becc500beac400be64700be8c500be68400be4c504be50700be50500be2c500bd203c0be30700be08700bdc4700be34700bde8700bda4700be0c500bd003c0bdec500bce03c0be14700bdf0700bd807c0bdcc500bdac500bdd4700bdb0700bd607c0bd84700bd60700bd88400bd68400bd402c0bd48400bd2c700bd04700bd34700bce4700bd14700bcec704bc84700bc84505bccc701bccc504bc64700bcc4500bcac700bccc500bca4520bba4500bc24604bc44704bc04601bc6c700bc8c500bc6c521bc0c501bc4c511bc0c500bc48510bc08500bc50700bc28610bc08600bbe4610bba4600bc30700bc0c601bbf0600bbf0700bbc45c1bbcc500bbc8500bbac600bb844d5bb8c701bb8c504bb88700bb88501bb604c1bb404c0bb403c1bb204c0bb6c700bb44700bb74700bb24700bb54700bb2c701bb003d0bb002d1bae03d2baf4700bae4700bb14700baec700ba60500bad06e4b9a0626ba38724b988720baa4720ba807e6b9c0728adc8600ab40202ba684e0ba604e2a728500ba64500ba48336b8b4702ba34626b874604b8a4700ba24624b864600b7c0718b6a0700ba006e0b9e0690b9c0620b760610b660602b8b4620b9a46e0b984634b864620b7e06e0b7a0630b6a0622b898720b888720b784720b9607e0b760722b874620b864620b9406f0b9206e0b900630b660627841051683ac500b8e84e5840442483a4301840042083a0300b8f4708a708702a70850483642008360207b2706278350606b26c626834c600b8c87c6b0686265f28605b2644158344404b2643148344304b0642145f24201b2604118340400b2603108340300b0602105f20204b8b87c0b8d4700b8b4684b884694b864680b880690b860680b84c502a5c8500a5c0203a62c410b848330b8243e1a620320b824682a584400a580103a56c501a560300b814642b7f0580b7e0580b7dc8c2b7b8780b7a8780b784780b760780b6e05c3a490510b70c422b7285d0b7484e0b6c8421a484420b7242a0b2c0601b240423a450601b710582a44c600b70c580b6e87c261c8600b6c8581a444400a44430061c4201b220400b220300b040208a3c8702a3c8500a3c42007900208b6b87c2b6b4680b6a4680b680690b660680b5c04d0b4404c0b5645c4b6407c0b6406c9a350713a350510b5ec428b6087d2b6085d0b6284e0b5a8421a344420b6042a0b580601b3c0429a310803a310601b5f0588a30c802a30c600b5ec5886188800b5c87c26188600b5a8581a304400a3043006184201b3a0400b3a0300b340209a2ec613a2ec511b58c498a2e8612a2e8510b588491a2e4320a2e4228b5606d2b5605d0b5601d1b548390b544390b5506c0b52c490b488320b5043e0b424320b468320b4e43f0b4c43e0b4a4330b404321b48c4a1b46c480b4884a0b468480b4446c0b4244a0b404480b3e43e9a290803a290601a288400b3a45c0b384400b1208c4b1206c6b1202c8b3207d2b3206d0b3202d9a26c713a26c510b3cc490b3a8321a264328b3007d2b3005d0b3603e0b340320b3001d0b38c40077043c177004c9a250803a250601a244400b3605c17700400b3445c0b0008c4b0006c6b0002c0b324700b3045c4b2e08c0b2e06c78310616830c61583084248308321b204420b204323a1ac511b2cc492a1a8510b2c8491a1a4320a1a4223a18c512a188511b1e0320b1e0223a14c512a148511a144320a144220b2a839782cc510b2843e582c0320b294709ab2c708abcc7078290610b26c4258288420b204700b1c4420b0a04e0b060420b278809a6f0803a050608632c8058248400b1a4400b1608c9ad308039fd060864cc8019fc8400b2245c9ac24400b1208c39fac510b24c490b2283219fa4320b0803e0b040320b218708ab0c700b1e47c2b1f4700b1e4702b1b472864ec720b1a8721b1047e9ac24720b1007e8ac20720b1d8809aaf0808aaec800b1ac401b0e48c071443c0b0e08c171404c2b198800b184800b140802b1748039f4c500b1648019f44300b120800b100300b18c7939f8c510b168320b0e0320b14c7939f2c510b1283219f24322b0f4800b108300b0e4802b0c07c0b0c03c0b0c47039e4c5019e443017160300b0b88039e90608aac880171404039e30608afe88019e24400b0805c0b078809a6d0808a6cc800b0208c9ad10808ad0c800b0445c0b0008c2b034800b024800b000804ab24700ab2450aa108706a108504ab04700ab0460497c071097c061771884c4aae4800aae46009e044019d2430064e040b9e6c8079e6c607718c504aac4800aac4600afe450aa1e8706a1e860aa008806a008600ad28400ad0830164c040ba02c717a02c510afe83e0ad083219d2432497a071097a051071203e064c032baa68710afc8597aa28510afa8410ace42209de0224afb48c0afb46c7854c5806448580acc43009dc030baa4c807aa4c607854c50baa28807aa286006448500aca8400ac883009da44009d643016480400644030baa8c717aa8c510af883e0ac88320aba46009d843206ec032baaac717aaac510ac683209d643206ea03289d4c7129d4c510ac483209d44320af603e0644032aa20c806a20c704af407d0af406d0ac284009d2440771a04c0af54700af208cb9ec8710af08590ac042209d0022b9eac8079eac60771ac506ab68500adc8404ae48804ae28700ad88404a9a4804a96470885208006440707a9f4727ae6c724ae28724a9847249760727aa14727ae8c724ae08720ad68400aee47e4a9647249740726a954725adec724ade8724a944720aec07e064407219bc8500aea02c6a8f88079c50609adb050b972c600ae888c0ae684c0ade83c0a7e0606a8d88029c50600a7c8600ae406c0ae203c0ae002c0ade01c0adc4587a7b4704a744700a744509960442581444039604321814430495a0718810070095a05128100504ada04946740410ada03906740317a934720adb0724a76872495c4720ad807e0ad602c0abec5009be8500a724500ad403906d20334a704700a704500a3c440495607188360700956051283605008a804107900404a6e4800a6e4600ad245019b4430882408028240600acc05c0ac20504a6c4800a6c4600ad045009ba430ba4ec807a4ec600ad2c50a62088066208600ad085019b44304acf08c0acf06c0ac505cba668807a668600acc85009b8020ba690807a6906009b68400aca04c0ac803c0ac602c0ac401cb9eec8079eec600ac2c5009b44304ac008c0ac006c0abec500a644403950432180a4300950041280a0400abe0330abc45c49260710926061aa904706a904600abc450492407109240610ab80510aba03caa88c806a88c700ab886c4920061092005108a40410ab64600ab44300ab706c0ab4c5e491e0530a90c700a84c60aa228700ab0860494e0718830070aa128700ab2838494c071882c070aa0a8800aae8600a6e8400a6c830882808016320400ab1460ba0cc710aaec510aac83e0a6c8321822432494a071070803e06320320a86c80ba79050ba0c862a81a8600a788500a6a840b6d0832a6308300a0c441181a44006d00411630040ba9c03e0a9c0399672032467203145f20300aaa88c0aa884c19d483c89ca4800a824600a6844096e843089ccc800a80c600a66c400aa646c0aa443c19d442c0aa2018ba9d8803a8d0600a93050b978c600aa088c0a9e84c0a9483c0a7e4600a9d8803a8f0600a7cc600a76c500a9a06c0a9803c0a9602c0a9401cba7907078390500a8a870683c850181244049460714840070ba79470b95f051783905099c08700a7a85096da8429a3e47098aa442178a4404942071881c0700a9204e9676042a9228510a904690a88423aa23461aa12c59aa0ac53b820c510a8ac41a70483ea6c8833a6308320a224610a1243e0a0a43318204320a864230a86053070403e06c8033063003289c70703a750507948c71b820c7086e6841863c8400a8e83e0a8c8397670832a67a83165f08300a524714a4247006c4041162a0400a8b47099c10703a75050a964851683c8504a4047018104400a89c800a878800a208700a844590a7b0506940871a81a87026c2841262a8402a7e83e2a7c839b67c832666e83165f08300a504710a424700a0844118164400a8243e0a8043998ae43209f0431178e4304940071881a07006c2041062a0400a7e03e0a7c039967c032466e03145f00300a7b062699c86e693e863683c8620a5e46e0a404620a06441180e440499c06e493e063483c0620a78c61783ec410a7083e181c432493c061483a06006bc0330a794700a75050b970c51783ec504a3e470181444098ac432178c4304938071881207006ba0410a76039466c0310a7506279a0c6e7944c63783ec620a648400a5a46e0a3e462499a06e493a063483806206b80410a7284e06b60430a710620a5846e0a3c462499806e493606348360620a6ac700a6ec527832c50a6308700a6c85265f08500a04431180c430493407148340700a6b470b954c517832c50262a8500a4e4714a3a4700a6843e0a6643998a643209ee43117884304930071880c0707996c6e7932c637832c62863c8620a648400a5446e0a4c4630a3a462499606e493206348320620a64c40180a4300a62c400a604500a5c4400a564303a5ac400a5a4400a5443036b4422262242006b403116220300a62c683a5ac400a5e4400a608590a5e83126f842e26b2423262242206f802e06b202306220220a5c8590a5a8310a5842e06b00230a568680a5484026224403a534700a50c700a4ec50863ec400a0285016200503a534800a52c800a4cc50261ec400a4a46c161e0500a53061a968c61870cc4e863ec420a1e8700a0084289c844206f604e06200420a5107126f4c4e261ec420a1c86009fe8420a4645c09f044206f404e061e0420a4f0800a4d060863ec80261ec6009fc8400a4445c09ee4400a4ac510a48c490a468500a448320a1a46009fa43206f203e061c0327a430703a3f0504a428700a3e8500a3a84036ae832261a8300a3645d06ae041161a0409a3f0703a3f0504a408700a40850178a4400a42c610a40c4126f083e26ac833261a8320a384510a3244d0a2c43e0a2a433178e43206f003e06ac033061a0324a3ec610a3ec410a3c83e178c43206aa0334a3ac700a3ac50861a870261a8500a3044d0a2843117884304a38c700a38c600a2e85c0a1447c4a1446c4a36c710a36c510a34c494a328700a328500a308320a2e4600a2643206ee03e06180324a2c4700a2c4504a2ac800a2ac600a28c400a2685c09f248c49f246c0a2443c0a22c70682ec600a1847c492e07148300700a23870a96cc61682ec600a1e8700a208326994c6e692cc63682ec620a1c8620a1646e499406e492c063482e0620a1ec700a1cc600a1a85c0a1447c0a194700a168500a144700a12470682a450492a071482c0700a104700a0e4400a134700a1087ca96a451682a4500a0e86e699246e6928463682a462499206e4928063482a0620a0d0800a0ac806826c600a04c4009f848c09e843c48280800a0d88089cec800a08c608640c400a0288009e643c88220800a06c500a0b88089cf0806826c608640c400a0088089c84800a090720a070506990c7e6826c7209fe87209f647e09f0472499007e48260720a054728640c7209fc87209f447e09ee472498e07e48240720a030800a00c8009fec6009fcc4009fa85c09f248c09e243c09f948009f685009f483009f248089c8c8009f0c6009eec4009ec46c09ea43c09e947209e6c7209e487e09e247259cec8019cec6009e0c5009ba8305822480182246019dc45c19d245049df08c09df06c09d505c59cc88019cc86009dc85009b842059cb08019cb06009b6c4009da04c09d803c09d602c09d401c59c8c8019c8c6009d2c5009b483049d008c09d006c09c6c7009cec527818c5019c0c4066c6831662e830591c471582047009cc45e09ca45909c845218a2451178e4504916071481a07009c7470b966c517818c506966871a81887059c483e09c4839b678832667883165f483019124511816450491207148160707988c6e7914c637818c62698886e69148636818862598846e5914463581846209c2423498806e4914063481806209c203309c306019bf05049c0c7009c0c50784ac405918471581c4701918451181c45018a0441178c440490e0714812070090e0510812050089e041078a04009c106279acc6e7962c63784ac62598646e59104635814462498206e490c0634810062090a041080e04009be03309bc429a62e870662e85009ba84265f48405908471580c4701908451180c45019b844e19b644919b4442189c44117884404908071480c0700908051080c05009b804e09b604909b4042089c0410788040597e45e5906453580a452197e43e1906433180a432497e05e4906053480a052097e03e0906033080a03209aa44009b2c4009a844009a4430098c03009b105009ae47009a207009b2c70098a03009b307c09b0c4909ac47096d843209a00709958032580403009aec5809acc400988030991a022580802009aec70099e07009acc70099c070098603009a886109aa85309a642e098402209a907c099a0700982030996e022580602009a6c6e099806209a4870098002009a507c099607099520225802020097e02009a2c5809a0c40099a440099643096ce422862842009a2c70099e47009a0c70099c4705804030099e849099c83186fe42e86c042386284220994061099202e09900235808022099a861099842e580602209968708628470098e0215802020099487009920700990880098e830098c870098a83009844300980420098d07c0988470098243096e4422863a420098ac6e0986462097e42058040620988870098683086de421863a42058080700984c6e0982862097e42058060620980c6e863a462097e4205802062096cc80097cc70094e8800904480096ac80094c8800902480097d870094a8800926870097a86009004800968c80097ac6008fe4800971460095ec600954c50a62cc40091c850580084006a84500978448466a440067c05009798800973060095cc50285246c097643c097442c06440180966c80095ac608638c50094888057fa85008fc4800972458466845008ae080096f0500958c500952c40091a84006a6440097148078494600964c800946880091885008fa480097188078494600962c80094488057f885048f848048ac080096f47e78494720960c7236d4c520950c40094287208f847208de07e08ac072096d871096b069b81f0610965051a702c4ea62cc4209228700968862091684206a0442087c04e067a04209674700963460b81f070091485057fe840069e450067805009674800961460b81f0808638c5009408800912850069c45008da08c096588009634800961460093e880091085008d808c095f07178510510956c4e093c8700920860090e84208f6470069a442087a04e0676042095f880095b4607851060093a880090c85057fc84048f44800698450095c448466644048aa0800674050065c040095b472095907e78510720950c500938872090a85008f4472069645008d407e08aa0720957472093687208f247208d207e08a807209550807845060a62cc800934880090884008f0480087604c09558807845060093288057f684048ee48048a6080095307e78450728638c720950c50093087208ee47208d007e08a607209510500906840094f871094d069b8430610947051094ac62093cc500934c42092e871092a84e58008420694442087204e067204209494700945460b843070093ac600932c508626c400692450067005009494800943460b8430800940c800938c600930c5057fa850069045008cc08c094788009454800943460093ec8057f885008ca08c0941061093f05186fcc4e8626c42092c871092884e57fe842068e442087004e066e042093d470093b07109390510936c4e57fc842068c44208c807c086e04e066c0420935880093308009310608626c8057f684008c608c086c04c092fc80092d08008c408c092b88009288800922c700926c620920c50092486e08ec470092387008c207c0921462091e86e08ea46208c006e08b406308a4062091e840091d080784d06009190500916c80090ec500908c40580088008e8480086a04c091d880784d0600914c80090cc508636c4048e648048a2080091b07e784d0720912c72090ac5036e0c4257fa87208e647208be07e08a207209194720910c720906c4057f887208e447208bc07e08a007209178800915080091306009110508636c4057fe88008ba08c086604c090f472090d072090b0500906c4057fc87208e247208b807e089e072086404c09094728636c720906c4057f687208e047208b607e089c07209058710903069785b06108fb0510900c6208f6c5008f0c4208ec87008fe86208e8842486244e466a442086204e066a04208fd48008f9460785b08008f4c6008eec5008e68504668450879e08c08fb88048f948008f946008e4850279a46c879a08c08f747048f507108f505108f2c4e08ea86008e2842279845c486044e4666442879807c086004e066604208f188048ef08008ef06008e0840279646c485e44c879608c085e04c08ed87008eac5008e988048e708008e706008e505008e2c5008e0c40279c46c485c44c879c08c085c04c08dc88008d685008ce480879408008df05008da88008d485008d084008cc48008be440879e080068a04008df05008d888008ca48008bc440879a08008dcc7908dac5108d8c4108c246008ba432068803208d6c6908d4c4108d283e08c847008c045008b84328798070068603208d0c5008c648008b6430879608008cec7908ccc5108cac4108c884008c683208c4461068403208c287008c084008bec5008bcc4008ba88008b884008b6830879c08008b4c7008b003c08b506008b206c08b287008b0c5008af48008ad46008aac6008a6c5008a28500682450088602c48ad48008ad46008a0850088402c48ab07108ab05108a8c4e08a4860089e8420680442089004e065c042088a02d088202c48a708008a7060089c840089605c088e04c088002c08a4c50089a05d089405c48a308008a306008a1050089ec50089cc40089205c088c04c089a870088802c0898c49089683208944600892432067e0320890850088e840088c4401602040088ac50088805c4886c710886c510884c4108828400880832087e43e087c880087a85008768400872480086a440086208015fc04008788400874830086843015f8030087d8800870480086644015fa040087b4720878c7e086e4720864440086007208774720874c7e086c472085e07208738800870880086e850086c84015f6040086b4720868c7e08668720864840085c07208638800860850085e840085c4402843880281f0600851050085ac60084c8800848850084484096a4830084f050085888c085684c064483c0846c50285206c085403c085202c064401c283f470285105177f1050084a87096d6842083e470085044257f044007c2071878c070084e04e965c0422819060084b050284cc6127f2c600818440084c43207f2430073c04105f4040283d470084b0702815050083c470081444007ea07d283947028110502848c5127f0c5008384700810440084843207f043007c0071878a070073a0410846039071c0312837062083646207e606f07cc06e07be063079006228334702844c5127eec500832470084443207ee43007bc0718788070280ac40080a4302831461282cc592828c5327f4c510840c41083a84008348320830461082c43e082843307f4432075c03f074003e073803305f20322821060083f0500842c6127f4c600838850083284096cc8328624830073604115f00400841470083f070281d050083c87057f044007e207d281ac51083cc4186fa83e86be8338624832082e461082a43e082643307f2432075a03f073e03e073403305f0032083b0600838c612812c41083683e07f043207e006d075803f073203308354700832c70280cc508624870082443107ee43007de07d075603d0831870082ec7007dc07d082d470082a470082988028230600826c800824c400820c700822c5277f2c50081cc40081a8700812840080c830080047107f447007da07d075403d0821470081ec5177f2c500818870081084096e2832863483007ba071478e0702808c6e27fec6377f2c620816862080e840080846e07fe46357f246207d806f07ca06e07b8063078e062081d0620814862080a830080646e07fc46357f046207d606f07c806e07b6063078c062081b4700818c700816c500814c4086dc831863483007fa47107f247007d407d075003d08130620810c62080ec40080a830080446e07f846307f046207d206f07c606e07b4063078a062074e03d080d0628634862080a830080246e07f646307ee46207d006f07c406e07b206307880620808840080683008044300802420080188007ff06007fd05007fac8007f8c5007f6c4007f547057f2c5057f0c4007f287007f084007ee83027e588007ec88007e885007e4480876608027e348027d705007ea88007e248007d6440876c08007ecc7927d4c5107eac4107d4432073003227e107007e8c6927d2c4107e683e07e047007d2432876a070072e03227df48027d0c5007de48007d0430876808007e4c7927dac5107e2c4107e084007de83207dc461072c03207db48007d8c5007d6c4007d488007d284007d0830876e0808767c8c07ce440876d87d27c8c4007c8030876b46d07ce85b27c683107cc42e07c6022876987d27c484007c4020876f87d07ca84007c883007c643007c442027bb47007c346007c0c6007bcc5007ba850072a450279e07c079e02c07c348027b746007b6850876c48c279a06c079a02c07c107127b505107bec4e07b4842876a47c074c44e072844227a405d279805c07aa04e071c04207a402d079802c07bd08027b306007b2840876848c074a44c279606c07ae05c07a804c079602c07bb08007b906007b705007b4c5007b2c40876e48c074844c279c06c07ac05c07a604c876248c27a006c07a002c27acc5107b0c4907ae83207ac432074603e072603227a706007aa85007a884007a644015e804007a4c50476448c07a206c07a005c079ec71079cc51079ac4107988400796832079443e878d070278d050078c440876c07d276c05d0792035076c01d878ac61278ac41079083e078a432876a06d276a04d077e03f0774033076a01d8788c702788c500788430876807d276805d078404d077c03d076801d478ec70078ec50078cc40078a8400788830876e07d276e05d078204d077a03d8782c712782c510786c4907848320782432876207d276205d077803e0772032076201d0780839877b080277b060077e850077c840077a440077805c15e2040077684115e283d0774c50077245c15e244c071e08c471e06c077003c671e02c476ec71076ec51076cc41076a8400768832076643e476407d076405d076204d2752c500760840075e830075243015dc030275b8802751060075a480075044015de0402759472274f0500760c7e0758472074e440074c0722757472075ec7e0756472074a072075d8802755060075a8800758850075684015da04007554720752c7e0750872074e84007480722749060074c850074a8400748440074605c074507815dc83c0742c6a273f47015de83d073e070074147015da83d073e4702737880073cc80073ac500736880072a480071803c2735880073d0800734880073048c15de44c072408c2733472073b0720732872072e47e0728472072207e071c072073988007370800734c800732c50072c48c15da44c072008c071403c272d4800730880072e840072c480072b0800728c50072645c15e844c071e08c2721480072488007228400720480071e080071cc50465e06c071a03c665e02c05d844c27154720718c72071687e0714472470808007080600712050470c480070c4600712450470a47047060700710c48070ec4a070a87c4704070070c05206f0050070b070070004006fe040470208006fc06046fa07006fa050070687c0704470070845206fa450070707007004400705470070245106fa45006f607146f0070070086e06fe46e06fc46306fa46206f806e06f406306f006206f804006f688006f486006f205c46f047006f045006ee04d46e908006e9060164844c06ec43c06ea42c064401846e6c8006dcc6006dac5046d088006ae86046a848006e84680682460467c08006e4c5006d8c4006ce85006a645046e2c8006e2c6006d6c5046cc88006cc86046a448006a446006ca86036a284006a246006e0c6006d4c5036a2c4006e708006e306046c888006ac86046a0480467a08006e788006e306046dcc8046c488006c2860469c48006e507e06e307206dec7e06dcc7246c687206e0842469e472467807206dec5006c085046dd08006dd06046be88006be86046db08006db06006d705046bc88006bc86006aa850469a480069a460068045046760800676060065c05006db47206d907e06d707246ba87206b885006d484246984720696450467407206b686006d283806d108006cd06006c8c8006bec6006bcc504694480467208006d188006cd06006c6c8006c2c6006bac5046ae880469048006cf07e06cd07206c4c7206b8c5006cac4206b487e06ae8724692472467007206c988006c708006c506006bec6046ac88006c307206c0c7e06bec7206b287e06ac872468e472466e07206bd47206bb07206b905006b6c5106b087e06aa872468c472466c07206b4c5006b285006b084046af08006af06046acc8006acc6006aac5006a908006a506006a0c80069ac50069488015fc44c466a08006a988006a5060069ec800698c500692880468248006a707e06a5072069cc720696c5006a2c420690872068a47e0682472466807206a1880069f080069d060068e880068848c15fa44c069b47206990720697050068c872068647e06804724666072069588006930800691060068ec80068cc50068448c15f644c068ac50068888006868400684480468308006830600680c50067e45c160244c067d080067ac800676c500672880066a480065603c067d8800678c800674c5006708800668480065403c067b8800679080066e880066408c06774720675072066c8720666472066207e065c07206738800671080066ec80066cc50066008c065003c066b88006690800666c50065e08c066488006628400660480065e080065cc50065a03c065802c06574720654c72065287e06504725640c801640c60064ec5046324800632460064c450563ec80163ec60164cc50463e880063e860064c850464b08c064b06c064505c164804c064803c064602c064401c464208c064206c063cc700640c521634c504630470063e452061a450461207185f0070063d4705638c511634c5006388714634870562a470062a450163ac6e1636c631634c62063a86e06368630634862462e462461606e461006345f4062063a840062844006390800637060462c48006264604634c700634c50462447006244501630c701632c521624c50063087006328520624850460e07145f20700631470062ec70162ac50062c85106248500620471461a470062ac62062886e06268630624862062246e061e463061a462461406e460c06345f0062162284006224401621080161f0600620c80061ec60061c45c561ac70161ac50461a870061a850061844d061687006140701614870061447016130800612c80060e880060a48015fc04c05fc03c06138800611080060c880060808c15fa04c060f880160d080060cc80060608c15f604c05f603c060b88025e646c85e608c1608c800608880060648085e6080060405c160204c060203c060002c05fe04c05fd47205fac7205f887e05f647225f147005f4c7005f047005ee07d15de03d05f347015f0c7005f087005ec07d15da03d05da02d25ed48015eec8005ee88005ec48085e008085e187d85e048c25e606c05ea05c15e804c05e803c05e602c85e007d25e005d05e404d15e203d05e202d05e001d25db47205dec7205dc87e05da47205d803d04d443025d484e05c845005d404e15ce04c24d885045d6c7e05d6c5e84da87224da85245d447205d445215ce44045c607205c605265bd46345ba46205ba45245d206e45d006345b606205d205e05d005305b605214c244004c243015ce04c05ce03c04b644094f686115cc83184f646105cc43114b402204b401205cd06e84e286204b002094bf07134af06184bec7124aec6114ae84204ae832155a442055a43225ca06c05ca02c84b8c702482c50048243002fc03025b347284d6872247885005b2472047842005a407e0596072055802102f80203495051247ac5005c885005c604e05c444e05c243c05c004e05be03c05bd87e25af47225bb46805ae47205ba468059e07e059c073059407205b806905b606834710502470c501470440047043012f404002f40306571461755ec597556c5372f2c5115b4c41655e859655685362f285105b484105b08334570461555e43e555643352f2432455e42e455642342f24220570061155e03e155603312f2032055e02e055602302f202205b5470949907134990518480c702480c5005b284e52ee44242ea43012ee04202ea03005b1880947708034770608476c802476c6081d288005ae87c21d2860555444152e8440455443142e8430452a42141ae420155404112e8040055403102e8030052a02101ae020346ec5115a8c4105a684005a283205ac43e05aa43305a0432146e03205a8c69346ac4105a6868246684005a443e146a032046602015a2c783464c5005a2878246485005a0478059e46c21cc4501464030046402001cc01094cf490345b47084cf090245b07081e6c90059cc8c21cac70145a850045a84001ca830155245005524400528430059806c94c805084c804081e00303458c51159ac492458851059a849059883314584320458422056e06015500320550022945507134550518450c702450c50059684e14544420450430129e042029c030058202c944f080344f060844ec80244ec6081c8880059487c21c8860144e440044e43001c8420058e05d058405c157e041129a040057e031029a030057402101a6020944d071344d061844cc71244cc61144c842044c832058c45c157c442057c432859207d056a07c259206d456a06c059202d656a02c944ac71344ac511590c49844a871244a8510590849058e833144a432044a422058c060157a032057a022058ac5d158883b15868391582831058843b0586439058243105844239448c713448c510582440058043e144803294470813447061057ec421446842057c470057a45c0578442857208d053c08c257206d453c06c057604e0574042057202d653c02c243f060043e840054e440057187094ad071344506184acc712444c6152e684242e6832154c442054c432056c07c9517071343d0618516c71243cc61143c842043c832056e45c95004428500432056a07c256d470343ac51243a851056c470143a432043a422056a070154a032054a022256806c056802c3431050056444c14300400566c689522871951e86134368411436022255d4729524c720564c40056287e0560873951e872055c072055f47094aac713438c51055c43e52e403284c0c80055a478342546014248501548450342b0510558c4e142a842054e4600548442052c043255588294d3082342306081e8c820554882142284005524820546440054008e84c8082055788094a9081342f06184a6c800554c4252e2842054c4700544442053e08c053004e052a042951508134210618512c800552c421420842055045c94fe442053c08c052e04e0528042254d872851cc72054ec50054c872054a47e053a07e053607385000722545882951b0821549050851ac820548c500546c400544882153848e94fe482026043c053808e84fe082126004c253f4800542c79341ec510540832053e480141e432053c080053a06005380320536880253407c053403c2531882341b0600532c8e85188820530482141a440052e0821260040052d060252b88294d108284d0c82052a8820528482052608e81e0082a4428806442870051c86044ac48004ac470051646043b608182e608003b607122e607005020610500060a4348806434860052483844aa48004aa460052243843b408182e408003b406122e40600520039051e038a4288906428870051a86004d284004d083044a849004a847005144601418440141243082e209022e2070050e06c04fe06011e804001e0030051d470b42cc81742cc61051ac51051883e04d083244a648004c047004a64600512450041843243b208103b2061025c03e01e80320517470b462c817462c610514c51a45e880645e860051285004ce832141243243b008103b0061025a03e01e6032451108c051106c050505cb49e881749e861050e851050c84904cc4220416022b4a108174a106104cac4204bc87004148420238442050a04e050803c050602c050401c0503880a48ac90648ac7044a489004ba88004a48700501470b41cc81741cc6104fec5104c8832041243244fc08d44fa08c04fc06d04fa06c04f803e01e003264b285004e284004f6468749d88274e708244e4c8204dec50449a88243ac48204f408e04f203c04f002c04ee01c34dd460240ac7004dcc6004c6c50140a850b47f080747f06072fb050a48c880648c86062fe850449848004984600454450140844043a608182ee08003a606122ee0600332051029e0500494460140445004ec039140244004ea84c140085004e804c0488450648f880240f06094e1050b3aac6172dec60639a881a2d8880222a84121dc84024e683e24e4839b1fa83261f883161b0830448e4800486460040e44093aa43252de430439a08182d8080022a04101dc04004e603e04e403991fa03241f803141b0030648d47294e1072340705063e487e639887362fe872448c4720484450140644043e407e439807342fe072b496c717496c517304c4104d683e448047004b8460048045004504400408432439407182ea070039405122ea0500330041029c040022203304e306e448246243e206e439606342fc062749747204e107273ecc7e73a4c737304c7204c4840447e472047c450040644033a243212da43043de07e439207342fa072039005122d6050022004104de03904dc03301f603104da84e04b6460047a450040444204d8428021e04304d70634478462047844243dc06e438e06342f806203dc04e038e04302f8042040244004d4428b474c807474c6004d2c5272f6c50a1d088061d086004d085261b08504476480047646004ce452044e45003fe430438c08182e8080038c06122e806004cc05e04ca05904c8052032e051029a050747547273d8c7e738ac7372f6c7281dc87204c484044744720472450338843212d443043d807e438a07342f6072038805122d405004c603344c4c6204c4c424470462047044203fc43004c242a43d606e438606342f406203d604e038604302f4042a492870649286004c0852630285004b884004be45e4372071037206104bc05904ba053032c051649346263ea86e63a0863630286244b246e437006304b905344b685304b684344b045e04b044e436e053036e04304b506e04b246204b0430436c06304928700488850048284004ae46904ad46104a2c7104aac5904a8c5372f0c510498c41049087004a685262ec850048084004768320444461043843e042e43312e0432438407142f207004a4053024603e021c03301d203204a3880348f0600497050b3aec6172f0c6084108800486860047e8500474840923683281de83004624814456480042c44112d844004a043e049e4399334432041c4311298430438008182e0080021a04111d0040049c03e049a03991fc03241f403141ae030348f072347d05073d4c7e7382c7372f0c72048e872047c8500472840321883221ce830046c47e0460473045647243d407e438207342f0072021804111ce04004994720497072347d0500494c51048c87204848500470830046a47e0454472042a44112d644043d007e437e07342ee072049387004914708410c71048ec51048cc41a39e85162ec850825083e822c83381de832045e47144524700442461043443e042843312de432048a423024203e021603301d003204894620486c630484c4163ce86e637c86362ec862224083e221483321ce832046846e045c46304524620440451043243e042643312dc43243ce06e437c06342ec062024003e021403301ce03204834620481062047ec63047cc41047a841047883e0470832046646e0450462043e451043043e042443312da43243cc06e437a06342ea062021203304774720474c720472c5081de87221ce8500470840046447e045a473044e472042243112d443043ca07e437807342e8072046e869046c841046a831046844004664300464422023e02e021002301cc02204630810461061045ec80045cc60045ac42043c8700420842045845c041c442023c04e01ca0424456c710456c510454c41445287004528500450840044e832044c461044a44d044843e04464331298432023a03e020e03301c803204458720442c720440c60043ec50043c872043a47e43c807e437607342e60720439472043687e04344720432450043044043c607e437407342e4072042f882042d082042b0500428c820426c600424c500422c400420882041e48e041c482041a43c43c408e42e20825410c801410c601418c527300c501408c404410880041086004188526300850040884003fe830536a48152e0480136a46112e0460141645e14144591412452132a4511298450436a08142e0080036a06102e0060041605e04140590412052032a05102980500411472040ec72040cc501406c4063e887e639c8736300872222883121da83053c047e536847352de472136645112dc450040a42343bc07e436207342d807204090634406c620406c4244048630404843040283103fc83053be46e536446352da46213be44e136444312da442040042343ba06e436006342d606203ba04e036004302d604203ff06381da86221da84203fc83053b846e535e46352d446213b844e135e44312d444243b806e435e06342d406203b804e035e04302d404203ea47003e243003f687103fa86903f886303f086103ee83103e043003da42203c202203f748c03f2c5803ecc4003f485903f085803e848003de44003d8430923442281d842003d408003c003093a802252d202003f2c7203f087203e647203d207203ef07e03ecc7203e447203d642003d007203be03003eb87003e887103e684903e4831824c42e822642381d842203ce07003bc02203e346203e0c6e03de86303dc42e03d642203cc06203ba02203db07e03d887281d847203d643003ca07203b802003d487103d284903d083103ce47003cc43003ca42203c806103c602e03c402352d202203c307e03c087203be83003bc47203ba43003b842052d207203a0c800396c5003b787103af08103b5069730b06103a7051039ec8003b2c620394c50038cc420384880037287003b0862036a842035c480020c442031e04e01fc04203afc9003ab47003a5460730b070039cc900392c60038ac5081d6c400382890036885052d0840435a490020a45003ac44841f2440433409001fa05001ee04003ab48203a346003a908e730b082039ac820390c600388c50322ec4203808820366850035a4820208450034c08e033408203a788203a548203a34600398c820386c40037e88203648500358482034a08e033208203a1c80039f880039d081039b0610399051824ac4e81d6c42037c880037087003628420206442034808c031a04e01f80420397872039547203930730391051038ec4e0386c42037a872036e860036084203564720204442034607e033c0730330072031804e030e04301f6042038d882038b082038906081d6c820386c500378882035e8400354482034408e032e082031604c038588003830810381061037f051037cc80037ac500378c420376871037484e52d08420202442034208c031404e01f404203738720370c72036ec50036c87e0352472034007e033a073032c072036b8820369082036706003650500362c820360c50035ec4052d08820350482033e08e032a082031204c035d880435b081035b06103590510356c500354c420352870035084222a046c431044e41f244282a008c031004e01f2042034ec79034cc51034ac4103488800346840034483203424800340460033e43282a00800200032033d060033ac80033806c033603c4335081033506103330510330c50032ec42032c870032a84201fe442032805d032605c032404e01ee042032202d032002c031f882031cc8e031a8820318850031684003144820312440031008211b2040030f060030c04c030287002fc84022f188022df0600305050230ac6122cec60030088002fa85002f6840923283281d483002f048002de440030a43202ce43002b20818298080027204111b0040030803e027803c030603991ee032026403101a603022ef472030507222db05002fe87202f483002ee47202da44002ca07f02ba07e02b0073029e072030387022ed4700300c7122d8c5102fec41824883e822483381d483202ec47002d843202c807d028803f027603e027003301b003202fd46222eb06202fac6322d6c4102f883e02f483202ea46202d643202c606f02b806e02ae063029c062028603f026e03322e947202f6c7222d4c5081d487202f484002e847202d443002c407f02b607e02ac073029a072028403d02f347002f0c7122e0c5102eec4102ec87002ea84002e883202e646102e443e02e243302ce43202c207d028203f027403e026c03301ae03202e147202dec7202dcc5002dac4002d887202d684002d483002d247e02d047302ce47202c007f02b407e02aa0730298072028003d22c348002ccc7922c0c5102cac4102c888002c684002c483202c248002c0432828c080026a032828d87d02be86b02bc869027886122b484102ba83102b843002b642202b402202b308122ab06102b105102aec5002acc4202aa842828c48c027e44e026844222a206d22a006c02a805d02a605c02a404e026404202a202d02a002c8298c712298c51029ec41029c840029a8320298432828c07d228c05d029604d029404c029203f029003e028e03301a6032028c01d22838822281060028ac8e02888820286850028484002824820280440027e08211a40402275472027c87f027a87e027887211a483d02764720274072226d88202730820270c82026ec50026c882026a48e026848211a444c026608e0264082026203d026003c425888c025886c025e85e025285c42504800250460025c452024845042460800246060025a052023a0500259472025707e02550730253072424e47242440720251472024e87e024c47e024a4730248472424207202400500247472024487e02424720240450023e07e023c073023a072423709002370700233060422cc90022cc700224c600222c50421c890021c870020e860420c490020c470023846801fe46041fc09001fc07001ee0600237882023508e0233082422ac820228c600220c500230c42421a8820218860022e842420a482020846041fa082022d882022b08202290600226c8e0224c8242168820214860420648241f8082022347342210720221052421ec73021ec53421287202128524204472020445241f607201f6052021d882021b08202190600216c820214c600212c50021088e020e882420248241f4082020d882020b08202090600206c820204c500202882020048e01fe48211b244c41f208201fd88201fb08201f8c8201f6c5001f488201f248201f008e01ee08201ec03d01ea03c51dec8011dec6011e8c5211d4c5041de88001de86001e885201d485041d248001d246001e645201c845041c008181ae08001c006121ae06001e405e01e205901e005201b605101a605001df47201dcc7201dac5001d887e01d687301d487241d047201ce45041c407e41be07341b007201d347211d0c7211cec5001d087201ce85001cc47e01ca47301c847241c207e41bc07341ae07201c707e11c487201c447201c207201c188211bf08201bec8201bc88201ba48201b808e01b608211b404d11b204c01b403d01b203c21af47211b0c7201b087201ae47201ac07f01aa07e01a807301a607211a403d01a402d618906380fc46220fc4424188063018804300fc0119113072311305280fac7220fac52819e872219e85281a247e910c47221a245e310c452111204100fa031019e02101a2019110c011819387221934619115073311505380fec7220fec5241a087201a0852019e84241864720186452419c07e4182072019c05e0182052019a04e110c042819946e61810632199059418006301980590180043617f06390f4c6230f4c4280f486220f4842819646f8194463219644f2194443417e063017e04310f403100f4021019601b0194013618b4638102c622102c524192863019285300ee430418e06e018e05e019106e911c863118e831811c463018e43110ec02200ec01290f2c7130eac51118ac4180f287120ea851018a84110ea43200ea422018c0690156061115203e1148033108e032015202e0148023008e022018b872217b472911707330e30518104c7220dcc502186851018884e017e842017a47210e244200dc4300186422017407e016c072015e061115004e1146043108a04201440310086030018402e0182022217988290f908230db06080f8c8220dac60805a882018087c2056860017e850017848210da44000da4300056420017208e0170083016a082114204110840400142031008403001300210050020017d47090e8c7130e8c51117ac4180e887120e8851017a8410178833415c461514a43e51404335082432414a42e41404234082422015c061114a03e11400331082032014a02e01400230082022117686930d88411174831017646920d84410174431017242310d802200d8012912708130d70618126c8120d6c610170c4310d684200d6832015a470113e442013e4320156070016e05c911e042811e03290d4c7130d4c51116cc4180d487120d4851016c841016a83310d443200d44220168061016604d016404c116203e11600331078032016202e01600230078022215d872912f07330d3061115f051812ec7320d2c61015ec51015c87210d284200d2832015a472113c442013c432015807e0156072015406e0153872214b472912cc7330d0c510150c41014e47e014c43e014a07210d00320149c822141882912b08330cf06101470518128c820144c500142c42014088210ce842013e482013c470013a442013808e0136083811e082013404e01320430130042012f471b0e6c8170e6c61012cc59012ac53708cc510116c41a0e088060e086001288526088850010484000f883240e848000f247000e8460012645200d445000cc43240ae081808208000ae0612082060012405e01220590120053011e05200940510078050007003e0068033005a032011d47e410a87220f0860010284040ea47240c407e40b0073408e07270e78827109082310105070c0c8e70acc83708cc82410888220ca860010085000f68403066832205883040e648200e446010ca44030aa432108043040c008e40ac083408c08200aa061208006000660411058040311a03e011a0390118033305c032005c03100500300117473910107231010524114c730114c5341068720106852011283200f483040e247200e245210c844040bc07e40a8073408a07200bc05e00a8053008a052011003e010e033010c032010b87260e147220f14600108c7320cac510106c4160ba87e60a68736088872206c83e2064833205883240e047200f046000de45000ca43240ba07e40a60734088072006c03e006403300580324103462010506301030514100c630100c4340fe86300fe84300fc83e00fa83300f483240dc46200ee45000dc44200c843240b806e40a4063408606200b804e00a40430086042006203300f947340f6c7200f6c528058872205885200f484040da47200da45200c643040b607e40a2073408407200b605e00a2053008405200f346340f086200f085200ee84040ec46e00ec45e409e063009e05300eb87200e947200e6c7300e4c5100e2c4100e087200de85000dc84000da83200d847e00d647300d447200d246100d043e00ce433108043240b407e40a00734082072006a03e0060033005603200cd47350cac7210cac5210c8c4040ca87200ca85200c884000c683050b247e509c473508047210b245e109c453108045240b207e409c073408007200b205e009c053008005200c587200c307e00c087300be84900bc83100ba47200b843000b642200b407200b202200b1c8200af88200ad08300ab06100a905100a6c8200a4c5000a2c4200a0882009e870009c842009a482005e442009808e00960830094082009204e0090043005c042008f8722083472008cc732080c51008ac4100888720086840008483200824720080432007e07f007c07e007a0730078072007603f007403e007203300500320071473406e87e006e85e406c472006c452406a072006a0520069883406708200670624064c820064c620062c5040608820060862405e482005e462405c082005c062005b4735058c721058c524058872005885240564720056452405407e40520734050072005405e005205300500528045462603f06320450519024c633024c4380208622020842804a463204a443004e43e004c4330046432403e0630044051003e04310240330020021004a013603d473901ec72301ec52801e872201e852800c472004846c200c4520046440403c073003c053101e031001e021000c01160414639028c633028c531044c41802886320288530044841101c432001c422404206e4030062004205e00300520041872203b472902ac73301ac51103ec41802a873201a851003e841003c833003a472101a432001a422003807e0036073003407200320610030060102e03e102c0331012032002e02e002c02300120224029872002b47300294614026c730026c530024c41402287200228520020840001e832401a472001c460001a4520018432401607e40140734012072001605e00140530012052001003e000e033000c03280074626005063200705190028633002843100a83180024632002443000a431000842340040630006051000404310020230002013000007f 19 6 13 11 4
def q41D : Forest := fun i => decodeNode 11 24 0x6366c583069321669283066d83066182865d83062f83061f8305f86205f46305dda305d2a3e5d10165d000e5d003e5cf0265cf2365cd02e5c90165c9a30dc6c385c503e5c5a305c4036dc40165bc42e5ba8325b82345b80345b80165b5026db400edb442e5b18325af2345af0345af21e5a66245a541eda462ada362a5a3216da162459e62459c624592a3858e41858863156c23756c82e567a3854da3854b63e54a42654843e54743e54242654243e54042654001e53f01653f00e53f02753ea3853c02e53c01653c024d3b43e53522e53462c53041c525624d2462852362452383052041c51b630d1a624d1a62851962451942851842851441851442850e42850b8385004284fe4184fe8384fb4284fa4184fa4184f7a384f46384f282e4ef83e4e72264e62164e623e4e542e4e341e4e362e4dd01e4dc0164dc00e4dc02e4db6364c2a384bca384bb21e4ba2164baa384af2164af22c4aec384a6a304a0a3849da3849c437492a38489a38487837486c38481630480a3847ba3847a631477437477a30476a38473a38472828472a3847182846d828466634c65620c6541f46562846462845e62045e62045da3845601a45582845041c44d41844a420447838444828443620c4241f442628441220440a38438a38437a38434831433637433a38431a38430a3842f42042f82842963e428630427221426628425016424628423828c20628c1d83041c628c1aa3841362940e628c0d83040b830409620c09418403a383ff8303fe8283fea383fd8283fda383fc6283fa8303f96203f98303f8634bf141f3f18383ec6283eb6203eb8383ea6203ea8383e94183e401a3e08383db8283db41c3d96283d74183d74203d44203d28383cf8383ce8283ce630bcd620bcd41f3cd6383cc6283cc2203cb012bc901abc76203c641c3c46283c24183c24203be4263bc8383b88283b701a3b7620bb641f3b66283b52203b44203b3a383ada383aca383a98313a86373a84203a5a3839a83839a420397838395420391420390a3838b63838b22837a22837821e375216375838363838360a3835e83735d83135d62035983835782835683834fa3834d83734c83134c838349830348a38347838347828347628345620344628343420343828341a3833ba38337838337a3833483833442033142033042032da3832ba3832963832962832022931f62831a62931983831783831463031383831042830f63030e42830da382fea382fc6382fca382ee6382ee8372ea2392e903f2e92282e4419ae22312df0372df034adf0312df2372de231ade03f2dd037adc0372dc031adca382daa382d8a342d8034ad80342d8419ad42342d3a322d002c2d0e462cf43c2cf23c2cf03c2cf4272ce2152ce62c2cd43e2cd42c2cd2342cb034acb0342cb0362ca4272c92152c962c2c843e2c842c2c8424ac700eac78362c5624ac521f2c521fac421f2c4219ac44252c34242c32362c32252c32242c321f2c2624abe4192be6202bd02e2bc22e2bb2382ba22e2ba0362ba424ab841cab4a382afc402ab624aa94192a9c382a72382a6c402a36202a363caa04192a063ca9f41929f41829d24029d23829bc4029902e298c4029622e29524029404029441f28a42ca89a3628841f28501f283a3827f04627f42ca7e23f27903f27801627744627442627403627301e27301627300e27322c27283927003f27001627001ca6e62826842826883626742826702626601e26601626600e266628265036265019a6322826001e25f43625e83625a62f25941c256a30254628a5441f25444625142625123625021e25000c25044624f42624fc4024e03624e01e24e01624e00e24e02724c234a4a41f24841ca48a38247e40246c4024622ca4521f24421ca4401f24401ca44831243a3824001ca4083123f42723e83123d62923c42923ca3823b21f23b21ca3b62023963423642ca35418a3542ca34418a34217234434233420233830a30838a2f84022e83022e628a2d624a2d42822d41922d630a2a620a2a620a2941f229628228630227628a26624a2642822641922623022622822563022462022442e22421e224c3822241922263821f63021f42e21fa3821e42821e23821ea3821b43e21b43721ac40217c40215839214828214a3921284021164021163021162021142e211a4021042821041821024021063020f62020f23620f21e20fa3920e63920e43f20e23920e62820d83620c42820c02620b01e20b01620b00e20b62820a03620a62920922f20922ca09229209a3820841ca08830206831204019a04214a03421200027200024a0002120083e1f76249f76381f46381f34299f183e1f06371ef83e1ed6381ea6381e94249e84189e84309e72171e74381e64381e50381e44401e34181e383e1e16371e04381df4181df6371de4311de6371dd2101ddc381da6301d9c401d721e1d72161d722c1d6c401d3a3f1d2c389d08349d04311d0a401cec401cda401cda301cdc401ca2241caa391c983f1c9a391c8c401c683f1c58281c4c389c38349c36311c3a401c1c401c0a401c0a301c08309bf8289bfa381be8389be8289be6271bec401bd8401bd8301bde401bc8401bcc401bb4401bb6311ba4371bac381b9a311b84201b7c401b583f1b4a391b3c401b28401b28301b28281b2a391b18391b18281b1a391b06201b0c389af8349af6311af4311afa401aec401ada301ada381ac8289ac6271acc401ab8301abc381aa6281aac401a98301a98281a96281a96201a98281a663c9a56289a56209a56349a46209a441f1a46281a363c9a26289a26209a24201a24191a22309a24381a14201a16281a06201a04401a04201a04181a083019e43819d62819ca4019ba3019a82899962719983019862819783019682819662819662019643819562499441919423019421919442819342019322019362819202e19262899162099142019141919121f191c4018ea3918d63f18da3918c63f18cc4018b44018b42818b42018ba3918a63f18a43918a42018ac4018942818942018922018963018644618542618501e18401618422118302718321918183818021917e01c97e21917c630979a3817883817862097783017663097641f176a38175638175c38174638174a38173238173c40172640172620172629171a3817062897083116ea3816d63816d62816d62016d83116c63116c62016c83116b41816b42016a41816a21816a21016ac40169830169828169640169628169620169a3816843816842016841816863c96562096563496441f16463c962620962420162419162230962a4016162816162016144016142016141816142d95d21715d42015b41815b21815b21015ba4015983895862715884015784015683015682815662815662015662495441915421915442815342015322015362815203615202e15263895162895162095142015141915121f15101a95041f14f62814d62014d42014d41814d62494c41914c21914c41c94b42814a42014a22014a02e14a42094962814822e14801e14862894762094742014741914721f14702e94702694763f14463f143c40142440142428142420142a3914163f14143914142014142814042014022014002e14083c13f63513ea3813b23813b840139839138c4013784013764013762813744013642013624013684013562813522e13544013442013424013404013462813301e13363913143f13123913122812e62412b62512a029129838128229124838123a3812222892243712123712123192123112102012044011f43011f02e11f22811e02691e21e11d21611d23411cc4011683f115839115421115628114830113a3911183f11183911142111141c110c4010e83f10d83910d62110dc4010c84010c83010c83910b63f10b63910ba3910a83910a82810a62890a628109428109420109830108630108628108c4010683f105839105621105c40104840104830104a39103839103828103c4010284010283010264010262810262810144010142010124010183010062810022e100c400fec400fd8400fda390fc8390fcc400fb8400fb6400fb6280fbc400fa8400fa6280fa4400f94200f92400f90400f96280f801e0f80160f8a390f66390f643f0f62390f66280f54280f48360f301e0f20160f200e0f20360f16290f02290f0a380ef4200ed8400ec8300ec6280eb4290eaa380e96380e94288e96310e84370e84318e84310e82200e76400e66300e622e0e64280e52268e54380e32380e2c400e08400e0c400df6400dfc400de4400dd2400dd02e0dc01e0dc0160dc0260dba390da6390da43f0da2390da6380d9a380d84380d84400d72400d702e0d501e0d50160d50268d40168d400e8d46390d343f0d32390d301e8d362f0ce2290ce02f0cd0298cd01e0cb8370c80160c74280c40270c42270c321e0c30270c201e0c2c3f0c12340c10348c10340c1a380be4270bec400bd43e0bd21f0bc2198bc6348bb4340bb21f0bb43c0ba23c0ba2360ba6460b94248b84198b84270b743e0b60168b54248b44198b40300b462e8b321d8b321c8b32118b32200b221f0b26210b12380b122e0b12210b10270b10210b10168b1c380af22e0ae2380ad0380ad0160ac6340a86200a743f0a74398a7a380a621f0a623c0a56270a3c400a16210a16210a022e0a062809f43909f23f09f62809e62009e44109e63c89d41909d24009d04009d03009d01909d44009c01e09c64709b24109b04109b83009a44109924109904709941c09721c09701c89701c097a3809562889541f095a3809462889442809483609342889342489302709201e09201609200e092c40091a3809062889003689003609001f09023408f04708e01e08e01608e00e08e01c88b42608902608701f08501c88583708283908101c88101988142708021408083187f21407e62907d42907d22907d02f07d02c87d02907d01987c62107b21507b42907a22f07a02c87a02987a829878421878837077231077218077234876a3087562c875629875429075029875c4007421f07421c87401f07401c874a39072839072628872c38071a38071628871620871211871a31070631870620870a3106f83106f63186f62086f42086f41f06fa3906e63906e62806e42006e43486d42086d41886d22006d21806d21106d84086c83086c64006c63006c62106c22e06c62886b62086b42806b42006b41906b23086b22686b21f06b21986bc3906a63906a63006a62806a43906a23f06aa3906943f069239069228069220069c4106884106882806864106863006862806862006844106824706824106821e06842906702f06702c867029067a39066639066628066211866831865621065421865418865211865831864418064434862431862a4606142c86163906043906083f05f63905fc3805e43885e42485e41885ea3105d63705d43185d21705d83f05c43905c21805c43885b42485b41885b23805b21805b21105b03085b01705b01185b83f05a43905a41805a23905a21805a21005ac38858834858631058431058e48057224057a41056847056c41055a41055a30055e40054c40054840854830854828854c39053a39053839853828853627053c41052841052830052628052c40051840851830851828851640051628051621051438851427051c3905063905062805043f050c4104f84104f83004f82804f64104f62804f62004fc4004e83084e82884e62804e62104e43804e42104e63c84d62884d62084d44004d42004d41904d24004d23004d21904d83004c64004c03604c01e04c83084b82884b62804b62104b43804b42104b02e84b02e04b02704b01684b01604bc4104a64704a44104a42804a42004a24104a22004a04104a83004902604921904701f04701c847839046c38045638845620845a3104463184441f044639043420043a3804263884262084243804242004241904223084221f042219842a3904163904162804162004143904142004141804123f04123984123904163c84062084044004042004041904024004021904043583f43483f41883f21803f21103f01103f84083e82883e62803e62103e42103e02e83e02e03e02703e01683e01603e62083d42003d41903d21903d02683d02603d01f83d01f03d01983d00e83d64703c44103c42803c42003c24103c22003c04103c43f83b43f03b43903b23903b03903b84103a64103a62803a44103a24703a24103a04703a04103a01e83a01e03a42f039229039029039a3903883f038839838839038a3903743f03723f037239837239037a3903643f03623903622803603f036039836039036234035c41034847034841034621034421034c41033841033830033647033641033a39832829032629832c41031841031830031641031630031628031447031441031c41030841030830030641030628030441030247030241030c4102f84102f64102f62802f44102f24102f04702f04102f01e82f01e02f42902e22902e02f02e02c82e02902ea3902d63902d62802d43f02d43982d43902da3902c43902c42802c23f02c23982c23902c83f02b23902b03902bc4102a64102a44102a24102a04702a04102a01e82a01e02a43902923902903f82903f02903982903902901682900c82742902642102602f02602702602c82500d824009824429823837022218822034821c3902042702021102001702001102043e01f42801fa3801e42081e41981e23481d21881d21181d62181c02e01c42081b41981b03081b02681b02601b01701b01181b62881a43901a23901a03f01a03901a037019c3901862081823f01821f018039018e41017828817628017621017441017241017238017221017047017041817027017021817021017a3881662c81662981642901622901602f01602c816029816029016a3f01501c814019814a3981362981341901301f013019813019013c3901263981262081283181182881162181142181141f011419811a39810629010420010a3180f42900f42000f22f00fc3900ea3900e63980e62880e62080e43900e42800e42000e41900e23f00e23980e23900e23080e21f00e21980ea3980d42900d42000d41800dc3900c83f00c43980c42480c41880c23900c21800c21100c03900c01100ce4100bc4100b84180b83080b82880b64100b62800b62100b44100b43800b42100b24100b04700b04180b04100b02700b02180bc3900a63980a62080a43900a42000a41900a23900a21900a03f80a03f00a03980a03900a01f80a01f00a01980aa3980942f009229009029009c41808831008631008628008431008231008031008a3980742900722900702f00702980702900721f00621980600980623600522000542080402f004c3900342080341980323900303f003039803039003030803030003017003011803a39802a3080262980262080242900242000241900223000222900221900202f00202980202900201f00201980201900221880121180102880102180100980103f800 i
def q41T := dagTraceTagsBin q41M 128 (dagTagBases q41N 0xff58bedc0abff0e07fffe05beff236e775ffed77f7ff9f22e6faab3f973cffdeeb2ff5fe7dc70fff85f861e478f78ffffec7fe6ffffe903e1957de073e7ff1ff7df841fbc60be7cfca0fffb89fcdfe1f97b722119e717ef7f50f9fffe10ffff08a07dbade9bcff19faf01ffffffa4929 0xa5fffefffebfffe7fffff95ffffe36e775ffeff7f7ff9f2026f0215f9f3e7fde7fff7fb7ffffdfffe7fe67f5fbf7effffec7ff6fbf7f209e1907deaf1e3ffdffdafffdffcfffe3dfdbcfffba7fedff7ffffdff6cffdf7cfffd3fdfffe4dffffbfffeffdb7fefff79fef9bffffffbdb9c 128) 12 q41D
def q41St := dagTraceBin q41M q41N 12 q41D
def q41Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 6, 5, 7] 0 i.val)
def q41Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 6, 5, 7] 0 i.val)
def q41Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 7, 4, 5, 6, 3] 0 i.val)
def q41Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 7, 4, 5, 6, 3] 0 i.val)
def q41Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 7, 4, 6, 5, 3] 0 i.val)
def q41Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 7, 4, 6, 5, 3] 0 i.val)
def q41Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 5, 6, 7] 0 i.val)
def q41Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 5, 6, 7] 0 i.val)
def q41Mp4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 6, 5, 7] 0 i.val)
def q41Mi4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 6, 5, 7] 0 i.val)
def q41Mp5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 1, 2, 0, 4, 5, 6, 3] 0 i.val)
def q41Mi5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 7, 4, 5, 6, 0] 0 i.val)
def q41Mp6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 1, 2, 0, 4, 6, 5, 3] 0 i.val)
def q41Mi6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 7, 4, 6, 5, 0] 0 i.val)
def q41Mp7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 7, 4, 5, 6, 0] 0 i.val)
def q41Mi7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 1, 2, 0, 4, 5, 6, 3] 0 i.val)
def q41Mp8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 7, 4, 6, 5, 0] 0 i.val)
def q41Mi8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 1, 2, 0, 4, 6, 5, 3] 0 i.val)
def q41Mp9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 1, 2, 3, 4, 5, 6, 0] 0 i.val)
def q41Mi9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 1, 2, 3, 4, 5, 6, 0] 0 i.val)
def q41Mp10 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 1, 2, 3, 4, 6, 5, 0] 0 i.val)
def q41Mi10 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 1, 2, 3, 4, 6, 5, 0] 0 i.val)
def q41Mv := dagMoves ([([qS2], q41Mp0, q41Mi0), ([qS21], q41Mp1, q41Mi1), ([qS21, qS2], q41Mp2, q41Mi2), ([qS4], q41Mp3, q41Mi3), ([qS4, qS2], q41Mp4, q41Mi4), ([qS22, qS21], q41Mp5, q41Mi5), ([qS22, qS21, qS2], q41Mp6, q41Mi6), ([qS4, qS21], q41Mp7, q41Mi7), ([qS4, qS21, qS2], q41Mp8, q41Mi8), ([qS22], q41Mp9, q41Mi9), ([qS22, qS2], q41Mp10, q41Mi10)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41A : DagMovesOK q41M q41G 256 q41Mv := dagMovesOfCheck (by decide +kernel)
def q41NB : Nat → List Bound := dagNodeBounds q41C.toArray 0xbf085f842fc217e10bf085f842fc217e10bf085f842fc037df1bef85f7c2fbe17df0bef85f7c2fbe17df0bee95f6cafb437d73beb0df582faa37d41bea05f502fa637d30be90df482fa417d20be88df442fa037d00be805f402f9e37ce1be705f382f9857cb1be50df282f9057c80be38df1c2f8c37c60be215f0c6f8617c21be08df042f8037bf1bdf85efc2f7e17be1bde15ee8af7237b81bdb15eccef6437b02bd78deb4af5657a92bd40de98af4a37a32bd095e7caf3a579c1bcd15e646f3037971bcb0de546f2837931bc90de482f2237901bc805e402f1e378f0bc695e2caf1437882bc38de186f0c17860bc305e182f0c17851bc195e086f00577f1bbe95df06ef637792bbb95dd4aee657712bb795db0eed6376a1bb415d94eec657621bb105d846ec217601bb005d802ebe375e1bae8dd706eb637592bac0dd602eae37561bab05d546ea837531ba985d4c2ea617521ba88dd406ea0174f1ba695d342e9a174b2ba495d242e8e57443ba18dcfd2e7a57394b9b95cd86e6857322b9815cb4ee56572b0b9585ca86e5237272b9295c88ee3e771a5b8c8dc606e2e37161b8a8dc4cae2437102b878dc3c2e1c37095b8485c206e0c57042b8205c102e0637021b808dbfcadfe16fe1b7e8dbf42dfa16fc1b7badbd86dea36f32b781dbc02de016ef1b770dbb0add816eb1b7585bac2dd436e91b740db9c6dc876e31b6fa5b74adba16dc1b6d8db686db416da0b6c8db606dae36d61b6a8db542daa16d50b6a0db4c6da436d11b680db38ad9a36cb2b6585b286d8e76c61b628db106d8636c30b6185b086d7e76be1b5e15ae8ad7236b90b5c85ae06d6e36b70b5b0dad46d6476b20b579dab86d5a36a94b5395a94ad4476a11b500da802d3e369f0b4f85a74ad38369a2b4b9da54ad2476920b488da406d1a768a3b4325a0cecfcb67d1b3c2d9cd6cdcb66b3b32b598cacc2565e3b2cad958eca676503b271592cec9436473b2295908ec7c963c2b1bad8d4ac6476311b171d8b0ac5456282b1315890ac4636212b0f958696c3056153b07b582d2c1256072b029580cac0075fe2afe157e4ebee55f61afa8d7ccabe255ef2af4b57a42bce55e34aefa5770ebb455d82aeb157582baa35d23ae79d7386b9675cb0ae3a5714ab8655c21ae0156fc6b7a55bc1add156e0ab6e35b61adb056d0ab6635b21ad88d6c06b5c55ad1ad5956a4ab5035a62ad19d684ab3a959a3acc8d65cab2a55941ac915640ab1a758c1ac49d6116b0455802abe9d5ecaaf255754ab91d5bceada556b2ab4955a06ace35670ab30d5982aca35641ab18d5886ac2355d4aae0d56c6aae95534aa81d534ea9655492aa40d518aa8855422aa0154f4ea7475364a98ad4b52a5475282a93154892a3e751b4a8c1d454ea26550f4a852d4156a0474ff3a7da53d969e674f12a77953b4a9d474e82a731538ce9bcb4db3a6c9535ca9aa54d32a689533ca994b4c73a6295305297a94b94a5b952d0e96454af3a561d2a4e94c74a42a5115279293494946a482522d691254863a419d200e8fc547c2a3c251d128e4546d5a351d19ce8c874622a3015174e8b654592a2c0d15c68ac34551a2995144a89c744d1a251d120a88c54433a2095100687c543b3a1ba50d86862b42d4a151d095684654212a0f1d06ce83254163a0a15044e81a940a3a0325010a80453ff39fd2cfe0a7ec53f249f79cfb0e7d453e739f294f88e7c053dc49ed14f5ce7aa53d419e98cf4867a413cf39e694f25278c73c429e114ef9277673b749d9a4ec8675e73ac39d424e912742739d49cd94e64a730339629ca14e48a71e738b49c41ce0d66fe937b49bc1cdd4e6e4736f39b61cda126ce336529b11cd7ce6b6935749aa1cd48a6a0534e29a59cd24a68e534529a11ccfce674b336499a14cc4e65e532e199614ca8a65053262990acc78e6385318498a24c412616b309298394c1866085300497e9cbeca5f252f7297a1cbc4e5dc72eb397494ba065ce32e5297194b8865be72dc396d8cb6865b232d7296a1cb41259e32cd296594b24a58e52c5296194af9657852ba295aacac5255e52ae195614aa8a55052a4495114a84653a929c194e04a6c65307296294a8ca48e51e728b494494a1ca50c3284294114a00a4fe327e193e149e124ec527339381c9bc64da526c19358c9a864d2326549320c984e4ba925a392d0495564a4724e4925249192482b23d491c2c8cd6458f228491224884e43a9219490aa48416418920759021c804e3f6d1f748f92c7bce3d691e748f0b476da3ae91d348e894738e392b1c728e294708e38231bf28de1c6dd6362d1ad48d2c4688e340519d38cd1c65ce32a519238c79c634a316518838c314610a302717d48bd945e4a2ea917238b79c5a962d2316638b28c58ca2c2515b68ac9455522a0b15008a714530a290914538a194500e280113f189f844f8627a3139489b944dc226c31333896b44aca24e9121688f94474a23651192889b443d2218710b18850c41ce208710318810c40461fc70fc287e043f021f630f658799c3c0e1da70ea387414398a1c670e0386dac360e1ac50d5186a8435421a830d13866a4328e18c90c1585f942e5a16a90b41859142c0a15e30ad2855942a4a14c70a338510c27ce13c309d184e0c26c61325099084c0c2512120908c4844242112102707e383d241e0a0e6b06f48361c1a120cc506158300c17c60bc305d182e0c168a0ae7056182a8c15060a63052182814138a098504b182494118e08a304148200c0fc607a5039481aa40c8e062302c581424098a044901f380e94068e0305016280a8c04ca022500e38059c024a00c700337ff2bfecdff06ff717fa1bfc4dfe02fee27f59bfa49fd02fe627f213f84dfbc6fdb37ec1bf54dfa82fd227e723f2cdf924fc727e21bf089f7e6fbd27de0bee4df6e4fb617da8bed05f644fb027d69bea8df522fa817d38be90df462f9e57cd23e555f228f8f27c693e19df048f7d57bca3dd8dee48f6d57b593d91debccf5b37aba3d549e9ecf4e17a59bd1d1e84af3b779ba3cc59e5c6f2b37941bc989e484f2317910bc845e3e4f1e178e13c521e1eaf0967831bc091e004eff177f0bbf09df62efa177c13be01dee2ef7077a1bbc4dddc6ee9577393b949dc64ee0376e9bb6c9dae8ed5276993b359d8ecec0775c43acd5d5caea777503ba711d308e96274923a3cdd14ae846740239e5dce6ce6e57359b98e1cc06e5c472c23954dca46e4f37243b905dc7c6e3b371c1b8d4dc60ae2d3713b3890dc444e1d570ca38551c246e0f37061b8289c0e6e043700237f4dbf0adf266f6337999bc48ddc66ebab7495b98cdc666dfbb6f0db6ccdaf76d5a36a0db4a6da056ce236611b24cd8e46c4ab6115afccd7a46ba335c4dade4d6b46b3a35859aba8d5766aa935451a96cd4746a293508da804d3b569ba34c59a5a8d2946922b484da3c6d18668a9b44c9a206d0c4683334109a044d00267f133f099f26cf54678a33b519d28ce546702b374d9ab0ccf6664b331519846cbd565ca32d519628caa7651bb27d1930ec935647a3230d90eac82563f231e918ee6c725635bb19598c46c60262f1317098b44c57362a1b13d5890ec41761e2b0e11864cc2d5612c3079d8366c17460a1b03998148c0555ffb2fe597e6cbf035f532f9917c66bdd65eca2f4d979e8bca55e1baef95772abb545d82aeb8974b2ba145ccc2e58d7266b9125c6a2e251708ab7f55bda2de0d6e6ab7125b792dad16ccab6425af32d6196a6ab4d65a3b2d095676eb383599aacbd16568b256590a2c78d632ab145587aac259606cafe557bbabc1d5da6ae8557132b7195b08ad53568a2b38d5948ac5556192b00d5788ab75559a2ac4955e4aab455492a91553eaa99654b92a495518ca8a254232a04d4f6ca78353b129c914daaa685531aa97d14b68a5745292a93914984a493522a291054808a3d351ca28d51460aa288510ba87514328a154508a282d940ac9ff64fd2a7d553dec9e964f2a277d93b689d744ea1a735d38ec9c254deaa6e8d368c9ad74d3b2689533c899a44ca3263d5314a98284bdba5d592e2896f24b43a59112bae95a34aaaa545129c694a44a2aa501527a6938549a9a4bd9254a92734921a488923e6919648aa2439d212a9072481a23fd11f688f8347a223c111da68e76471a2380d1b6a8d74469a233d1194a8c9146482311517728b29457222a9114aa89e744a522411112e882743f221da10e2a86a7432aa18510b8a8566427421219082e83b641a3a0b5d050a825340f3a065502c68115405b201d1006880033fe99fdd8fea47f143f539f918fc267df23ecb1f550fa0a7ce23e431f0d4f7e87ba53db99ed0cf5cc7a863d221e84cf36c79563c919e3ccf12c78543bfb1de94eee677253b721daccecac76143ad39d518e9ea74963a0c1cf14e6ea734339821cb10e4ea721638db1c51ce1cc7095382a1c08cdf8c6f66377b9bad0dce86df836cb1b4d8d9ca6c8636221afd4d6f06b5235919abccd54a6a8235299a814d3a66976349a1a3d0d14a684633fa99e58cec666e83352198dccbac658532a219410c9886466321998ee0c7066335318198b4cc546625530ec1868cc2c86115306a18250c0c65ff72fcb17d8cbe845ef52f3c17858bb4e5d462e82171a8b7d05b862d8b96a9cb4aa59c92cc216510b1cc58952c1b15f94af4857462b8995b50ad4656282ae31555caa0a54d32a3b15094a7c853b329c194d10a62652b62932948cca40651c428c214510a20850a62832140cca0064fa627b213bdc9d4a4e1926db135d09a2c4c89261a92f9496944b13256a1299c944849e424ca9249c918c4857240a11f148f264763239211b548d0a463522eb1159c89b2445821ec10d608592424820eb9059c81d040591ffb0ff0c7e723ea91f140f7187b083cea1e3b8f0d077e83b871da20eb9875483a821d130e7cc72f039071c440e0d46fac37581b828da986caa35e71abb8d41c692e343619eb0ce14664c32a8191b8c75862ec30f818438c0985f8c2f66177b8b9a45c0c2db516a38b32058ae2be715c30acd455ac2a85151a8a75852ce290614620a198504827b713a389b5c4cce25f712b4893a048b223d811b388b64447421d610bb083e0412c20450fe407ca83d501e190ecc0746039301c270ddb86ce035341a270cdb86558319218660c0305e982e8c16c80b2b8579c2b0c15080a440505c271213080944048d423ac1167088a8429c20500fd507b383c181d880e5706ec0359c19b20c7605f482cec15700a7405128266412120897040c01e9c0e6e06c70333018180b2e051802628112007720365017b809e0040e01a600a30035c00ce0006 0xc40c40c31030030450827000802010400c10400010000410000010c10400012000400010000400400400400400410000400410010410410000410410430430410c10410440400c10430470c00400400400400430400c104104e1010c40010410400030000410410400410001c004134004004004d04400304134d08004200d0c11c11001c30440410c404d1001010c404004d1020c30470c11c710104739224100100138104105204104139208004104004e1c10414810471c71ce1c11c40c05830430c90000000c10000001c00000ca2400ca2800001000410010010000000020400800410020030420000420400000050c51060014d400d0c51491820cd0c518510310318930500625110300108318014408b0061032c51020c019400004600b1820c02df1575c92c52403451420011420050050805cb0800833061420000420400420404c000200100100100200100c18508024008100c18504200c1850000820000530130010014c17140020410400400400440830402c004428004a0015030015410c10c10450013470410801c00840d400304914004304050108104100304000000100004d0400014c31210081410050010430410000010c114004110300034424100150104910404004d10005d00110200004004304004004004129900a04000d0c004900e04938158004100004004a0010010011000438414400c120408004408004004204000110300140004608700d00100a0400514c00460c12c02c60810020010800570810082c008120004004004004200100100144004b04608008004004004004004004102074108008100006040004d0c004724004004904004000150601450004d0010010401020010804011840800c10900010830402c005004024100124000105008101008004340181d08004204080306000101000380005000500104104304304500104408000100108100200010310a0440032813451020050030430401420c10030432850433430400ce0c10c10450c50010cd0c11400430c10c14c304d1400432810c17400c10010c11430c13450ca04e0c12810011430431000400410411000440440012840030011001000c11000c40012871010011010030441000c11c40010c11040010ca0430410010c128110a0440012842811090080400472840012842811012011ca1012800c110a1810442840011030430060481c00430531c10c10c11842070c128a0440481c128910004310604804328004004100114000100165500304e0400011000433850401400483870030440c53810431811431000440040040040031000440010011100410470411c10401c10072c11c11c11473874c10481c004004101300100e1c20010c17014884c10124c101404004004000149300148004e1c20410520014810071001000524c00440120010070070070410070010c71001c004d1c01c034100104334004014134d1030400c11400c134004d1030013400c11030011090c00470030511000c10840c100700304d14210300110a0011000440c004200d04200d04d0800c11020013470810043400030461020c100d1c31440c11800c00440c004700a0510840c10020c40460040c00471810c30470c11c00460c404d0c304d04304134308d10100334404500010304604d14408300710a1031031c40c14031c30431c11c30430411c30470c10c70c11c40c11c900004608d0002811c00460c11400470404c11c11ce48624101a0522410121890400010013924c13920ce04708105205220705204108004e48604200005208005218504201400004004004e4911c204e4870ce1c109404201c24005205208148104e4874c13921c00470c11c30470c70473870400c70830401c72413471d408100508e0040c71000c71090c01831d01090c01840c05872403471c90090042840c14030490015010014050141c20400840081020010830400880011000c20071871024844881020061c200e0800470800012011c20000000000c01800c300000400300a4c06d00db1832882400ca2862872431082400d60032842400430180534001d400a50301b0082402401c00000c30030161c00c02800d61c02911000430c058700a28058a2402801c02400c70c024024000110400110004400110100100140458a1162800400430401001000d004105400004000000140014004500104000005404c1020012c204030304200318210d00110c1030460801020012020c100508028400118200a1870c21011081020c60402c61c30805c200b00204004b2011820001410c50010c61020034061c40800c40800d01020162840031c40101c10800800000100004004061c40c200110308019010308018710a4070c10800810020824004000530130450831061420c18840440494414c004004701104005404d30218500b1831420061440c200b3020c41852403c52400464440013c21850490172c20c01851820074075000011d40014400471812c04061c22c018200b7d72c52460193c508004f14200144005f5cb3061420020013c00813c200124004900100f04c1853c20013cc18504200f00108004204008004f01108104900e48704200108008109824005824004950005400128004f0010014000505013c200140005610a0011440d10013c05480811020c100b14124054f2140011442800472840011442810141471030011421030402c40011440800c61851020c10020c11c21c10401c51c10d01475012070813850520800830071472410051020032c00c60841412401440800c648004005250005208005234510004574004d3051020000457410195450800481c20410050800403c808004200804e1c33c20522400520800452430404820423813850470800583401810c43020c43075011030010c10531c014060004d10004144310710300300185300184545300100170d30814408100d14408c01714204b0050c10030401420c10011030040c005100170d3081440013451032400480c004e3052470011490c00582400462440c614024524101358a00160a0010c004409d00154d30808004d3052470420010400011ca04a0c00430016980c004615908a0401850192020460830403430013cc1c938118424100b18809524101a08910304028004920004300110244304000844114300144604808b0060450830062c42020030014060832c01822c00c004b18064709420004604808b0170800482c00815d920f08004f2c20015c12c200f20004b08604000154f2c81460010882400572060452c20020013c004005d0420060c004934a00118708b00928004900128904050004004d0c004b1c20400011020cb0011840800c10900c00460800d004610308b00408300118404308b0090400800c141d08004008a40d1440810050010c30401420c10062021000011852861400840cc1c00c42881430014401050812988534430010d105c0130431810c508001a4420430c508e3800ce0450ce0ca14218a3820050c304d28115304a38d1410c504628a04a04e00304a0450130433860450cd1811422810cd1400431420011830c11432013822030450800460c32810c17400433811850cd18508a7050010c61422850010c01420d81002811000c15411c00471000451840010c11040030440c005a10004364510900604a6550020462041c00c40402840c004400a0551c900804d1031c00474440010c51010131001812040011872860440800c40010c400218120004728400128428115500108620710920004620404a10318a0442810870011881474c80460081474c10141850431011880461ca2c608010301a1410c404620a2051c44400431460440800d954214120e14400005954e1c00c11811403870c11850061434000c41860401040011190871091c00440011870811c65010070461d53881d304e1531c154804120704070004e2070020484c100e1871420404884c101404900805250100e1c20410921840014940401001c40c14401c40070c10070800431c70013470040c71000c50cd00100d10300118510928c64100d3051c40c264010300110a0011c40c004c1440d104018710304d3050801030013d52021800470833450401030016485450060812042400451020c11801092800440c00420033410831011803461c11420c02c60840c01446820c10040c604500544408304018110314200718114304d0cd1851010c04061031c40c11030421c42430070411031c20c11cb0c71c900730508600004724004704c1421801c60c11401c005a05520700204624101218904050154f2000813925010061c20481c20527000400813061410804861410803c008108004e48704200130614200108008148e4941c10040c01c40930401c40830072011c20c10073474412411c13051c20060021cc1c54821800871411801840070d01090c018c1470440c00842430063470180c95804040c63400541c40830071000c240e14004708d1440800483850870401c20062060801d338704e20708018108400838610220500608710d0121123461440880021c00462063821c50061422002061021c018200738700204e2060451c200901b18040311b1850c000a4002882460c01802861400840c72431082400c524100314444100344300161b2091800db18a6cb18400214320900a2061010800c54c10800d01d400a6c82400c00561831c02c40800430162854471010800c058a1c90040c12400041861004040162854471010800c458a1030064000c419d0540071000c201034c14408101714204b00508008014304200c20304608400c1850830061403020c43070c608434004434c2040c61410806c81830812c02061420c020610b0c20101870c22c05cb00205b5cb20118508008014314118a1420011830800c419018400228408058a0031844070021060400840800d000340c1440c218014408300640710200318c14218018008c1850420040800d068005c2510490012400530014cc1850c201a44005c30005800118510914100915600158500118c1400511494410110434412cc18508014200178f18214904f1980015cf2c224118500f1c60022cf24004f18108b01f5cf2c51820407853c204f4490017d73cb30614108008005e3c204c18578f0813c20013c008160524004608951800160250900160614950005614004c1460015800490013c20014022c100f1820011442800451020c00552051c20011851c40c108b0081cf2c05420552051cf0800451c428108b0101471030422c01440c608004765514720204510318200740b1471020c04051c40c608b01615828004300174d3051022000595523081420015cf2c520200114a2000812000813923cc1871422014853c800204c1806060831103051c40c01430016980e300144068104389370004324004c28424614100654808c14068c0c408504014824004c2854400451023084410180084413061514c069130004c04620508030614420201a4420cc0402481821410061081420060852110060c524018508a0403cb1480860012c60880450061082c201a1420c100809918524005518500b2024481420011852c80803c818008b5c83cb0800573cb2061420012462822c00c22c10101831022c06c81970c50801881440830062050910c01891420c018524128e18314220534218a0401420dc1530010ce1850c10881510c20480050831850c204800214318400914129500708604834418004728b1870801031136850010d95471400421885471510010882051c418b0800c714101508620b1c62050802c81c61440800d954e1c30460852000441821d539320704e1870011422061010801cb1c01033051092860403051cd1032c21803056840c204065520c14018205521130500204610304c14200f5481421800462c40c21401000431821cf3051c60020553c81cc14004608c1853c00421840c10801cc1461c200b3051c61030801810850081471880801851020081852c22006c81891410036c61440800c81061420031850014436cb2060021432c71060021431471840800db20318c0450803081840c21406cb2060c21400401420c41800850c40c630508030615101a30614005118525300c05130614201a31118214018915130018500958630508004f19130508004f30614b0805de2cf24218505e3c01822df5cb15e18f0817d72c030615e3c20581495060022c230500f18008b5481473c60022df3cc20614200130228624500c0881a414901a0831853005481803050884461403023061480802091850803c818b08501b20614908300600508854b1c600508854f20c1462c00861420086c81850020db3081850c200c08614f4403cc1850803061422402de3c630508f20614c00278f306142 17 4 6
def q41Ck := dagCheckNodeV3 q41M q41G q41NB 1796 q41St q41Mv q41L q41S q41T
def q41RA (token : Nat) : Bool :=
  let s := rootState q41N 12 token
  !dagAllowedRootBin q41M q41E s.2.1 || dagLocalBin q41M q41G (dagKnownClosesBin q41G q41C) s ||
  dagRefBin q41M 1796 q41St q41Mv (fun p tok => dagFindLink (q41L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41RB0 : treeBlock 0 64 q41RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41RB64 : treeBlock 64 64 q41RA = true := by decide +kernel
theorem q41R : dagCheckRootsBin q41M q41G (dagKnownClosesBin q41G q41C) q41E (dagRefBin q41M 1796 q41St q41Mv (fun p tok => dagFindLink (q41L p) tok) 0) q41N 12 = true := (@treeBlock_merge 0 64 64 q41RA q41RB0 q41RB64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B0 : treeBlock 0 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B16 : treeBlock 16 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B32 : treeBlock 32 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B48 : treeBlock 48 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B64 : treeBlock 64 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B80 : treeBlock 80 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B96 : treeBlock 96 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B112 : treeBlock 112 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B128 : treeBlock 128 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B144 : treeBlock 144 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B160 : treeBlock 160 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B176 : treeBlock 176 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B192 : treeBlock 192 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B208 : treeBlock 208 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B224 : treeBlock 224 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B240 : treeBlock 240 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B256 : treeBlock 256 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B272 : treeBlock 272 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B288 : treeBlock 288 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B304 : treeBlock 304 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B320 : treeBlock 320 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B336 : treeBlock 336 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B352 : treeBlock 352 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B368 : treeBlock 368 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B384 : treeBlock 384 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B400 : treeBlock 400 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B416 : treeBlock 416 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B432 : treeBlock 432 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B448 : treeBlock 448 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B464 : treeBlock 464 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B480 : treeBlock 480 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B496 : treeBlock 496 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B512 : treeBlock 512 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B528 : treeBlock 528 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B544 : treeBlock 544 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B560 : treeBlock 560 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B576 : treeBlock 576 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B592 : treeBlock 592 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B608 : treeBlock 608 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B624 : treeBlock 624 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B640 : treeBlock 640 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B656 : treeBlock 656 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B672 : treeBlock 672 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B688 : treeBlock 688 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B704 : treeBlock 704 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B720 : treeBlock 720 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B736 : treeBlock 736 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B752 : treeBlock 752 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B768 : treeBlock 768 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B784 : treeBlock 784 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B800 : treeBlock 800 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B816 : treeBlock 816 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B832 : treeBlock 832 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B848 : treeBlock 848 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B864 : treeBlock 864 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B880 : treeBlock 880 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B896 : treeBlock 896 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B912 : treeBlock 912 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B928 : treeBlock 928 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B944 : treeBlock 944 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B960 : treeBlock 960 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B976 : treeBlock 976 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B992 : treeBlock 992 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1008 : treeBlock 1008 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1024 : treeBlock 1024 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1040 : treeBlock 1040 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1056 : treeBlock 1056 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1072 : treeBlock 1072 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1088 : treeBlock 1088 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1104 : treeBlock 1104 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1120 : treeBlock 1120 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1136 : treeBlock 1136 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1152 : treeBlock 1152 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1168 : treeBlock 1168 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1184 : treeBlock 1184 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1200 : treeBlock 1200 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1216 : treeBlock 1216 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1232 : treeBlock 1232 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1248 : treeBlock 1248 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1264 : treeBlock 1264 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1280 : treeBlock 1280 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1296 : treeBlock 1296 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1312 : treeBlock 1312 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1328 : treeBlock 1328 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1344 : treeBlock 1344 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1360 : treeBlock 1360 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1376 : treeBlock 1376 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1392 : treeBlock 1392 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1408 : treeBlock 1408 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1424 : treeBlock 1424 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1440 : treeBlock 1440 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1456 : treeBlock 1456 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1472 : treeBlock 1472 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1488 : treeBlock 1488 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1504 : treeBlock 1504 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1520 : treeBlock 1520 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1536 : treeBlock 1536 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1552 : treeBlock 1552 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1568 : treeBlock 1568 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1584 : treeBlock 1584 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1600 : treeBlock 1600 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1616 : treeBlock 1616 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1632 : treeBlock 1632 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1648 : treeBlock 1648 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1664 : treeBlock 1664 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1680 : treeBlock 1680 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1696 : treeBlock 1696 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1712 : treeBlock 1712 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1728 : treeBlock 1728 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1744 : treeBlock 1744 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1760 : treeBlock 1760 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1776 : treeBlock 1776 16 q41Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41B1792 : treeBlock 1792 4 q41Ck = true := by decide +kernel
theorem q41Bk : treeBlock 0 1796 q41Ck = true := (@treeBlock_merge 0 912 884 q41Ck (@treeBlock_merge 0 464 448 q41Ck (@treeBlock_merge 0 240 224 q41Ck (@treeBlock_merge 0 128 112 q41Ck (@treeBlock_merge 0 64 64 q41Ck (@treeBlock_merge 0 32 32 q41Ck (@treeBlock_merge 0 16 16 q41Ck q41B0 q41B16) (@treeBlock_merge 32 16 16 q41Ck q41B32 q41B48)) (@treeBlock_merge 64 32 32 q41Ck (@treeBlock_merge 64 16 16 q41Ck q41B64 q41B80) (@treeBlock_merge 96 16 16 q41Ck q41B96 q41B112))) (@treeBlock_merge 128 64 48 q41Ck (@treeBlock_merge 128 32 32 q41Ck (@treeBlock_merge 128 16 16 q41Ck q41B128 q41B144) (@treeBlock_merge 160 16 16 q41Ck q41B160 q41B176)) (@treeBlock_merge 192 32 16 q41Ck (@treeBlock_merge 192 16 16 q41Ck q41B192 q41B208) q41B224))) (@treeBlock_merge 240 112 112 q41Ck (@treeBlock_merge 240 64 48 q41Ck (@treeBlock_merge 240 32 32 q41Ck (@treeBlock_merge 240 16 16 q41Ck q41B240 q41B256) (@treeBlock_merge 272 16 16 q41Ck q41B272 q41B288)) (@treeBlock_merge 304 32 16 q41Ck (@treeBlock_merge 304 16 16 q41Ck q41B304 q41B320) q41B336)) (@treeBlock_merge 352 64 48 q41Ck (@treeBlock_merge 352 32 32 q41Ck (@treeBlock_merge 352 16 16 q41Ck q41B352 q41B368) (@treeBlock_merge 384 16 16 q41Ck q41B384 q41B400)) (@treeBlock_merge 416 32 16 q41Ck (@treeBlock_merge 416 16 16 q41Ck q41B416 q41B432) q41B448)))) (@treeBlock_merge 464 224 224 q41Ck (@treeBlock_merge 464 112 112 q41Ck (@treeBlock_merge 464 64 48 q41Ck (@treeBlock_merge 464 32 32 q41Ck (@treeBlock_merge 464 16 16 q41Ck q41B464 q41B480) (@treeBlock_merge 496 16 16 q41Ck q41B496 q41B512)) (@treeBlock_merge 528 32 16 q41Ck (@treeBlock_merge 528 16 16 q41Ck q41B528 q41B544) q41B560)) (@treeBlock_merge 576 64 48 q41Ck (@treeBlock_merge 576 32 32 q41Ck (@treeBlock_merge 576 16 16 q41Ck q41B576 q41B592) (@treeBlock_merge 608 16 16 q41Ck q41B608 q41B624)) (@treeBlock_merge 640 32 16 q41Ck (@treeBlock_merge 640 16 16 q41Ck q41B640 q41B656) q41B672))) (@treeBlock_merge 688 112 112 q41Ck (@treeBlock_merge 688 64 48 q41Ck (@treeBlock_merge 688 32 32 q41Ck (@treeBlock_merge 688 16 16 q41Ck q41B688 q41B704) (@treeBlock_merge 720 16 16 q41Ck q41B720 q41B736)) (@treeBlock_merge 752 32 16 q41Ck (@treeBlock_merge 752 16 16 q41Ck q41B752 q41B768) q41B784)) (@treeBlock_merge 800 64 48 q41Ck (@treeBlock_merge 800 32 32 q41Ck (@treeBlock_merge 800 16 16 q41Ck q41B800 q41B816) (@treeBlock_merge 832 16 16 q41Ck q41B832 q41B848)) (@treeBlock_merge 864 32 16 q41Ck (@treeBlock_merge 864 16 16 q41Ck q41B864 q41B880) q41B896))))) (@treeBlock_merge 912 448 436 q41Ck (@treeBlock_merge 912 224 224 q41Ck (@treeBlock_merge 912 112 112 q41Ck (@treeBlock_merge 912 64 48 q41Ck (@treeBlock_merge 912 32 32 q41Ck (@treeBlock_merge 912 16 16 q41Ck q41B912 q41B928) (@treeBlock_merge 944 16 16 q41Ck q41B944 q41B960)) (@treeBlock_merge 976 32 16 q41Ck (@treeBlock_merge 976 16 16 q41Ck q41B976 q41B992) q41B1008)) (@treeBlock_merge 1024 64 48 q41Ck (@treeBlock_merge 1024 32 32 q41Ck (@treeBlock_merge 1024 16 16 q41Ck q41B1024 q41B1040) (@treeBlock_merge 1056 16 16 q41Ck q41B1056 q41B1072)) (@treeBlock_merge 1088 32 16 q41Ck (@treeBlock_merge 1088 16 16 q41Ck q41B1088 q41B1104) q41B1120))) (@treeBlock_merge 1136 112 112 q41Ck (@treeBlock_merge 1136 64 48 q41Ck (@treeBlock_merge 1136 32 32 q41Ck (@treeBlock_merge 1136 16 16 q41Ck q41B1136 q41B1152) (@treeBlock_merge 1168 16 16 q41Ck q41B1168 q41B1184)) (@treeBlock_merge 1200 32 16 q41Ck (@treeBlock_merge 1200 16 16 q41Ck q41B1200 q41B1216) q41B1232)) (@treeBlock_merge 1248 64 48 q41Ck (@treeBlock_merge 1248 32 32 q41Ck (@treeBlock_merge 1248 16 16 q41Ck q41B1248 q41B1264) (@treeBlock_merge 1280 16 16 q41Ck q41B1280 q41B1296)) (@treeBlock_merge 1312 32 16 q41Ck (@treeBlock_merge 1312 16 16 q41Ck q41B1312 q41B1328) q41B1344)))) (@treeBlock_merge 1360 224 212 q41Ck (@treeBlock_merge 1360 112 112 q41Ck (@treeBlock_merge 1360 64 48 q41Ck (@treeBlock_merge 1360 32 32 q41Ck (@treeBlock_merge 1360 16 16 q41Ck q41B1360 q41B1376) (@treeBlock_merge 1392 16 16 q41Ck q41B1392 q41B1408)) (@treeBlock_merge 1424 32 16 q41Ck (@treeBlock_merge 1424 16 16 q41Ck q41B1424 q41B1440) q41B1456)) (@treeBlock_merge 1472 64 48 q41Ck (@treeBlock_merge 1472 32 32 q41Ck (@treeBlock_merge 1472 16 16 q41Ck q41B1472 q41B1488) (@treeBlock_merge 1504 16 16 q41Ck q41B1504 q41B1520)) (@treeBlock_merge 1536 32 16 q41Ck (@treeBlock_merge 1536 16 16 q41Ck q41B1536 q41B1552) q41B1568))) (@treeBlock_merge 1584 112 100 q41Ck (@treeBlock_merge 1584 64 48 q41Ck (@treeBlock_merge 1584 32 32 q41Ck (@treeBlock_merge 1584 16 16 q41Ck q41B1584 q41B1600) (@treeBlock_merge 1616 16 16 q41Ck q41B1616 q41B1632)) (@treeBlock_merge 1648 32 16 q41Ck (@treeBlock_merge 1648 16 16 q41Ck q41B1648 q41B1664) q41B1680)) (@treeBlock_merge 1696 64 36 q41Ck (@treeBlock_merge 1696 32 32 q41Ck (@treeBlock_merge 1696 16 16 q41Ck q41B1696 q41B1712) (@treeBlock_merge 1728 16 16 q41Ck q41B1728 q41B1744)) (@treeBlock_merge 1760 32 4 q41Ck (@treeBlock_merge 1760 16 16 q41Ck q41B1760 q41B1776) q41B1792))))))
theorem q41K : KnownBin q41C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q33Bin) q8Bin) q2Bin) q6Bin) q18Bin) q34Bin) q38Bin) q20Bin) q5Bin) q28Bin) q23Bin) q32Bin) q24Bin) q30Bin) q25Bin) q31Bin) q3Bin) q1Bin) q19Bin) q22Bin) q17Bin) q37Bin) q16Bin) q14Bin) q36Bin) q29Bin) q11Bin) q21Bin) q27Bin) q15Bin) q40Bin) q39Bin) q13Bin) q0Bin) q35Bin) q12Bin) q26Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41Bin : BinLower q41M q41W q41G 13 := by
  apply lowerDagV3 _ _ _ _ q41A _ _ _ q41K _ (fun _ b hb => dagNodeBounds_mem b hb) q41R q41Bk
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
def q42M : Word := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev q42G : Word := qGoal &&& q42M
abbrev q42W : List Word := projectDAGStock q42M qBase [0, 1, 2, 3, 4, 5, 6, 7]
def q42E := unpackWitnesses q42W [68228, 330884, 567376, 858244, 1124484, 1394820, 1673348, 1941584]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q42Bin : BinLower q42M q42W q42G 14 := by
  apply essentialLiftBin (witnesses := q42E) (cut := q41M)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesBinOfCheck (old := q41W) (by decide +kernel)
  · exact q41Bin
  · decide +kernel
theorem binLowerEq {m m2 : Word} {s s2 : List Word} {t t2 : Word} {k : Nat}
    (hm : m = m2) (hs : s = s2) (ht : t = t2) (h : BinLower m s t k) : BinLower m2 s2 t2 k := by
  subst hm; subst hs; subst ht; exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootLower : BinLower (fullMask 256) qBase qGoal 14 :=
  binLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) q42Bin

end PEqualNP.Outside.L_meta_56807.Cert

namespace PEqualNP.Outside.L_meta_56807

open PEqualNP.CircuitLowerBounds

def upperGates : List Gate :=
  [⟨.or, [0, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [18, 7]⟩, ⟨.or, [15, 6]⟩, ⟨.and, [20, 19]⟩, ⟨.or, [16, 21]⟩]

def graphList : List Nat := [0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7]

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

end PEqualNP.Outside.L_meta_56807

namespace PEqualNP.Outside.L_meta_56807
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_56807.Contraction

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

end PEqualNP.Outside.L_meta_56807

theorem PEqualNP.Outside.L_meta_56807 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hg _ hu
  apply PEqualNP.Outside.L_meta_56807.finish _ gates o hg hu
  exact PEqualNP.Outside.L_meta_56807.Cert.rootLower
