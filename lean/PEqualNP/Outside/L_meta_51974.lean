import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_51974.Contraction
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

end PEqualNP.Outside.L_meta_51974.Contraction

namespace PEqualNP.Outside.L_meta_51974.Cert
open PEqualNP.Outside.L_meta_51974.Contraction

def qS0 : WordMoveStep := ([(0x9999999999999999999999999999999999999999999999999999999999999999, 0), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x4444444444444444444444444444444444444444444444444444444444444444, 1)])
def qS1 : WordMoveStep := ([(0xffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff, 0), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff000000000000ffff000000000000ffff000000000000ffff00000000, 16)])
def qS2 : WordMoveStep := ([(0xff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff, 0), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff0000, 8)])
def qS3 : WordMoveStep := ([(0xffffffffffffffff00000000000000000000000000000000ffffffffffffffff, 0), (0xffffffffffffffff0000000000000000, 64)], [(0xffffffffffffffff00000000000000000000000000000000, 64)])
def qS4 : WordMoveStep := ([(0xaa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55, 0), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0x5500550055005500550055005500550055005500550055005500550055005500, 7)])
def qS5 : WordMoveStep := ([(0xcc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33, 0), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x3300330033003300330033003300330033003300330033003300330033003300, 6)])
def qS6 : WordMoveStep := ([(0xf00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f, 0), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f00, 4)])
def qS7 : WordMoveStep := ([(0xffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff, 0), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000000000000000, 48)])
def qS8 : WordMoveStep := ([(0xffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff, 0), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffffffff000000000000000000000000ffffffff0000000000000000, 32)])
def qS9 : WordMoveStep := ([(0xaaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555, 0), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0x5555000055550000555500005555000055550000555500005555000055550000, 15)])
def qS10 : WordMoveStep := ([(0xcccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333, 0), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x3333000033330000333300003333000033330000333300003333000033330000, 14)])
def qS11 : WordMoveStep := ([(0xf0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f, 0), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000, 12)])
def qS12 : WordMoveStep := ([], [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 8)])
def qS13 : WordMoveStep := ([], [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 4)])
def qS14 : WordMoveStep := ([(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff, 0)], [(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 32)])
def qS15 : WordMoveStep := ([(0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x3030303030303030303030303030303030303030303030303030303030303030, 2)])
def qS16 : WordMoveStep := ([(0xff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ff, 0), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00000000, 24)])
def qS17 : WordMoveStep := ([(0xffffffffffffffff0000000000000000ffffffffffffffff, 0)], [(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 64)])
def qS18 : WordMoveStep := ([(0x3333333333333333333333333333333333333333333333333333333333333333, 0)], [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 2)])
def qS19 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff, 0)], [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 16)])
def qS20 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 0)], [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 8)])
def qS21 : WordMoveStep := ([(0x5555555555555555555555555555555555555555555555555555555555555555, 1)], [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 1)])
def qS22 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 32)], [])
def qS23 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4)], [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 4)])
def qS24 : WordMoveStep := ([(0xffffffffffffffffffffffffffffffff, 0)], [(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000, 128)])
def qS25 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8)], [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 8)])
def qS26 : WordMoveStep := ([(0xcccccccc33333333cccccccc33333333cccccccc33333333cccccccc33333333, 0), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0x3333333300000000333333330000000033333333000000003333333300000000, 30)])
def qS27 : WordMoveStep := ([(0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f, 0), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f00000000, 28)])
def qS28 : WordMoveStep := ([(0xaaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555, 0), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0x5555555500000000555555550000000055555555000000005555555500000000, 31)])
def qS29 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555, 0), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)], [(0x5555555555555555000000000000000055555555555555550000000000000000, 63)])
def qS30 : WordMoveStep := ([(0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5, 0), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0x5050505050505050505050505050505050505050505050505050505050505050, 3)])
def qS31 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f, 0), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0000000000000000, 60)])
def qS32 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa55555555555555555555555555555555, 0), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 127)], [(0x5555555555555555555555555555555500000000000000000000000000000000, 127)])
def qS33 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ff, 0), (0xff00ff00ff00ff00ff00ff00ff00ff00, 120)], [(0xff00ff00ff00ff00ff00ff00ff00ff00000000000000000000000000000000, 120)])
def qS34 : WordMoveStep := ([(0xffffffff00000000ffffffff0000000000000000ffffffff00000000ffffffff, 0), (0xffffffff00000000ffffffff00000000, 96)], [(0xffffffff00000000ffffffff00000000000000000000000000000000, 96)])
def qS35 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff, 0), (0xffff0000ffff0000ffff0000ffff0000, 112)], [(0xffff0000ffff0000ffff0000ffff00000000000000000000000000000000, 112)])
def qS36 : WordMoveStep := ([(0xcccccccccccccccc3333333333333333cccccccccccccccc3333333333333333, 0), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0x3333333333333333000000000000000033333333333333330000000000000000, 62)])
def qS37 : WordMoveStep := ([(0xcccccccccccccccccccccccccccccccc33333333333333333333333333333333, 0), (0xcccccccccccccccccccccccccccccccc, 126)], [(0x3333333333333333333333333333333300000000000000000000000000000000, 126)])
def qS38 : WordMoveStep := ([(0xff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff, 0), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff0000000000000000, 56)])
def qBase : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def qGoal : Word := 0xffffffffffffffffffffffffffffffeefffffffffffffefefffefffceeeeaa00
def q0M : Word := 0x300030000000000030003
abbrev q0G : Word := qGoal &&& q0M
abbrev q0W : List Word := projectDAGStock q0M qBase [0, 4, 6]
def q0F : Bound := (q0M, q0W, 4, q0G)
def q0E := unpackWitnesses q0W [33344, 303168, 565264]
abbrev q0N : List Word := normStock q0M q0W
def q0C : List Bound := []
def q0S : DagSample := (0x80448041009040211201402050, 6)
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
def q1M : Word := 0xf00000f00
abbrev q1G : Word := qGoal &&& q1M
abbrev q1W : List Word := projectDAGStock q1M qBase [0, 1, 3]
def q1F : Bound := (q1M, q1W, 3, q1G)
def q1E := unpackWitnesses q1W [5642, 280097, 541706]
abbrev q1N : List Word := normStock q1M q1W
def q1C : List Bound := []
def q1S : DagSample := (0x1009100881409108241422, 5)
def q1L : DagLinkList := dagExtractLinks 0x9 0x7 2 1 3 1 1
def q1D : Forest := fun i => decodeNode 1 4 0xe i
def q1T := dagTraceTagsBin q1M 5 (dagTagBases q1N 0x26d6 0x7755 5) 2 q1D
def q1St := dagTraceBin q1M q1N 2 q1D
def q1Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1A : DagMovesOK q1M q1G 256 q1Mv := dagMovesOfCheck (by decide +kernel)
def q1NB : Nat → List Bound := dagNodeBounds q1C.toArray 0x0 0x0 2 1 1
def q1Ck := dagCheckNodeV4 q1M q1G q1NB 1 q1St q1Mv q1L q1S q1T
def q1RA (token : Nat) : Bool :=
  let s := rootState q1N 2 token
  !dagAllowedRootBin q1M q1E s.2.1 || dagLocalBin q1M q1G (dagKnownClosesBin q1G q1C) s ||
  dagRefBin q1M 1 q1St q1Mv (fun p tok => dagFindLink (q1L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1RB0 : treeBlock 0 8 q1RA = true := by decide +kernel
theorem q1R : dagCheckRootsBin q1M q1G (dagKnownClosesBin q1G q1C) q1E (dagRefBin q1M 1 q1St q1Mv (fun p tok => dagFindLink (q1L p) tok) 0) q1N 2 = true := q1RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1B0 : treeBlock 0 1 q1Ck = true := by decide +kernel
theorem q1Bk : treeBlock 0 1 q1Ck = true := q1B0
theorem q1K : KnownBin q1C := (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1Bin : BinLower q1M q1W q1G 3 := by
  apply lowerDagV4 _ _ _ _ q1A _ _ _ q1K _ (fun _ b hb => dagNodeBounds_mem b hb) q1R q1Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q1C.all (fun b => q1M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q2M : Word := 0x500050000000000050005
abbrev q2G : Word := qGoal &&& q2M
abbrev q2W : List Word := projectDAGStock q2M qBase [1, 4, 6]
def q2F : Bound := (q2M, q2W, 4, q2G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2Bin : BinLower q2M q2W q2G 4 := dagShiftLowerBin (width := 256) [qS0] q0Bin (by decide +kernel)
def q3M : Word := 0x5000000050000000500000005
abbrev q3G : Word := qGoal &&& q3M
abbrev q3W : List Word := projectDAGStock q3M qBase [1, 5, 6]
def q3F : Bound := (q3M, q3W, 4, q3G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3Bin : BinLower q3M q3W q3G 4 := dagShiftLowerBin (width := 256) [qS0, qS1] q0Bin (by decide +kernel)
def q4M : Word := 0x30300000000000000000000000000000303
abbrev q4G : Word := qGoal &&& q4M
abbrev q4W : List Word := projectDAGStock q4M qBase [0, 3, 7]
def q4F : Bound := (q4M, q4W, 4, q4G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4Bin : BinLower q4M q4W q4G 4 := dagShiftLowerBin (width := 256) [qS2, qS3] q0Bin (by decide +kernel)
def q5M : Word := 0x3000300000000000000000000000000030003
abbrev q5G : Word := qGoal &&& q5M
abbrev q5W : List Word := projectDAGStock q5M qBase [0, 4, 7]
def q5F : Bound := (q5M, q5W, 4, q5G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5Bin : BinLower q5M q5W q5G 4 := dagShiftLowerBin (width := 256) [qS3] q0Bin (by decide +kernel)
def q6M : Word := 0x5000500000000000000000000000000050005
abbrev q6G : Word := qGoal &&& q6M
abbrev q6W : List Word := projectDAGStock q6M qBase [1, 4, 7]
def q6F : Bound := (q6M, q6W, 4, q6G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6Bin : BinLower q6M q6W q6G 4 := dagShiftLowerBin (width := 256) [qS0, qS3] q0Bin (by decide +kernel)
def q7M : Word := 0x50000000500000000000000000000000500000005
abbrev q7G : Word := qGoal &&& q7M
abbrev q7W : List Word := projectDAGStock q7M qBase [1, 5, 7]
def q7F : Bound := (q7M, q7W, 4, q7G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7Bin : BinLower q7M q7W q7G 4 := dagShiftLowerBin (width := 256) [qS0, qS1, qS3] q0Bin (by decide +kernel)
def q8M : Word := 0x1010000010100000000000000000000010100000101
abbrev q8G : Word := qGoal &&& q8M
abbrev q8W : List Word := projectDAGStock q8M qBase [3, 5, 7]
def q8F : Bound := (q8M, q8W, 4, q8G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8Bin : BinLower q8M q8W q8G 4 := dagShiftLowerBin (width := 256) [qS4, qS5, qS6, qS1, qS3] q0Bin (by decide +kernel)
def q9M : Word := 0x3000000000000000300000000000000030000000000000003
abbrev q9G : Word := qGoal &&& q9M
abbrev q9W : List Word := projectDAGStock q9M qBase [0, 6, 7]
def q9F : Bound := (q9M, q9W, 4, q9G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9Bin : BinLower q9M q9W q9G 4 := dagShiftLowerBin (width := 256) [qS7, qS8, qS3] q0Bin (by decide +kernel)
def q10M : Word := 0x5000000000000000500000000000000050000000000000005
abbrev q10G : Word := qGoal &&& q10M
abbrev q10W : List Word := projectDAGStock q10M qBase [1, 6, 7]
def q10F : Bound := (q10M, q10W, 4, q10G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10Bin : BinLower q10M q10W q10G 4 := dagShiftLowerBin (width := 256) [qS0, qS7, qS8, qS3] q0Bin (by decide +kernel)
def q11M : Word := 0x10001000000000001000100000000000100010000000000010001
abbrev q11G : Word := qGoal &&& q11M
abbrev q11W : List Word := projectDAGStock q11M qBase [4, 6, 7]
def q11F : Bound := (q11M, q11W, 4, q11G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11Bin : BinLower q11M q11W q11G 4 := dagShiftLowerBin (width := 256) [qS9, qS10, qS11, qS2, qS7, qS8, qS3] q0Bin (by decide +kernel)
def q12M : Word := 0x50005000000000005000500
abbrev q12G : Word := qGoal &&& q12M
abbrev q12W : List Word := projectDAGStock q12M qBase [1, 4, 6]
def q12F : Bound := (q12M, q12W, 4, q12G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12Bin : BinLower q12M q12W q12G 4 := dagShiftLowerBin (width := 256) [qS12, qS0] q0Bin (by decide +kernel)
def q13M : Word := 0x30003000000000000000000000000000300030
abbrev q13G : Word := qGoal &&& q13M
abbrev q13W : List Word := projectDAGStock q13M qBase [0, 4, 7]
def q13F : Bound := (q13M, q13W, 4, q13G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13Bin : BinLower q13M q13W q13G 4 := dagShiftLowerBin (width := 256) [qS13, qS3] q0Bin (by decide +kernel)
def q14M : Word := 0xa000a00050005
abbrev q14G : Word := qGoal &&& q14M
abbrev q14W : List Word := projectDAGStock q14M qBase [0, 1, 4]
def q14F : Bound := (q14M, q14W, 4, q14G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14Bin : BinLower q14M q14W q14G 4 := dagShiftLowerBin (width := 256) [qS14, qS15, qS6, qS16, qS1, qS8] q0Bin (by decide +kernel)
def q15M : Word := 0x303000000000303
abbrev q15G : Word := qGoal &&& q15M
abbrev q15W : List Word := projectDAGStock q15M qBase [0, 3, 4]
def q15F : Bound := (q15M, q15W, 4, q15G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15Bin : BinLower q15M q15W q15G 4 := dagShiftLowerBin (width := 256) [qS14, qS16, qS1, qS8] q0Bin (by decide +kernel)
def q16M : Word := 0x30003000000000000030003
abbrev q16G : Word := qGoal &&& q16M
abbrev q16W : List Word := projectDAGStock q16M qBase [0, 3, 4]
def q16F : Bound := (q16M, q16W, 4, q16G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16Bin : BinLower q16M q16W q16G 4 := dagShiftLowerBin (width := 256) [qS17, qS16, qS1, qS8] q0Bin (by decide +kernel)
def q17M : Word := 0x90900000909
abbrev q17G : Word := qGoal &&& q17M
abbrev q17W : List Word := projectDAGStock q17M qBase [0, 3, 5]
def q17F : Bound := (q17M, q17W, 4, q17G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17Bin : BinLower q17M q17W q17G 4 := dagShiftLowerBin (width := 256) [qS18, qS2, qS8] q0Bin (by decide +kernel)
def q18M : Word := 0x500000505000005
abbrev q18G : Word := qGoal &&& q18M
abbrev q18W : List Word := projectDAGStock q18M qBase [1, 3, 5]
def q18F : Bound := (q18M, q18W, 4, q18G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18Bin : BinLower q18M q18W q18G 4 := dagShiftLowerBin (width := 256) [qS19, qS0, qS2, qS8] q0Bin (by decide +kernel)
def q19M : Word := 0xc030000000000000c03
abbrev q19G : Word := qGoal &&& q19M
abbrev q19W : List Word := projectDAGStock q19M qBase [0, 1, 6]
def q19F : Bound := (q19M, q19W, 4, q19G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19Bin : BinLower q19M q19W q19G 4 := dagShiftLowerBin (width := 256) [qS20, qS15, qS6, qS2] q0Bin (by decide +kernel)
def q20M : Word := 0x30000030000000003000003
abbrev q20G : Word := qGoal &&& q20M
abbrev q20W : List Word := projectDAGStock q20M qBase [0, 3, 6]
def q20F : Bound := (q20M, q20W, 4, q20G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20Bin : BinLower q20M q20W q20G 4 := dagShiftLowerBin (width := 256) [qS19, qS2] q0Bin (by decide +kernel)
def q21M : Word := 0xa0000000500000000000000000000000a00000005
abbrev q21G : Word := qGoal &&& q21M
abbrev q21W : List Word := projectDAGStock q21M qBase [0, 1, 7]
def q21F : Bound := (q21M, q21W, 4, q21G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21Bin : BinLower q21M q21W q21G 4 := dagShiftLowerBin (width := 256) [qS14, qS15, qS6, qS2, qS3] q0Bin (by decide +kernel)
def q22M : Word := 0x500000500000000000000000000000005000005
abbrev q22G : Word := qGoal &&& q22M
abbrev q22W : List Word := projectDAGStock q22M qBase [1, 3, 7]
def q22F : Bound := (q22M, q22W, 4, q22G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q22Bin : BinLower q22M q22W q22G 4 := dagShiftLowerBin (width := 256) [qS19, qS0, qS2, qS3] q0Bin (by decide +kernel)
def q23M : Word := 0x5050a0a
abbrev q23G : Word := qGoal &&& q23M
abbrev q23W : List Word := projectDAGStock q23M qBase [0, 1, 3]
def q23F : Bound := (q23M, q23W, 3, q23G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23Bin : BinLower q23M q23W q23G 3 := dagShiftLowerBin (width := 256) [qS19, qS21, qS0, qS5, qS22] q1Bin (by decide +kernel)
def q24M : Word := 0x300030000000000300030
abbrev q24G : Word := qGoal &&& q24M
abbrev q24W : List Word := projectDAGStock q24M qBase [0, 2, 4]
def q24F : Bound := (q24M, q24W, 4, q24G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24Bin : BinLower q24M q24W q24G 4 := dagShiftLowerBin (width := 256) [qS17, qS23, qS6, qS16, qS1, qS8] q0Bin (by decide +kernel)
def q25M : Word := 0x5000500000000000000000000000005000500
abbrev q25G : Word := qGoal &&& q25M
abbrev q25W : List Word := projectDAGStock q25M qBase [1, 3, 4]
def q25F : Bound := (q25M, q25W, 4, q25G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25Bin : BinLower q25M q25W q25G 4 := dagShiftLowerBin (width := 256) [qS24, qS25, qS0, qS16, qS1, qS8] q0Bin (by decide +kernel)
def q26M : Word := 0x102010201020102
abbrev q26G : Word := qGoal &&& q26M
abbrev q26W : List Word := projectDAGStock q26M qBase [0, 4, 5]
def q26F : Bound := (q26M, q26W, 3, q26G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26Bin : BinLower q26M q26W q26G 3 := dagShiftLowerBin (width := 256) [qS20, qS9, qS26, qS27, qS2, qS1, qS22] q1Bin (by decide +kernel)
def q27M : Word := 0x505000000000000050500
abbrev q27G : Word := qGoal &&& q27M
abbrev q27W : List Word := projectDAGStock q27M qBase [1, 3, 6]
def q27F : Bound := (q27M, q27W, 4, q27G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27Bin : BinLower q27M q27W q27G 4 := dagShiftLowerBin (width := 256) [qS19, qS25, qS0, qS2] q0Bin (by decide +kernel)
def q28M : Word := 0x7070707
abbrev q28G : Word := qGoal &&& q28M
abbrev q28W : List Word := projectDAGStock q28M qBase [0, 1, 3, 4]
def q28E := unpackWitnesses q28W [12824, 275480, 528897, 799754]
abbrev q28N : List Word := normStock q28M q28W
def q28C : List Bound := []
def q28S : DagSample := (0x502420120c0481009010483009080440209008441412, 10)
def q28L : DagLinkList := dagExtractLinks 0x9 0xf 2 1 4 1 1
def q28D : Forest := fun i => decodeNode 1 5 0x1e i
def q28T := dagTraceTagsBin q28M 10 (dagTagBases q28N 0x97a5e6ae54 0x778064ba67 10) 3 q28D
def q28St := dagTraceBin q28M q28N 3 q28D
def q28Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28A : DagMovesOK q28M q28G 256 q28Mv := dagMovesOfCheck (by decide +kernel)
def q28NB : Nat → List Bound := dagNodeBounds q28C.toArray 0x0 0x0 2 1 1
def q28Ck := dagCheckNodeV4 q28M q28G q28NB 1 q28St q28Mv q28L q28S q28T
def q28RA (token : Nat) : Bool :=
  let s := rootState q28N 3 token
  !dagAllowedRootBin q28M q28E s.2.1 || dagLocalBin q28M q28G (dagKnownClosesBin q28G q28C) s ||
  dagRefBin q28M 1 q28St q28Mv (fun p tok => dagFindLink (q28L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28RB0 : treeBlock 0 16 q28RA = true := by decide +kernel
theorem q28R : dagCheckRootsBin q28M q28G (dagKnownClosesBin q28G q28C) q28E (dagRefBin q28M 1 q28St q28Mv (fun p tok => dagFindLink (q28L p) tok) 0) q28N 3 = true := q28RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28B0 : treeBlock 0 1 q28Ck = true := by decide +kernel
theorem q28Bk : treeBlock 0 1 q28Ck = true := q28B0
theorem q28K : KnownBin q28C := (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28Bin : BinLower q28M q28W q28G 4 := by
  apply lowerDagV4 _ _ _ _ q28A _ _ _ q28K _ (fun _ b hb => dagNodeBounds_mem b hb) q28R q28Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q28C.all (fun b => q28M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q29M : Word := 0xf0a0f0a
abbrev q29G : Word := qGoal &&& q29M
abbrev q29W : List Word := projectDAGStock q29M qBase [0, 1, 3, 4]
def q29F : Bound := (q29M, q29W, 4, q29G)
def q29E := unpackWitnesses q29W [12824, 275480, 529923, 799754]
abbrev q29N : List Word := normStock q29M q29W
def q29C : List Bound := []
def q29S : DagSample := (0x10090502c14090c044060b01824021100824141a, 9)
def q29L : DagLinkList := dagExtractLinks 0x9 0xf 2 1 4 1 1
def q29D : Forest := fun i => decodeNode 1 5 0x1e i
def q29T := dagTraceTagsBin q29M 9 (dagTagBases q29N 0xdb849da 0xf0c983ddf 9) 3 q29D
def q29St := dagTraceBin q29M q29N 3 q29D
def q29Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29A : DagMovesOK q29M q29G 256 q29Mv := dagMovesOfCheck (by decide +kernel)
def q29NB : Nat → List Bound := dagNodeBounds q29C.toArray 0x0 0x0 2 1 1
def q29Ck := dagCheckNodeV4 q29M q29G q29NB 1 q29St q29Mv q29L q29S q29T
def q29RA (token : Nat) : Bool :=
  let s := rootState q29N 3 token
  !dagAllowedRootBin q29M q29E s.2.1 || dagLocalBin q29M q29G (dagKnownClosesBin q29G q29C) s ||
  dagRefBin q29M 1 q29St q29Mv (fun p tok => dagFindLink (q29L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29RB0 : treeBlock 0 16 q29RA = true := by decide +kernel
theorem q29R : dagCheckRootsBin q29M q29G (dagKnownClosesBin q29G q29C) q29E (dagRefBin q29M 1 q29St q29Mv (fun p tok => dagFindLink (q29L p) tok) 0) q29N 3 = true := q29RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29B0 : treeBlock 0 1 q29Ck = true := by decide +kernel
theorem q29Bk : treeBlock 0 1 q29Ck = true := q29B0
theorem q29K : KnownBin q29C := (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29Bin : BinLower q29M q29W q29G 4 := by
  apply lowerDagV4 _ _ _ _ q29A _ _ _ q29K _ (fun _ b hb => dagNodeBounds_mem b hb) q29R q29Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q29C.all (fun b => q29M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q30M : Word := 0x3300330000000000300030
abbrev q30G : Word := qGoal &&& q30M
abbrev q30W : List Word := projectDAGStock q30M qBase [0, 2, 4, 6]
def q30F : Bound := (q30M, q30W, 5, q30G)
def q30E := unpackWitnesses q30W [33344, 297024, 565312, 829460]
abbrev q30N : List Word := normStock q30M q30W
def q30C : List Bound := [q24F]
def q30S : DagSample := (0x2850201102815029148041029040844028542854201402844, 11)
def q30L : DagLinkList := dagExtractLinks 0xe38c70a68301 0x6428543c483e383224291421000f 6 3 12 3 1
def q30D : Forest := fun i => decodeNode 3 15 0x85150f1c1f1832285250848078 i
def q30T := dagTraceTagsBin q30M 11 (dagTagBases q30N 0xc2f18978908 0xeae9097d5bd 11) 4 q30D
def q30St := dagTraceBin q30M q30N 4 q30D
def q30Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30A : DagMovesOK q30M q30G 256 q30Mv := dagMovesOfCheck (by decide +kernel)
def q30NB : Nat → List Bound := dagNodeBounds q30C.toArray 0x2aa9 0x0 2 1 1
def q30Ck := dagCheckNodeV4 q30M q30G q30NB 7 q30St q30Mv q30L q30S q30T
def q30RA (token : Nat) : Bool :=
  let s := rootState q30N 4 token
  !dagAllowedRootBin q30M q30E s.2.1 || dagLocalBin q30M q30G (dagKnownClosesBin q30G q30C) s ||
  dagRefBin q30M 7 q30St q30Mv (fun p tok => dagFindLink (q30L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30RB0 : treeBlock 0 16 q30RA = true := by decide +kernel
theorem q30R : dagCheckRootsBin q30M q30G (dagKnownClosesBin q30G q30C) q30E (dagRefBin q30M 7 q30St q30Mv (fun p tok => dagFindLink (q30L p) tok) 0) q30N 4 = true := q30RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30B0 : treeBlock 0 7 q30Ck = true := by decide +kernel
theorem q30Bk : treeBlock 0 7 q30Ck = true := q30B0
theorem q30K : KnownBin q30C := (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q24Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30Bin : BinLower q30M q30W q30G 5 := by
  apply lowerDagV4 _ _ _ _ q30A _ _ _ q30K _ (fun _ b hb => dagNodeBounds_mem b hb) q30R q30Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q30C.all (fun b => q30M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q31M : Word := 0xf0f0c0c
abbrev q31G : Word := qGoal &&& q31M
abbrev q31W : List Word := projectDAGStock q31M qBase [0, 1, 3, 4]
def q31F : Bound := (q31M, q31W, 4, q31G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q31Bin : BinLower q31M q31W q31G 4 := dagShiftLowerBin (width := 256) [qS9, qS5] q29Bin (by decide +kernel)
def q32M : Word := 0xf0f0f
abbrev q32G : Word := qGoal &&& q32M
abbrev q32W : List Word := projectDAGStock q32M qBase [0, 1, 3, 4]
def q32F : Bound := (q32M, q32W, 4, q32G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q32Bin : BinLower q32M q32W q32G 4 := dagShiftLowerBin (width := 256) [qS9, qS5] q28Bin (by decide +kernel)
def q33M : Word := 0xf0a00000f0a
abbrev q33G : Word := qGoal &&& q33M
abbrev q33W : List Word := projectDAGStock q33M qBase [0, 1, 3, 5]
def q33F : Bound := (q33M, q33W, 4, q33G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q33Bin : BinLower q33M q33W q33G 4 := dagShiftLowerBin (width := 256) [qS4, qS1] q29Bin (by decide +kernel)
def q34M : Word := 0x50500000f0f
abbrev q34G : Word := qGoal &&& q34M
abbrev q34W : List Word := projectDAGStock q34M qBase [0, 1, 3, 5]
def q34F : Bound := (q34M, q34W, 4, q34G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q34Bin : BinLower q34M q34W q34G 4 := dagShiftLowerBin (width := 256) [qS28, qS26, qS16, qS1] q28Bin (by decide +kernel)
def q35M : Word := 0xf0f00000c0c
abbrev q35G : Word := qGoal &&& q35M
abbrev q35W : List Word := projectDAGStock q35M qBase [0, 1, 3, 5]
def q35F : Bound := (q35M, q35W, 4, q35G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35Bin : BinLower q35M q35W q35G 4 := dagShiftLowerBin (width := 256) [qS28, qS26, qS16, qS1] q29Bin (by decide +kernel)
def q36M : Word := 0xf000a000f000a
abbrev q36G : Word := qGoal &&& q36M
abbrev q36W : List Word := projectDAGStock q36M qBase [0, 1, 4, 5]
def q36F : Bound := (q36M, q36W, 4, q36G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q36Bin : BinLower q36M q36W q36G 4 := dagShiftLowerBin (width := 256) [qS9, qS26, qS2, qS1] q29Bin (by decide +kernel)
def q37M : Word := 0xf000f000f
abbrev q37G : Word := qGoal &&& q37M
abbrev q37W : List Word := projectDAGStock q37M qBase [0, 1, 4, 5]
def q37F : Bound := (q37M, q37W, 4, q37G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q37Bin : BinLower q37M q37W q37G 4 := dagShiftLowerBin (width := 256) [qS9, qS26, qS2, qS1] q28Bin (by decide +kernel)
def q38M : Word := 0x303020203030202
abbrev q38G : Word := qGoal &&& q38M
abbrev q38W : List Word := projectDAGStock q38M qBase [0, 3, 4, 5]
def q38F : Bound := (q38M, q38W, 4, q38G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q38Bin : BinLower q38M q38W q38G 4 := dagShiftLowerBin (width := 256) [qS26, qS27, qS2] q29Bin (by decide +kernel)
def q39M : Word := 0x303030303000300
abbrev q39G : Word := qGoal &&& q39M
abbrev q39W : List Word := projectDAGStock q39M qBase [0, 3, 4, 5]
def q39F : Bound := (q39M, q39W, 4, q39G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q39Bin : BinLower q39M q39W q39G 4 := dagShiftLowerBin (width := 256) [qS4, qS10, qS11, qS16, qS1] q29Bin (by decide +kernel)
def q40M : Word := 0x505040405050404
abbrev q40G : Word := qGoal &&& q40M
abbrev q40W : List Word := projectDAGStock q40M qBase [1, 3, 4, 5]
def q40F : Bound := (q40M, q40W, 4, q40G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q40Bin : BinLower q40M q40W q40G 4 := dagShiftLowerBin (width := 256) [qS0, qS5, qS6, qS2, qS1] q29Bin (by decide +kernel)
def q41M : Word := 0x505050505000500
abbrev q41G : Word := qGoal &&& q41M
abbrev q41W : List Word := projectDAGStock q41M qBase [1, 3, 4, 5]
def q41F : Bound := (q41M, q41W, 4, q41G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41Bin : BinLower q41M q41W q41G 4 := dagShiftLowerBin (width := 256) [qS28, qS10, qS27] q29Bin (by decide +kernel)
def q42M : Word := 0xf0a0000000000000f0a
abbrev q42G : Word := qGoal &&& q42M
abbrev q42W : List Word := projectDAGStock q42M qBase [0, 1, 3, 6]
def q42F : Bound := (q42M, q42W, 4, q42G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q42Bin : BinLower q42M q42W q42G 4 := dagShiftLowerBin (width := 256) [qS7, qS8] q29Bin (by decide +kernel)
def q43M : Word := 0xf0f0000000000000c0c
abbrev q43G : Word := qGoal &&& q43M
abbrev q43W : List Word := projectDAGStock q43M qBase [0, 1, 3, 6]
def q43F : Bound := (q43M, q43W, 4, q43G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q43Bin : BinLower q43M q43W q43G 4 := dagShiftLowerBin (width := 256) [qS29, qS5, qS7, qS8] q29Bin (by decide +kernel)
def q44M : Word := 0xf0000000000000f0f
abbrev q44G : Word := qGoal &&& q44M
abbrev q44W : List Word := projectDAGStock q44M qBase [0, 1, 3, 6]
def q44F : Bound := (q44M, q44W, 4, q44G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q44Bin : BinLower q44M q44W q44G 4 := dagShiftLowerBin (width := 256) [qS29, qS5, qS7, qS8] q28Bin (by decide +kernel)
def q45M : Word := 0x30203020000000003020302
abbrev q45G : Word := qGoal &&& q45M
abbrev q45W : List Word := projectDAGStock q45M qBase [0, 3, 4, 6]
def q45F : Bound := (q45M, q45W, 5, q45G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q45Bin : BinLower q45M q45W q45G 5 := dagShiftLowerBin (width := 256) [qS9, qS6, qS7] q30Bin (by decide +kernel)
def q46M : Word := 0x10103030000000001010303
abbrev q46G : Word := qGoal &&& q46M
abbrev q46W : List Word := projectDAGStock q46M qBase [0, 3, 4, 6]
def q46F : Bound := (q46M, q46W, 4, q46G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46Bin : BinLower q46M q46W q46G 4 := dagShiftLowerBin (width := 256) [qS10, qS11, qS7, qS8] q28Bin (by decide +kernel)
def q47M : Word := 0xf0000000f0000000a0000000a
abbrev q47G : Word := qGoal &&& q47M
abbrev q47W : List Word := projectDAGStock q47M qBase [0, 1, 5, 6]
def q47F : Bound := (q47M, q47W, 5, q47G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q47Bin : BinLower q47M q47W q47G 5 := dagShiftLowerBin (width := 256) [qS0, qS15, qS1] q30Bin (by decide +kernel)
def q48M : Word := 0x505000005000000050500000500
abbrev q48G : Word := qGoal &&& q48M
abbrev q48W : List Word := projectDAGStock q48M qBase [1, 3, 5, 6]
def q48F : Bound := (q48M, q48W, 5, q48G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q48Bin : BinLower q48M q48W q48G 5 := dagShiftLowerBin (width := 256) [qS0, qS6, qS7, qS8] q30Bin (by decide +kernel)
def q49M : Word := 0x30003000300030003000300000000
abbrev q49G : Word := qGoal &&& q49M
abbrev q49W : List Word := projectDAGStock q49M qBase [0, 4, 5, 6]
def q49F : Bound := (q49M, q49W, 5, q49G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q49Bin : BinLower q49M q49W q49G 5 := dagShiftLowerBin (width := 256) [qS27, qS16] q30Bin (by decide +kernel)
def q50M : Word := 0x110011001100110011000000110000
abbrev q50G : Word := qGoal &&& q50M
abbrev q50W : List Word := projectDAGStock q50M qBase [2, 4, 5, 6]
def q50F : Bound := (q50M, q50W, 5, q50G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50Bin : BinLower q50M q50W q50G 5 := dagShiftLowerBin (width := 256) [qS30, qS15, qS11, qS2, qS1] q30Bin (by decide +kernel)
def q51M : Word := 0x1010101010101010101000001010000
abbrev q51G : Word := qGoal &&& q51M
abbrev q51W : List Word := projectDAGStock q51M qBase [3, 4, 5, 6]
def q51F : Bound := (q51M, q51W, 4, q51G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q51Bin : BinLower q51M q51W q51G 4 := dagShiftLowerBin (width := 256) [qS29, qS5, qS31, qS2, qS1] q29Bin (by decide +kernel)
def q52M : Word := 0xf0f00000000000000000000000000000c0c
abbrev q52G : Word := qGoal &&& q52M
abbrev q52W : List Word := projectDAGStock q52M qBase [0, 1, 3, 7]
def q52F : Bound := (q52M, q52W, 5, q52G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q52Bin : BinLower q52M q52W q52G 5 := dagShiftLowerBin (width := 256) [qS15, qS2, qS3] q30Bin (by decide +kernel)
def q53M : Word := 0x505050500000000000000000000000005000500
abbrev q53G : Word := qGoal &&& q53M
abbrev q53W : List Word := projectDAGStock q53M qBase [1, 3, 4, 7]
def q53F : Bound := (q53M, q53W, 5, q53G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q53Bin : BinLower q53M q53W q53G 5 := dagShiftLowerBin (width := 256) [qS0, qS6, qS3] q30Bin (by decide +kernel)
def q54M : Word := 0xf0000000f00000000000000000000000a0000000a
abbrev q54G : Word := qGoal &&& q54M
abbrev q54W : List Word := projectDAGStock q54M qBase [0, 1, 5, 7]
def q54F : Bound := (q54M, q54W, 5, q54G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q54Bin : BinLower q54M q54W q54G 5 := dagShiftLowerBin (width := 256) [qS0, qS15, qS1, qS3] q30Bin (by decide +kernel)
def q55M : Word := 0xf00000000000000000000000f0000000f
abbrev q55G : Word := qGoal &&& q55M
abbrev q55W : List Word := projectDAGStock q55M qBase [0, 1, 5, 7]
def q55F : Bound := (q55M, q55W, 4, q55G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q55Bin : BinLower q55M q55W q55G 4 := dagShiftLowerBin (width := 256) [qS32, qS26, qS33, qS1, qS34, qS3] q28Bin (by decide +kernel)
def q56M : Word := 0x300030003000300000000000000000003000300000000
abbrev q56G : Word := qGoal &&& q56M
abbrev q56W : List Word := projectDAGStock q56M qBase [0, 4, 5, 7]
def q56F : Bound := (q56M, q56W, 5, q56G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q56Bin : BinLower q56M q56W q56G 5 := dagShiftLowerBin (width := 256) [qS27, qS16, qS3] q30Bin (by decide +kernel)
def q57M : Word := 0x10101010101010100000000000000000101000001010000
abbrev q57G : Word := qGoal &&& q57M
abbrev q57W : List Word := projectDAGStock q57M qBase [3, 4, 5, 7]
def q57F : Bound := (q57M, q57W, 5, q57G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q57Bin : BinLower q57M q57W q57G 5 := dagShiftLowerBin (width := 256) [qS4, qS5, qS11, qS1, qS3] q30Bin (by decide +kernel)
def q58M : Word := 0x33000000000000003000000000000000330000000000000030
abbrev q58G : Word := qGoal &&& q58M
abbrev q58W : List Word := projectDAGStock q58M qBase [0, 2, 6, 7]
def q58F : Bound := (q58M, q58W, 5, q58G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58Bin : BinLower q58M q58W q58G 5 := dagShiftLowerBin (width := 256) [qS35, qS34] q30Bin (by decide +kernel)
def q59M : Word := 0x505000000000000050500000000000005000000000000000500
abbrev q59G : Word := qGoal &&& q59M
abbrev q59W : List Word := projectDAGStock q59M qBase [1, 3, 6, 7]
def q59F : Bound := (q59M, q59W, 5, q59G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q59Bin : BinLower q59M q59W q59G 5 := dagShiftLowerBin (width := 256) [qS0, qS6, qS7, qS8, qS3] q30Bin (by decide +kernel)
def q60M : Word := 0x110011000000000010001000000000001100110000000000100010
abbrev q60G : Word := qGoal &&& q60M
abbrev q60W : List Word := projectDAGStock q60M qBase [2, 4, 6, 7]
def q60F : Bound := (q60M, q60W, 5, q60G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q60Bin : BinLower q60M q60W q60G 5 := dagShiftLowerBin (width := 256) [qS9, qS10, qS2, qS35, qS34] q30Bin (by decide +kernel)
def q61M : Word := 0x30003000000000003000300000000000300030000000000030003
abbrev q61G : Word := qGoal &&& q61M
abbrev q61W : List Word := projectDAGStock q61M qBase [0, 4, 6, 7]
def q61F : Bound := (q61M, q61W, 7, q61G)
def q61E := unpackWitnesses q61W [66176, 336000, 622720, 884800]
abbrev q61N : List Word := normStock q61M q61W
def q61C : List Bound := [q0F, q5F, q9F, q11F]
def q61S : DagSample := (0x20104805008140201140204021140240209000a0402414030080c0, 12)
def q61L : DagLinkList := dagExtractLinks 0x8e11c2384708e11c2384708e11c230c608c114620c408630c210c1182104200bf17c2f81e8bd0782ec5d0b91720e05c03715f09e0fc1781f01e00b001 0xaa10154202ac4052030a11013218284404a860a31013816264404a8609a1012c182403c4609881104ea18a24293484260104a018a10292004283104e4191f43e348645c10470109e0191202277108e4211b44e348844c0c46810990190e02263104bc209243218844580f880191502e12044531089c1892442168444413880210f02e0e0443a1086c190c442168642813848210803e0e0641a0cc2a1984423060660808c08098000f 11 4 12 6 1
def q61D : Forest := fun i => decodeNode 6 18 0x3101d0186f101302c46100d830300f0a04c210a470291f104643e180646c4216108544e151085019171044841100f8402e1310838310d108304e0c108302e0e1082832091082432081382042080f820320a0cc14330508c10330408c10130403c0 i
def q61T := dagTraceTagsBin q61M 12 (dagTagBases q61N 0x63388f1f8f44 0xfb3cef3fef5d 12) 6 q61D
def q61St := dagTraceBin q61M q61N 6 q61D
def q61Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q61A : DagMovesOK q61M q61G 256 q61Mv := dagMovesOfCheck (by decide +kernel)
def q61NB : Nat → List Bound := dagNodeBounds q61C.toArray 0x1f27c1e2781d2709c0701c0701b26c1b068992641896217a5a9685a15a5293a4e1314c122449023c8f03a4e8384c4290841904409004 0x98449de213139c8d9b4e8dc99cd8e4e4 10 3 2
def q61Ck := dagCheckNodeV4 q61M q61G q61NB 43 q61St q61Mv q61L q61S q61T
def q61RA (token : Nat) : Bool :=
  let s := rootState q61N 6 token
  !dagAllowedRootBin q61M q61E s.2.1 || dagLocalBin q61M q61G (dagKnownClosesBin q61G q61C) s ||
  dagRefBin q61M 43 q61St q61Mv (fun p tok => dagFindLink (q61L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q61RB0 : treeBlock 0 16 q61RA = true := by decide +kernel
theorem q61R : dagCheckRootsBin q61M q61G (dagKnownClosesBin q61G q61C) q61E (dagRefBin q61M 43 q61St q61Mv (fun p tok => dagFindLink (q61L p) tok) 0) q61N 6 = true := q61RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q61B0 : treeBlock 0 16 q61Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q61B16 : treeBlock 16 16 q61Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q61B32 : treeBlock 32 11 q61Ck = true := by decide +kernel
theorem q61Bk : treeBlock 0 43 q61Ck = true := (@treeBlock_merge 0 32 11 q61Ck (@treeBlock_merge 0 16 16 q61Ck q61B0 q61B16) q61B32)
theorem q61K : KnownBin q61C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q11Bin) q9Bin) q5Bin) q0Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q61Bin : BinLower q61M q61W q61G 7 := by
  apply lowerDagV4 _ _ _ _ q61A _ _ _ q61K _ (fun _ b hb => dagNodeBounds_mem b hb) q61R q61Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q61C.all (fun b => q61M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q62M : Word := 0xf000f0f000f00
abbrev q62G : Word := qGoal &&& q62M
abbrev q62W : List Word := projectDAGStock q62M qBase [0, 1, 3, 4]
def q62E := unpackWitnesses q62W [25136, 287792, 541706, 811553]
abbrev q62N : List Word := normStock q62M q62W
def q62C : List Bound := [q1F]
def q62S : DagSample := (0x1088c140b050241009180c4301a10088142210824141a108c44219, 12)
def q62L : DagLinkList := dagExtractLinks 0x9 0xf 2 1 4 1 1
def q62D : Forest := fun i => decodeNode 1 5 0x1e i
def q62T := dagTraceTagsBin q62M 12 (dagTagBases q62N 0x7438bf3874d 0x7f49ebf3f754 12) 4 q62D
def q62St := dagTraceBin q62M q62N 4 q62D
def q62Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q62A : DagMovesOK q62M q62G 256 q62Mv := dagMovesOfCheck (by decide +kernel)
def q62NB : Nat → List Bound := dagNodeBounds q62C.toArray 0x1 0x0 2 1 1
def q62Ck := dagCheckNodeV4 q62M q62G q62NB 1 q62St q62Mv q62L q62S q62T
def q62RA (token : Nat) : Bool :=
  let s := rootState q62N 4 token
  !dagAllowedRootBin q62M q62E s.2.1 || dagLocalBin q62M q62G (dagKnownClosesBin q62G q62C) s ||
  dagRefBin q62M 1 q62St q62Mv (fun p tok => dagFindLink (q62L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q62RB0 : treeBlock 0 16 q62RA = true := by decide +kernel
theorem q62R : dagCheckRootsBin q62M q62G (dagKnownClosesBin q62G q62C) q62E (dagRefBin q62M 1 q62St q62Mv (fun p tok => dagFindLink (q62L p) tok) 0) q62N 4 = true := q62RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q62B0 : treeBlock 0 1 q62Ck = true := by decide +kernel
theorem q62Bk : treeBlock 0 1 q62Ck = true := q62B0
theorem q62K : KnownBin q62C := (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q1Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q62Bin : BinLower q62M q62W q62G 5 := by
  apply lowerDagV4 _ _ _ _ q62A _ _ _ q62K _ (fun _ b hb => dagNodeBounds_mem b hb) q62R q62Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q62C.all (fun b => q62M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q63M : Word := 0x50005000000000005000500000000000500050000000000050005
abbrev q63G : Word := qGoal &&& q63M
abbrev q63W : List Word := projectDAGStock q63M qBase [1, 4, 6, 7]
def q63F : Bound := (q63M, q63W, 7, q63G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63Bin : BinLower q63M q63W q63G 7 := dagShiftLowerBin (width := 256) [qS0] q61Bin (by decide +kernel)
def q64M : Word := 0x500000005000000050000000500000005000000050000000500000005
abbrev q64G : Word := qGoal &&& q64M
abbrev q64W : List Word := projectDAGStock q64M qBase [1, 5, 6, 7]
def q64F : Bound := (q64M, q64W, 7, q64G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64Bin : BinLower q64M q64W q64G 7 := dagShiftLowerBin (width := 256) [qS0, qS1] q61Bin (by decide +kernel)
def q65M : Word := 0xc030c03000000000c030c03
abbrev q65G : Word := qGoal &&& q65M
abbrev q65W : List Word := projectDAGStock q65M qBase [0, 1, 4, 6]
def q65F : Bound := (q65M, q65W, 7, q65G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65Bin : BinLower q65M q65W q65G 7 := dagShiftLowerBin (width := 256) [qS20, qS15, qS6, qS16, qS1, qS34, qS3] q61Bin (by decide +kernel)
def q66M : Word := 0xa000a00050005000a000a00050005
abbrev q66G : Word := qGoal &&& q66M
abbrev q66W : List Word := projectDAGStock q66M qBase [0, 1, 4, 6]
def q66F : Bound := (q66M, q66W, 7, q66G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q66Bin : BinLower q66M q66W q66G 7 := dagShiftLowerBin (width := 256) [qS14, qS15, qS6, qS16, qS1, qS34, qS3] q61Bin (by decide +kernel)
def q67M : Word := 0xc030c030000000000000000000000000c030c03
abbrev q67G : Word := qGoal &&& q67M
abbrev q67W : List Word := projectDAGStock q67M qBase [0, 1, 4, 7]
def q67F : Bound := (q67M, q67W, 7, q67G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67Bin : BinLower q67M q67W q67G 7 := dagShiftLowerBin (width := 256) [qS20, qS15, qS6, qS16, qS1, qS8] q61Bin (by decide +kernel)
def q68M : Word := 0xa000a000500050000000000000000000a000a00050005
abbrev q68G : Word := qGoal &&& q68M
abbrev q68W : List Word := projectDAGStock q68M qBase [0, 1, 4, 7]
def q68F : Bound := (q68M, q68W, 7, q68G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q68Bin : BinLower q68M q68W q68G 7 := dagShiftLowerBin (width := 256) [qS14, qS15, qS6, qS16, qS1, qS8] q61Bin (by decide +kernel)
def q69M : Word := 0x30300000000030300000000000000000303000000000303
abbrev q69G : Word := qGoal &&& q69M
abbrev q69W : List Word := projectDAGStock q69M qBase [0, 3, 4, 7]
def q69F : Bound := (q69M, q69W, 7, q69G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q69Bin : BinLower q69M q69W q69G 7 := dagShiftLowerBin (width := 256) [qS14, qS16, qS1, qS8] q61Bin (by decide +kernel)
def q70M : Word := 0x9090000090900000000000000000000090900000909
abbrev q70G : Word := qGoal &&& q70M
abbrev q70W : List Word := projectDAGStock q70M qBase [0, 3, 5, 7]
def q70F : Bound := (q70M, q70W, 7, q70G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q70Bin : BinLower q70M q70W q70G 7 := dagShiftLowerBin (width := 256) [qS18, qS2, qS8] q61Bin (by decide +kernel)
def q71M : Word := 0x50000050500000500000000000000000500000505000005
abbrev q71G : Word := qGoal &&& q71M
abbrev q71W : List Word := projectDAGStock q71M qBase [1, 3, 5, 7]
def q71F : Bound := (q71M, q71W, 7, q71G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q71Bin : BinLower q71M q71W q71G 7 := dagShiftLowerBin (width := 256) [qS19, qS0, qS2, qS8] q61Bin (by decide +kernel)
def q72M : Word := 0x5000005000000000500000500000000050000050000000005000005
abbrev q72G : Word := qGoal &&& q72M
abbrev q72W : List Word := projectDAGStock q72M qBase [1, 3, 6, 7]
def q72F : Bound := (q72M, q72W, 7, q72G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q72Bin : BinLower q72M q72W q72G 7 := dagShiftLowerBin (width := 256) [qS19, qS0, qS2] q61Bin (by decide +kernel)
def q73M : Word := 0x100000101000001010000010100000101000001010000010100000101000001
abbrev q73G : Word := qGoal &&& q73M
abbrev q73W : List Word := projectDAGStock q73M qBase [3, 5, 6, 7]
def q73F : Bound := (q73M, q73W, 7, q73G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q73Bin : BinLower q73M q73W q73G 7 := dagShiftLowerBin (width := 256) [qS19, qS4, qS5, qS6, qS1] q61Bin (by decide +kernel)
def q74M : Word := 0x5050a0a05050a0a
abbrev q74G : Word := qGoal &&& q74M
abbrev q74W : List Word := projectDAGStock q74M qBase [0, 1, 3, 5]
def q74F : Bound := (q74M, q74W, 5, q74G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q74Bin : BinLower q74M q74W q74G 5 := dagShiftLowerBin (width := 256) [qS19, qS21, qS0, qS5, qS1, qS22] q62Bin (by decide +kernel)
def q75M : Word := 0x30003000000000030003000000000000300030000000000300030
abbrev q75G : Word := qGoal &&& q75M
abbrev q75W : List Word := projectDAGStock q75M qBase [0, 2, 4, 7]
def q75F : Bound := (q75M, q75W, 7, q75G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q75Bin : BinLower q75M q75W q75G 7 := dagShiftLowerBin (width := 256) [qS17, qS23, qS6, qS16, qS1, qS8] q61Bin (by decide +kernel)
def q76M : Word := 0x707070707070707
abbrev q76G : Word := qGoal &&& q76M
abbrev q76W : List Word := projectDAGStock q76M qBase [0, 1, 3, 4, 5]
def q76F : Bound := (q76M, q76W, 6, q76G)
def q76E := unpackWitnesses q76W [25136, 287792, 553008, 811553, 1077272]
abbrev q76N : List Word := normStock q76M q76W
def q76C : List Bound := [q15F, q18F]
def q76S : DagSample := (0x14090c0683012050686038050482012100881009180c40209100a00422008443038108c44211, 17)
def q76L : DagLinkList := dagExtractLinks 0x9 0x1f 2 1 5 1 1
def q76D : Forest := fun i => decodeNode 1 6 0x3e i
def q76T := dagTraceTagsBin q76M 17 (dagTagBases q76N 0x111ef80e593a6e06e1ed49 0xd7ef002585bee56f7ed5c 17) 5 q76D
def q76St := dagTraceBin q76M q76N 5 q76D
def q76Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q76A : DagMovesOK q76M q76G 256 q76Mv := dagMovesOfCheck (by decide +kernel)
def q76NB : Nat → List Bound := dagNodeBounds q76C.toArray 0x2 0x2 4 2 1
def q76Ck := dagCheckNodeV4 q76M q76G q76NB 1 q76St q76Mv q76L q76S q76T
def q76RA (token : Nat) : Bool :=
  let s := rootState q76N 5 token
  !dagAllowedRootBin q76M q76E s.2.1 || dagLocalBin q76M q76G (dagKnownClosesBin q76G q76C) s ||
  dagRefBin q76M 1 q76St q76Mv (fun p tok => dagFindLink (q76L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q76RB0 : treeBlock 0 32 q76RA = true := by decide +kernel
theorem q76R : dagCheckRootsBin q76M q76G (dagKnownClosesBin q76G q76C) q76E (dagRefBin q76M 1 q76St q76Mv (fun p tok => dagFindLink (q76L p) tok) 0) q76N 5 = true := q76RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q76B0 : treeBlock 0 1 q76Ck = true := by decide +kernel
theorem q76Bk : treeBlock 0 1 q76Ck = true := q76B0
theorem q76K : KnownBin q76C := (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q18Bin) q15Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q76Bin : BinLower q76M q76W q76G 6 := by
  apply lowerDagV4 _ _ _ _ q76A _ _ _ q76K _ (fun _ b hb => dagNodeBounds_mem b hb) q76R q76Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q76C.all (fun b => q76M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q77M : Word := 0xf0a0f0a0f0a0f0a
abbrev q77G : Word := qGoal &&& q77M
abbrev q77W : List Word := projectDAGStock q77M qBase [0, 1, 3, 4, 5]
def q77F : Bound := (q77M, q77W, 6, q77G)
def q77E := unpackWitnesses q77W [12824, 280097, 545313, 811553, 1077272]
abbrev q77N : List Word := normStock q77M q77W
def q77C : List Bound := [q26F, q29F, q33F]
def q77S : DagSample := (0x140b0c044060b0c064141a04024301a1088c0623008244209108a41028008443038108c44211, 17)
def q77L : DagLinkList := dagExtractLinks 0x9 0x1f 2 1 5 1 1
def q77D : Forest := fun i => decodeNode 1 6 0x3e i
def q77T := dagTraceTagsBin q77M 17 (dagTagBases q77N 0x1414547fa0c2e97e1fcc9 0x1bc14577f90faeb7f7fd9c 17) 5 q77D
def q77St := dagTraceBin q77M q77N 5 q77D
def q77Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q77A : DagMovesOK q77M q77G 256 q77Mv := dagMovesOfCheck (by decide +kernel)
def q77NB : Nat → List Bound := dagNodeBounds q77C.toArray 0x3 0x24 4 2 2
def q77Ck := dagCheckNodeV4 q77M q77G q77NB 1 q77St q77Mv q77L q77S q77T
def q77RA (token : Nat) : Bool :=
  let s := rootState q77N 5 token
  !dagAllowedRootBin q77M q77E s.2.1 || dagLocalBin q77M q77G (dagKnownClosesBin q77G q77C) s ||
  dagRefBin q77M 1 q77St q77Mv (fun p tok => dagFindLink (q77L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q77RB0 : treeBlock 0 32 q77RA = true := by decide +kernel
theorem q77R : dagCheckRootsBin q77M q77G (dagKnownClosesBin q77G q77C) q77E (dagRefBin q77M 1 q77St q77Mv (fun p tok => dagFindLink (q77L p) tok) 0) q77N 5 = true := q77RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q77B0 : treeBlock 0 1 q77Ck = true := by decide +kernel
theorem q77Bk : treeBlock 0 1 q77Ck = true := q77B0
theorem q77K : KnownBin q77C := (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q33Bin) q29Bin) q26Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q77Bin : BinLower q77M q77W q77G 6 := by
  apply lowerDagV4 _ _ _ _ q77A _ _ _ q77K _ (fun _ b hb => dagNodeBounds_mem b hb) q77R q77Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q77C.all (fun b => q77M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q78M : Word := 0xf0a0f0a000000000f0a0f0a
abbrev q78G : Word := qGoal &&& q78M
abbrev q78W : List Word := projectDAGStock q78M qBase [0, 1, 3, 4, 6]
def q78F : Bound := (q78M, q78W, 7, q78G)
def q78E := unpackWitnesses q78W [37448, 300104, 529923, 831560, 1093656]
abbrev q78N : List Word := normStock q78M q78W
def q78C : List Bound := [q12F, q29F, q42F, q45F]
def q78S : DagSample := (0x144a05068140b0502430110182c30190184c100924124301a0190c904a019040209009040211241603058, 19)
def q78L : DagLinkList := dagExtractLinks 0xf1e3c78f1c785b8690581 0x2a0d0e0429019200899089005c40223c1c190e0a09840381a14880a42026001f 7 3 12 4 1
def q78D : Forest := fun i => decodeNode 4 16 0x8346019402e38382438204c2038242910291013101f0 i
def q78T := dagTraceTagsBin q78M 19 (dagTagBases q78N 0x601431ac7e122b2d37c3fd14 0x7d7430aebe0a2f3d77f7fdbd 19) 6 q78D
def q78St := dagTraceBin q78M q78N 6 q78D
def q78Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q78A : DagMovesOK q78M q78G 256 q78Mv := dagMovesOfCheck (by decide +kernel)
def q78NB : Nat → List Bound := dagNodeBounds q78C.toArray 0x162c58b162c5894e9184 0x21349c 7 3 2
def q78Ck := dagCheckNodeV4 q78M q78G q78NB 11 q78St q78Mv q78L q78S q78T
def q78RA (token : Nat) : Bool :=
  let s := rootState q78N 6 token
  !dagAllowedRootBin q78M q78E s.2.1 || dagLocalBin q78M q78G (dagKnownClosesBin q78G q78C) s ||
  dagRefBin q78M 11 q78St q78Mv (fun p tok => dagFindLink (q78L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q78RB0 : treeBlock 0 32 q78RA = true := by decide +kernel
theorem q78R : dagCheckRootsBin q78M q78G (dagKnownClosesBin q78G q78C) q78E (dagRefBin q78M 11 q78St q78Mv (fun p tok => dagFindLink (q78L p) tok) 0) q78N 6 = true := q78RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q78B0 : treeBlock 0 11 q78Ck = true := by decide +kernel
theorem q78Bk : treeBlock 0 11 q78Ck = true := q78B0
theorem q78K : KnownBin q78C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q45Bin) q42Bin) q29Bin) q12Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q78Bin : BinLower q78M q78W q78G 7 := by
  apply lowerDagV4 _ _ _ _ q78A _ _ _ q78K _ (fun _ b hb => dagNodeBounds_mem b hb) q78R q78Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q78C.all (fun b => q78M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q79M : Word := 0x5050f0f0000000005050f0f
abbrev q79G : Word := qGoal &&& q79M
abbrev q79W : List Word := projectDAGStock q79M qBase [0, 1, 3, 4, 6]
def q79F : Bound := (q79M, q79W, 7, q79G)
def q79E := unpackWitnesses q79W [37448, 300104, 529923, 831560, 1093656]
abbrev q79N : List Word := normStock q79M q79W
def q79C : List Bound := [q2F, q12F, q19F, q23F, q43F, q46F]
def q79S : DagSample := (0x184800420014090500c140060b0c06806090506814120502c300908048804200824144a051080412201402050009041009011088041, 24)
def q79L : DagLinkList := dagExtractLinks 0x30c30c30341 0x5843442e304f202f1023001f 6 3 12 3 1
def q79D : Forest := fun i => decodeNode 3 15 0x210ca17104f205e408c80f8 i
def q79T := dagTraceTagsBin q79M 24 (dagTagBases q79N 0x39123df84cfb45378f05320d87fa44 0x7a1e3de50e7bf5e7ef850208effbde 24) 6 q79D
def q79St := dagTraceBin q79M q79N 6 q79D
def q79Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q79A : DagMovesOK q79M q79G 256 q79Mv := dagMovesOfCheck (by decide +kernel)
def q79NB : Nat → List Bound := dagNodeBounds q79C.toArray 0x796a5a4a2504 0x499043a44360 8 3 3
def q79Ck := dagCheckNodeV4 q79M q79G q79NB 6 q79St q79Mv q79L q79S q79T
def q79RA (token : Nat) : Bool :=
  let s := rootState q79N 6 token
  !dagAllowedRootBin q79M q79E s.2.1 || dagLocalBin q79M q79G (dagKnownClosesBin q79G q79C) s ||
  dagRefBin q79M 6 q79St q79Mv (fun p tok => dagFindLink (q79L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q79RB0 : treeBlock 0 32 q79RA = true := by decide +kernel
theorem q79R : dagCheckRootsBin q79M q79G (dagKnownClosesBin q79G q79C) q79E (dagRefBin q79M 6 q79St q79Mv (fun p tok => dagFindLink (q79L p) tok) 0) q79N 6 = true := q79RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q79B0 : treeBlock 0 6 q79Ck = true := by decide +kernel
theorem q79Bk : treeBlock 0 6 q79Ck = true := q79B0
theorem q79K : KnownBin q79C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q46Bin) q43Bin) q23Bin) q19Bin) q12Bin) q2Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q79Bin : BinLower q79M q79W q79G 7 := by
  apply lowerDagV4 _ _ _ _ q79A _ _ _ q79K _ (fun _ b hb => dagNodeBounds_mem b hb) q79R q79Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q79C.all (fun b => q79M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q80M : Word := 0xf0f0f00000000000f0f0f
abbrev q80G : Word := qGoal &&& q80M
abbrev q80W : List Word := projectDAGStock q80M qBase [0, 1, 3, 4, 6]
def q80E := unpackWitnesses q80W [37448, 300104, 529923, 827456, 1089552]
abbrev q80N : List Word := normStock q80M q80W
def q80C : List Bound := [q0F, q27F, q2F, q32F, q19F, q43F]
def q80S : DagSample := (0x24140140b05024201101048904a0182c141204024804108048804200844805008140144a008240241, 18)
def q80L : DagLinkList := dagExtractLinks 0x148b4c1 0x1c287089023206401f 5 2 11 2 1
def q80D : Forest := fun i => decodeNode 3 14 0x844811903240f8 i
def q80T := dagTraceTagsBin q80M 18 (dagTagBases q80N 0x234dcb0ced9b4766819eea2 0x3f7dc94fefbf77e5811eeaf 18) 6 q80D
def q80St := dagTraceBin q80M q80N 6 q80D
def q80Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q80A : DagMovesOK q80M q80G 256 q80Mv := dagMovesOfCheck (by decide +kernel)
def q80NB : Nat → List Bound := dagNodeBounds q80C.toArray 0xc32d605 0x3410d3302 7 3 3
def q80Ck := dagCheckNodeV4 q80M q80G q80NB 4 q80St q80Mv q80L q80S q80T
def q80RA (token : Nat) : Bool :=
  let s := rootState q80N 6 token
  !dagAllowedRootBin q80M q80E s.2.1 || dagLocalBin q80M q80G (dagKnownClosesBin q80G q80C) s ||
  dagRefBin q80M 4 q80St q80Mv (fun p tok => dagFindLink (q80L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q80RB0 : treeBlock 0 32 q80RA = true := by decide +kernel
theorem q80R : dagCheckRootsBin q80M q80G (dagKnownClosesBin q80G q80C) q80E (dagRefBin q80M 4 q80St q80Mv (fun p tok => dagFindLink (q80L p) tok) 0) q80N 6 = true := q80RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q80B0 : treeBlock 0 4 q80Ck = true := by decide +kernel
theorem q80Bk : treeBlock 0 4 q80Ck = true := q80B0
theorem q80K : KnownBin q80C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q43Bin) q19Bin) q32Bin) q2Bin) q27Bin) q0Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q80Bin : BinLower q80M q80W q80G 7 := by
  apply lowerDagV4 _ _ _ _ q80A _ _ _ q80K _ (fun _ b hb => dagNodeBounds_mem b hb) q80R q80Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q80C.all (fun b => q80M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q81M : Word := 0xf000f0f000000000f000f0f
abbrev q81G : Word := qGoal &&& q81M
abbrev q81W : List Word := projectDAGStock q81M qBase [0, 1, 3, 4, 6]
def q81F : Bound := (q81M, q81W, 7, q81G)
def q81E := unpackWitnesses q81W [37448, 300104, 529923, 831560, 1093656]
abbrev q81N : List Word := normStock q81M q81W
def q81C : List Bound := [q12F, q20F, q44F, q43F, q19F]
def q81S : DagSample := (0x1068004204160805801108140b0502430190c024060b00864100920104301a20108141a241603058009040209051281442, 22)
def q81L : DagLinkList := dagExtractLinks 0x30c30c30341 0x5833403f302f20231019001f 6 3 12 3 1
def q81D : Forest := fun i => decodeNode 3 15 0x20cc81f902f2046406480f8 i
def q81T := dagTraceTagsBin q81M 22 (dagTagBases q81N 0x3e01f333b8f13b68f480a261fd44 0x3fe7f371bef3f9eefd86a33bfd5f 22) 6 q81D
def q81St := dagTraceBin q81M q81N 6 q81D
def q81Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q81A : DagMovesOK q81M q81G 256 q81Mv := dagMovesOfCheck (by decide +kernel)
def q81NB : Nat → List Bound := dagNodeBounds q81C.toArray 0x34da94b0d03 0xc013212058 7 3 3
def q81Ck := dagCheckNodeV4 q81M q81G q81NB 6 q81St q81Mv q81L q81S q81T
def q81RA (token : Nat) : Bool :=
  let s := rootState q81N 6 token
  !dagAllowedRootBin q81M q81E s.2.1 || dagLocalBin q81M q81G (dagKnownClosesBin q81G q81C) s ||
  dagRefBin q81M 6 q81St q81Mv (fun p tok => dagFindLink (q81L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q81RB0 : treeBlock 0 32 q81RA = true := by decide +kernel
theorem q81R : dagCheckRootsBin q81M q81G (dagKnownClosesBin q81G q81C) q81E (dagRefBin q81M 6 q81St q81Mv (fun p tok => dagFindLink (q81L p) tok) 0) q81N 6 = true := q81RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q81B0 : treeBlock 0 6 q81Ck = true := by decide +kernel
theorem q81Bk : treeBlock 0 6 q81Ck = true := q81B0
theorem q81K : KnownBin q81C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q19Bin) q43Bin) q44Bin) q20Bin) q12Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q81Bin : BinLower q81M q81W q81G 7 := by
  apply lowerDagV4 _ _ _ _ q81A _ _ _ q81K _ (fun _ b hb => dagNodeBounds_mem b hb) q81R q81Bk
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
def q82M : Word := 0x70007000700070007000700070007
abbrev q82G : Word := qGoal &&& q82M
abbrev q82W : List Word := projectDAGStock q82M qBase [0, 1, 4, 5, 6]
def q82F : Bound := (q82M, q82W, 7, q82G)
def q82E := unpackWitnesses q82W [33344, 296000, 565312, 835648, 1105968]
abbrev q82N : List Word := normStock q82M q82W
def q82C : List Bound := [q0F, q3F]
def q82S : DagSample := (0x4222010484022180c44231108442012201080442080448041008448050081400241010884060201804241, 19)
def q82L : DagLinkList := dagExtractLinks 0x9 0x1f 2 1 5 1 1
def q82D : Forest := fun i => decodeNode 1 6 0x3e i
def q82T := dagTraceTagsBin q82M 19 (dagTagBases q82N 0xe3f71c7234347d1ff8ff288 0x5fbf78c123db77d0ffd7f6bd 19) 6 q82D
def q82St := dagTraceBin q82M q82N 6 q82D
def q82Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q82A : DagMovesOK q82M q82G 256 q82Mv := dagMovesOfCheck (by decide +kernel)
def q82NB : Nat → List Bound := dagNodeBounds q82C.toArray 0x2 0x1 4 2 1
def q82Ck := dagCheckNodeV4 q82M q82G q82NB 1 q82St q82Mv q82L q82S q82T
def q82RA (token : Nat) : Bool :=
  let s := rootState q82N 6 token
  !dagAllowedRootBin q82M q82E s.2.1 || dagLocalBin q82M q82G (dagKnownClosesBin q82G q82C) s ||
  dagRefBin q82M 1 q82St q82Mv (fun p tok => dagFindLink (q82L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q82RB0 : treeBlock 0 32 q82RA = true := by decide +kernel
theorem q82R : dagCheckRootsBin q82M q82G (dagKnownClosesBin q82G q82C) q82E (dagRefBin q82M 1 q82St q82Mv (fun p tok => dagFindLink (q82L p) tok) 0) q82N 6 = true := q82RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q82B0 : treeBlock 0 1 q82Ck = true := by decide +kernel
theorem q82Bk : treeBlock 0 1 q82Ck = true := q82B0
theorem q82K : KnownBin q82C := (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q3Bin) q0Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q82Bin : BinLower q82M q82W q82G 7 := by
  apply lowerDagV4 _ _ _ _ q82A _ _ _ q82K _ (fun _ b hb => dagNodeBounds_mem b hb) q82R q82Bk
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
def q83M : Word := 0x3000f0003000f0003000f0003000f
abbrev q83G : Word := qGoal &&& q83M
abbrev q83W : List Word := projectDAGStock q83M qBase [0, 1, 4, 5, 6]
def q83F : Bound := (q83M, q83W, 7, q83G)
def q83E := unpackWitnesses q83W [33344, 296000, 565312, 835648, 1105968]
abbrev q83N : List Word := normStock q83M q83W
def q83C : List Bound := [q0F, q3F]
def q83S : DagSample := (0x1088c06110188c6031180444231108442011201040211201402050011084022201080241010884060201804241, 20)
def q83L : DagLinkList := dagExtractLinks 0x9 0x1f 2 1 5 1 1
def q83D : Forest := fun i => decodeNode 1 6 0x3e i
def q83T := dagTraceTagsBin q83M 20 (dagTagBases q83N 0x3eea08ffa00e84bfb1ff448 0x19beee6eff6008861fbaff5dd 20) 6 q83D
def q83St := dagTraceBin q83M q83N 6 q83D
def q83Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83A : DagMovesOK q83M q83G 256 q83Mv := dagMovesOfCheck (by decide +kernel)
def q83NB : Nat → List Bound := dagNodeBounds q83C.toArray 0x2 0x2 4 2 1
def q83Ck := dagCheckNodeV4 q83M q83G q83NB 1 q83St q83Mv q83L q83S q83T
def q83RA (token : Nat) : Bool :=
  let s := rootState q83N 6 token
  !dagAllowedRootBin q83M q83E s.2.1 || dagLocalBin q83M q83G (dagKnownClosesBin q83G q83C) s ||
  dagRefBin q83M 1 q83St q83Mv (fun p tok => dagFindLink (q83L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83RB0 : treeBlock 0 32 q83RA = true := by decide +kernel
theorem q83R : dagCheckRootsBin q83M q83G (dagKnownClosesBin q83G q83C) q83E (dagRefBin q83M 1 q83St q83Mv (fun p tok => dagFindLink (q83L p) tok) 0) q83N 6 = true := q83RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83B0 : treeBlock 0 1 q83Ck = true := by decide +kernel
theorem q83Bk : treeBlock 0 1 q83Ck = true := q83B0
theorem q83K : KnownBin q83C := (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q3Bin) q0Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83Bin : BinLower q83M q83W q83G 7 := by
  apply lowerDagV4 _ _ _ _ q83A _ _ _ q83K _ (fun _ b hb => dagNodeBounds_mem b hb) q83R q83Bk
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
def q84M : Word := 0x330033000000000030003000000000003300330000000000300030
abbrev q84G : Word := qGoal &&& q84M
abbrev q84W : List Word := projectDAGStock q84M qBase [0, 2, 4, 6, 7]
def q84E := unpackWitnesses q84W [68228, 297024, 600196, 886916, 1146944]
abbrev q84N : List Word := normStock q84M q84W
def q84C : List Bound := [q13F, q30F, q58F, q60F, q24F, q75F]
def q84S : DagSample := (0x2014480c10225080540a14028442031108c00a0540a15029140a410a15080414221480442014108940a2500a850211080c0423110844, 24)
def q84L : DagLinkList := dagExtractLinks 0x51828c1460a3051828c1460a305106881440a10cf0e7813a19d04e827033619b04d826c13609b04d066813409a04b8e50726193049064432209104882441220910470e343162862c18e006f277523815bc2d0764230117c2b83534a9053c69c14b1a5052048e14511ea0c1a5a31a9882805e001 0xa291004302638ac4851489022812145220086c4410d88022b1004302618803c1100382181314301e38601c110088218130426200704400fc8705f8130bf62406a44029c08020a139bc42114e83d28c8629b0108a722608005c0fc058ddb1083e4273748420f58a0d6b1023722825a4408c40a01e012028020176c480ec8901a01703a02446f05c0e58a05bb1212d22405a0480e18901bb108a241886c44e4b48841a90f4320270620420d18a019b110b241c0640388c60b858b120312240500480c00b8178170ae02605c02c2b58841691082c02705604d0a80981481142802114e03d09c03a12b130a602604c02c094038121110222200464380800981090c0226240428300818900f81701e02223b05e0758928a11481421923805e4400a40e00f81001932ec438290864520cd1322102643246c09e8d013919021a1c04206c07e0d00f81901981c0326598868c01381801f02f05e05a0a44ab14894625126c482210620a9148142250264480208440901781102902004a03c0920701200d02301804102c05c0300890a82f014c494250a404a0c90822901043241c0bc8301480701f00c03281589f02313a036213048432150764220e483418c0244320484681010c0501d80803900c06201008c0100980001f 13 5 13 7 3
def q84D : Forest := fun i => decodeNode 7 20 0x6202e0222802626620254271b02e1a0161a42719628180241822417024176281662415621142271421e94628136221301c132241202e1102e10016102210f0270f0268f0260f0228f0210f00e8f0160d00e0d2220c21c0b62409418096240802e07022076248601f0601f8501f050198501f0482f038290322903225032240302f030290302503024830240302303020830170362482419022190201f020190201d8101c8101881011810098100f80 i
def q84T := dagTraceTagsBin q84M 24 (dagTagBases q84N 0x3f09efc9148447371f20c2709cfd89 0xff8fefd20584f377df2dfa7bfefdbc 24) 7 q84D
def q84St := dagTraceBin q84M q84N 7 q84D
def q84Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 7, 5, 6, 4] 0 i.val)
def q84Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 7, 5, 6, 4] 0 i.val)
def q84Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 0, 5, 6, 7] 0 i.val)
def q84Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 0, 5, 6, 7] 0 i.val)
def q84Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 1, 2, 3, 0, 5, 6, 4] 0 i.val)
def q84Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 7, 5, 6, 0] 0 i.val)
def q84Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 7, 5, 6, 0] 0 i.val)
def q84Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 1, 2, 3, 0, 5, 6, 4] 0 i.val)
def q84Mv := dagMoves ([([qS35], q84Mp0, q84Mi0), ([qS9], q84Mp1, q84Mi1), ([qS32, qS35], q84Mp2, q84Mi2), ([qS9, qS35], q84Mp3, q84Mi3)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84A : DagMovesOK q84M q84G 256 q84Mv := dagMovesOfCheck (by decide +kernel)
def q84NB : Nat → List Bound := dagNodeBounds q84C.toArray 0xa4290a4290a2688a2288a2281a02809ca699a261982609826098260966589625896258962589625896258946498ea388e2388c629869fc7c5db729b3689925ed715a5615493b4e1314c11b428f3388d92f09c1f0550b405 0x1944a2110504c22d10cb21a0884032110604428206d10d02d10e045a845688 10 3 3
def q84Ck := dagCheckNodeV4 q84M q84G q84NB 70 q84St q84Mv q84L q84S q84T
def q84RA (token : Nat) : Bool :=
  let s := rootState q84N 7 token
  !dagAllowedRootBin q84M q84E s.2.1 || dagLocalBin q84M q84G (dagKnownClosesBin q84G q84C) s ||
  dagRefBin q84M 70 q84St q84Mv (fun p tok => dagFindLink (q84L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84RB0 : treeBlock 0 32 q84RA = true := by decide +kernel
theorem q84R : dagCheckRootsBin q84M q84G (dagKnownClosesBin q84G q84C) q84E (dagRefBin q84M 70 q84St q84Mv (fun p tok => dagFindLink (q84L p) tok) 0) q84N 7 = true := q84RB0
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
theorem q84B64 : treeBlock 64 6 q84Ck = true := by decide +kernel
theorem q84Bk : treeBlock 0 70 q84Ck = true := (@treeBlock_merge 0 48 22 q84Ck (@treeBlock_merge 0 32 16 q84Ck (@treeBlock_merge 0 16 16 q84Ck q84B0 q84B16) q84B32) (@treeBlock_merge 48 16 6 q84Ck q84B48 q84B64))
theorem q84K : KnownBin q84C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q75Bin) q24Bin) q60Bin) q58Bin) q30Bin) q13Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84Bin : BinLower q84M q84W q84G 8 := by
  apply lowerDagV4 _ _ _ _ q84A _ _ _ q84K _ (fun _ b hb => dagNodeBounds_mem b hb) q84R q84Bk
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
def q85M : Word := 0xf0f0a0a0f0f0a0a
abbrev q85G : Word := qGoal &&& q85M
abbrev q85W : List Word := projectDAGStock q85M qBase [0, 1, 3, 4, 5]
def q85F : Bound := (q85M, q85W, 6, q85G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q85Bin : BinLower q85M q85W q85G 6 := dagShiftLowerBin (width := 256) [qS26, qS2] q77Bin (by decide +kernel)
def q86M : Word := 0x30f030f030f030f
abbrev q86G : Word := qGoal &&& q86M
abbrev q86W : List Word := projectDAGStock q86M qBase [0, 1, 3, 4, 5]
def q86F : Bound := (q86M, q86W, 6, q86G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q86Bin : BinLower q86M q86W q86G 6 := dagShiftLowerBin (width := 256) [qS4, qS1] q76Bin (by decide +kernel)
def q87M : Word := 0xf0f0c0c0f0f0c0c
abbrev q87G : Word := qGoal &&& q87M
abbrev q87W : List Word := projectDAGStock q87M qBase [0, 1, 3, 4, 5]
def q87F : Bound := (q87M, q87W, 6, q87G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q87Bin : BinLower q87M q87W q87G 6 := dagShiftLowerBin (width := 256) [qS0, qS5, qS2, qS1] q77Bin (by decide +kernel)
def q88M : Word := 0xf0f0f0f0c0c0c0c
abbrev q88G : Word := qGoal &&& q88M
abbrev q88W : List Word := projectDAGStock q88M qBase [0, 1, 3, 4, 5]
def q88F : Bound := (q88M, q88W, 6, q88G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q88Bin : BinLower q88M q88W q88G 6 := dagShiftLowerBin (width := 256) [qS0, qS16] q77Bin (by decide +kernel)
def q89M : Word := 0xf0f0f000f0f0f
abbrev q89G : Word := qGoal &&& q89M
abbrev q89W : List Word := projectDAGStock q89M qBase [0, 1, 3, 4, 5]
def q89F : Bound := (q89M, q89W, 6, q89G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q89Bin : BinLower q89M q89W q89G 6 := dagShiftLowerBin (width := 256) [qS9, qS5] q76Bin (by decide +kernel)
def q90M : Word := 0xf0f0f0f0f000f00
abbrev q90G : Word := qGoal &&& q90M
abbrev q90W : List Word := projectDAGStock q90M qBase [0, 1, 3, 4, 5]
def q90F : Bound := (q90M, q90W, 6, q90G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q90Bin : BinLower q90M q90W q90G 6 := dagShiftLowerBin (width := 256) [qS28, qS10] q77Bin (by decide +kernel)
def q91M : Word := 0xf0f0f0f0f0f
abbrev q91G : Word := qGoal &&& q91M
abbrev q91W : List Word := projectDAGStock q91M qBase [0, 1, 3, 4, 5]
def q91F : Bound := (q91M, q91W, 6, q91G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q91Bin : BinLower q91M q91W q91G 6 := dagShiftLowerBin (width := 256) [qS9, qS26, qS2, qS1] q76Bin (by decide +kernel)
def q92M : Word := 0x5050505000000000f0f0f0f
abbrev q92G : Word := qGoal &&& q92M
abbrev q92W : List Word := projectDAGStock q92M qBase [0, 1, 3, 4, 6]
def q92F : Bound := (q92M, q92W, 7, q92G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92Bin : BinLower q92M q92W q92G 7 := dagShiftLowerBin (width := 256) [qS7] q79Bin (by decide +kernel)
def q93M : Word := 0xf000f000000000f0f0f0f
abbrev q93G : Word := qGoal &&& q93M
abbrev q93W : List Word := projectDAGStock q93M qBase [0, 1, 3, 4, 6]
def q93F : Bound := (q93M, q93W, 7, q93G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93Bin : BinLower q93M q93W q93G 7 := dagShiftLowerBin (width := 256) [qS7] q80Bin (by decide +kernel)
def q94M : Word := 0xf000f00000000000f0f0f0f
abbrev q94G : Word := qGoal &&& q94M
abbrev q94W : List Word := projectDAGStock q94M qBase [0, 1, 3, 4, 6]
def q94F : Bound := (q94M, q94W, 7, q94G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94Bin : BinLower q94M q94W q94G 7 := dagShiftLowerBin (width := 256) [qS7] q81Bin (by decide +kernel)
def q95M : Word := 0xf000f000f000f000f000f
abbrev q95G : Word := qGoal &&& q95M
abbrev q95W : List Word := projectDAGStock q95M qBase [0, 1, 4, 5, 6]
def q95F : Bound := (q95M, q95W, 7, q95G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q95Bin : BinLower q95M q95W q95G 7 := dagShiftLowerBin (width := 256) [qS0, qS16, qS7] q80Bin (by decide +kernel)
def q96M : Word := 0x130013001300130013001300130013
abbrev q96G : Word := qGoal &&& q96M
abbrev q96W : List Word := projectDAGStock q96M qBase [0, 2, 4, 5, 6]
def q96F : Bound := (q96M, q96W, 7, q96G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96Bin : BinLower q96M q96W q96G 7 := dagShiftLowerBin (width := 256) [qS9, qS15] q83Bin (by decide +kernel)
def q97M : Word := 0x55000000550055005500550055
abbrev q97G : Word := qGoal &&& q97M
abbrev q97W : List Word := projectDAGStock q97M qBase [1, 2, 4, 5, 6]
def q97F : Bound := (q97M, q97W, 7, q97G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q97Bin : BinLower q97M q97W q97G 7 := dagShiftLowerBin (width := 256) [qS0, qS15, qS2, qS7, qS8] q80Bin (by decide +kernel)
def q98M : Word := 0x5050505050005000505050505000500
abbrev q98G : Word := qGoal &&& q98M
abbrev q98W : List Word := projectDAGStock q98M qBase [1, 3, 4, 5, 6]
def q98F : Bound := (q98M, q98W, 7, q98G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q98Bin : BinLower q98M q98W q98G 7 := dagShiftLowerBin (width := 256) [qS28, qS10, qS27] q78Bin (by decide +kernel)
def q99M : Word := 0x50005000500050505050505050505
abbrev q99G : Word := qGoal &&& q99M
abbrev q99W : List Word := projectDAGStock q99M qBase [1, 3, 4, 5, 6]
def q99F : Bound := (q99M, q99W, 7, q99G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q99Bin : BinLower q99M q99W q99G 7 := dagShiftLowerBin (width := 256) [qS28, qS10, qS27, qS7] q80Bin (by decide +kernel)
def q100M : Word := 0x5000500050005000505050505050505
abbrev q100G : Word := qGoal &&& q100M
abbrev q100W : List Word := projectDAGStock q100M qBase [1, 3, 4, 5, 6]
def q100F : Bound := (q100M, q100W, 7, q100G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q100Bin : BinLower q100M q100W q100G 7 := dagShiftLowerBin (width := 256) [qS28, qS10, qS27, qS7] q81Bin (by decide +kernel)
def q101M : Word := 0x5050f0f00000000000000000000000005050f0f
abbrev q101G : Word := qGoal &&& q101M
abbrev q101W : List Word := projectDAGStock q101M qBase [0, 1, 3, 4, 7]
def q101F : Bound := (q101M, q101W, 7, q101G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q101Bin : BinLower q101M q101W q101G 7 := dagShiftLowerBin (width := 256) [qS4, qS10, qS16, qS1, qS3] q83Bin (by decide +kernel)
def q102M : Word := 0xf000f0000000000000000000000000f0f0f0f
abbrev q102G : Word := qGoal &&& q102M
abbrev q102W : List Word := projectDAGStock q102M qBase [0, 1, 3, 4, 7]
def q102F : Bound := (q102M, q102W, 7, q102G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q102Bin : BinLower q102M q102W q102G 7 := dagShiftLowerBin (width := 256) [qS35, qS3] q80Bin (by decide +kernel)
def q103M : Word := 0x50500000505000000000000000000000f0f00000f0f
abbrev q103G : Word := qGoal &&& q103M
abbrev q103W : List Word := projectDAGStock q103M qBase [0, 1, 3, 5, 7]
def q103F : Bound := (q103M, q103W, 7, q103G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103Bin : BinLower q103M q103W q103G 7 := dagShiftLowerBin (width := 256) [qS4, qS35, qS34, qS3] q80Bin (by decide +kernel)
def q104M : Word := 0x30300000303000000000000000000000f0f00000f0f
abbrev q104G : Word := qGoal &&& q104M
abbrev q104W : List Word := projectDAGStock q104M qBase [0, 1, 3, 5, 7]
def q104F : Bound := (q104M, q104W, 7, q104G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q104Bin : BinLower q104M q104W q104G 7 := dagShiftLowerBin (width := 256) [qS28, qS26, qS16, qS35, qS34, qS3] q80Bin (by decide +kernel)
def q105M : Word := 0xf00000f0f00000000000000000000000f00000f0f
abbrev q105G : Word := qGoal &&& q105M
abbrev q105W : List Word := projectDAGStock q105M qBase [0, 1, 3, 5, 7]
def q105F : Bound := (q105M, q105W, 7, q105G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q105Bin : BinLower q105M q105W q105G 7 := dagShiftLowerBin (width := 256) [qS26, qS2, qS3] q83Bin (by decide +kernel)
def q106M : Word := 0x700070007000700000000000000000007000700070007
abbrev q106G : Word := qGoal &&& q106M
abbrev q106W : List Word := projectDAGStock q106M qBase [0, 1, 4, 5, 7]
def q106F : Bound := (q106M, q106W, 7, q106G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q106Bin : BinLower q106M q106W q106G 7 := dagShiftLowerBin (width := 256) [qS3] q82Bin (by decide +kernel)
def q107M : Word := 0x50005000500050000000000000000000f000f000f000f
abbrev q107G : Word := qGoal &&& q107M
abbrev q107W : List Word := projectDAGStock q107M qBase [0, 1, 4, 5, 7]
def q107F : Bound := (q107M, q107W, 7, q107G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q107Bin : BinLower q107M q107W q107G 7 := dagShiftLowerBin (width := 256) [qS9, qS26, qS2, qS35, qS34, qS3] q80Bin (by decide +kernel)
def q108M : Word := 0xf000f000f00000000000000000000000f000f000f
abbrev q108G : Word := qGoal &&& q108M
abbrev q108W : List Word := projectDAGStock q108M qBase [0, 1, 4, 5, 7]
def q108F : Bound := (q108M, q108W, 7, q108G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q108Bin : BinLower q108M q108W q108G 7 := dagShiftLowerBin (width := 256) [qS28, qS10, qS3] q82Bin (by decide +kernel)
def q109M : Word := 0xf000f0000000000000000000f000f000f000f
abbrev q109G : Word := qGoal &&& q109M
abbrev q109W : List Word := projectDAGStock q109M qBase [0, 1, 4, 5, 7]
def q109F : Bound := (q109M, q109W, 7, q109G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q109Bin : BinLower q109M q109W q109G 7 := dagShiftLowerBin (width := 256) [qS0, qS16, qS35, qS3] q80Bin (by decide +kernel)
def q110M : Word := 0x303030300000000000000000303030303030303
abbrev q110G : Word := qGoal &&& q110M
abbrev q110W : List Word := projectDAGStock q110M qBase [0, 3, 4, 5, 7]
def q110F : Bound := (q110M, q110W, 7, q110G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q110Bin : BinLower q110M q110W q110G 7 := dagShiftLowerBin (width := 256) [qS4, qS10, qS11, qS16, qS35, qS34, qS3] q80Bin (by decide +kernel)
def q111M : Word := 0x5050505050500000000000000000000050505050505
abbrev q111G : Word := qGoal &&& q111M
abbrev q111W : List Word := projectDAGStock q111M qBase [1, 3, 4, 5, 7]
def q111F : Bound := (q111M, q111W, 7, q111G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q111Bin : BinLower q111M q111W q111G 7 := dagShiftLowerBin (width := 256) [qS9, qS26, qS11, qS2, qS1, qS3] q82Bin (by decide +kernel)
def q112M : Word := 0x5050000050500000000000000000505050505050505
abbrev q112G : Word := qGoal &&& q112M
abbrev q112W : List Word := projectDAGStock q112M qBase [1, 3, 4, 5, 7]
def q112F : Bound := (q112M, q112W, 7, q112G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q112Bin : BinLower q112M q112W q112G 7 := dagShiftLowerBin (width := 256) [qS0, qS5, qS6, qS2, qS35, qS34, qS3] q80Bin (by decide +kernel)
def q113M : Word := 0x30300000000000003030000000000000f0f0000000000000f0f
abbrev q113G : Word := qGoal &&& q113M
abbrev q113W : List Word := projectDAGStock q113M qBase [0, 1, 3, 6, 7]
def q113F : Bound := (q113M, q113W, 7, q113G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q113Bin : BinLower q113M q113W q113G 7 := dagShiftLowerBin (width := 256) [qS29, qS5, qS35, qS34] q80Bin (by decide +kernel)
def q114M : Word := 0xf0000000000000f0f000000000000000f0000000000000f0f
abbrev q114G : Word := qGoal &&& q114M
abbrev q114W : List Word := projectDAGStock q114M qBase [0, 1, 3, 6, 7]
def q114F : Bound := (q114M, q114W, 7, q114G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q114Bin : BinLower q114M q114W q114G 7 := dagShiftLowerBin (width := 256) [qS4, qS36, qS2, qS8, qS3] q82Bin (by decide +kernel)
def q115M : Word := 0x5050505000000000505050500000000050005000000000005000500
abbrev q115G : Word := qGoal &&& q115M
abbrev q115W : List Word := projectDAGStock q115M qBase [1, 3, 4, 6, 7]
def q115F : Bound := (q115M, q115W, 8, q115G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q115Bin : BinLower q115M q115W q115G 8 := dagShiftLowerBin (width := 256) [qS0, qS6, qS3] q84Bin (by decide +kernel)
def q116M : Word := 0xf000000000000000f0000000f0000000f0000000f0000000f
abbrev q116G : Word := qGoal &&& q116M
abbrev q116W : List Word := projectDAGStock q116M qBase [0, 1, 5, 6, 7]
def q116F : Bound := (q116M, q116W, 7, q116G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q116Bin : BinLower q116M q116W q116G 7 := dagShiftLowerBin (width := 256) [qS28, qS37, qS35] q82Bin (by decide +kernel)
def q117M : Word := 0xf0f0f0f0f0f0f0f
abbrev q117G : Word := qGoal &&& q117M
abbrev q117W : List Word := projectDAGStock q117M qBase [0, 1, 3, 4, 5]
def q117F : Bound := (q117M, q117W, 7, q117G)
def q117E := unpackWitnesses q117W [25136, 287792, 553008, 811553, 1077272]
abbrev q117N : List Word := normStock q117M q117W
def q117C : List Bound := [q29F, q31F, q14F, q15F, q17F, q18F, q36F, q39F, q35F]
def q117S : DagSample := (0x1088c140b05024060b0c06806090506860380504810090188c6031180442012100880209100a00422008443038108c44211, 22)
def q117L : DagLinkList := dagExtractLinks 0x30c30c30341 0x5c434833342320431013001f 6 3 12 3 1
def q117D : Forest := fun i => decodeNode 3 15 0x310cc1994232086404c80f8 i
def q117T := dagTraceTagsBin q117M 22 (dagTagBases q117N 0x2e1b42559be02f9bf463c1fb349 0x1af7b4895fbe54ffbf6e3edfb95c 22) 6 q117D
def q117St := dagTraceBin q117M q117N 6 q117D
def q117Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q117A : DagMovesOK q117M q117G 256 q117Mv := dagMovesOfCheck (by decide +kernel)
def q117NB : Nat → List Bound := dagNodeBounds q117C.toArray 0x224f2692c92409 0x1407650213768150423 9 4 4
def q117Ck := dagCheckNodeV4 q117M q117G q117NB 6 q117St q117Mv q117L q117S q117T
def q117RA (token : Nat) : Bool :=
  let s := rootState q117N 6 token
  !dagAllowedRootBin q117M q117E s.2.1 || dagLocalBin q117M q117G (dagKnownClosesBin q117G q117C) s ||
  dagRefBin q117M 6 q117St q117Mv (fun p tok => dagFindLink (q117L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q117RB0 : treeBlock 0 32 q117RA = true := by decide +kernel
theorem q117R : dagCheckRootsBin q117M q117G (dagKnownClosesBin q117G q117C) q117E (dagRefBin q117M 6 q117St q117Mv (fun p tok => dagFindLink (q117L p) tok) 0) q117N 6 = true := q117RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q117B0 : treeBlock 0 6 q117Ck = true := by decide +kernel
theorem q117Bk : treeBlock 0 6 q117Ck = true := q117B0
theorem q117K : KnownBin q117C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q35Bin) q39Bin) q36Bin) q18Bin) q17Bin) q15Bin) q14Bin) q31Bin) q29Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q117Bin : BinLower q117M q117W q117G 7 := by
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
def q118M : Word := 0xf000f000f000f000f000f000f000f
abbrev q118G : Word := qGoal &&& q118M
abbrev q118W : List Word := projectDAGStock q118M qBase [0, 1, 4, 5, 6]
def q118E := unpackWitnesses q118W [33344, 296000, 565312, 835648, 1105968]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q118Bin : BinLower q118M q118W q118G 7 := by
  apply essentialLiftBin (witnesses := q118E) (cut := q66M)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesBinOfCheck (old := q66W) (by decide +kernel)
  · exact q66Bin
  · decide +kernel
def q119M : Word := 0xf000f000f000f00000f000f000f000f
abbrev q119G : Word := qGoal &&& q119M
abbrev q119W : List Word := projectDAGStock q119M qBase [0, 1, 3, 4, 5]
def q119F : Bound := (q119M, q119W, 7, q119G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q119Bin : BinLower q119M q119W q119G 7 := dagShiftLowerBin (width := 256) [qS17, qS38] q118Bin (by decide +kernel)
def q120M : Word := 0x5f005f005f005f005f005f005f005f
abbrev q120G : Word := qGoal &&& q120M
abbrev q120W : List Word := projectDAGStock q120M qBase [0, 1, 2, 4, 5, 6]
def q120E := unpackWitnesses q120W [33344, 296000, 559168, 827456, 1097792, 1368112]
abbrev q120N : List Word := normStock q120M q120W
def q120C : List Bound := [q0F, q3F, q49F, q50F, q14F, q95F, q96F, q97F]
def q120S : DagSample := (0xa05828121088c28110305860340304840220188c60310a0d042311084420120110880420190440240211080440310820112010402110814080500a1100241010884060201804241, 32)
def q120L : DagLinkList := dagExtractLinks 0x119 0x184603f 3 1 11 1 1
def q120D : Forest := fun i => decodeNode 2 13 0x211a0fc i
def q120T := dagTraceTagsBin q120M 32 (dagTagBases q120N 0x1478f7f773df8fdf30d887112183fa3fda0fbff1fffc4508 0xf57d77f725dfd7df209881112b9bfb5fdaa7bffafffeedbd 32) 8 q120D
def q120St := dagTraceBin q120M q120N 8 q120D
def q120Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q120A : DagMovesOK q120M q120G 256 q120Mv := dagMovesOfCheck (by decide +kernel)
def q120NB : Nat → List Bound := dagNodeBounds q120C.toArray 0x1e87 0x8d10d1d78 7 3 3
def q120Ck := dagCheckNodeV4 q120M q120G q120NB 2 q120St q120Mv q120L q120S q120T
def q120RA (token : Nat) : Bool :=
  let s := rootState q120N 8 token
  !dagAllowedRootBin q120M q120E s.2.1 || dagLocalBin q120M q120G (dagKnownClosesBin q120G q120C) s ||
  dagRefBin q120M 2 q120St q120Mv (fun p tok => dagFindLink (q120L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q120RB0 : treeBlock 0 64 q120RA = true := by decide +kernel
theorem q120R : dagCheckRootsBin q120M q120G (dagKnownClosesBin q120G q120C) q120E (dagRefBin q120M 2 q120St q120Mv (fun p tok => dagFindLink (q120L p) tok) 0) q120N 8 = true := q120RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q120B0 : treeBlock 0 2 q120Ck = true := by decide +kernel
theorem q120Bk : treeBlock 0 2 q120Ck = true := q120B0
theorem q120K : KnownBin q120C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q97Bin) q96Bin) q95Bin) q14Bin) q50Bin) q49Bin) q3Bin) q0Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q120Bin : BinLower q120M q120W q120G 9 := by
  apply lowerDagV4 _ _ _ _ q120A _ _ _ q120K _ (fun _ b hb => dagNodeBounds_mem b hb) q120R q120Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q120C.all (fun b => q120M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q121M : Word := 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b
abbrev q121G : Word := qGoal &&& q121M
abbrev q121W : List Word := projectDAGStock q121M qBase [0, 1, 3, 4, 5, 6]
def q121F : Bound := (q121M, q121W, 8, q121G)
def q121E := unpackWitnesses q121W [37448, 280097, 553008, 831560, 1101896, 1368112]
abbrev q121N : List Word := normStock q121M q121W
def q121C : List Bound := [q0F, q17F, q51F, q15F, q38F]
def q121S : DagSample := (0x804324024100b0182c06090184c0611241606038180a00623180c46011100a03038108c442111088c06430190410092010402090c1603050008448050081400241040a04060201809028, 33)
def q121L : DagLinkList := dagExtractLinks 0x50a14284982ac601 0x744064407450644250514851305120431031003f 7 3 12 3 1
def q121D : Forest := fun i => decodeNode 4 16 0x450244220512851105110431031103f0 i
def q121T := dagTraceTagsBin q121M 33 (dagTagBases q121N 0x12f7e7ffe038c036f8639f4fb7c323f07ffc22ffe0fdff9489 0x3877f3fffc3bc1b6f9efdf67b7f92ff37ffc88fff67dfff7bc 33) 7 q121D
def q121St := dagTraceBin q121M q121N 7 q121D
def q121Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q121A : DagMovesOK q121M q121G 256 q121Mv := dagMovesOfCheck (by decide +kernel)
def q121NB : Nat → List Bound := dagNodeBounds q121C.toArray 0x8079715b43322204 0x210213448888 8 3 3
def q121Ck := dagCheckNodeV4 q121M q121G q121NB 8 q121St q121Mv q121L q121S q121T
def q121RA (token : Nat) : Bool :=
  let s := rootState q121N 7 token
  !dagAllowedRootBin q121M q121E s.2.1 || dagLocalBin q121M q121G (dagKnownClosesBin q121G q121C) s ||
  dagRefBin q121M 8 q121St q121Mv (fun p tok => dagFindLink (q121L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q121RB0 : treeBlock 0 64 q121RA = true := by decide +kernel
theorem q121R : dagCheckRootsBin q121M q121G (dagKnownClosesBin q121G q121C) q121E (dagRefBin q121M 8 q121St q121Mv (fun p tok => dagFindLink (q121L p) tok) 0) q121N 7 = true := q121RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q121B0 : treeBlock 0 8 q121Ck = true := by decide +kernel
theorem q121Bk : treeBlock 0 8 q121Ck = true := q121B0
theorem q121K : KnownBin q121C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q38Bin) q15Bin) q51Bin) q17Bin) q0Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q121Bin : BinLower q121M q121W q121G 8 := by
  apply lowerDagV4 _ _ _ _ q121A _ _ _ q121K _ (fun _ b hb => dagNodeBounds_mem b hb) q121R q121Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q121C.all (fun b => q121M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q122M : Word := 0x5050f0f05050f0f05050f0f05050f0f
abbrev q122G : Word := qGoal &&& q122M
abbrev q122W : List Word := projectDAGStock q122M qBase [0, 1, 3, 4, 5, 6]
def q122F : Bound := (q122M, q122W, 9, q122G)
def q122E := unpackWitnesses q122W [37448, 300104, 553008, 831560, 1101896, 1368112]
abbrev q122N : List Word := normStock q122M q122W
def q122C : List Bound := [q3F, q40F, q46F, q17F, q79F, q100F, q43F, q99F, q12F, q74F, q51F]
def q122S : DagSample := (0x121808860320184800422412806410190c00502416030580c1406060181c0060b0c06806090506860380504842230502c30091008840280c0e030280188c2012201080209051281442010488050081401009201040241010884060201809028, 43)
def q122L : DagLinkList := dagExtractLinks 0xe0e0e0e0e0e0e0e0e0b3a1a0a01901 0x1b8c0c86c5a302813138b68c533c1f1817ca0b640571829880fc2066003f 8 4 12 4 1
def q122D : Forest := fun i => decodeNode 4 16 0xc60586c5460504c4c5b1c53183e105f105b10571053103f1033103f0 i
def q122T := dagTraceTagsBin q122M 43 (dagTagBases q122N 0xbf28b88fbfdce0c8e7be4f0a8fb78fe06051c241c27fcf583ff87801fffd249 0x3b3f4afb8fbfdc754cf3be9fc2dd97efe260510240427fcf59fffdfddffffdedc 43) 8 q122D
def q122St := dagTraceBin q122M q122N 8 q122D
def q122Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q122A : DagMovesOK q122M q122G 256 q122Mv := dagMovesOfCheck (by decide +kernel)
def q122NB : Nat → List Bound := dagNodeBounds q122C.toArray 0x1e9ba36e6d4982ad3546918e41661ee2582a005 0x12312312361561024014902657435968017204572372830565a6401943a57408 11 4 4
def q122Ck := dagCheckNodeV4 q122M q122G q122NB 14 q122St q122Mv q122L q122S q122T
def q122RA (token : Nat) : Bool :=
  let s := rootState q122N 8 token
  !dagAllowedRootBin q122M q122E s.2.1 || dagLocalBin q122M q122G (dagKnownClosesBin q122G q122C) s ||
  dagRefBin q122M 14 q122St q122Mv (fun p tok => dagFindLink (q122L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q122RB0 : treeBlock 0 64 q122RA = true := by decide +kernel
theorem q122R : dagCheckRootsBin q122M q122G (dagKnownClosesBin q122G q122C) q122E (dagRefBin q122M 14 q122St q122Mv (fun p tok => dagFindLink (q122L p) tok) 0) q122N 8 = true := q122RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q122B0 : treeBlock 0 14 q122Ck = true := by decide +kernel
theorem q122Bk : treeBlock 0 14 q122Ck = true := q122B0
theorem q122K : KnownBin q122C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q51Bin) q74Bin) q12Bin) q99Bin) q43Bin) q100Bin) q79Bin) q17Bin) q46Bin) q40Bin) q3Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q122Bin : BinLower q122M q122W q122G 9 := by
  apply lowerDagV4 _ _ _ _ q122A _ _ _ q122K _ (fun _ b hb => dagNodeBounds_mem b hb) q122R q122Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q122C.all (fun b => q122M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q123M : Word := 0xf000f000f000f0f0f0f0f0f0f0f0f
abbrev q123G : Word := qGoal &&& q123M
abbrev q123W : List Word := projectDAGStock q123M qBase [0, 1, 3, 4, 5, 6]
def q123F : Bound := (q123M, q123W, 9, q123G)
def q123E := unpackWitnesses q123W [33344, 296000, 553008, 827456, 1097792, 1368112]
abbrev q123N : List Word := normStock q123M q123W
def q123C : List Bound := [q0F, q3F, q66F, q87F, q93F, q99F, q117F]
def q123S : DagSample := (0x42230502c14090188c60311804440220c0e0423110844804101108804201904805008140024110180806010904100908044301a0182c2012050686038008441028008244028010881442, 33)
def q123L : DagLinkList := dagExtractLinks 0x9 0x3f 2 1 6 1 1
def q123D : Forest := fun i => decodeNode 1 7 0x7e i
def q123T := dagTraceTagsBin q123M 33 (dagTagBases q123N 0xc6d8bae5bcff87cf23cf90fb23fcfea7ff003ffcc20016dc 0x1bcedbbaf1fd7fd7cf2fef95fb89fd7eefff577ffec2001491 33) 8 q123D
def q123St := dagTraceBin q123M q123N 8 q123D
def q123Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q123A : DagMovesOK q123M q123G 256 q123Mv := dagMovesOfCheck (by decide +kernel)
def q123NB : Nat → List Bound := dagNodeBounds q123C.toArray 0x7 0x163581 6 3 3
def q123Ck := dagCheckNodeV4 q123M q123G q123NB 1 q123St q123Mv q123L q123S q123T
def q123RA (token : Nat) : Bool :=
  let s := rootState q123N 8 token
  !dagAllowedRootBin q123M q123E s.2.1 || dagLocalBin q123M q123G (dagKnownClosesBin q123G q123C) s ||
  dagRefBin q123M 1 q123St q123Mv (fun p tok => dagFindLink (q123L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q123RB0 : treeBlock 0 64 q123RA = true := by decide +kernel
theorem q123R : dagCheckRootsBin q123M q123G (dagKnownClosesBin q123G q123C) q123E (dagRefBin q123M 1 q123St q123Mv (fun p tok => dagFindLink (q123L p) tok) 0) q123N 8 = true := q123RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q123B0 : treeBlock 0 1 q123Ck = true := by decide +kernel
theorem q123Bk : treeBlock 0 1 q123Ck = true := q123B0
theorem q123K : KnownBin q123C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q117Bin) q99Bin) q93Bin) q87Bin) q66Bin) q3Bin) q0Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q123Bin : BinLower q123M q123W q123G 9 := by
  apply lowerDagV4 _ _ _ _ q123A _ _ _ q123K _ (fun _ b hb => dagNodeBounds_mem b hb) q123R q123Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q123C.all (fun b => q123M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q124M : Word := 0xf000f000f000f000f0f0f0f0f0f0f0f
abbrev q124G : Word := qGoal &&& q124M
abbrev q124W : List Word := projectDAGStock q124M qBase [0, 1, 3, 4, 5, 6]
def q124F : Bound := (q124M, q124W, 9, q124G)
def q124E := unpackWitnesses q124W [37448, 300104, 553008, 831560, 1101896, 1355800]
abbrev q124N : List Word := normStock q124M q124W
def q124C : List Bound := [q12F, q16F, q100F, q17F, q87F, q14F, q86F, q94F, q15F, q89F, q117F, q119F]
def q124S : DagSample := (0x61300048603201844020b0112804120086420581088c140b050240623180c46011100883038108c442112412490092412890580c160144a241a0902808044100908048060b0c0680609008446038050681412008240422100a01028108240249, 43)
def q124L : DagLinkList := dagExtractLinks 0x1424c8912243360c0681 0x4910914603a140c4502b13c8c4b1b11c404f080fc003f 7 3 13 4 1
def q124D : Forest := fun i => decodeNode 4 17 0x8853460442821141189e2c4b16238813c407e203f0 i
def q124T := dagTraceTagsBin q124M 43 (dagTagBases q124N 0x19a061f94ee08cb7dbc72f0c791cea87fbf647f3fb8fedffa0ffff7927b00a250 0x19ade7ff4ee34e3ffbeb2fdf797eeadffbf713fffbd7ffff867fffffe7b00b73b 43) 8 q124D
def q124St := dagTraceBin q124M q124N 8 q124D
def q124Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q124A : DagMovesOK q124M q124G 256 q124Mv := dagMovesOfCheck (by decide +kernel)
def q124NB : Nat → List Bound := dagNodeBounds q124C.toArray 0xa026290a1369d55414c421008 0x13212315401273502416023143054805b94627a0 10 4 4
def q124Ck := dagCheckNodeV4 q124M q124G q124NB 10 q124St q124Mv q124L q124S q124T
def q124RA (token : Nat) : Bool :=
  let s := rootState q124N 8 token
  !dagAllowedRootBin q124M q124E s.2.1 || dagLocalBin q124M q124G (dagKnownClosesBin q124G q124C) s ||
  dagRefBin q124M 10 q124St q124Mv (fun p tok => dagFindLink (q124L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q124RB0 : treeBlock 0 64 q124RA = true := by decide +kernel
theorem q124R : dagCheckRootsBin q124M q124G (dagKnownClosesBin q124G q124C) q124E (dagRefBin q124M 10 q124St q124Mv (fun p tok => dagFindLink (q124L p) tok) 0) q124N 8 = true := q124RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q124B0 : treeBlock 0 10 q124Ck = true := by decide +kernel
theorem q124Bk : treeBlock 0 10 q124Ck = true := q124B0
theorem q124K : KnownBin q124C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q119Bin) q117Bin) q89Bin) q15Bin) q94Bin) q86Bin) q14Bin) q87Bin) q17Bin) q100Bin) q16Bin) q12Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q124Bin : BinLower q124M q124W q124G 9 := by
  apply lowerDagV4 _ _ _ _ q124A _ _ _ q124K _ (fun _ b hb => dagNodeBounds_mem b hb) q124R q124Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q124C.all (fun b => q124M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q125M : Word := 0x70707070707070700000000000000000707070707070707
abbrev q125G : Word := qGoal &&& q125M
abbrev q125W : List Word := projectDAGStock q125M qBase [0, 1, 3, 4, 5, 7]
def q125F : Bound := (q125M, q125W, 9, q125G)
def q125E := unpackWitnesses q125W [66176, 328832, 594048, 860288, 1130624, 1400880]
abbrev q125N : List Word := normStock q125M q125W
def q125C : List Bound := [q4F, q5F, q53F, q56F, q57F, q71F, q76F, q110F]
def q125S : DagSample := (0x5024301a0c048141a180e01412100886031100a03038108c442110804900820120810094020402090422100880520802110824100900c22002810108840a0402804281, 30)
def q125L : DagLinkList := dagExtractLinks 0x9 0x3f 2 1 6 1 1
def q125D : Forest := fun i => decodeNode 1 7 0x7e i
def q125T := dagTraceTagsBin q125M 30 (dagTagBases q125N 0x89f1f7de04c7111273e8f7e0a1fe3ff41fffc7ffe5108 0x6bfdf7dc00c11110bbed77e5adff5ff44fffebffedbbd 30) 8 q125D
def q125St := dagTraceBin q125M q125N 8 q125D
def q125Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q125A : DagMovesOK q125M q125G 256 q125Mv := dagMovesOfCheck (by decide +kernel)
def q125NB : Nat → List Bound := dagNodeBounds q125C.toArray 0x8 0x8d63e8 8 4 3
def q125Ck := dagCheckNodeV4 q125M q125G q125NB 1 q125St q125Mv q125L q125S q125T
def q125RA (token : Nat) : Bool :=
  let s := rootState q125N 8 token
  !dagAllowedRootBin q125M q125E s.2.1 || dagLocalBin q125M q125G (dagKnownClosesBin q125G q125C) s ||
  dagRefBin q125M 1 q125St q125Mv (fun p tok => dagFindLink (q125L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q125RB0 : treeBlock 0 64 q125RA = true := by decide +kernel
theorem q125R : dagCheckRootsBin q125M q125G (dagKnownClosesBin q125G q125C) q125E (dagRefBin q125M 1 q125St q125Mv (fun p tok => dagFindLink (q125L p) tok) 0) q125N 8 = true := q125RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q125B0 : treeBlock 0 1 q125Ck = true := by decide +kernel
theorem q125Bk : treeBlock 0 1 q125Ck = true := q125B0
theorem q125K : KnownBin q125C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q110Bin) q76Bin) q71Bin) q57Bin) q56Bin) q53Bin) q5Bin) q4Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q125Bin : BinLower q125M q125W q125G 9 := by
  apply lowerDagV4 _ _ _ _ q125A _ _ _ q125K _ (fun _ b hb => dagNodeBounds_mem b hb) q125R q125Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q125C.all (fun b => q125M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q126M : Word := 0xf000f0f000000000f000f0f000000000f000f0f000000000f000f0f
abbrev q126G : Word := qGoal &&& q126M
abbrev q126W : List Word := projectDAGStock q126M qBase [0, 1, 3, 4, 6, 7]
def q126F : Bound := (q126M, q126W, 9, q126G)
def q126E := unpackWitnesses q126W [66176, 328832, 594048, 831560, 1147008, 1413192]
abbrev q126N : List Word := normStock q126M q126W
def q126C : List Bound := [q4F, q12F, q9F, q72F, q81F, q114F]
def q126S : DagSample := (0x140b0502430190c024060b0c06806090086480412416030580512814420402500812010804824020806810506830980c22002090422100880520802810090480c0403009088, 31)
def q126L : DagLinkList := dagExtractLinks 0x119 0x184203f 3 1 11 1 1
def q126D : Forest := fun i => decodeNode 2 13 0x210a0fc i
def q126T := dagTraceTagsBin q126M 31 (dagTagBases q126N 0x11e7773b9f317dfda9fe7fe0117c0fbfc1bff8fffe8908 0x3d3ff7739af3a7dfcbdff3fe1707c57bfcfbffd7ffedfbd 31) 8 q126D
def q126St := dagTraceBin q126M q126N 8 q126D
def q126Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q126A : DagMovesOK q126M q126G 256 q126Mv := dagMovesOfCheck (by decide +kernel)
def q126NB : Nat → List Bound := dagNodeBounds q126C.toArray 0x1906 0x69518 7 3 3
def q126Ck := dagCheckNodeV4 q126M q126G q126NB 2 q126St q126Mv q126L q126S q126T
def q126RA (token : Nat) : Bool :=
  let s := rootState q126N 8 token
  !dagAllowedRootBin q126M q126E s.2.1 || dagLocalBin q126M q126G (dagKnownClosesBin q126G q126C) s ||
  dagRefBin q126M 2 q126St q126Mv (fun p tok => dagFindLink (q126L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q126RB0 : treeBlock 0 64 q126RA = true := by decide +kernel
theorem q126R : dagCheckRootsBin q126M q126G (dagKnownClosesBin q126G q126C) q126E (dagRefBin q126M 2 q126St q126Mv (fun p tok => dagFindLink (q126L p) tok) 0) q126N 8 = true := q126RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q126B0 : treeBlock 0 2 q126Ck = true := by decide +kernel
theorem q126Bk : treeBlock 0 2 q126Ck = true := q126B0
theorem q126K : KnownBin q126C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q114Bin) q81Bin) q72Bin) q9Bin) q12Bin) q4Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q126Bin : BinLower q126M q126W q126G 9 := by
  apply lowerDagV4 _ _ _ _ q126A _ _ _ q126K _ (fun _ b hb => dagNodeBounds_mem b hb) q126R q126Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q126C.all (fun b => q126M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q127M : Word := 0x30300000303000003030000030300000f0f00000f0f00000f0f00000f0f
abbrev q127G : Word := qGoal &&& q127M
abbrev q127W : List Word := projectDAGStock q127M qBase [0, 1, 3, 5, 6, 7]
def q127F : Bound := (q127M, q127W, 9, q127G)
def q127E := unpackWitnesses q127W [66176, 300104, 594048, 868480, 1147008, 1413192]
abbrev q127N : List Word := normStock q127M q127W
def q127C : List Bound := [q3F, q8F, q9F, q104F, q113F, q4F]
def q127S : DagSample := (0x14880188c0622100a08041051281442101808060240a100814022010881028100a010a0402812030100c024220140b1088c10090182c904a008240422040a00442100888042009040681, 33)
def q127L : DagLinkList := dagExtractLinks 0x10840e1 0x6fa78ba3f 5 2 6 2 1
def q127D : Forest := fun i => decodeNode 3 9 0x7cbc5d3f8 i
def q127T := dagTraceTagsBin q127M 33 (dagTagBases q127N 0x2df79c2f8d74fc85f8e39fbcbf83fcfba5ff003ffccc001b5c 0x27ff9eaf8f36fcadfeefafbfbfb9fd7befff377fffcc001251 33) 8 q127D
def q127St := dagTraceBin q127M q127N 8 q127D
def q127Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q127A : DagMovesOK q127M q127G 256 q127Mv := dagMovesOfCheck (by decide +kernel)
def q127NB : Nat → List Bound := dagNodeBounds q127C.toArray 0xb50d585 0xb1808a318 7 3 3
def q127Ck := dagCheckNodeV4 q127M q127G q127NB 4 q127St q127Mv q127L q127S q127T
def q127RA (token : Nat) : Bool :=
  let s := rootState q127N 8 token
  !dagAllowedRootBin q127M q127E s.2.1 || dagLocalBin q127M q127G (dagKnownClosesBin q127G q127C) s ||
  dagRefBin q127M 4 q127St q127Mv (fun p tok => dagFindLink (q127L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q127RB0 : treeBlock 0 64 q127RA = true := by decide +kernel
theorem q127R : dagCheckRootsBin q127M q127G (dagKnownClosesBin q127G q127C) q127E (dagRefBin q127M 4 q127St q127Mv (fun p tok => dagFindLink (q127L p) tok) 0) q127N 8 = true := q127RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q127B0 : treeBlock 0 4 q127Ck = true := by decide +kernel
theorem q127Bk : treeBlock 0 4 q127Ck = true := q127B0
theorem q127K : KnownBin q127C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q4Bin) q113Bin) q104Bin) q9Bin) q8Bin) q3Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q127Bin : BinLower q127M q127W q127G 9 := by
  apply lowerDagV4 _ _ _ _ q127A _ _ _ q127K _ (fun _ b hb => dagNodeBounds_mem b hb) q127R q127Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q127C.all (fun b => q127M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q128M : Word := 0xf0f0000000000000f0f00000f0f00000f0f00000f0f00000f0f
abbrev q128G : Word := qGoal &&& q128M
abbrev q128W : List Word := projectDAGStock q128M qBase [0, 1, 3, 5, 6, 7]
def q128F : Bound := (q128M, q128W, 9, q128G)
def q128E := unpackWitnesses q128W [66176, 328832, 594048, 839752, 1147008, 1413192]
abbrev q128N : List Word := normStock q128M q128W
def q128C : List Bound := [q4F, q3F, q19F, q47F, q52F, q55F, q59F, q35F, q114F, q116F]
def q128S : DagSample := (0x240a090c81088c140b05024060b24128060920104144a05109008101209008201a04108840220148200a0480c04030090880188c1009100888042100a01028008244060010888060009044281, 34)
def q128L : DagLinkList := dagExtractLinks 0x8888817269616052422b0c01 0x1442c510c12031520c12c40410c4e01e43100c42c3a0c4c4222808c90531a0c4442308078003f 8 3 13 4 1
def q128D : Forest := fun i => decodeNode 4 17 0x20c1d880cc403418910888046505314188908c403c203f0 i
def q128T := dagTraceTagsBin q128M 34 (dagTagBases q128N 0xc26ddcf73264ef4f720be7ac7ef47f9ee9bfe003ffa80000adc 0xdafdddf738a56f7f7259ebaefcf5ffaefbffeb77ffc80000291 34) 8 q128D
def q128St := dagTraceBin q128M q128N 8 q128D
def q128Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q128A : DagMovesOK q128M q128G 256 q128Mv := dagMovesOfCheck (by decide +kernel)
def q128NB : Nat → List Bound := dagNodeBounds q128C.toArray 0xf8f1dbc3ab9a8a65523406 0x501601210701065310104201439801 8 3 4
def q128Ck := dagCheckNodeV4 q128M q128G q128NB 11 q128St q128Mv q128L q128S q128T
def q128RA (token : Nat) : Bool :=
  let s := rootState q128N 8 token
  !dagAllowedRootBin q128M q128E s.2.1 || dagLocalBin q128M q128G (dagKnownClosesBin q128G q128C) s ||
  dagRefBin q128M 11 q128St q128Mv (fun p tok => dagFindLink (q128L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q128RB0 : treeBlock 0 64 q128RA = true := by decide +kernel
theorem q128R : dagCheckRootsBin q128M q128G (dagKnownClosesBin q128G q128C) q128E (dagRefBin q128M 11 q128St q128Mv (fun p tok => dagFindLink (q128L p) tok) 0) q128N 8 = true := q128RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q128B0 : treeBlock 0 11 q128Ck = true := by decide +kernel
theorem q128Bk : treeBlock 0 11 q128Ck = true := q128B0
theorem q128K : KnownBin q128C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q116Bin) q114Bin) q35Bin) q59Bin) q55Bin) q52Bin) q47Bin) q19Bin) q3Bin) q4Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q128Bin : BinLower q128M q128W q128G 9 := by
  apply lowerDagV4 _ _ _ _ q128A _ _ _ q128K _ (fun _ b hb => dagNodeBounds_mem b hb) q128R q128Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q128C.all (fun b => q128M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q129M : Word := 0x7000700070007000700070007000700070007000700070007000700070007
abbrev q129G : Word := qGoal &&& q129M
abbrev q129W : List Word := projectDAGStock q129M qBase [0, 1, 4, 5, 6, 7]
def q129F : Bound := (q129M, q129W, 10, q129G)
def q129E := unpackWitnesses q129W [66176, 328832, 598144, 868480, 1147008, 1409088]
abbrev q129N : List Word := normStock q129M q129W
def q129C : List Bound := [q61F, q64F, q82F, q5F, q106F]
def q129S : DagSample := (0x108880412100886031108c442112010804422010480500814040602018042410804900820120820114020402114024020900108840a040280428100a0402414030080c0, 30)
def q129L : DagLinkList := dagExtractLinks 0x119 0x533f 3 1 6 1 1
def q129D : Forest := fun i => decodeNode 2 8 0x4dfc i
def q129T := dagTraceTagsBin q129M 30 (dagTagBases q129N 0x1cfc7dfc7211c1ca39da3fd1f9ff1ffc03ffe3fff9484 0xbeff7dfe301041cefddbbfd0faffaffd37fffbfffb5dd 30) 9 q129D
def q129St := dagTraceBin q129M q129N 9 q129D
def q129Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q129A : DagMovesOK q129M q129G 256 q129Mv := dagMovesOfCheck (by decide +kernel)
def q129NB : Nat → List Bound := dagNodeBounds q129C.toArray 0x1204 0x681881 7 3 3
def q129Ck := dagCheckNodeV4 q129M q129G q129NB 2 q129St q129Mv q129L q129S q129T
def q129RA (token : Nat) : Bool :=
  let s := rootState q129N 9 token
  !dagAllowedRootBin q129M q129E s.2.1 || dagLocalBin q129M q129G (dagKnownClosesBin q129G q129C) s ||
  dagRefBin q129M 2 q129St q129Mv (fun p tok => dagFindLink (q129L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q129RB0 : treeBlock 0 64 q129RA = true := by decide +kernel
theorem q129R : dagCheckRootsBin q129M q129G (dagKnownClosesBin q129G q129C) q129E (dagRefBin q129M 2 q129St q129Mv (fun p tok => dagFindLink (q129L p) tok) 0) q129N 9 = true := q129RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q129B0 : treeBlock 0 2 q129Ck = true := by decide +kernel
theorem q129Bk : treeBlock 0 2 q129Ck = true := q129B0
theorem q129K : KnownBin q129C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q106Bin) q5Bin) q82Bin) q64Bin) q61Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q129Bin : BinLower q129M q129W q129G 10 := by
  apply lowerDagV4 _ _ _ _ q129A _ _ _ q129K _ (fun _ b hb => dagNodeBounds_mem b hb) q129R q129Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q129C.all (fun b => q129M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q130M : Word := 0x30303030f0f0f0f030303030f0f0f0f
abbrev q130G : Word := qGoal &&& q130M
abbrev q130W : List Word := projectDAGStock q130M qBase [0, 1, 3, 4, 5, 6]
def q130F : Bound := (q130M, q130W, 9, q130G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q130Bin : BinLower q130M q130W q130G 9 := dagShiftLowerBin (width := 256) [qS28, qS10] q122Bin (by decide +kernel)
def q131M : Word := 0xf0f0f0f00000f0f0f0f0f0f00000f0f
abbrev q131G : Word := qGoal &&& q131M
abbrev q131W : List Word := projectDAGStock q131M qBase [0, 1, 3, 4, 5, 6]
def q131F : Bound := (q131M, q131W, 8, q131G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q131Bin : BinLower q131M q131W q131G 8 := dagShiftLowerBin (width := 256) [qS28, qS10] q121Bin (by decide +kernel)
def q132M : Word := 0x50f050f050f050f0000000000000000050f050f050f050f
abbrev q132G : Word := qGoal &&& q132M
abbrev q132W : List Word := projectDAGStock q132M qBase [0, 1, 3, 4, 5, 7]
def q132F : Bound := (q132M, q132W, 9, q132G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q132Bin : BinLower q132M q132W q132G 9 := dagShiftLowerBin (width := 256) [qS6, qS3] q120Bin (by decide +kernel)
def q133M : Word := 0x5050f0f05050f0f000000000000000005050f0f05050f0f
abbrev q133G : Word := qGoal &&& q133M
abbrev q133W : List Word := projectDAGStock q133M qBase [0, 1, 3, 4, 5, 7]
def q133F : Bound := (q133M, q133W, 9, q133G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q133Bin : BinLower q133M q133W q133G 9 := dagShiftLowerBin (width := 256) [qS26, qS11, qS2, qS3] q120Bin (by decide +kernel)
def q134M : Word := 0x50505050f0f0f0f0000000000000000050505050f0f0f0f
abbrev q134G : Word := qGoal &&& q134M
abbrev q134W : List Word := projectDAGStock q134M qBase [0, 1, 3, 4, 5, 7]
def q134F : Bound := (q134M, q134W, 9, q134G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q134Bin : BinLower q134M q134W q134G 9 := dagShiftLowerBin (width := 256) [qS26, qS2] q125Bin (by decide +kernel)
def q135M : Word := 0x50505050505050500000000000000000f0f0f0f0f0f0f0f
abbrev q135G : Word := qGoal &&& q135M
abbrev q135W : List Word := projectDAGStock q135M qBase [0, 1, 3, 4, 5, 7]
def q135F : Bound := (q135M, q135W, 9, q135G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q135Bin : BinLower q135M q135W q135G 9 := dagShiftLowerBin (width := 256) [qS4, qS1, qS3] q123Bin (by decide +kernel)
def q136M : Word := 0x30f030f030f030f0000000000000000030f030f030f030f
abbrev q136G : Word := qGoal &&& q136M
abbrev q136W : List Word := projectDAGStock q136M qBase [0, 1, 3, 4, 5, 7]
def q136F : Bound := (q136M, q136W, 9, q136G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q136Bin : BinLower q136M q136W q136G 9 := dagShiftLowerBin (width := 256) [qS4, qS1] q125Bin (by decide +kernel)
def q137M : Word := 0x3030f0f03030f0f000000000000000003030f0f03030f0f
abbrev q137G : Word := qGoal &&& q137M
abbrev q137W : List Word := projectDAGStock q137M qBase [0, 1, 3, 4, 5, 7]
def q137F : Bound := (q137M, q137W, 9, q137G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q137Bin : BinLower q137M q137W q137G 9 := dagShiftLowerBin (width := 256) [qS9, qS5, qS6, qS3] q120Bin (by decide +kernel)
def q138M : Word := 0x30303030f0f0f0f0000000000000000030303030f0f0f0f
abbrev q138G : Word := qGoal &&& q138M
abbrev q138W : List Word := projectDAGStock q138M qBase [0, 1, 3, 4, 5, 7]
def q138F : Bound := (q138M, q138W, 9, q138G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q138Bin : BinLower q138M q138W q138G 9 := dagShiftLowerBin (width := 256) [qS0, qS27, qS16, qS3] q120Bin (by decide +kernel)
def q139M : Word := 0x30303030303030300000000000000000f0f0f0f0f0f0f0f
abbrev q139G : Word := qGoal &&& q139M
abbrev q139W : List Word := projectDAGStock q139M qBase [0, 1, 3, 4, 5, 7]
def q139F : Bound := (q139M, q139W, 9, q139G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q139Bin : BinLower q139M q139W q139G 9 := dagShiftLowerBin (width := 256) [qS28, qS26, qS16, qS1, qS3] q123Bin (by decide +kernel)
def q140M : Word := 0xf0f0f000f0f0f0000000000000000000f0f0f000f0f0f
abbrev q140G : Word := qGoal &&& q140M
abbrev q140W : List Word := projectDAGStock q140M qBase [0, 1, 3, 4, 5, 7]
def q140F : Bound := (q140M, q140W, 9, q140G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q140Bin : BinLower q140M q140W q140G 9 := dagShiftLowerBin (width := 256) [qS9, qS5] q125Bin (by decide +kernel)
def q141M : Word := 0xf000f0f0f0f0f0000000000000000000f000f0f0f0f0f
abbrev q141G : Word := qGoal &&& q141M
abbrev q141W : List Word := projectDAGStock q141M qBase [0, 1, 3, 4, 5, 7]
def q141F : Bound := (q141M, q141W, 9, q141G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q141Bin : BinLower q141M q141W q141G 9 := dagShiftLowerBin (width := 256) [qS4, qS10, qS27, qS16, qS1, qS3] q120Bin (by decide +kernel)
def q142M : Word := 0xf000f000f000f00000000000000000f0f0f0f0f0f0f0f
abbrev q142G : Word := qGoal &&& q142M
abbrev q142W : List Word := projectDAGStock q142M qBase [0, 1, 3, 4, 5, 7]
def q142F : Bound := (q142M, q142W, 9, q142G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142Bin : BinLower q142M q142W q142G 9 := dagShiftLowerBin (width := 256) [qS3] q123Bin (by decide +kernel)
def q143M : Word := 0xf0f0f0f0f0f000000000000000000000f0f0f0f0f0f
abbrev q143G : Word := qGoal &&& q143M
abbrev q143W : List Word := projectDAGStock q143M qBase [0, 1, 3, 4, 5, 7]
def q143F : Bound := (q143M, q143W, 9, q143G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q143Bin : BinLower q143M q143W q143G 9 := dagShiftLowerBin (width := 256) [qS9, qS26, qS2, qS1] q125Bin (by decide +kernel)
def q144M : Word := 0xf0f00000f0f00000000000000000f0f0f0f0f0f0f0f
abbrev q144G : Word := qGoal &&& q144M
abbrev q144W : List Word := projectDAGStock q144M qBase [0, 1, 3, 4, 5, 7]
def q144F : Bound := (q144M, q144W, 9, q144G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q144Bin : BinLower q144M q144W q144G 9 := dagShiftLowerBin (width := 256) [qS26, qS2, qS3] q123Bin (by decide +kernel)
def q145M : Word := 0xf0f0f0f00000000000000000f0f0f0f0f0f0f0f
abbrev q145G : Word := qGoal &&& q145M
abbrev q145W : List Word := projectDAGStock q145M qBase [0, 1, 3, 4, 5, 7]
def q145F : Bound := (q145M, q145W, 9, q145G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q145Bin : BinLower q145M q145W q145G 9 := dagShiftLowerBin (width := 256) [qS0, qS16, qS3] q123Bin (by decide +kernel)
def q146M : Word := 0xf000f00000000000f0f0f0f000000000f000f00000000000f0f0f0f
abbrev q146G : Word := qGoal &&& q146M
abbrev q146W : List Word := projectDAGStock q146M qBase [0, 1, 3, 4, 6, 7]
def q146F : Bound := (q146M, q146W, 9, q146G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q146Bin : BinLower q146M q146W q146G 9 := dagShiftLowerBin (width := 256) [qS7] q126Bin (by decide +kernel)
def q147M : Word := 0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f
abbrev q147G : Word := qGoal &&& q147M
abbrev q147W : List Word := projectDAGStock q147M qBase [0, 1, 3, 5, 6, 7]
def q147F : Bound := (q147M, q147W, 9, q147G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q147Bin : BinLower q147M q147W q147G 9 := dagShiftLowerBin (width := 256) [qS4, qS8] q128Bin (by decide +kernel)
def q148M : Word := 0x30300000303000003030000030303030303030303030303030303030303
abbrev q148G : Word := qGoal &&& q148M
abbrev q148W : List Word := projectDAGStock q148M qBase [0, 3, 4, 5, 6, 7]
def q148F : Bound := (q148M, q148W, 9, q148G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q148Bin : BinLower q148M q148W q148G 9 := dagShiftLowerBin (width := 256) [qS28, qS10, qS11] q127Bin (by decide +kernel)
def q149M : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
abbrev q149G : Word := qGoal &&& q149M
abbrev q149W : List Word := projectDAGStock q149M qBase [0, 1, 3, 4, 5, 6]
def q149F : Bound := (q149M, q149W, 10, q149G)
def q149E := unpackWitnesses q149W [37448, 300104, 553008, 831560, 1101896, 1368112]
abbrev q149N : List Word := normStock q149M q149W
def q149C : List Bound := [q3F, q0F, q12F, q117F, q49F, q19F, q85F, q15F, q35F, q47F, q87F, q79F, q31F, q51F, q43F, q98F, q17F, q94F, q131F, q65F, q88F, q92F, q121F, q130F, q122F, q123F, q124F, q38F, q66F, q78F, q81F, q83F]
def q149S : DagSample := (0x42220c048300918088302801888142808044904a019040643040a000120184c061101048603218048142a0014090580c16030501818090681098460701088c140b05024060b0c0680609050686038050480623180c460111008840280c0e04231108441009201042012201080209051281442008448050081400241010884060201809028, 59)
def q149L : DagLinkList := dagExtractLinks 0xc40c40c40c21c01be1be0be0be0be0be0be0be0be0bc1ba1b24b20aa4a81a80a429c49c09c09a19a09819809809619609229208e28e08c18828618418408217c36e76c15e75a23cf3a1289223030001 0x6686066c6067460e346264862dd870e4c7c5c8406483860c60dac585e8705a46c62049614625c8625f4615cc5256031580195b462588625206c56c405407c56c625005e5446152c51504214e46e4c03e4c462c1462a80514a029bf463bd462c886e464633e4333c43148429aa053bb46146c533a83298061a6053260331802144c63388324346340c5e3ec533cc523a86238852364633445e324532c039240332203116021300192e0132c8312b05328c5e268632483322831204521e06e1c05e1a02e18862168321403e890538ec438a8539284f1284b108430e8330c4530a44308423820538604b840430602b04023020130003f 12 5 13 6 1
def q149D : Forest := fun i => decodeNode 6 19 0xa305e838900930d189fa30bcc527a8c4da189963124461418a279084f2371c4622c052510a496298ec631a8c62b17856298ac52150c42a14852318a45e148a62806450098a831120a61b1783431868330d0621914830370605e0c05c1a18824190403e090960a10c141982453048860908c10158202304026080fc0 i
def q149T := dagTraceTagsBin q149M 59 (dagTagBases q149N 0x37a67fe85c70db795a90ff2537e4f7d56fd3701f373fd7de043bd131bc7d87bd783f487ff87f8ff00ffffd489 0x1ee67feb5df3db7fccc6ff893ffcf7956fd172afb79fd0dfe71bdb37bf7dbffcfa3f613ffdffbffbbffffd7bc 59) 9 q149D
def q149St := dagTraceBin q149M q149N 9 q149D
def q149Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 4, 2, 3, 1, 0, 6, 7] 0 i.val)
def q149Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 4, 2, 3, 1, 0, 6, 7] 0 i.val)
def q149Mv := dagMoves ([([qS28, qS10], q149Mp0, q149Mi0)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q149A : DagMovesOK q149M q149G 256 q149Mv := dagMovesOfCheck (by decide +kernel)
def q149NB : Nat → List Bound := dagNodeBounds q149C.toArray 0xd72d61d60d42d13cf2ce1ce0cc2cb1ca1c91c81c71c52c32be5bc2b75b25ae4ab3a47a139e39959639158e38958728437d77a37196d46a36826355e55775344c746642437b34328c20813d0c700c 0x5080a2280200812048580038ec3bd870890133505144a4005870040161105484021202500b600a9cc384c3010a171d0c194020d1b021de65a4432c1261390a02c6a0b9a06c1a8140043acc320a3530163224953eac96a80114ac00a86100aeba3cc4e0c0112e81518998a5cb18402906e854c60c49e9508c824da3044c058ea4966f8b7bba1fdf3 12 4 5
def q149Ck := dagCheckNodeV4 q149M q149G q149NB 52 q149St q149Mv q149L q149S q149T
def q149RA (token : Nat) : Bool :=
  let s := rootState q149N 9 token
  !dagAllowedRootBin q149M q149E s.2.1 || dagLocalBin q149M q149G (dagKnownClosesBin q149G q149C) s ||
  dagRefBin q149M 52 q149St q149Mv (fun p tok => dagFindLink (q149L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q149RB0 : treeBlock 0 64 q149RA = true := by decide +kernel
theorem q149R : dagCheckRootsBin q149M q149G (dagKnownClosesBin q149G q149C) q149E (dagRefBin q149M 52 q149St q149Mv (fun p tok => dagFindLink (q149L p) tok) 0) q149N 9 = true := q149RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q149B0 : treeBlock 0 16 q149Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q149B16 : treeBlock 16 16 q149Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q149B32 : treeBlock 32 16 q149Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q149B48 : treeBlock 48 4 q149Ck = true := by decide +kernel
theorem q149Bk : treeBlock 0 52 q149Ck = true := (@treeBlock_merge 0 32 20 q149Ck (@treeBlock_merge 0 16 16 q149Ck q149B0 q149B16) (@treeBlock_merge 32 16 4 q149Ck q149B32 q149B48))
theorem q149K : KnownBin q149C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q83Bin) q81Bin) q78Bin) q66Bin) q38Bin) q124Bin) q123Bin) q122Bin) q130Bin) q121Bin) q92Bin) q88Bin) q65Bin) q131Bin) q94Bin) q17Bin) q98Bin) q43Bin) q51Bin) q31Bin) q79Bin) q87Bin) q47Bin) q35Bin) q15Bin) q85Bin) q19Bin) q49Bin) q117Bin) q12Bin) q0Bin) q3Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q149Bin : BinLower q149M q149W q149G 10 := by
  apply lowerDagV4 _ _ _ _ q149A _ _ _ q149K _ (fun _ b hb => dagNodeBounds_mem b hb) q149R q149Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q149C.all (fun b => q149M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q150M : Word := 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f
abbrev q150G : Word := qGoal &&& q150M
abbrev q150W : List Word := projectDAGStock q150M qBase [0, 1, 3, 4, 5, 7]
def q150F : Bound := (q150M, q150W, 11, q150G)
def q150E := unpackWitnesses q150W [66176, 328832, 594048, 860288, 1130624, 1400880]
abbrev q150N : List Word := normStock q150M q150W
def q150C : List Bound := [q4F, q56F, q6F, q53F, q7F, q90F, q5F, q117F, q52F, q29F, q54F, q57F, q85F, q36F, q69F, q39F, q68F, q15F, q67F, q87F, q8F, q14F, q71F, q70F, q102F, q109F, q17F, q77F, q101F, q38F, q18F, q31F, q103F, q35F, q21F, q34F, q41F, q25F, q37F, q40F, q88F, q91F, q22F, q107F, q108F, q111F, q112F, q132F, q140F, q105F, q110F, q125F, q133F, q134F, q135F, q136F, q137F, q138F, q139F, q141F, q142F, q143F, q144F, q145F]
def q150S : DagSample := (0x18a006821022002280008814220c04802a1402442032108a00612402a0403140284602810a8006830c2400492042600090040e000090c0442031018881428080e03028082c000110c06430090004806130184404120086500b0102c060a018240148a180c83098000a04229050a84209040a002310804400a010a8460b01088c140b05024060b0c0680609050686038050480623180c460111008840280c0e0423110844100940204201201209008201a0402090422100880520802110824100900c22002810108840a0402804281, 92)
def q150L : DagLinkList := dagExtractLinks 0xf900f900f900f900f900f843f840f7c2f7c0f7c0f7c0f7c0f781f741f740f740f740f740f701f6c1f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f6c0f681f680f680f680f680f680f680f680f680f680f680f680f680f680f680f680f680f680f680f680f680f680f641f640f601f5c1f5c0f5c0f5c0f5c0f5c0f5c0f5c0f5c0f5c0f5c0f5c0f5c0f5c0f581f580f580f580f541f540f540f540f4c2f481f480f306f186f141f140f101f0c1efc4ee85ee02ed82ed02ec43ec01eb04eac1eac0eac0ea81ea41e9c2e9c0e9c0e9c0e9c0e9c0e9c0e9c0e885e802e7c1e742e683e5c3e542e483e402e400e3c1e3c0e381e284e1c3e181e180e141e101e0c1e0c0e042e001e000df82df02df00de82de80de41de40de40dd83dd80dd80dd02dd00dd00dc82dc02dc00db82db41db01da82da02d9c1d981d980d980d980d980d980d941d901d882d841d801d800d800d800d800d800d800d7c1d781d702d643d5c2d581d502d500d4c1d481d441d401d3c1d303d300d300d300d2c1d2c0d242d240d240d201d1c1d1c0d181d180d180d141d140d101d082d080cf06cf00cec1cec0cd46cd40cd40cd01cc82cc41cb05cac1ca81ca80ca41ca40ca01c982c941c940c883c841c783c702c700c682c602c5c1c5c0c503c500c4c1c4c0c3c4c342c2c2c281c145c083c080c041c001c000bfc1bf81bf80bf80bf80bf41bf01bf00bdc5bd81bd80bd41bc44bc40bc40bc40bbc2bb81bb80bb80bb41bb40bb40bb40bb40bb40bac2b946b805b800b686b584b406b304b300b243b144b083afc3aec4ad07abc5a90ba58ea445a305a2049a209847964895c293c89342910990c18f858e458b8b8a4588488705848a820a81047f477ec27c4a7ac679857845735473407205720070c570c070036f046c4b688f66c7660364c55f175d475c835b455948578755c74da14c844b064a43488743d341c8418140843c513b443a8336cf301b2ccd1ff41ad4174e0baf006d0001 0xbb51816eb0606baa141aea8522ba00e42eb0600bad1802e8c500ba4181ae606c0b991802e68400b9b1b06db4603b941412844310b900c62900616b8e1c26d50700b8b140ed4c406b4a1802d24504b8d184adf0600b8c148ed4c526b521482c60198a68185edd4620b831402dec506b4a1896860514a180c42e10620b7c141ad48622a00104ec80394a300c42dc0292a501042da0292a580c528a0210b741482dac524a210c56d6c604b651b96d6c625a381052780210b6518927c0212a60104a9204149e80c4ad50600b5b1602d48702b411f02d046c0b551842d30520b451892cc47c0a791302ca45c0b39130ea24340b331402ca8583a8a1212c8c500b221c02c90610b1b10a27e4614b101f024604c0b13141ac14610b091902bc45c0ad90f0a740500ae91702b443c29d81402c2c510ac91302c04640afa1f1aa647c0a810f1aa446e6a7b1f029ec4c0af21742b88490af41802bb0580ae41482b6c6c0acb1402ae86c0adb1442b4c490acc1482b0c6e0ac20c82a24610abb1442acc490aab1782a88740a991302a40180a8b1f029e8400a811b829e862899818428a8306a6d185a7645e0a2310029c8520a131002824206a1a1c02808406a321c029a868098013029485c0978171a8e8700a4a17029884c29a914027ec40094a1702968310a5314029706e0a5318826443109c1100292c5c0a431302928410a420f1a7a8700a4310827ac4c69181f024604c0a331e0286c600a3b16027886c69681b1a4a05c0a0314028d4610a2b17a26446169d117828843969701782874620a110e428203409b914028106209f21b827244109b110027e43909f20c827a84c09e518826a45009d11c027646809d21b427305009a212026284009c20f826ec4109b310026a84129a214025805c09a210826644e29a4140268c40099a0c126507c898a1c125647c0993141262862098a108e4444e69101b8a63050098b10026084009711c025ec5009831b825ec62096918825803909580c425c86d096a10424a8310963140256c5009521c0254c7c094b17024e470094a10424c46209410d824842109080a424a462091a10024e86d093213824a8420910184248c4e091a188244870090b139e3105115f010de3546278c418821442215e814495c031461808d62505208110c45d605f2558105184031588414863ec53084a0c857845346090cc24003e185c18023e0592550104d5a031787e1c9e0ac72687a1c9a0a4722548144d520412540104d7e03308f00a4150011453810414203108e00a620246145180841c801f050004c974041452808413e01308e80cd14802104f004ce2cc4208b218913a03104e8084e2ec4268aa18c23884325c910c1c642e08d810c0a802e888a1c023484808c912423044804b80855f3062487b188a1ac50886a1c021e86208411b820a46207d910512c03104b00841e601918a61c95f307218631b0a26c5037c31002288720872180218858183a1211f247208391b09f045054c014513003108b51ba1ca06f851018c22e059448008520284c08b20f214c07104d80c422a02984781c511e04107080f4134031689d186223069886c184229053488b17921ac52089b109a0685e67f214d9f085247fa0cd1fe46308191381fc44307c11091fe42387101be18c06984e018e11c061774017c9d004f47100fd18c03944e00cd11c03167b00bd9e4029678808c1ec01f07900641e2013786518822506e088a0ca1ce06f85b018c220049449008421f0630874145216c6a086b1099f086285a818c96e04344880c420484c44a8104219052085b14821485e176017c95804144a00c421202907a807d12604104c80c520f46248341b8210c63083b14420cc4985a018c9680334450084114011082c18c208c6e08191889640434468084112011081113020243c259814511804108000641ff05207f31c81fa87207e11f81f64722640164962051445810411003107800841f401907cd18c9f105207c21889ee46e07b91791eb07a47b41481ecc7207ab1691e847e07a117819444c46510f01e706347931081e4862858118c960443478c1481e2c7247821c81e085247781f81de05e47701340ba04c07700f50ba03c67461c99d947a07631b41d0c5166c91f99c046c07011701b243e743018090c050673e1c59b047c06b91381da43407641841d705966d11f81d445406f11381ac43c24381081d244406a90f01d1462073c1f81ca84907121059b647e06e91701a844e06991301cc43e24281401cb052666a1f819684c07211f80a842407180601c5052070b1c999887e065213013a83c07041481bec5e06f217c1ba84106e20e41b746306d41ac1b305306c31b81aec6b06b31781aac4e06a310c1a6c4206921b81a286b068217819e84e067210c19a46b066118c19643906510c40a8429064908c18c84006420c9100441062813018e03e063310a10246343f90c598806e04e807818ac42062118a0fa06364ea18813a83282a01b90a803e65b61c4186c6e655218812a84204a210018483883c91c590e46e06090e58ea06e06000d196b87105ac14994e87e649a1c995a86e654a18815a85e054a14814e84e049a10817e83963481f98e806e03a01780d204e05f51f992e87205ea16012483005e11650f443105d815196f87264b21c812284005d212012083005c91250f843105c011016f47205b41f816b07205a31f9930872056217014c84e051212411e84204e210411c840059a0f8164839058a0c8908451241114010244943d910416043903981700d004e05780f80c803c05731b815a863056210415683963d118c0f242363001b8142c4a04cb1080bc04e05531bc152c6305420f810644062f81b814ec63053310c14a86e05221b014684e04ea0f98f846363181b814505264db1c8142c5205021f813e85e04f217013a83c04e4148136c7a04d31c8132c5203c11058c407e02e813013146304bc1ac12d06304ab1ac128c6a049b18c124c5e048b148120c4e047b10c11cc42046a1b811886b045a18c11485e044a13811084364011ad8f6463643117810a44e042110c10444203f90e50f043303b90c58d806f63081b98ae06763901780d603f03500f40ac035043a1bc10c46204290898b606e2424144108c4203f21280ec84222d11380b404e241310410684004120c810305204031c80fec4003f21480fa45e03801780b204c43cc1f90f506e43e41790f705203e31f80f6c7203d31b80f2c5e43c31080f0c4103bb1010ec87203b21490de47e33891b8cb845e62e01f98e206e03781780ea86f03a218c0e684103220c40e4462038818c0e002b037808c0dc03e036b1f80d8872035a1080d4840034b18c0d0c43033a1bc0cc84f032a1380c884203191b80c446303091880c045e02f91480bc44302e90c40b806302d81780b404302c80e40b107202ba1c80ac83042a01300aa05c42a00f80a802e722518d47b052127314c07683301d20c80a646e02911780a243e02810b845a05f10e814c83204141700fd03e0330278065c8746351e414889cc6f226b18c09cc5f026b14c894c4f21cb10d87886202520ec07283361b918846e45202610f806643280e018c438053212012483004320b8104c4c03b30f00cc04802900c008c02e0210258064018011320b109880863025210c09246e024113808e44c02310b885804f20d810d02c03101500bc02a023022806508546342241bc08906b021c18c08505341db1ad074c6a41cb18d07ac5e41e3149082c4e420312cc7ec4331f310808286e02021ac07e86301f218807a85e01e214807684b01d212807284341b11b906a46b41a118d06646201c117806e45201b113806a44b01a110c06644281581be04a06b80d018c45e05f215813c84a04b20d010d05203f41180e502803340980c405202f01180a4028023009808406401f0188064060013004004585946b615d18d85b06b017c14d85cc6f01731ac05ac5f016313c056c4361521ad85286301520ec05283361391b985045e014113804e43e01010b9c24052209010984b463013318c04ac43611a1898488520122108046832807918d01e43361081b984405e011013804203e010007983746b60d518d83b06b60e418d83ec6f00fb1ac03cc6300eb17c038c5300db13c034c4360b21b982a86b60a218d82686260ca17983085360ba14803284e00c210c02e84200b20f802a83b00a20cc02683260791ad81c4636091179822453608114802444e008910c02044200790ec01c43360581bd81406e604819d8100626068179818052006813801804200580fc01403e00480dc010032902c17dc0b05b702414e40ec5f503b16d40cc53102b13d40ac4b102310e00e85f403a16d00c853103a13cc0e84b103210c80a83f302a0ec808833802917d80a45b602114dc0e44f603912d80c44320390fc00e43b00310cd00a42f00290ac008423801817e00405b800814c40604f101012c40204320180fc80403b20080ccc0602f30100acc02023001807c00401b000804c00003f 16 6 13 9 4
def q150D : Forest := fun i => decodeNode 9 22 0x28c172a305aa0c1646364b8063188294520c50e82843a0a50a62942a8c50762c3ea8c2f98293e68c4f82263d98a0f542c3d60c2f36213cd8a0f0628bac8c8e843e39e0c0df82c37e0a4dd628b5d892d7829351064d3628b45892d162f3410e8cf226338030ce63e3348dccc43132d0a4c14342dd098b48372b58c4ad420a918849e62c2668c29562f25487295a312488729101a2460c48f21ca3d0648e4262368c48b2342210da8782821507c84620a0d88083420a0d8807f4181f98a07a6201dd8dc746311d10da734209cd8a0716281c18f86d42099886c6643698909c6242118989c5e4311790e05d62716807c5002c93c0524d01992108646021919090452249148904502c909078410149060a63f6210fe0dc3e4190f80923e8318f60a23d6210f60a43b6290ed0bc3b0148ed8c6396288e5892398318e18dc372310dc8983621e0d8032368290d58e4354390d48fc352390d403235a318d10c43422f0d18e43362d0cc8bc338318c90c4326390c50a43102f0c407a3121a0be0c22e82c8b88a82e2220b68c42c83f0b087c2c8290ac8fc2b00c0ae0a42a6390aa0a42962f0a50be294208a507229a318a20d6288298a18dc286358a18bc286270a1886286210a10dc284358a10bc284270a1086282358a08c62821c8a0862282118a10642601f099884246210888c4226370810702021c8800682041c87e8fc1e42c0788b21e02a0790901c2248700881ca3906e0fc1b83906d8fc1b41f06d0721b41906c8721b01f06d8dc1a4318690821a41c8698de1863186107c1863185d8861743705d0d81742705e0a4166290590fc1642f0590b81641e05a0a41563d0558e4156290568c6148358520c6146358518d4146318518bc1462905189c14621851884144370510d6144318510bc144270510861443784c8c41321104d88412420045064118290418e4106200410a41022f0418fc0f63903d8dc0f62f03d8820f62003d0a40f4378390c60e4208388c40e0318380560e01183807c0d63f0310e40c4210310800c63182d8860b43782d09e0b42702d0840b23702c8c60b23102c8bc0b22902c8860b21882c0c60b02f02c0860b01c82e0e40a4390290600a02e02405c092370208bc0821f02085c0800c8218be0762981c87c0700c81d0860623701889c0622601885c0600c81a0d6058318160a6054370150d6054318150c40542f0150a405425815094054218148bc0522901489c052258148860522101403e0500c814026058298118d60462f81189e046218110760441981089c0421f0118c60362180d0840341900c09c0301f00c03c036358098c60262f8098a602627809886024270090860242100907c0241d8090660241900889c022218088840221d808866020270080840201f80807c0201b8080640221d804866012158048460100f8040360100980407e00 i
def q150T := dagTraceTagsBin q150M 92 (dagTagBases q150N 0xfe79be3e25fea50b8e1ceeeb1afafdfcbe77f2537e3df74fd6f4e33de81f80f9be3dffd2bc1344053e6f44c6fe3f62907d81fe34487e90ffff19e7503fdfe0bf8ffffd1108 0x2ecf3fdfe5fead6bbe7ceee3befafcfe3ef7f893ff5df7f9ffd56b3feb5f957dbf5dffdbedf313f93f6f6cdeff5fdfda7fffff16bc7ec27fffaff75fffffeffffffffdbbbd 92) 10 q150D
def q150St := dagTraceBin q150M q150N 10 q150D
def q150Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 4, 3, 1, 6, 7] 0 i.val)
def q150Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 4, 3, 1, 6, 7] 0 i.val)
def q150Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 2, 5, 4, 3, 6, 7] 0 i.val)
def q150Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 2, 5, 4, 3, 6, 7] 0 i.val)
def q150Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 0, 2, 1, 3, 4, 6, 7] 0 i.val)
def q150Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 3, 2, 4, 5, 0, 6, 7] 0 i.val)
def q150Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 5, 4, 6, 7] 0 i.val)
def q150Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 5, 4, 6, 7] 0 i.val)
def q150Mp4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 5, 2, 0, 1, 3, 6, 7] 0 i.val)
def q150Mi4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 4, 2, 5, 0, 1, 6, 7] 0 i.val)
def q150Mp5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 1, 0, 5, 6, 7] 0 i.val)
def q150Mi5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 1, 0, 5, 6, 7] 0 i.val)
def q150Mp6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 4, 2, 5, 0, 1, 6, 7] 0 i.val)
def q150Mi6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 5, 2, 0, 1, 3, 6, 7] 0 i.val)
def q150Mp7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 3, 2, 4, 5, 0, 6, 7] 0 i.val)
def q150Mi7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 0, 2, 1, 3, 4, 6, 7] 0 i.val)
def q150Mp8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 4, 2, 3, 1, 0, 6, 7] 0 i.val)
def q150Mi8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 4, 2, 3, 1, 0, 6, 7] 0 i.val)
def q150Mv := dagMoves ([([qS26, qS2], q150Mp0, q150Mi0), ([qS0, qS16], q150Mp1, q150Mi1), ([qS28, qS26, qS16, qS1], q150Mp2, q150Mi2), ([qS4, qS1], q150Mp3, q150Mi3), ([qS9, qS26, qS2, qS1], q150Mp4, q150Mi4), ([qS9, qS5], q150Mp5, q150Mi5), ([qS4, qS10, qS16, qS1], q150Mp6, q150Mi6), ([qS0, qS5, qS2, qS1], q150Mp7, q150Mi7), ([qS28, qS10], q150Mp8, q150Mi8)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150A : DagMovesOK q150M q150G 256 q150Mv := dagMovesOfCheck (by decide +kernel)
def q150NB : Nat → List Bound := dagNodeBounds q150C.toArray 0x166cecc95990b3216606cb15942b1cd6346c6858c1b163624ac395861b0a36106c205840b08160c6c185830b0616086c08d801b0016002bf157d1af835e8abc8d790af035e02bb8d761aea35d06b915702ade35bc2b70d6c2ad455a46b395670aca55906b115602abe35786ae8d5d0aba15706ad8d574aaa55452a7954c3a96352c2a41d480a8e35186a305460a8c15146a20d431a8435046a00d3f1a7c34f0a9e05393a6e54d0e98252d3a56549d2930d242a42747528ca5154a1cf429282ad0059fc53e1a7934ef39d873a4e731ce339be936d26c94d729a4b3392659cc7498a530525f1cbc297452d925924af3954b29925214a0493a7268e4b2491591a9228e42ac83290071ed63c1c7448e451c0a369c6b28d071912309c5d48b47160a29ac4f4894b11ce212c3d587650e0e19ac31284f5085a0f941b48307054e082c0c48109005dff1bfb37f42fd55f8a3ee37d48f8ddf093dd47b64f60de9abd1279c6f291e413c447826ef51dd1bb647648ebcdd61ba937502e8d5d10b9f3732ce58dca1390471c4e291c2ab7f66f4add91b9236e46d66d995af435866a6ad3d1a5a34746868cfd19e1b3846688cb9995232736486c7998d23155620ac31183ab0256022bf157baaf165dc6ba9172aae235b6eb5d16a1ad045988b24d6392c5257ceae915c12b535628ab8d559aa8354a6a8514f1a9b35324a58d4a129315224a38d42ca8144fe49ed13ba27524e0a9b8935226734c86984d2f1a5b34ae894d1281a4c448ae8fd91bc234345cc8a55113a1e44366859508320b540ac7f24f9c9ed63c927720eba9d16396c702cdd31b28356e6994cfb99a532c86418c4b98362f8e5d5cb7b16782bf05694aaa94f628784f589ac12f6249648108cb916321ee430c82b90051f103b3072b8e051b6a34686628c6618482e645848a6a139425d448b08e310b21e3439306e40d2a17ac2ca8554093810241c402cc041805a807b800f 0x1020020000861802c42021801021805021820000060002003412420020020800c20c60060c620021f20100004004210300200f04318100400304600f0c094f0c00895404020820022c40cb54f1802c214e1030c604310b28252d50d0802812c200b54005400418128318010204b0801010c200a3820401825030811802c42021802041881002061080c424201404819b0803e700034308a0040c11000400815402c0b040220aa88288210214b04026201400292208600f2810800049551402420032c02110801c620505114004844020d01e0861150c495d11a0037800c42010c411e0c110b8110401810c00420131c31832150d54c80470c80035489da75434269f6832016cd0c08c231d68064555e01968d6881d31416c06672c300d8c231d0808400da6da78a6820232cc00214368064d3c744300844010602a0440c20010c200b08085421f8502c830009e08900a08130811d29d3800613812c01560400405812406c20430420033419040c940f0c41831460040440c16cd00108d28100a34e0800439020cd04214610c40f0c405538c08939000c04f0c22460d160104318534a1020c414311614060d38f2432802440436005cd1c100d04200304018100c20d08028304908c28048920230210028e2020402017c05810011000cd2820010e43005cd1c100704210075304028d14100704610008c40304228c08704f1000431c50431400c13c900110b3203cd0892870050010c11033a324035108b21138e69100730a0c500e00504324135604a0d80500435434030490c12400432ca54904224100224128b0422662413d540b46608904a0812502c72890890802cb00b2014401580422404442cb2400e62492c0b8126e2c224224100b0482c0051aca243184093283a041936480c5040102146a121441831c50441933c12041800051820851871431063202805040ce14011758e14012060c0c128508014304a46038400a2c701408704a01b0c61025051c80420065cb09001730b1c200c28b1c008b2965c321c5040806030440800443888541801596010c200804e0040581440c200b5064c05064c028e0451001521d504200f1c308401048218400504f35508700c1472c100a2c80c70420087c904200719320030275618700548765e0031536c420d0420191d91430870013cd6430870004c11d90d331b1412036991c01023001411c31020021463050c41c20021463050cb1c200c1077014892c120c0022ca2440565c320200c2922095810084c17c04895810102854890c71000420097010c00421464021412980690c024239838329104708030a1490d81c10804d730521c2870403021d80455c76410d204330524a1dc04400c28e14785f2c3101a486c06050c10050c1482a4125331228720904b4401dc00124e00b06cad65d9287052106407597390482146287b7081c10ec6f8184881d7710380a1c5935cc6c5c9948759740e2031c00925973901dc07ffbdf3beb9e37db5d33c2f 15 4 6
def q150Ck := dagCheckNodeV4 q150M q150G q150NB 375 q150St q150Mv q150L q150S q150T
def q150RA (token : Nat) : Bool :=
  let s := rootState q150N 10 token
  !dagAllowedRootBin q150M q150E s.2.1 || dagLocalBin q150M q150G (dagKnownClosesBin q150G q150C) s ||
  dagRefBin q150M 375 q150St q150Mv (fun p tok => dagFindLink (q150L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150RB0 : treeBlock 0 64 q150RA = true := by decide +kernel
theorem q150R : dagCheckRootsBin q150M q150G (dagKnownClosesBin q150G q150C) q150E (dagRefBin q150M 375 q150St q150Mv (fun p tok => dagFindLink (q150L p) tok) 0) q150N 10 = true := q150RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B0 : treeBlock 0 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B16 : treeBlock 16 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B32 : treeBlock 32 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B48 : treeBlock 48 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B64 : treeBlock 64 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B80 : treeBlock 80 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B96 : treeBlock 96 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B112 : treeBlock 112 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B128 : treeBlock 128 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B144 : treeBlock 144 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B160 : treeBlock 160 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B176 : treeBlock 176 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B192 : treeBlock 192 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B208 : treeBlock 208 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B224 : treeBlock 224 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B240 : treeBlock 240 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B256 : treeBlock 256 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B272 : treeBlock 272 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B288 : treeBlock 288 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B304 : treeBlock 304 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B320 : treeBlock 320 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B336 : treeBlock 336 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B352 : treeBlock 352 16 q150Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150B368 : treeBlock 368 7 q150Ck = true := by decide +kernel
theorem q150Bk : treeBlock 0 375 q150Ck = true := (@treeBlock_merge 0 192 183 q150Ck (@treeBlock_merge 0 96 96 q150Ck (@treeBlock_merge 0 48 48 q150Ck (@treeBlock_merge 0 32 16 q150Ck (@treeBlock_merge 0 16 16 q150Ck q150B0 q150B16) q150B32) (@treeBlock_merge 48 32 16 q150Ck (@treeBlock_merge 48 16 16 q150Ck q150B48 q150B64) q150B80)) (@treeBlock_merge 96 48 48 q150Ck (@treeBlock_merge 96 32 16 q150Ck (@treeBlock_merge 96 16 16 q150Ck q150B96 q150B112) q150B128) (@treeBlock_merge 144 32 16 q150Ck (@treeBlock_merge 144 16 16 q150Ck q150B144 q150B160) q150B176))) (@treeBlock_merge 192 96 87 q150Ck (@treeBlock_merge 192 48 48 q150Ck (@treeBlock_merge 192 32 16 q150Ck (@treeBlock_merge 192 16 16 q150Ck q150B192 q150B208) q150B224) (@treeBlock_merge 240 32 16 q150Ck (@treeBlock_merge 240 16 16 q150Ck q150B240 q150B256) q150B272)) (@treeBlock_merge 288 48 39 q150Ck (@treeBlock_merge 288 32 16 q150Ck (@treeBlock_merge 288 16 16 q150Ck q150B288 q150B304) q150B320) (@treeBlock_merge 336 32 7 q150Ck (@treeBlock_merge 336 16 16 q150Ck q150B336 q150B352) q150B368))))
theorem q150K : KnownBin q150C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q145Bin) q144Bin) q143Bin) q142Bin) q141Bin) q139Bin) q138Bin) q137Bin) q136Bin) q135Bin) q134Bin) q133Bin) q125Bin) q110Bin) q105Bin) q140Bin) q132Bin) q112Bin) q111Bin) q108Bin) q107Bin) q22Bin) q91Bin) q88Bin) q40Bin) q37Bin) q25Bin) q41Bin) q34Bin) q21Bin) q35Bin) q103Bin) q31Bin) q18Bin) q38Bin) q101Bin) q77Bin) q17Bin) q109Bin) q102Bin) q70Bin) q71Bin) q14Bin) q8Bin) q87Bin) q67Bin) q15Bin) q68Bin) q39Bin) q69Bin) q36Bin) q85Bin) q57Bin) q54Bin) q29Bin) q52Bin) q117Bin) q5Bin) q90Bin) q7Bin) q53Bin) q6Bin) q56Bin) q4Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q150Bin : BinLower q150M q150W q150G 11 := by
  apply lowerDagV4 _ _ _ _ q150A _ _ _ q150K _ (fun _ b hb => dagNodeBounds_mem b hb) q150R q150Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q150C.all (fun b => q150M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q151M : Word := 0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f
abbrev q151G : Word := qGoal &&& q151M
abbrev q151W : List Word := projectDAGStock q151M qBase [0, 1, 3, 4, 6, 7]
def q151F : Bound := (q151M, q151W, 10, q151G)
def q151E := unpackWitnesses q151W [66176, 328832, 594048, 860288, 1147008, 1413192]
abbrev q151N : List Word := normStock q151M q151W
def q151C : List Bound := [q4F, q63F, q19F, q29F, q12F, q65F, q81F, q94F, q52F, q61F, q67F, q113F, q31F, q126F, q146F]
def q151S : DagSample := (0x90582414030580c140309824320140b05024060b0c068060908044141a05048804120108144a05108805008140100940204201201209008201a0402090422100880520802110824100900c22002810090480c0403009088, 39)
def q151L : DagLinkList := dagExtractLinks 0xa8a8a1a0a09991909090744d250b01 0xd4306a18360c18880b0314010900457062742250172408c804488323a19180f8a06640321a118808c2026003f 8 3 12 4 1
def q151D : Forest := fun i => decodeNode 4 16 0x83084404831302e302338322432203e20332032242310231013103f0 i
def q151T := dagTraceTagsBin q151M 39 (dagTagBases q151N 0x3f137ce773fe991e3dff501777c7bc0f479bf8fc2ff03fff8f9fffd1108 0x3fd7ffe773fe299f5dff00b337ebbd8f5fdbfd7ceff37fffd7ffffdbbbd 39) 9 q151D
def q151St := dagTraceBin q151M q151N 9 q151D
def q151Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q151A : DagMovesOK q151M q151G 256 q151Mv := dagMovesOfCheck (by decide +kernel)
def q151NB : Nat → List Bound := dagNodeBounds q151C.toArray 0x7edea715ab6155d4b9133d0cd2b0770fc07 0x4100452410210683205341073261031072c032810a51072968b16a39701edba591 10 3 4
def q151Ck := dagCheckNodeV4 q151M q151G q151NB 14 q151St q151Mv q151L q151S q151T
def q151RA (token : Nat) : Bool :=
  let s := rootState q151N 9 token
  !dagAllowedRootBin q151M q151E s.2.1 || dagLocalBin q151M q151G (dagKnownClosesBin q151G q151C) s ||
  dagRefBin q151M 14 q151St q151Mv (fun p tok => dagFindLink (q151L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q151RB0 : treeBlock 0 64 q151RA = true := by decide +kernel
theorem q151R : dagCheckRootsBin q151M q151G (dagKnownClosesBin q151G q151C) q151E (dagRefBin q151M 14 q151St q151Mv (fun p tok => dagFindLink (q151L p) tok) 0) q151N 9 = true := q151RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q151B0 : treeBlock 0 14 q151Ck = true := by decide +kernel
theorem q151Bk : treeBlock 0 14 q151Ck = true := q151B0
theorem q151K : KnownBin q151C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q146Bin) q126Bin) q31Bin) q113Bin) q67Bin) q61Bin) q52Bin) q94Bin) q81Bin) q65Bin) q12Bin) q29Bin) q19Bin) q63Bin) q4Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q151Bin : BinLower q151M q151W q151G 10 := by
  apply lowerDagV4 _ _ _ _ q151A _ _ _ q151K _ (fun _ b hb => dagNodeBounds_mem b hb) q151R q151Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q151C.all (fun b => q151M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q152M : Word := 0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f
abbrev q152G : Word := qGoal &&& q152M
abbrev q152W : List Word := projectDAGStock q152M qBase [0, 1, 3, 5, 6, 7]
def q152F : Bound := (q152M, q152W, 10, q152G)
def q152E := unpackWitnesses q152W [66176, 328832, 594048, 868480, 1147008, 1413192]
abbrev q152N : List Word := normStock q152M q152W
def q152C : List Bound := [q4F, q64F, q52F, q7F, q3F, q17F, q54F, q59F, q19F, q48F, q104F, q128F, q9F, q8F, q10F, q35F, q127F, q43F, q47F, q70F, q113F, q147F]
def q152S : DagSample := (0x403090060050a842290022042a1001080643019040442241a0426101a0c148a2432042230502c14090182c904a018240623018881028100a04209201048042051281442101808060240a0100940204402201209008201a0402090422100880520804221028100a010a0402810090480c0403009088, 52)
def q152L : DagLinkList := dagExtractLinks 0x8a08a08a08a08a08918728618608518418318218118108108108108108108107d47b27927637337307307036c46936726166106015f15f05e15e05e05d15c15b15385124f24e14774524143983903272f32c32932812622422312211991451400b901a001 0x10508082840c00202090a1058a0804403f220202130fd09874c503c22e1d90f2d40a07c45c3d21a1f2160f509079060394201c20c0ed8a270832b70195d00fce805e5e0113a8301ca130e085166040374261a9140cc8806c84c34228191104c48806a43e30020978100d007c6643e3283018b140c18a0610602f62812a102b50645a4412e219d08106b007e420212c00f95807c9c026400312601096c180b20c256c5a24621151178a489c5043ca302113b168990a44ac509f0189200bc5c022428501f4204f1106708804643e19020cb81008807c42c51204218f10cc708643403e180198b80c87d8c03a4311b2184f41c0798a03ac409c6300e21006d06034440198380c31425d8c02e84015420070084598a22a84a104190a110c4c8671e0330d01089007c4402720c60104204600c4300420e0110f63087214835080188320b2198510c82407c1003307019422146190970a8430622582910c108620642302021c0808c040260003f 12 4 13 7 1
def q152D : Forest := fun i => decodeNode 7 20 0x62839426364263542c2b4242b8302a628a9830254262521425426244262321f2201f2221f208301f6281d830196281821997830148309362d1322f132271321e1362d1242912628110179121f1001f106288e4218e6300d6280c6200c4200b4180b2200a8380962809420086288542505221852198500f85009854200463082429024200241902219822190201f02019820190222581221812188121181021810098101f80 i
def q152T := dagTraceTagsBin q152M 52 (dagTagBases q152N 0xea66139f9cfc75cb249e3e3cffc7d906373e3fe8bcef87c6fe3f3c0defc0ffff173f1ffffd1108 0xea66d1bffcfc7de3311f3f5cffdfd92ef33f5feebeeff3deff5fffddefce7fffa3fffffffdbbbd 52) 9 q152D
def q152St := dagTraceBin q152M q152N 9 q152D
def q152Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 6, 5, 7] 0 i.val)
def q152Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 6, 5, 7] 0 i.val)
def q152Mv := dagMoves ([([qS4, qS8], q152Mp0, q152Mi0)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q152A : DagMovesOK q152M q152G 256 q152Mv := dagMovesOfCheck (by decide +kernel)
def q152NB : Nat → List Bound := dagNodeBounds q152C.toArray 0xab1ab0aa1aa0aa0aa0aa0a91a90a81a80a71a70a70a70a61a60a51a32a039c49b19a19919819449138e38a48918908908638247e47c27b17657336f46d26b26746255e45955635334c74844354033883533142c52932632151d41941361030d3067006 0x2038230b9200000028c04119a400c273000930043230c1380052246508081004650200f014410182718043081841006c02403218412006738c2031e4100a2d5a9221940128408290082902028408781051040a1040a1040b10d41010208044b28082506ab84e81 12 4 5
def q152Ck := dagCheckNodeV4 q152M q152G q152NB 66 q152St q152Mv q152L q152S q152T
def q152RA (token : Nat) : Bool :=
  let s := rootState q152N 9 token
  !dagAllowedRootBin q152M q152E s.2.1 || dagLocalBin q152M q152G (dagKnownClosesBin q152G q152C) s ||
  dagRefBin q152M 66 q152St q152Mv (fun p tok => dagFindLink (q152L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q152RB0 : treeBlock 0 64 q152RA = true := by decide +kernel
theorem q152R : dagCheckRootsBin q152M q152G (dagKnownClosesBin q152G q152C) q152E (dagRefBin q152M 66 q152St q152Mv (fun p tok => dagFindLink (q152L p) tok) 0) q152N 9 = true := q152RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q152B0 : treeBlock 0 16 q152Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q152B16 : treeBlock 16 16 q152Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q152B32 : treeBlock 32 16 q152Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q152B48 : treeBlock 48 16 q152Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q152B64 : treeBlock 64 2 q152Ck = true := by decide +kernel
theorem q152Bk : treeBlock 0 66 q152Ck = true := (@treeBlock_merge 0 48 18 q152Ck (@treeBlock_merge 0 32 16 q152Ck (@treeBlock_merge 0 16 16 q152Ck q152B0 q152B16) q152B32) (@treeBlock_merge 48 16 2 q152Ck q152B48 q152B64))
theorem q152K : KnownBin q152C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q147Bin) q113Bin) q70Bin) q47Bin) q43Bin) q127Bin) q35Bin) q10Bin) q8Bin) q9Bin) q128Bin) q104Bin) q48Bin) q19Bin) q59Bin) q54Bin) q17Bin) q3Bin) q7Bin) q52Bin) q64Bin) q4Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q152Bin : BinLower q152M q152W q152G 10 := by
  apply lowerDagV4 _ _ _ _ q152A _ _ _ q152K _ (fun _ b hb => dagNodeBounds_mem b hb) q152R q152Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q152C.all (fun b => q152M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q153M : Word := 0x303030303030303030303030303030303030303030303030303030303030303
abbrev q153G : Word := qGoal &&& q153M
abbrev q153W : List Word := projectDAGStock q153M qBase [0, 3, 4, 5, 6, 7]
def q153F : Bound := (q153M, q153W, 10, q153G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q153Bin : BinLower q153M q153W q153G 10 := dagShiftLowerBin (width := 256) [qS28, qS10, qS11] q152Bin (by decide +kernel)
def q154M : Word := 0x505050505050505050505050505050505050505050505050505050505050505
abbrev q154G : Word := qGoal &&& q154M
abbrev q154W : List Word := projectDAGStock q154M qBase [1, 3, 4, 5, 6, 7]
def q154F : Bound := (q154M, q154W, 10, q154G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q154Bin : BinLower q154M q154W q154G 10 := dagShiftLowerBin (width := 256) [qS28, qS10, qS27] q151Bin (by decide +kernel)
def q155M : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
abbrev q155G : Word := qGoal &&& q155M
abbrev q155W : List Word := projectDAGStock q155M qBase [0, 1, 3, 4, 5, 6, 7]
def q155E := unpackWitnesses q155W [66176, 328832, 594048, 860288, 1130624, 1409152, 1675336]
abbrev q155N : List Word := normStock q155M q155W
def q155C : List Bound := [q61F, q57F, q150F, q149F, q52F, q64F, q9F, q63F, q0F, q3F, q8F, q10F, q56F, q113F, q12F, q87F, q11F, q115F, q31F, q152F, q69F, q81F, q131F, q38F, q78F, q79F, q19F, q35F, q85F, q15F, q40F, q153F, q151F, q73F, q98F, q70F, q127F, q66F, q130F, q129F, q148F, q17F, q126F, q154F]
def q155S : DagSample := (0x300b0108c04134028804a00184890c0402450098402c04031100c80012040a0008200240041a0122804320128860220522042220008800a0180a030280188814280004460a02412830190c02460900804406830184c0611010489058180c86012108a4142a1082490680522890c80c26042a1182c042230502c14090182c301a01824141a180e014120188c6031180444022100a03038108c44211201048042051281442201402050101808060240a0100940204201201209008201a0402090422100880520802110824100900c22004221028100a010a0402810090480c0403009088, 101)
def q155L : DagLinkList := dagExtractLinks 0x98c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098c098a198a098a098a09881982397e297c197c096c896a19662964195c495c095a19581956195609560950394e194a294a0948194619460946094609441942193e293e093e093c1938293429340932192e292a292629260926092419221920191e191c191a191819161914191409140914091029100910090c290c09063902290018fe18fc18fc08fc08fc08fc08fc08fc08fa18f818f808f808f808f808f808f808f808f808f808f808f618f418f028f008ee18ec18ec08ec08ea18e818e618e418e408e218e018de18de08de08dc18d828d618ce48ce08cc18ca18c818c808c808c808c808c808c618c228bc38b638b228ae28ae08a838a618a608a2289c389c089a189818980898089808980896189418940894089408940894089408940894089408921890188c2888288618860886088608860880387c287c087c087c087c0874486c4868285e58564854183cc83c08382830481e980c9808280807fc67f257ea47de67d837d617d037ca37ca07c247ba47b247ac37ac07ac07a447a027a0079a379817961796078a678057800776576e4766475e475e07545754075407540754074e37464744173e3738373617341732172a472a07281726171a6710570c270636f496e486dc46da16d056c846c236ba46b436b40691268c26825678566c666c066a16662662265e265e065e065e065e065e065e065e065c165c065826580656165606541654065406521648564426440644064026400640063e163c163c063c063a163a063816380630462c262c062a162626222622061c360e760455fc45f445e865dc65d635d415ca55c435c215bc35a0e59655960594158c458445802578457425740560a558454c654255385530452e152c152c052a152435240520251845161510350e150c150c05082506150415021502050014fe14fe04fe04fe04f644f414f404f404ee34ea24e434e404e214e204e204e014dc24dc04dc04dc04dc04d444d024d004c844bc64ba14b434a86494a490248a3470d4627437641cd41443feb3ec93e443d0a3be93b263a47394838e338e0380736ab368136423602344e33e3330730b32fc72e2d2cea2ce02ab2287227c5270626c2264425672468230b22842261226021e4212621011f101de91c8b1c421b291a661a601851172916a4168115a7150514a313c713a112c712a111890e980d880c4a0b290ac3085407a5047a0213002f0001 0xf55c8075d070759080f6008c76004cf61880754c80761872f4c069f4806375c0497580437240416e003174c02974802375d870759c8075408c751480751072710041744031f1402174cc7074d07074d870749080744c80f14080749480749c8073c08c745480745c80740c8073cc8074187973d062f38460ee4470f28460f00470738450f34460ef8470734460730470724070ee8470f2c460f0448072c470ef4470ef0470f0c470efc480f08480eec480728450735062738c6ef3547c735058731070f2d06072cc70731870f2d060f2d06272d870728c6e72507072587070c460708470720c7171c83270448072188c718840714c507004606fc4806f84606f44606f04606ec47071d47c718c70715070710c716e007071806e714062711480711c806e84706e44506f0c5070cc486fcc80708c706ecc407050717090616ecc42704c726e8c406f8c70700c686fd0636e8c426dc04e6f907c6f4c4e6d804e6f10686e8c706ecc626e98706e4c6e6e10706e18706dc0706d80606dc8706d88606dd8706d88606d8862d54071e4405163c0316d0c726d407eeb5c826ccc826b0c506c8882d48071e340616300416d0039ea5c806a5050ea20906a1060ecc09c6cc04c6c803c6c485c6c084cd3c0815380416ad0906a8c70e98c62698871d28071e90069e7c0636bc0496b80435ac04152803169002967c0236bd8726a50726b9c826a10826b408e6b004c6a90706ac863e2c071e8c069e7806362c0414b403168c0296780236a9870d4c071e380616a40496a00435a80414b003168802967402362403152402169948069d07262005152004166c031d2c021699c80d6008151c041668031d58021d6c08161c051664031d64021e28071e84069e70063618041518031694029d44071614031514021695871d40071610031510021d7c07160c03150c021d500816080514ac041660031d78081604051508041d70031d3408160005150404165c031e400515fc03150002169107068cc80684c6068008c691872688c7268d871689062684c62684c7268147167d48067909067107066cc9065cc70d2c09067dc82675082668c8265408ed58082679c81675472671072660c7265008c671082664c8264c08ed6408266dc8166947266507265cc7266108265cc8264808ed70082659879655062650c8064cc62648862618c41dd0470c70460638c71cd0470c7446059403edf0460634c71644c69dec450640c49cc8470dc84605f84705f44605f047063107263cc7ecec4725ec4605e84605e446063948062d050618c50dd4480da80805b807c639c8063548c631058ce04805e0470cdc4805dc470629050ccc480dcc47062d080629060620c81618c80610c7c600c61cd44805d84705ac07062d871629062608c63ce44705d44625c407d5b406e5a806262907261cc73cf04725d0460625469621c8161d472605072600c72cf4480619871614c6ecd84705cc46261187260d47ecfc472609482605082600c82cf84825fcc7ece84725c8460df106fded06edc90625f905f5f505e5e50525e0c635f0c4b5ecc495c8c41d9846fd8046ec74462d9c45f59c05f59803f58003e4740325e94605e5060dd5c805e14705d5050dccc705ccc505dd4725d1050dccc725c8c504700405d98725d50725d10605ccc725c8c60d8447e5c50505c5080cc44805bc8715c08595bd8795b98715b88715b98805b4c405b4c725b005c5b1050da9c805a9050da408c5a404c5a003c5ad8725a90725a4c725a087259c47059d07059847059947059507059088c58c87c58407059587258006059147158d87258947e585872581060540c5057cc484fc470550c90578c70534c404f8480cac0904a408c57007056d081561071579061534c424f447057547c568c8155cc7153083256508155907157106152cc4256cc72518c404f04804a008c56807e56407254cc80560c72528c50cb008055c07e558072548c80554c784ec4604e847054d071551063518c424e447048804e54dc8054908c4e04704dc470544c4e4d846048404e529070541068520c81518c80510c7c53cc6e538c69534c62504c614d44704b408049c07c53006e52c06252987251cc734d04604bc07e4b0072525469521c8151d472509072504c72519871514c6e4cc46249406351187250d47e509082504c824b808e4ac082500c7e4c84604f10714fd0694f90634e90614e4c704f4c624d8c604d4c424c443d48004e4f1c804e90704dcc704ccc404ed07e4e90724e0c724d0c504c8c404740504e58704e10614d8c604ccc4247c04e4dd0634d8c624c8c4247804e4700424d58724d10604ccc724c8c604c58724c08324bc8404c14694bcc524b8853cb1c804b0c504b58714b10624acc63ca806e4a98714a0c714a4c5349c8324988324a1c8049d87249947e49505049505249508249007e49083248cc8c48888048486048007048d47148987148486247c06248487247806048187247c872478860474460470460475060470c60b7407146c059374041458031b70061370031b8007136c051454041468029448c7246487ea40073b7c061368041460029c31c82b644703644502a0440c2d872444c7342cc41c5c07e45c03e2a001dc29c82c5508e45906e440c83428c51454c492a0448c4c08e45006e44c03eb60061360041b5c06139405135c041c21c80c4908c420c50448c483e0840a34081b540713540514440494400432b40412340311d00213e0840a30081b500713500519a40412300311a4021435070bfd068424c80c14c62c08c604148814088803fc87cc3c86e43c869438863be88623e88613e0860a28081b48071bd8069bbc0633480412280313d80293bc023435872431073420c72410873a44073b8406142c0494280432b00412240313d40293b802316c0212200313d00293b4023168021425871421062c08c623f0863a38071b580633440411cc0313cc0293b0023164021c08c7240c873a48073b880613400411a00313c80293ac02316002141d46941806933c03121c021415c8141147240d0723ecc723e8872a540813380512180413a8031a4c02140987140486e3e0862a2c071b4c0633340412140314000291540213fd8723f947ea5c0733f40593300312100213f10823ecc823e8882a5808332c05120c0413a40313e487e3e0872a3c073b780613280412080313dc02914c0213240512040413a00313d98733d50623d10523ccc723c8c623c407e3c006e3bdc833b94723b54623b10823ad0723a8c823a4c723a0c6239c08e398083a4c082395060395062b9006e39146238cc6e389080385070379060358c8134cc61348c419ec480b1047095c4609a0080ab00702dc06c94c06027803e36106035d050b1c470389871379062350c63334c419f0470b1446230c07d38587238107f37d07e37907237505f37105e35d052354c7336cc4b368c49328c419f847232046036444a2ec06d29805f28803f27403e16c03236146235d06231c4622c806327003e260033168032359c8135547234505034cc72334c509f448031847230808d2fc08c2d407e2b407216404015403035148234105034cc82328c509fc4823144702f408e9a408216004014c03034987334507234106233cc7e338c73334c72330c6e32cc63328c62324c53a0047231046230407f2f00732e806f2cc06e2c40632b0062b11872b1d461b1507232106031d052318c73314c61310c41a8047fa6447e95c472a9445fae444d2e406d29405f28003f26403e15c03230d080308c81304c419e848099408099587d3014692dd4612fc8712f88692f48532f105199448c2ed0702e8c412e4470aa80702e147e2dd472aa946d2d90592d48732d08592cc8312c94622c5051aa847c29046e27c44e2c006e2bc05c2b804eab18722b4c732b0c41aa407e94c072aa806d2ac05f2a804d2a403e14c0322a001d29d47e29907229447229007228d06e289472284c7e28047227c07227987327506227105226c87e26886e26406226146224908124507125d06925906323d061238c80254c6222cc60228c422004709cc0801c407c25006e24c06295406018c04e249c8123d072230c72214c401fc4721bc07e1b00731a4072154040245c8224108e23d082234c82224c50208c401f84701dc08e1d008216c05014c040220c5016805023987123506322cc62214c421f44621ac06317c04e17004316404223107322cc72208c421f046017804e16004222987322506222105221cc7e218c73214c72210c6e20cc63208c62204c531ec4621d807e1d40731cc0721b406e1a80631a00622018721fd0731f90611f4c721f0c601ecc421e843d17404e15c0421e54691e0c691dcc531d88321d50529cd8711d10631ccc429c806e9540621c804e1540421c58721c147e1bcc731b8c591b48321b14831ad0821a90521a50731a0c4219c07e95407219804e14c04219403d190c4918d873188c7e184c6e180c5e17c87217886217406217108216d062169052164c72160c6215c46215807e15407215006e14c06291187293cc7f938c7e934c738ecc72148c5f144c5e140c53120c5211c87311084113c83b1388391348330ec8318680738c00610d80530c004113003b12c03912803308c031068023125462120c6210c8410e48318c80630d40510bc04106402390987111d063108c428f88620f88428600718b80630b8043060031044021119073104c428f88720ec84286c0738c40610b404305c0310380210e48420b004305803111587311106210d052108c72104c6210087e0fc8730f88720f486e0f08630ec8620e88530e48528700738cc0630ac0410540310e00290dc0230280218d54620d90630d50518d006e0d004e0cd8730c94630c50720c10620bd0520b8c730b4c630b0c530acc418504720a84620a407f0a007e09c07383807209806f09406e09006308c06208805f08405e08005307c03f07803e07403302803207187306d073069063065053060c7205cc62058c52054c4205046204c07e04807304407204006e03c06303806203405e03004e02c043028042811463815063821053818c63024c53020c4301c86301885301484301083380406380805300c04300803300402300007f 16 5 14 9 1
def q155D : Forest := fun i => decodeNode 9 23 0x30e5ad61c354e406a408cd4a0e5a761c346e40679c80cdb0f395418b2a6375f1058bcb0e17661c2e86375cd870b5b1195b51f29a03752c062a5b90148312280830cf8c729e98d13c418e7483e4e4c4e9ba0d136318a6cc384d0c6e99b0e12d61c24043147c07e8c80731301322201e44485c8810991061ca18e4142c08e8580990b218e14c384240498480870941ca0ce4041587180b0e4f661c5e88313d0c7279a8e2f27209dee40bb547276a104ec7205d6a393ad07275a104ea3209d4c3cba1062741900e83189d04313a0c69701892df31f9b6e4035948c6b20b0d661c5a4839345469683902cf51c99ec38b38c6e6730e4cd51f99aa41331082661904cc31f99682fb2505e649896c9312592a303210606428e0c751c98cc3931507262a0c0c531c98a6303150806110b2c161e580c402d8c725a20a0af61c95a8392b4c725510e4aa41c14ca382858724f28e29c61c936a3f26d8724d20c09a312130830a5947c4aa0c29431c92603f24c0724998e49201f924039248c7848a0c68f72011c846238c4e4620d08b31b916634a2cc624580dc8b018916c392294694439028751c90ec38a18c6e4330e48551f90a841210c824218fc8341a502831a04c6240b9008041f8fe8391fd8703f20c27e418cfa6311f58723e20c07c31c8f86301f18723da8d2773148ee4299dd8713a20c474318ce8c389ccc533939007061c8dca3f1b90823590646851c4c6c389808722fb0e45e21c8bc4301790602c18c0580164a601494087e2780524f00f89883712cc492580dc4b00f8966241200492400864821a48c43191987222a0e64501248a02191587121a0c44351a482034905c812028e44041c880c388fc86e1f80523f61c87ca3f0f80591f21043d32087a4410f487e1e10e43c00a478c398e50621ca0a43931c8726310e407e1c80dc39720c70a390e14621c21043841c8706410e0c721c18c4380238700418e10621b28c43531b86ac388c987218a0fe3141f8628390c505f18a0bc31312c626248c444a18a8c430418860e408bd47217a9042e32085cc398b10721620c42c31f8586398b0c721618dc2c318c586310b0c531620c02b4148566398acc611598822b4200546408a8c411528d22921c4524348a485314a0a22841c04e62089c47013a8fc2651c84c82c8988731310b22620c44ca310950511280dc2501704a027094c7312188224017c4802689003e12003a2451f84683908c4721180e42341b844a39080c7e1008e42001c840c3987d0620fa0a41f21f83e43707c0620fa8c41e41a43a831874c620e80dc1d01883ae40871c820da11c1b420836c388650630ca0e61831c830c398590620b20a41631f82c639858c720b18dc16318c2c631058c530b30e41541cc2a830854c720a98c01531082a21e8554690a18d214314c2841905105209a0c61231082402704987208a8fc1131cc2262c84483208a906104208208290410730798840f01f81e02703c03d0798920e61cc1a63f034c6e0698bc0d21c81a43103406206a1040c41881682902cc720598c40b11881603f02c0720580dc0b01881662f828c5e0518a60a20ec1441c8288330500760a00e4140198294620498c409418c1083981d87302a0c40541480a639014c620290fc0521cc0a43901486e0290c60521880a42981485202805205008c0a83181105102009c0461cc06a3180d07201a0c40341480663980cc630198a60331040623100c07f0180fc0301cc0603780c06e0180c60301880602f80c05e0180a60300fc0601f00c03301b0e60241cc048318090530118e402318804629008c420108c40201f8040398080720100dc02018c0403100805e01009c02010c04021008c5300988601218c0242980484300906601010c020198040230080fe00 i
def q155T := dagTraceTagsBin q155M 101 (dagTagBases q155N 0xf6ffffd90f5e85c71fe73bf1c2f9413bbca5bc94df1fc7bdfefef6772c7ec0701f3df3e3dfeda065ffb481faf44c79f7f1ffd3c5e202ffd2e3f487f1fff8fff7fffffbfdf5ffffe01ffffe3c87956fbaffc1ffffffd11108 0x7dfffef7f8f5eb5df3fff3bf1e4ffc2f9fc3dbe24ff9febbdfefbf7f7ac7ee872afbcf3f5dfe7ffff79d0f9faf6cdfdf7faffffe7fadeefc5e3f613f7fffd7ff7fffffbfdf5ffffe6cfffff5dc7ffffffffffffffffdbbbbd 101) 12 q155D
def q155St := dagTraceBin q155M q155N 12 q155D
def q155Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 4, 2, 3, 1, 0, 6, 7] 0 i.val)
def q155Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 4, 2, 3, 1, 0, 6, 7] 0 i.val)
def q155Mv := dagMoves ([([qS28, qS10], q155Mp0, q155Mi0)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155A : DagMovesOK q155M q155G 256 q155Mv := dagMovesOfCheck (by decide +kernel)
def q155NB : Nat → List Bound := dagNodeBounds q155C.toArray 0x883287f487a58782877187438722870286f186e186c2868486538623860285d385c185a28582856285518532850384f184d284b2848384628442841383e383c2838483628342832282e482a482738243822281f381a58173814381048097805480057fe27f957f727f437f137ee37ec27ea27e647e247de47da47d647d337d037cd37c947c637c337bf47bd27bb27b927b727b527af67ac37a847a2679f379c3798479627924790278d378b27883783577e577c277847744771376c57684764475d775857544751374e374a474647433741273d473b273747343730472c4728472627233720371c4719371637142711370b67092706370246ff36fd26fb26f746f346f036ec46ea26e826df96da56d826d356cf46cb46c746c436c046ba66b736b346b126ad46ab26a566a3269f469b469926963692468c66875682567e46777670766a6661965b66556650564b5649264636424640263b563656342631362f262b462656233621261e361b3618361626133610360e260b36083605360055fc45f845f625f245ed55ea35e555e325de55d865d265cb75c385c035bc45b575aba5a4759f559c3595758f65896581857c557a2573756e556b3565655e75577552554f354d254945463543353f453c353a25382531752a7525551c9515750ba50384fe54f774f254ee44eb34e834e444de64da44d554d144cd44c944c634c064bd34b944b544af64a784a2549d5495848f64887483547b8477447164698465446054588451744d444944454441443c54366432442d542a34264423341f441b4418341624142411340e340a440373fd63f673f333f033eb53e743e343df43dc33d843d533d143ce33ca43c733c343c033bb53b743b343af43a963a633a1539d439a33964390638a6382837b7373836b8360b35a6355534c9341b33a7330a325b31c93175312530b7307430162fa72f462ef52e782e162da72d282cb72c652c332be52bb32b652b152ad42a6729d92985292628e428952863282427d52794274526f526a526552632260325d325942545252224f324b424832462242423e423b323742334230322c422842244220421c42166212420e4209520451ff51f4b1ec81e841e171d891d441caa1c371bd61b761b071aa61a2819a8195518d8184917e617b3175616ab162815e41595154514d7147614071397132712b7127411da115811141098105410140f7a0f250e990e450e040db50d650cf70c870bea0b770acb0a5709f6098709260899081807c5077506e90695064505c80575052504d5041c03b60356030502b5025601ba015600e700770007 0x1d18310729d2481c62892c418168d04618d29204400a04010a25719e0c71093883052052d010a1924067842881a341b4041834005c419e1831cc20121b1dd0c41ca486207a5d1ca19241b0c628a2481877491d219d40728b0440cd08a1c70c629d2481c61cb1842822cb5c31811012c318119b2d76891cd10868d1092cd10824d11a3411062c418b10a1843410dd5c724134009a2da04664679229228418a0c704304604300a1102c31c10016c419e40910b10b1000572d70cb04b5c42c610028b18428304b19e84800a10808e51228150a00414008e2483ce50f18a04710f0011443c01011c40410047041d704f0042c90477450c70412471890401810431c40c61c10031c41dd0402411090060490012482441dd2091014860091106c629204e08844114e40115138114128840c04544804519e14a04c2883434021480c708641b20334241e11740b4840cb0d01893103892103080c608710678d10e2c42ce1855cb5cc4032022cb5c400b1844032c678940400629004c1080903174001092071843c415204c1102021cc04f1881c43cc2050043c13046d02021dc31020710830648010870e1573083c010420214818815220d2c34053060c72cc00614e04615008538040d08e00e30620e10814e04538121b04810e1081082000440013c02942063ca10800a2830043c620f00a5080122853c62483c648728f1831ca2894881873c30442ca14700a1902cd0440c608a1c548a1c30863542880064811210c71422ca0010cb1800876441c218d1c10ca1100022c82840862c81c40862cc1102d71420013d708b70b0438c44022cc20008b34004950408b1802831022c61100c62822c13de08614070f18f0c12c308608e1810c22c308670b3c668424804a3445870cd08624508e1806843890cd08b28111934219c51a38910d0c22c46c83470c218524238670901909a2d168e24b0c03ce0852051081c31418cf2831410e30463a30c604314f04800f2a408038f48a28804301490628608038600f3844031470542893c60c704f0031413c02416cf11024d0c704904d0c21c904d14308011908d1da04424d0832cb04770804334201411b3470831860403c914238600f05f0c21441092150801401c110804011604011c14125c2c704971a1870490031410c11421d91c124101b14124504f2401012431090490490012470492040010cd1c424200e1880090435881840013812450482030011030071070c01040c00450480430049842885412400495400490012550850000495880442405842560042440012521890960020091011c22495801160041895411080c50904811ca8d01413080ce09048114c40239104e1480cc40730e40308500140630e3ca0c20053080c78c628f0054811cc0c540e08004a3cc1881430021cf30e0c21403c11cc40308e6c03c41d030d60308014d30814318248044608038434264500438d0832d800570c0c80803443481c20c634c20500f44008e1810cc1102021cc2481401083cc19200404c2181000871c33080840073080040c42011470882150411881522c80981581ce3113ca1431cc11160330b38214404508e40120508e60030e0400853885413420195ce00c21064c20e18c1082030051131c30040441c22042001081d930414138404508e10838520114239308810814b64c14300100c3831470480c00401011591c12d114c10d00110600184300a4431420218453c60d400a4c31405143403c600a90f1918d4a2418508300a91301fa0518f4421408510c23c500f5060c01422870c214004484d0c50022873540c614200e44d0801433401421c70d33450800c01021cd1440c700d08b34b0c77000850c70803543440c01c21835064cd3c50800115421460808910031c23456964445400c708d9463c50c20110c21510050919611c31414550430850072410c215f3c50800c18890c05421560010d30875930450c20060a20225913558050830000c14c215f10314125625f0c16421621412439012565410c59007c22640d30014414c00df0851050025490025459511412405a00898114c508059624d8055410488583050c70803181c00c21544864cf60c0c50808915420053936000c21d31cc0d908044c2028808933510150831431d83081020050021e59581cc38e0d102514c0873470806260193086084c31c40801400951d300215858d4d932258d5400600c24c731f4c31420118030021437d30874c31c200344508702a4453600c04c21c50030a74514df8030858184d10c202b7d38039c2 16 4 6
def q155Ck := dagCheckNodeV4 q155M q155G q155NB 473 q155St q155Mv q155L q155S q155T
def q155RA (token : Nat) : Bool :=
  let s := rootState q155N 12 token
  !dagAllowedRootBin q155M q155E s.2.1 || dagLocalBin q155M q155G (dagKnownClosesBin q155G q155C) s ||
  dagRefBin q155M 473 q155St q155Mv (fun p tok => dagFindLink (q155L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155RB0 : treeBlock 0 64 q155RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155RB64 : treeBlock 64 64 q155RA = true := by decide +kernel
theorem q155R : dagCheckRootsBin q155M q155G (dagKnownClosesBin q155G q155C) q155E (dagRefBin q155M 473 q155St q155Mv (fun p tok => dagFindLink (q155L p) tok) 0) q155N 12 = true := (@treeBlock_merge 0 64 64 q155RA q155RB0 q155RB64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B0 : treeBlock 0 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B16 : treeBlock 16 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B32 : treeBlock 32 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B48 : treeBlock 48 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B64 : treeBlock 64 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B80 : treeBlock 80 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B96 : treeBlock 96 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B112 : treeBlock 112 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B128 : treeBlock 128 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B144 : treeBlock 144 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B160 : treeBlock 160 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B176 : treeBlock 176 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B192 : treeBlock 192 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B208 : treeBlock 208 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B224 : treeBlock 224 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B240 : treeBlock 240 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B256 : treeBlock 256 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B272 : treeBlock 272 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B288 : treeBlock 288 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B304 : treeBlock 304 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B320 : treeBlock 320 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B336 : treeBlock 336 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B352 : treeBlock 352 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B368 : treeBlock 368 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B384 : treeBlock 384 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B400 : treeBlock 400 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B416 : treeBlock 416 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B432 : treeBlock 432 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B448 : treeBlock 448 16 q155Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155B464 : treeBlock 464 9 q155Ck = true := by decide +kernel
theorem q155Bk : treeBlock 0 473 q155Ck = true := (@treeBlock_merge 0 240 233 q155Ck (@treeBlock_merge 0 128 112 q155Ck (@treeBlock_merge 0 64 64 q155Ck (@treeBlock_merge 0 32 32 q155Ck (@treeBlock_merge 0 16 16 q155Ck q155B0 q155B16) (@treeBlock_merge 32 16 16 q155Ck q155B32 q155B48)) (@treeBlock_merge 64 32 32 q155Ck (@treeBlock_merge 64 16 16 q155Ck q155B64 q155B80) (@treeBlock_merge 96 16 16 q155Ck q155B96 q155B112))) (@treeBlock_merge 128 64 48 q155Ck (@treeBlock_merge 128 32 32 q155Ck (@treeBlock_merge 128 16 16 q155Ck q155B128 q155B144) (@treeBlock_merge 160 16 16 q155Ck q155B160 q155B176)) (@treeBlock_merge 192 32 16 q155Ck (@treeBlock_merge 192 16 16 q155Ck q155B192 q155B208) q155B224))) (@treeBlock_merge 240 128 105 q155Ck (@treeBlock_merge 240 64 64 q155Ck (@treeBlock_merge 240 32 32 q155Ck (@treeBlock_merge 240 16 16 q155Ck q155B240 q155B256) (@treeBlock_merge 272 16 16 q155Ck q155B272 q155B288)) (@treeBlock_merge 304 32 32 q155Ck (@treeBlock_merge 304 16 16 q155Ck q155B304 q155B320) (@treeBlock_merge 336 16 16 q155Ck q155B336 q155B352))) (@treeBlock_merge 368 64 41 q155Ck (@treeBlock_merge 368 32 32 q155Ck (@treeBlock_merge 368 16 16 q155Ck q155B368 q155B384) (@treeBlock_merge 400 16 16 q155Ck q155B400 q155B416)) (@treeBlock_merge 432 32 9 q155Ck (@treeBlock_merge 432 16 16 q155Ck q155B432 q155B448) q155B464))))
theorem q155K : KnownBin q155C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q154Bin) q126Bin) q17Bin) q148Bin) q129Bin) q130Bin) q66Bin) q127Bin) q70Bin) q98Bin) q73Bin) q151Bin) q153Bin) q40Bin) q15Bin) q85Bin) q35Bin) q19Bin) q79Bin) q78Bin) q38Bin) q131Bin) q81Bin) q69Bin) q152Bin) q31Bin) q115Bin) q11Bin) q87Bin) q12Bin) q113Bin) q56Bin) q10Bin) q8Bin) q3Bin) q0Bin) q63Bin) q9Bin) q64Bin) q52Bin) q149Bin) q150Bin) q57Bin) q61Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155Bin : BinLower q155M q155W q155G 13 := by
  apply lowerDagV4 _ _ _ _ q155A _ _ _ q155K _ (fun _ b hb => dagNodeBounds_mem b hb) q155R q155Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q155C.all (fun b => q155M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q156M : Word := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev q156G : Word := qGoal &&& q156M
abbrev q156W : List Word := projectDAGStock q156M qBase [0, 1, 2, 3, 4, 5, 6, 7]
def q156E := unpackWitnesses q156W [68228, 330884, 563272, 858244, 1124484, 1394820, 1673348, 1937480]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q156Bin : BinLower q156M q156W q156G 14 := by
  apply essentialLiftBin (witnesses := q156E) (cut := q155M)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesBinOfCheck (old := q155W) (by decide +kernel)
  · exact q155Bin
  · decide +kernel
theorem binLowerEq {m m2 : Word} {s s2 : List Word} {t t2 : Word} {k : Nat}
    (hm : m = m2) (hs : s = s2) (ht : t = t2) (h : BinLower m s t k) : BinLower m2 s2 t2 k := by
  subst hm; subst hs; subst ht; exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootLower : BinLower (fullMask 256) qBase qGoal 14 :=
  binLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) q156Bin

end PEqualNP.Outside.L_meta_51974.Cert

namespace PEqualNP.Outside.L_meta_51974

open PEqualNP.CircuitLowerBounds

def upperGates : List Gate :=
  [⟨.or, [0, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [17, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [5, 19]⟩, ⟨.and, [20, 11]⟩, ⟨.or, [18, 21]⟩]

def graphList : List Nat := [0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7]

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

end PEqualNP.Outside.L_meta_51974

namespace PEqualNP.Outside.L_meta_51974
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_51974.Contraction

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

end PEqualNP.Outside.L_meta_51974

theorem PEqualNP.Outside.L_meta_51974 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hg _ hu
  apply PEqualNP.Outside.L_meta_51974.finish _ gates o hg hu
  exact PEqualNP.Outside.L_meta_51974.Cert.rootLower
