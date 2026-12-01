import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_122908.Contraction
open PEqualNP.CircuitLowerBounds
def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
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
def zdf (base : List Word) (token : Nat) : List Word :=
  List.rec (motive := fun _ => Nat → List Word) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def zdd (base : List Word) (fuel token : Nat) : RowState :=
  (fuel, zdf base token, [])
def zbe (w : Word) (ws : List Word) : List Word :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
abbrev Bound := Nat × List Word × Nat × Word
def ze6 (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def zd6 (mask : Nat) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if ze6 mask word then count + 1 else count) words
def z68 (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
theorem z9b (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp
def ze1 (i j : Nat) (word : Word) : Prop :=
  word.testBit i = word.testBit j
def zc3 (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask
def zea (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b
variable {mask : Nat} {target : Word}
def zf4 (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬zc3 mask w
def zf5 (mask word : Nat) : Prop := word &&& mask = word
theorem z7a {x w : Word} {ws : List Word} :
    x ∈ zbe w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [zbe]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: zbe w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem z47 {w : Word} {ws : List Word} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (zbe w ws).Nodup := by
  induction ws with
  | nil => simp [zbe]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: zbe w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [z7a, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩
theorem z7b (w : Word) (ws : List Word) :
    (zbe w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [z7a]
theorem z92 {ws : List Word} (nd : ws.Nodup) (w : Word) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
def ze5 (save : Bool) (w : Word) (ws : List Word) : List Word :=
  if save then ws else ws.erase w
theorem zd8 {ws : List Word} (nd : ws.Nodup) (save : Bool) (w : Word) :
    (ze5 save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem zbf (save : Bool) (w : Word) (ws : List Word) :
    ∀ v ∈ ze5 save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem zee {ws : List Word} (nd : ws.Nodup) {w : Word} {U : Finset Word}
    (eq : ws.toFinset = insert w U) :
    (ze5 (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [ze5, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [ze5, hw, z92 nd, eq]
theorem zac {ws : List Word} (nd : ws.Nodup) {a b : Word} {U : Finset Word}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (ze5 (decide (b ∈ U)) b (ze5 (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := zee nd eq
  rw [x] at h
  exact zee (zd8 nd _ _) h
theorem zec {ws : List Word} {x : Word} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem z4c (base : List Word) (token : Nat) : (zdf base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then zdf ws (token >>> 1)
      else w :: zdf ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem zde (base : List Word) (S : Finset Word) :
    ∃ token < 2 ^ base.length, (zdf base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [zdf]⟩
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
    · change (if code &&& 1 == 0 then zdf ws (code >>> 1)
        else w :: zdf ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]
theorem z62 {i : Nat} (mt : zf5 mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
variable {rows : Nat}
def fullMask (rows : Nat) : Nat := 2 ^ rows - 1
theorem zf9 (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl
theorem z67 (bank : List (BitVec rows)) (i : Nat) :
    z68 (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
abbrev zc0 (m a : Word) : Prop := a &&& m = 0 ∨ a &&& m = m
def zeb (m : Word) (s : Finset (Word)) := s.filter (zc0 m)
def z9e (m : Word) (s : Finset (Word)) := s.image fun w => w &&& m
theorem zfb {m a : Word} {s : Finset (Word)} (ha : a ∉ s) :
    (zeb m (insert a s)).card = (zeb m s).card + (if zc0 m a then 1 else 0) := by
  by_cases f : zc0 m a <;> simp [zeb,Finset.filter_insert,f,ha]
theorem flLe (m a : Word) (s : Finset (Word)) :
    (zeb m (insert a s)).card ≤ (zeb m s).card + (if zc0 m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [zfb old]
theorem zfd (m a : Word) (s : Finset (Word)) :
    z9e m (insert a s) = insert (a &&& m) (z9e m s) := Finset.image_insert ..
theorem zf7 {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]
theorem zd1 (m a b : Word) (d : Bool) :
    zea d a b &&& m = zea d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [zea, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem zfc {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    zc0 m (mask ^^^ a) ↔ zc0 m a := by
  unfold zc0
  rw [zf7 sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]
def z63 (m : Word) (s : Finset (Word)) := insert 0 (insert m (z9e m s))
theorem z77 (mask : Nat) {words : List Word} (nodup : words.Nodup) :
    zd6 mask words = (zeb mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : ze6 mask w = true ↔ zc0 mask w := by
      simp [ze6, zc0]
    change (if ze6 mask w then zd6 mask ws + 1 else zd6 mask ws) = _
    rw [List.toFinset_cons, zfb fresh, ih nd.2]
    by_cases h : zc0 mask w
    · simp [h, bool.mpr h]
    · have no : ze6 mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
abbrev zcd (rows : Nat) := Fin rows → Bool
def za9 (f : zcd rows) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem zd4 (f : zcd rows) (i : Fin rows) :
    (za9 f).getLsbD i.val = f i := by
  simp only [za9, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem zd3 (a b : zcd rows) :
    za9 (fun i => a i && b i) = za9 a &&& za9 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, zd4 a ⟨i, hi⟩, zd4 b ⟨i, hi⟩, zd4 _ ⟨i, hi⟩]
theorem ze3 (a b : zcd rows) :
    za9 (fun i => a i || b i) = za9 a ||| za9 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, zd4 a ⟨i, hi⟩, zd4 b ⟨i, hi⟩, zd4 _ ⟨i, hi⟩]
def zda (f : zcd rows) : Word := (za9 f).toNat
def zf2 (sourceIndex : Fin rows → Fin rows) (word : Word) : Word :=
  zda fun i => word.testBit (sourceIndex i).val
theorem zdb : zda (fun _ : Fin rows => false) = 0 := by
  have eq : za9 (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [zd4 _ ⟨i, hi⟩]
    simp
  simp [zda, eq]
theorem zb4 (sourceIndex : Fin rows → Fin rows) : zf2 sourceIndex 0 = 0 := by
  simpa [zf2] using (zdb (rows := rows))
theorem zc5 (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    zf2 sourceIndex (a &&& b) = zf2 sourceIndex a &&& zf2 sourceIndex b := by
  simp only [zf2, Nat.testBit_and, zda, zd3, BitVec.toNat_and]
theorem zdc (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    zf2 sourceIndex (a ||| b) = zf2 sourceIndex a ||| zf2 sourceIndex b := by
  simp only [zf2, Nat.testBit_or, zda, ze3, BitVec.toNat_or]
theorem zc8 (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    zf2 sourceIndex (a ^^^ b) = zf2 sourceIndex a ^^^ zf2 sourceIndex b := by
  have eq : za9 (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      za9 (fun i => a.testBit (sourceIndex i).val) ^^^
      za9 (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, zd4 _ ⟨i, hi⟩, zd4 _ ⟨i, hi⟩, zd4 _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [zf2, zda, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem zc6 (sourceIndex : Fin rows → Fin rows) (word : Word) (i : Fin rows) :
    (zf2 sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  zd4 _ i
theorem z65 (sourceIndex : Fin rows → Fin rows) (word i : Word) (h : rows ≤ i) :
    (zf2 sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (za9 _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem zc7 (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Word} (ba : zf5 (fullMask rows) a) (bb : zf5 (fullMask rows) b)
    (eq : zf2 sourceIndex a = zf2 sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [zc6, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]
abbrev Witness := Word × Nat × Nat
def zb5 (w : Witness) : Word := w.1
def essentialB (mask target : Word) (stock : List Word) (entry : Witness) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
def unpackWitnesses (stock : List Word) (codes : List Nat) : List Witness :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes
def ze8 (mask goal : Word) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ zf2 select mask = mask ∧ zf2 select goal = goal
abbrev WordMoveStep := List (Word × Nat) × List (Word × Nat)
abbrev WordMove := List WordMoveStep
def zf0 (m : WordMoveStep) (w : Word) : Word :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def zcc (f : Word → Word) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem z6d : zcc (fun _ => 0) := by
  simp [zcc]
theorem za4 {f g : Word → Word} (hf : zcc f) (hg : zcc g) :
    zcc (fun w => f w ||| g w) := by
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
theorem z6c (mask n : Nat) : zcc (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem z53 (mask n : Nat) : zcc (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem z7e (move : WordMoveStep) : zcc (zf0 move) := by
  obtain ⟨left, right⟩ := move
  unfold zf0
  apply za4
  · induction left with
    | nil => exact z6d
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact za4 (z6c part count) ih
  · induction right with
    | nil => exact z6d
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact za4 (z53 part count) ih
def zef (move : WordMove) (w : Word) : Word :=
  (List.rec (motive := fun _ => Word → Word) id
    (fun step _ next w => next (zf0 step w)) move) w
theorem za3 : zcc id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem z6b {f g : Word → Word} (hf : zcc f) (hg : zcc g) :
    zcc (fun w => f (g w)) := by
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
theorem z7d (move : WordMove) : zcc (zef move) := by
  induction move with
  | nil => exact za3
  | cons op ops ih =>
    change zcc (fun w => zef ops (zf0 op w))
    exact z6b ih (z7e op)
def zb2 (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0
theorem z83 (select : Fin rows → Fin rows) : zcc (zf2 select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (zf2 select w).testBit ii.val = true ↔ _
    rw [zc6]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (zf2 select (2 ^ (select ii).val)).testBit ii.val = true
      rw [zc6, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (zf2 select (2^j)).testBit ii.val = true at bit
      rw [zc6, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [z65 _ _ _ (Nat.le_of_not_gt inside)]
    simp [z65 _ _ _ (Nat.le_of_not_gt inside)]
theorem z34 {select : Fin rows → Fin rows} {mask : Word} {move : WordMove}
    (bounded : zf5 (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      zef move (2 ^ i.val) = zf2 select (2 ^ i.val))
    {w : Word} (masked : zf5 mask w) : zef move w = zf2 select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [z7d, z83]
  have source {j : Nat} (bit : w.testBit j = true) :
      zef move (2^j) = zf2 select (2^j) := by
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
theorem z9a {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      zf2 select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (zf2 select (2 ^ j.val)).testBit pos.val = _
    rw [zc6, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [z65 _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]
theorem z3c {select inverse : Fin rows → Fin rows} {mask goal : Word} {move : WordMove}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : zf5 (fullMask rows) mask)
    (gm : zf5 mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      zef move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : zef move mask = mask) (sameGoal : zef move goal = goal) :
    ze8 mask goal select ∧ ∀ w, zf5 mask w → zef move w = zf2 select w := by
  have agree {w : Word} (hw : zf5 mask w) : zef move w = zf2 select w :=
    z34 bm (fun i h => (basis i h).trans (z9a left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [zf5])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
theorem zb0 {mask w : Word} (bm : zf5 (fullMask rows) mask)
    (bw : zf5 mask w) : zf5 (fullMask rows) w := by
  unfold zf5 at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem z5d {mask w : Word} {select : Fin rows → Fin rows}
    (same : zf2 select mask = mask) (hw : zf5 mask w) :
    zf5 mask (zf2 select w) := by
  unfold zf5 at *
  rw [← same, ← zc5, hw]
def dagForceWord {α : Type} (word : Word) (cont : Word → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem z55 {α : Type} (word : Word) (cont : Word → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl
def z70 (words : List Word) (cont : List Word → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Word → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem z3e (words : List Word) (cont : List Word → Bool) :
    z70 words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => z70 ws (fun rest => cont (v :: rest))) = _
    rw [z55, ih]
abbrev DagLink := Nat × Nat
abbrev DagLinks := Nat → Nat → Option DagLink
def z90 (directed : Bool) (ws : List Word) : Word → Word → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws
theorem zb9 {v w : Word} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem z2e {directed : Bool} {ws : List Word} {positive negative : Word}
    (fail : z90 directed ws positive negative = false) :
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
          z90 directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (z90 directed ws offP))))) = false at fail
    simp only [z55, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := zb9 hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply zb9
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
abbrev DagSignals := Word × Word
def z6f (tags : List DagSignals) (use : List DagSignals → Bool) : Bool :=
  (List.rec (motive := fun _ => (List DagSignals → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use
theorem z3d (tags : List DagSignals) (use : List DagSignals → Bool) :
    z6f tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      z6f rest (fun tail => use ((up,down)::tail)))) = _
    simp only [z55, ih]
def zba (mask : Word) (ws : List Word) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem z58 {mask : Word} {ws : List Word} (ok : zba mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, zf5 mask w := by
  simp only [zba, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
theorem z3f (w : Word) (ws : List Word) :
    (zbe w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: zbe w ws).length = _
    split <;> simp [ih]
theorem z71 (keep : Bool) (w : Word) (ws : List Word) :
    ws.length - (if keep then 0 else 1) ≤ (ze5 keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [ze5]
theorem z64 {mask : Word} {ws : List Word}
    (all : ∀ w ∈ ws, zf5 mask w) (i : Nat) : zf5 mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [zf5]
  | some w => exact all w (List.mem_of_getElem? h)
def DagMovesOK (mask goal : Word) (width : Nat) (moves : Array WordMove) : Prop :=
  ∀ (i : Nat) (m : WordMove), moves[i]? = some m →
    ∃ select : Fin width → Fin width, ze8 mask goal select ∧
      ∀ w, zf5 mask w → zef m w = zf2 select w
abbrev DagMoveRecord (width : Nat) := WordMove × (Fin width → Fin width) × (Fin width → Fin width)
def dagMoves (cert : List (DagMoveRecord width)) : Array WordMove := (cert.map Prod.fst).toArray
def z21 {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      zef move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    zef move mask = mask ∧ zef move goal = goal
def projectDAGStock (mask : Word) (source : List Word) (indices : List Nat) : List Word :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices
theorem stockMaskedOfCheck {mask : Word} {stock : List Word}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, zf5 mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
def ze2 (mask : Word) (move : WordMove) (word : Word) : Word :=
  zef move (word &&& mask)
def z57 (mask : Word) (move : WordMove) : Nat → Word → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (zef move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)
theorem z56 (mask : Word) (move : WordMove) : zcc (ze2 mask move) := by
  apply z6b (z7d move)
  simpa using z53 mask 0
theorem z74 (mask : Word) (move : WordMove) (i : Nat) :
    ze2 mask move (2 ^ i) = if mask.testBit i then zef move (2^i) else 0 := by
  have select : 2 ^ i &&& mask = if mask.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.true_and]
      cases mask.testBit i <;> simp
    · cases h : mask.testBit i <;> simp [Nat.testBit_and, Nat.testBit_two_pow, same, h]
  rw [ze2, select]
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [z7d]
    simp
theorem z22 {mask : Word} {move : WordMove} {n : Nat} {occupied : Word}
    (ok : z57 mask move n occupied = true) :
    (∀ j < n, ∀ b, (ze2 mask move (2^j)).testBit b = true → occupied.testBit b = false) ∧
    (∀ j < n, ∀ k < n, ∀ b, (ze2 mask move (2^j)).testBit b = true →
      (ze2 mask move (2^k)).testBit b = true → j = k) := by
  induction n generalizing occupied with
  | zero => simp
  | succ n ih =>
    let col := zef move (2^n)
    change (if mask.testBit n then dagForceWord col (fun w =>
      Nat.beq (w &&& occupied) 0 && dagForceWord (occupied ||| w) (z57 mask move n))
      else z57 mask move n occupied) = true at ok
    cases active : mask.testBit n
    · simp [active,z55] at ok
      obtain ⟨existing,unique⟩ := ih ok
      have dead : ze2 mask move (2^n) = 0 := by simp [z74,active]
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
    · simp only [active,ite_true,z55,Bool.and_eq_true] at ok
      have disjoint := Nat.beq_eq.mp ok.1
      obtain ⟨existing,unique⟩ := ih ok.2
      have colEq : ze2 mask move (2^n) = col := by simp [z74,active,col]
      have old {j b : Nat} (hj : j < n) (h : (ze2 mask move (2^j)).testBit b = true) :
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
theorem z75 {mask : Word} {move : WordMove} {width : Nat}
    (bounded : zf5 (fullMask width) mask) (checked : z57 mask move width 0 = true) :
    (∀ a b, ze2 mask move (a &&& b) = ze2 mask move a &&& ze2 mask move b) ∧
    (∀ a b, ze2 mask move (a ||| b) = ze2 mask move a ||| ze2 mask move b) ∧
    (∀ a b, ze2 mask move (a ^^^ b) = ze2 mask move a ^^^ ze2 mask move b) := by
  let f := ze2 mask move
  have lin := z56 mask move
  have uniq {j k i : Nat} (hj : (f (2^j)).testBit i = true) (hk : (f (2^k)).testBit i = true) : j = k := by
    have within {m : Nat} (a : (f (2^m)).testBit i = true) : m < width := by
      by_contra! big
      have eq := congrArg (fun w => Nat.testBit w m) bounded
      have zero : mask.testBit m = false := by
        simpa [zf5,fullMask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
      simp [f,z74,zero] at a
    exact (z22 checked).2 j (within hj) k (within hk) i hj hk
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
def zbd {rows : Nat} (bank : List (BitVec rows)) (g : Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | GateOp.or => args.foldr (· ||| ·) 0
  | GateOp.not => ~~~(args.headD 0)
  | _ => 0
def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : Gate) :
    List (BitVec rows) :=
  bank ++ [zbd bank g]
theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem zd7 {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem ze4 {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem zbc {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : Gate)
    (hop : g.op ∈ ({GateOp.and,
      GateOp.or,
      GateOp.not} : Set GateOp)) :
    (zbd bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [zbd, GateOp.eval, zd7, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [zbd, GateOp.eval, ze4, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [zbd, GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]
theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and,
      GateOp.or,
      GateOp.not} : Set GateOp) ∧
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
        zbc bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
def z88 (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ a b, z68 mask bank a ∧ z68 mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)
theorem z19 {mask : Nat} {bank : List Word} {w : Word}
    (av : z68 mask bank w) : z88 mask bank w :=
  ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩
def zd9 (mask word : Word) : Bool :=
  dagForceWord (word &&& mask) (fun v => v == 0 || v == mask)
theorem z96 (mask word : Word) : zd9 mask word = ze6 mask word := by
  simp [zd9, ze6, z55]
def zbb (mask : Word) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if zd9 mask word then count + 1 else count) words
theorem z78 (mask : Word) (words : List Word) : zbb mask words = zd6 mask words := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    change (if zd9 mask w then zbb mask ws + 1 else zbb mask ws) =
      (if ze6 mask w then zd6 mask ws + 1 else zd6 mask ws)
    rw [z96, ih]
def z37 (target : Word) (bound : Bound) : Bool :=
  let (mask, _, _, goal) := bound
  (target &&& mask) == goal && goal != 0 && goal != mask
abbrev DagLinkList := Nat → List (Nat × Nat × Nat)
def za6 : List (Nat × Nat × Nat) → Nat → Option DagLink
  | [], _ => none
  | (tk, ds, au) :: rest, token =>
      if Nat.beq tk token then some (ds, au) else za6 rest token
def z38 (ls : List (Nat × Nat × Nat)) (cont : List (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun e _ next k =>
      dagForceWord e.1 (fun tk =>
        dagForceWord e.2.1 (fun ds =>
          dagForceWord e.2.2 (fun au =>
            next (fun rest => k ((tk, ds, au) :: rest)))))) ls) cont
theorem z1e (ls : List (Nat × Nat × Nat)) (cont : List (Nat × Nat × Nat) → Bool) :
    z38 ls cont = cont ls := by
  induction ls generalizing cont with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨tk, ds, au⟩ := e
    change dagForceWord tk (fun tk' => dagForceWord ds (fun ds' => dagForceWord au (fun au' =>
      z38 es (fun rest => cont ((tk', ds', au') :: rest))))) = _
    rw [z55, z55, z55, ih]
def z43 (bounds : Array Bound) (dataPacked cutBits : Nat) : Nat → Nat → List Bound
  | 0, _ => []
  | n + 1, pos =>
      match bounds[unpack dataPacked cutBits pos]? with
      | none => z43 bounds dataPacked cutBits n (pos + 1)
      | some b => b :: z43 bounds dataPacked cutBits n (pos + 1)
theorem z17 {bounds : Array Bound} {dataPacked cutBits : Nat} :
    ∀ cnt off b, b ∈ z43 bounds dataPacked cutBits cnt off → b ∈ bounds.toList := by
  intro cnt
  induction cnt with
  | zero => intro _ _ h; cases h
  | succ n ih =>
    intro off b h
    unfold z43 at h
    split at h
    · exact ih _ _ h
    next x hx =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hx)
      · exact ih _ _ h
def dagNodeBounds (bounds : Array Bound) (idxPacked dataPacked indexWidth sizeBits cutBits i : Nat) : List Bound :=
  let entry := unpack idxPacked indexWidth i
  z43 bounds dataPacked cutBits (entry &&& fullMask sizeBits) (entry >>> sizeBits)
theorem dagNodeBounds_mem {bounds : Array Bound} {idxPacked dataPacked indexWidth sizeBits cutBits i : Nat} :
    ∀ b ∈ dagNodeBounds bounds idxPacked dataPacked indexWidth sizeBits cutBits i, b ∈ bounds.toList :=
  fun b h => z17 _ _ b h
def ze7 (mask w : Word) : Word :=
  if w < mask ^^^ w then w else mask ^^^ w
theorem z50 (mask w : Word) : mask ^^^ (mask ^^^ w) = w := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
theorem z81 (mask w : Word) : ze7 mask (mask ^^^ w) = ze7 mask w := by
  unfold ze7
  rw [z50]
  by_cases h : w < mask ^^^ w
  · have h' : ¬(mask ^^^ w < w) := Nat.lt_asymm h
    simp [h, h']
  · by_cases h' : mask ^^^ w < w
    · simp [h, h']
    · have eq : w = mask ^^^ w := Nat.le_antisymm (Nat.le_of_not_lt h') (Nat.le_of_not_lt h)
      rw [if_neg h', if_neg h]; exact eq
theorem z61 (mask w : Word) : ze7 mask w = w ∨ ze7 mask w = mask ^^^ w := by
  unfold ze7; split <;> simp
theorem z7f (mask w : Word) : ze7 mask (ze7 mask w) = ze7 mask w := by
  rcases z61 mask w with h | h
  · rw [h, h]
  · rw [h, z81, h]
theorem z82 (mask : Word) : ze7 mask 0 = 0 := by
  unfold ze7
  rw [Nat.xor_zero]
  by_cases h : 0 < mask
  · rw [if_pos h]
  · have hm : mask = 0 := Nat.eq_zero_of_not_pos h
    rw [hm]; rfl
theorem z80 (mask : Word) : ze7 mask mask = 0 := by
  have h : ze7 mask (mask ^^^ 0) = ze7 mask 0 := z81 mask 0
  rwa [Nat.xor_zero, z82] at h
theorem zc1 {mask w : Word} (hw : zf5 mask w) : zf5 mask (mask ^^^ w) := by
  apply Nat.eq_of_testBit_eq; intro i
  have bit := congrArg (fun n : Nat => n.testBit i) hw
  simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
  cases hm : mask.testBit i <;> simp_all
theorem zb1 {mask w : Word} (hw : zf5 mask w) : zf5 mask (ze7 mask w) := by
  rcases z61 mask w with h | h
  · rw [h]; exact hw
  · rw [h]; exact zc1 hw
theorem zc4 {mask w : Word} (hp : zc3 mask w) : zc3 mask (mask ^^^ w) := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg (fun x => mask ^^^ x) h
    rw [z50, Nat.xor_zero] at this
    exact hp.2 this
  · intro h
    have := congrArg (fun x => mask ^^^ x) h
    rw [z50, Nat.xor_self] at this
    exact hp.1 this
theorem zb3 {mask w : Word} (hp : zc3 mask w) : zc3 mask (ze7 mask w) := by
  rcases z61 mask w with h | h
  · rw [h]; exact hp
  · rw [h]; exact zc4 hp
theorem z91 {mask a b : Word} (ma : zf5 mask a) (mb : zf5 mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  have bb := congrArg (fun n : Nat => n.testBit i) mb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at ba bb ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
theorem za8 {mask a b : Word} (ma : zf5 mask a) (mb : zf5 mask b) :
    mask ^^^ (a ||| b) = (mask ^^^ a) &&& (mask ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  have bb := congrArg (fun n : Nat => n.testBit i) mb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at ba bb ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
theorem z1a {mask a : Word} (ma : zf5 mask a) : a &&& (mask ^^^ a) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at ba ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> simp_all
theorem z26 {mask a : Word} (ma : zf5 mask a) : a ||| (mask ^^^ a) = mask := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at ba ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> simp_all
theorem z5f {mask a : Word} (ma : zf5 mask a) : a ||| mask = mask := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  simp only [Nat.testBit_and, Nat.testBit_or] at ba ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> simp_all
def AvBin (mask : Word) (bank : List Word) (w : Word) : Prop :=
  w = 0 ∨ w = mask ∨ w ∈ bank ∨ (mask ^^^ w) ∈ bank
theorem zce {mask : Word} {bank : List Word} {w : Word}
    (h : AvBin mask bank w) : AvBin mask bank (mask ^^^ w) := by
  rcases h with rfl | hmask | hm | hm
  · exact Or.inr (Or.inl (Nat.xor_zero mask))
  · rw [hmask]; exact Or.inl (Nat.xor_self mask)
  · exact Or.inr (Or.inr (Or.inr (by rwa [z50])))
  · exact Or.inr (Or.inr (Or.inl hm))
theorem z89 {mask : Word} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvBin mask big x) (av : AvBin mask small w) : AvBin mask big w := by
  rcases av with rfl | rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
  · simpa [z50] using zce (sub (mask ^^^ w) h)
theorem za1 {mask : Word} {bank : List Word} {w : Word}
    (h : z68 mask bank w) : AvBin mask bank w := by
  rcases h with rfl | rfl | hm
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl hm))
theorem z97 {mask : Word} {bank : List Word} {w : Word}
    (all : ∀ x ∈ bank, zf5 mask x) (av : AvBin mask bank w) : zf5 mask w := by
  rcases av with rfl | rfl | hm | hm
  · simp [zf5]
  · simp [zf5]
  · exact all _ hm
  · simpa [z50] using zc1 (all _ hm)
def ze9 (mask : Word) (bank : List Word) (out : Word) : Prop :=
  ∃ a b, AvBin mask bank a ∧ AvBin mask bank b ∧ (out = a &&& b ∨ out = a ||| b)
theorem z5b {mask : Word} {small big : List Word} {out : Word}
    (sub : ∀ x ∈ small, AvBin mask big x) (g : ze9 mask small out) : ze9 mask big out := by
  rcases g with ⟨a, b, ha, hb, eq⟩
  exact ⟨a, b, z89 sub ha, z89 sub hb, eq⟩
theorem z5e {mask : Word} {bank : List Word} {out : Word}
    (all : ∀ x ∈ bank, zf5 mask x) (g : ze9 mask bank out) : zf5 mask out := by
  rcases g with ⟨a, b, ha, hb, rfl | rfl⟩
  · have ma := z97 all ha; have mb := z97 all hb
    simp only [zf5] at ma mb ⊢; rw [Nat.land_assoc, mb]
  · have ma := z97 all ha; have mb := z97 all hb
    apply Nat.eq_of_testBit_eq; intro i
    have ba := congrArg (fun n : Nat => n.testBit i) ma
    have bb := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at ba bb ⊢
    cases hm : mask.testBit i <;> simp_all
def z69 (mask : Word) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => ze9 mask roots w ∧ z69 mask (w :: roots) ws
def BinLower (mask : Word) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, z69 mask roots values →
    AvBin mask (values ++ roots) target → minimum ≤ values.length
theorem z36 {mask : Word} {small big values : List Word}
    (supply : ∀ w ∈ small, AvBin mask big w) (build : z69 mask small values) :
    z69 mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨z5b supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
    · exact z89 (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (supply _ hw)
theorem z35 {mask : Word} {roots first second : List Word}
    (left : z69 mask roots first)
    (right : z69 mask (first ++ roots) second) :
    z69 mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    exact z36 (fun x hx => Or.inr (Or.inr (Or.inl (by
      simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hx)))) right
def zf6 (mask : Word) (op : Nat) (a b : Word) : Word :=
  if op == 0 then a &&& b
  else if op == 1 then a ||| b
  else if op == 2 then a &&& (mask ^^^ b)
  else (mask ^^^ a) &&& b
def zc2 (mask : Word) (op : Nat) (a b : Word) : Word :=
  ze7 mask (zf6 mask op a b)
def zf3 (op : Nat) : Nat :=
  if op == 2 then 3 else if op == 3 then 2 else op
theorem zc9 {op : Nat} (h : op < 4) : zf3 op < 4 := by
  unfold zf3
  split
  · decide
  · split
    · decide
    · exact h
theorem za2 (mask : Word) {op : Nat} (hop : op < 4) (a b : Word) :
    zf6 mask (zf3 op) b a = zf6 mask op a b := by
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [zf6, zf3, Nat.land_comm, Nat.lor_comm]
theorem z48 (mask : Word) {op : Nat} (hop : op < 4) (a b : Word) :
    zc2 mask (zf3 op) b a = zc2 mask op a b := by
  unfold zc2; rw [za2 mask hop]
theorem z23 {mask : Word} {bank : List Word} {op : Nat} {a b : Word}
    (hop : op < 4) (ma : zf5 mask a) (mb : zf5 mask b)
    (ha : AvBin mask bank a) (hb : AvBin mask bank b) :
    ze9 mask bank (zc2 mask op a b) := by
  have hna := zce ha
  have hnb := zce hb
  have mna := zc1 ma
  have mnb := zc1 mb
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  unfold zc2
  rcases z61 mask (zf6 mask op a b) with heq | heq
  · rw [heq]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨a, b, ha, hb, Or.inl rfl⟩
    · exact ⟨a, b, ha, hb, Or.inr rfl⟩
    · exact ⟨a, mask ^^^ b, ha, hnb, Or.inl rfl⟩
    · exact ⟨mask ^^^ a, b, hna, hb, Or.inl rfl⟩
  · rw [heq]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨mask ^^^ a, mask ^^^ b, hna, hnb, Or.inr (z91 ma mb)⟩
    · exact ⟨mask ^^^ a, mask ^^^ b, hna, hnb, Or.inl (za8 ma mb)⟩
    · refine ⟨mask ^^^ a, b, hna, hb, Or.inr ?_⟩
      change mask ^^^ (a &&& (mask ^^^ b)) = (mask ^^^ a) ||| b
      rw [z91 ma mnb, z50]
    · refine ⟨a, mask ^^^ b, ha, hnb, Or.inr ?_⟩
      change mask ^^^ ((mask ^^^ a) &&& b) = a ||| (mask ^^^ b)
      rw [z91 mna mb, z50]
def LiveBin (mask target : Word) : Nat → Finset Word → Prop
  | 0, S => S = {ze7 mask target} ∧ zc3 mask target
  | k + 1, S =>
    ∃ (U : Finset Word) (a b : Word) (op : Nat),
      op < 4 ∧ S = insert a (insert b U) ∧
      zc3 mask a ∧ zc3 mask b ∧ a ≠ b ∧
      ze7 mask a = a ∧ ze7 mask b = b ∧
      zc2 mask op a b ∉ insert a (insert b U) ∧
      LiveBin mask target k (insert (zc2 mask op a b) U)
theorem LiveBin.stop {mask target : Word} (hp : zc3 mask target) :
    LiveBin mask target 0 {ze7 mask target} := ⟨rfl, hp⟩
theorem LiveBin.step {mask target : Word} {k : Nat} {U : Finset Word} {a b : Word} {op : Nat}
    (hop : op < 4) (ha : zc3 mask a) (hb : zc3 mask b) (hab : a ≠ b)
    (na : ze7 mask a = a) (nb : ze7 mask b = b)
    (hfresh : zc2 mask op a b ∉ insert a (insert b U))
    (tail : LiveBin mask target k (insert (zc2 mask op a b) U)) :
    LiveBin mask target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, op, hop, rfl, ha, hb, hab, na, nb, hfresh, tail⟩
theorem LiveBin.ind {mask target : Word}
    {motive : ∀ (k : Nat) (S : Finset Word), LiveBin mask target k S → Prop}
    (stop : ∀ (hp : zc3 mask target), motive 0 {ze7 mask target} (LiveBin.stop hp))
    (step : ∀ {k : Nat} {U : Finset Word} {a b : Word} {op : Nat}
      (hop : op < 4) (ha : zc3 mask a) (hb : zc3 mask b) (hab : a ≠ b)
      (na : ze7 mask a = a) (nb : ze7 mask b = b)
      (hfresh : zc2 mask op a b ∉ insert a (insert b U))
      (tail : LiveBin mask target k (insert (zc2 mask op a b) U)),
      motive k (insert (zc2 mask op a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (LiveBin.step hop ha hb hab na nb hfresh tail))
    {k : Nat} {S : Finset Word} (h : LiveBin mask target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, op, hop, rfl, ha, hb, hab, na, nb, hf, tail⟩ := h
    exact step hop ha hb hab na nb hf tail (ih tail)
theorem z95 {mask target : Word} {k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S) : ∀ a ∈ S, zc3 mask a ∧ ze7 mask a = a := by
  induction h using LiveBin.ind with
  | stop hp =>
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨zb3 hp, z7f mask target⟩
  | step hop ha hb hab na nb hf tail ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨⟨ha, na⟩, ⟨hb, nb⟩, fun w hw => ih w (Finset.mem_insert_of_mem hw)⟩
theorem zae {mask target : Word} {k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S) : S.card ≤ k + 1 := by
  induction h using LiveBin.ind with
  | stop => simp
  | @step k U a b op hop ha hb hab na nb hf tail ih =>
    have hu : zc2 mask op a b ∉ U := fun hm =>
      hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    omega
def zb7 (mask : Word) (nws : List Word) (w : Word) : Prop :=
  ∃ op a b, op < 4 ∧ a ∈ nws ∧ b ∈ nws ∧ zc3 mask a ∧ zc3 mask b ∧
    ze7 mask a = a ∧ ze7 mask b = b ∧ a ≠ b ∧ w = zc2 mask op a b
theorem z3b {mask : Word} {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, zf5 mask w) (g : ze9 mask bank out) :
    zf4 mask (bank.map (ze7 mask)) (ze7 mask out) ∨
    zb7 mask (bank.map (ze7 mask)) (ze7 mask out) := by
  let nbank := bank.map (ze7 mask)
  have c0 : zf4 mask nbank 0 := Or.inr fun h => h.1 rfl
  have cnorm (x : Word) (hx : AvBin mask bank x) :
      x = 0 ∨ x = mask ∨ (ze7 mask x ∈ nbank ∧ zc3 mask (ze7 mask x)) := by
    by_cases hz : x = 0
    · exact Or.inl hz
    by_cases hm : x = mask
    · exact Or.inr (Or.inl hm)
    have hp : zc3 mask x := ⟨hz, hm⟩
    refine Or.inr (Or.inr ⟨?_, zb3 hp⟩)
    rcases (hx.resolve_left hz).resolve_left hm with hmem | hmem
    · exact List.mem_map_of_mem hmem
    · rw [← z81]; exact List.mem_map_of_mem hmem
  rcases g with ⟨a, b, ha, hb, eq⟩
  have ma := z97 all ha
  have mb := z97 all hb
  have trivial_word (w : Word) (hw : AvBin mask bank w) : zf4 mask nbank (ze7 mask w) := by
    rcases cnorm w hw with rfl | rfl | ⟨hm, _⟩
    · rw [z82]; exact c0
    · rw [z80]; exact c0
    · exact Or.inl hm
  rcases cnorm a ha with rfl | rfl | ⟨hma, pa⟩
  · rcases eq with rfl | rfl
    · simp only [Nat.zero_and, z82]; exact Or.inl c0
    · simp only [Nat.zero_or]; exact Or.inl (trivial_word b hb)
  · rcases eq with rfl | rfl
    · rw [Nat.land_comm, mb]; exact Or.inl (trivial_word b hb)
    · rw [Nat.lor_comm, z5f mb, z80]; exact Or.inl c0
  rcases cnorm b hb with rfl | rfl | ⟨hmb, pb⟩
  · rcases eq with rfl | rfl
    · simp only [Nat.and_zero, z82]; exact Or.inl c0
    · simp only [Nat.or_zero]; exact Or.inl (trivial_word a ha)
  · rcases eq with rfl | rfl
    · rw [ma]; exact Or.inl (trivial_word a ha)
    · rw [z5f ma, z80]; exact Or.inl c0
  let na := ze7 mask a
  let nb := ze7 mask b
  have mna : zf5 mask na := zb1 ma
  have mnb : zf5 mask nb := zb1 mb
  by_cases same : na = nb
  · have hrel : b = a ∨ b = mask ^^^ a := by
      rcases z61 mask a with ea | ea <;> rcases z61 mask b with eb | eb
      · left; exact eb.symm.trans (same.symm.trans ea)
      · right
        have h1 : a = mask ^^^ b := ea.symm.trans (same.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1
        rw [z50] at this; exact this.symm
      · right; exact eb.symm.trans (same.symm.trans ea)
      · left
        have h1 : mask ^^^ a = mask ^^^ b := ea.symm.trans (same.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1
        rw [z50, z50] at this; exact this.symm
    rcases hrel with rfl | rfl <;> rcases eq with rfl | rfl
    · rw [Nat.and_self]; exact Or.inl (Or.inl hma)
    · rw [Nat.or_self]; exact Or.inl (Or.inl hma)
    · rw [z1a ma, z82]; exact Or.inl c0
    · rw [z26 ma, z80]; exact Or.inl c0
  have ea : a = na ∨ a = mask ^^^ na := by
    rcases z61 mask a with h | h
    · exact Or.inl h.symm
    · right; have := congrArg (fun z => mask ^^^ z) h; rw [z50] at this; exact this.symm
  have eb : b = nb ∨ b = mask ^^^ nb := by
    rcases z61 mask b with h | h
    · exact Or.inl h.symm
    · right; have := congrArg (fun z => mask ^^^ z) h; rw [z50] at this; exact this.symm
  have mkWit (op : Nat) (hop : op < 4) (heq : ze7 mask out = zc2 mask op na nb) :
      zb7 mask nbank (ze7 mask out) :=
    ⟨op, na, nb, hop, hma, hmb, pa, pb, z7f mask a, z7f mask b, same, heq⟩
  right
  rcases eq with hout | hout <;> rcases ea with hea | hea <;> rcases eb with heb | heb
  · exact mkWit 0 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 2 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 3 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 1 (by decide) (by rw [hout, hea, heb, ← za8 mna mnb, z81]; rfl)
  · exact mkWit 1 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 3 (by decide) (by
      have h1 : mask ^^^ ((mask ^^^ na) &&& nb) = na ||| (mask ^^^ nb) := by
        rw [z91 (zc1 mna) mnb, z50]
      rw [hout, hea, heb, ← h1, z81]; rfl)
  · exact mkWit 2 (by decide) (by
      have h1 : mask ^^^ (na &&& (mask ^^^ nb)) = (mask ^^^ na) ||| nb := by
        rw [z91 mna (zc1 mnb), z50]
      rw [hout, hea, heb, ← h1, z81]; rfl)
  · exact mkWit 0 (by decide) (by rw [hout, hea, heb, ← z91 mna mnb, z81]; rfl)
theorem zf1 {mask target : Word} {nws : List Word} {z : Word} {k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S)
    (hz : zf4 mask nws z ∨ zb7 mask nws z) (sub : ∀ a ∈ S, a ∈ nws ++ [z]) :
    ∃ k' S', k' ≤ k + 1 ∧ LiveBin mask target k' S' ∧ ∀ a ∈ S', a ∈ nws := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ nws
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      rcases (by simpa using sub a ha : a ∈ nws ∨ a = z) with hu | rfl
      · exact hu
      · exact hw
    · have hp := (z95 h z hm).1
      rcases hz with hr | ⟨op, a, b, hop, ha, hb, pa, pb, na, nb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (zc2 mask op a b)
        have ht : LiveBin mask target k (insert (zc2 mask op a b) U) := by
          simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ nws := by
          intro v hv
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hmem
        have hf : zc2 mask op a b ∉ insert a (insert b U) := by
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
theorem z59 {mask target : Word} {roots values : List Word}
    (all : ∀ w ∈ roots, zf5 mask w) (builds : z69 mask roots values)
    (hit : AvBin mask (values ++ roots) target) (p : zc3 mask target) :
    ∃ k S, k ≤ values.length ∧ LiveBin mask target k S ∧ ∀ w ∈ S, w ∈ roots.map (ze7 mask) := by
  have hm : ze7 mask target ∈ (values ++ roots).map (ze7 mask) := by
    rcases (hit.resolve_left p.1).resolve_left p.2 with hmem | hmem
    · exact List.mem_map_of_mem hmem
    · rw [← z81]; exact List.mem_map_of_mem hmem
  induction values generalizing roots with
  | nil =>
    exact ⟨0, {ze7 mask target}, Nat.zero_le _, LiveBin.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, zf5 mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact z5e all builds.1
      · exact all _ hv
    have ht : AvBin mask (ws ++ w :: roots) target := by
      rcases hit with rfl | rfl | hmem | hmem
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hmem)))
      · exact Or.inr (Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hmem)))
    have hm' : ze7 mask target ∈ (ws ++ w :: roots).map (ze7 mask) := by
      rcases (ht.resolve_left p.1).resolve_left p.2 with hmem | hmem
      · exact List.mem_map_of_mem hmem
      · rw [← z81]; exact List.mem_map_of_mem hmem
    obtain ⟨k, S, hk, live, sub⟩ := ih next builds.2 ht hm'
    have available : ∀ v ∈ S, v ∈ roots.map (ze7 mask) ++ [ze7 mask w] := by
      intro v h
      simpa [List.map_cons, or_comm] using sub v h
    obtain ⟨k', S', hk', hl, hsub⟩ := zf1 live (z3b all builds.1) available
    exact ⟨k', S', by simp only [List.length_cons]; omega, hl, hsub⟩
theorem zb6 {i j mask w : Word} (m : ze1 i j mask) (hw : ze1 i j w) :
    ze1 i j (ze7 mask w) := by
  rcases z61 mask w with h | h
  · rw [h]; exact hw
  · rw [h]; simp only [ze1, Nat.testBit_xor] at m hw ⊢; rw [m, hw]
theorem z7c {mask target : Word} {i j k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S) (m : ze1 i j mask)
    (all : ∀ w ∈ S, ze1 i j w) : ze1 i j target := by
  induction h using LiveBin.ind with
  | stop =>
    have hn := all _ (Finset.mem_singleton_self _)
    rcases z61 mask target with h | h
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
    · unfold zc2
      apply zb6 m
      have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have mm : mask.testBit i = mask.testBit j := m
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl <;>
        simp [zf6, ze1, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, aa, bb, mm]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem z18 {mask goal : Word} {ws : List Word} {k : Nat}
    (goalMask : zf5 mask goal) (live : LiveBin mask goal k ws.toFinset) :
    z90 false ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : z90 false ws goal (mask ^^^ goal) = false := by
    cases h : z90 false ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, agree⟩ := z2e openPair
  have pm := z62 goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => z62 goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  have same := z7c live (pm.trans nm.1.symm) (fun w hw => by
    simpa [ze1] using agree w (List.mem_toFinset.mp hw))
  simp [ze1, hp, nm.2] at same
theorem z11 {mask target : Word} {stock : List Word} {entry : Witness}
    {S : Finset Word} {k : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock.map (ze7 mask)) (live : LiveBin mask target k S) :
    ze7 mask (zb5 entry) ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp, mn⟩, tp⟩, tn⟩, unequal⟩, rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, ze1 p n x := by
    intro x hx
    obtain ⟨orig, omem, rfl⟩ := List.mem_map.mp (sub x hx)
    have horig : orig ≠ w := fun e => no (by simpa [zb5, e] using hx)
    have h := List.all_eq_true.mp rest orig omem
    have hag : ze1 p n orig := by simpa [horig, ze1] using h
    exact zb6 (mp.trans mn.symm) hag
  have agree := z7c live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [ze1, tp, falseBit] at agree
def z8c (m g : Word) : Nat → Finset Word → Prop
  | 0, s => g ∈ s ∨ (m ^^^ g) ∈ s
  | n + 1, s => z8c m g n s ∨
      ∃ a b, (a ∈ s ∨ m ^^^ a ∈ s) ∧ (b ∈ s ∨ m ^^^ b ∈ s) ∧
        ∃ d : Bool, z8c m g n (insert (zea d a b) s)
theorem z86 {m g : Word} {n : Nat} {s q : Finset Word}
    (sub : ∀ w ∈ s, w ∈ q ∨ m ^^^ w ∈ q) (h : z8c m g n s) : z8c m g n q := by
  induction n generalizing s q with
  | zero =>
    rcases h with h1 | h1
    · exact sub g h1
    · rcases sub (m ^^^ g) h1 with h2 | h2
      · exact Or.inr h2
      · rw [z50] at h2; exact Or.inl h2
  | succ n ih =>
    have subPair {x : Word} (hx : x ∈ s ∨ m ^^^ x ∈ s) : x ∈ q ∨ m ^^^ x ∈ q := by
      rcases hx with h1 | h1
      · exact sub x h1
      · rcases sub (m ^^^ x) h1 with h2 | h2
        · exact Or.inr h2
        · rw [z50] at h2; exact Or.inl h2
    rcases h with h | ⟨a, b, ha, hb, d, h⟩
    · exact Or.inl (ih sub h)
    · refine Or.inr ⟨a, b, subPair ha, subPair hb, d, ih ?_ h⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inl (Finset.mem_insert_self _ _)
      · rcases sub w hw with hq | hq
        · exact Or.inl (Finset.mem_insert_of_mem hq)
        · exact Or.inr (Finset.mem_insert_of_mem hq)
theorem z29 {mask goal n : Nat} {pool : Finset Word} {bank : List Word}
    (h : z8c mask goal n pool) (supply : ∀ w ∈ pool, AvBin mask bank w) :
    ∃ values, values.length ≤ n ∧ z69 mask bank values ∧
      AvBin mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero =>
    refine ⟨[], Nat.le_refl _, trivial, ?_⟩
    rcases h with h1 | h1
    · exact supply goal h1
    · simpa [z50] using zce (supply _ h1)
  | succ n ih =>
    have supPair {w : Word} (hw : w ∈ pool ∨ mask ^^^ w ∈ pool) : AvBin mask bank w := by
      rcases hw with h1 | h1
      · exact supply w h1
      · simpa [z50] using zce (supply _ h1)
    rcases h with h | ⟨a, b, ha, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · let w := zea d a b
      have g : ze9 mask bank w :=
        ⟨a, b, supPair ha, supPair hb, by cases d <;> simp [w, zea]⟩
      have growing : ∀ v ∈ insert w pool, AvBin mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
        · exact z89 (fun _ hh => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hh)))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih h growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      exact z89 (fun x hx => Or.inr (Or.inr (Or.inl (by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)))) hit
theorem zd0 {mask m : Word} (sub : mask &&& m = m) {op : Nat} (hop : op < 4) (a b : Word) :
    zf6 mask op a b &&& m = zf6 m op (a &&& m) (b &&& m) := by
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · exact zd1 m a b false
  · exact zd1 m a b true
  · change (a &&& (mask ^^^ b)) &&& m = (a &&& m) &&& (m ^^^ (b &&& m))
    rw [← zf7 sub b]; exact zd1 m a (mask ^^^ b) false
  · change ((mask ^^^ a) &&& b) &&& m = (m ^^^ (a &&& m)) &&& (b &&& m)
    rw [← zf7 sub a]; exact zd1 m (mask ^^^ a) b false
theorem zf8 {mask m : Word} (sub : mask &&& m = m) (a : Word) :
    zc0 m (ze7 mask a) ↔ zc0 m a := by
  rcases z61 mask a with h | h
  · rw [h]
  · rw [h]; exact zfc sub a
theorem zd5 {mask m : Word} (sub : mask &&& m = m) {op : Nat} (hop : op < 4) {a b : Word}
    (ha : zc0 m a) (hb : zc0 m b) : zc0 m (zc2 mask op a b) := by
  rw [zc2, zf8 sub]
  unfold zc0 at *
  rw [zd0 sub hop]
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;>
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [zf6, ha, hb]
theorem z9d {mask m : Word} (sub : mask &&& m = m) {op : Nat} (hop : op < 4) {a b : Word}
    (h : zc0 m a ∨ zc0 m b) :
    zf6 mask op a b &&& m = 0 ∨ zf6 mask op a b &&& m = m ∨
    zf6 mask op a b &&& m = a &&& m ∨ zf6 mask op a b &&& m = m ^^^ (a &&& m) ∨
    zf6 mask op a b &&& m = b &&& m ∨ zf6 mask op a b &&& m = m ^^^ (b &&& m) := by
  rw [zd0 sub hop]
  have top1 (x : Word) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]; simp
  have top2 (x : Word) : m ||| (x &&& m) = m := by rw [Nat.lor_comm]; exact z5f (z9b m x)
  have top3 (x : Word) : (m ^^^ (x &&& m)) &&& m = m ^^^ (x &&& m) :=
    zc1 (z9b m x)
  have right1 (x : Word) : (x &&& m) &&& m = x &&& m := z9b m x
  have right2 (x : Word) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  have right3 (x : Word) : m &&& (m ^^^ (x &&& m)) = m ^^^ (x &&& m) := by
    rw [Nat.land_comm]; exact top3 x
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> rcases h with (ha | ha) | (hb | hb) <;>
    simp [zf6, *, top1, top2, top3, right1, right2, right3]
theorem z5c {mask goal : Word} {k : Nat} {s : Finset Word}
    (run : LiveBin mask goal k s) (m : Word) (submask : mask &&& m = m)
    (properGoal : ¬ zc0 m goal) :
    ∃ n, n + (zeb m s).card ≤ k ∧ z8c m (goal &&& m) n (z63 m s) := by
  induction run using LiveBin.ind with
  | stop =>
    refine ⟨0, ?_, ?_⟩
    · have pgn : ¬ zc0 m (ze7 mask goal) := by rwa [zf8 submask]
      simp only [zeb, Finset.filter_singleton, pgn, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · rcases z61 mask goal with h | h
      · left; simp [z63, z9e, h]
      · right; rw [← zf7 submask goal, ← h]; simp [z63, z9e]
  | @step k u a b op hop pa pb ab na nb fresh tail ih =>
    let v := zc2 mask op a b
    obtain ⟨n, cap, built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n + (zeb m (insert v u)).card ≤ k at cap
    rw [zfb nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    have hv_rel : v &&& m = zf6 mask op a b &&& m ∨
        v &&& m = m ^^^ (zf6 mask op a b &&& m) := by
      rcases z61 mask (zf6 mask op a b) with h | h
      · left; simp [v, zc2, h]
      · right; simp [v, zc2, h, zf7 submask]
    by_cases simple : zc0 m a ∨ zc0 m b
    · have budget : n + (zeb m (insert a (insert b u))).card ≤ k + 1 := by
        by_cases fa : zc0 m a <;> by_cases fb : zc0 m b <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | have vf : zc0 m v := zd5 submask hop fa fb; simp only [vf, ite_true] at cap; omega | omega | tauto
      refine ⟨n, budget, z86 ?_ built⟩
      intro w hw
      simp only [z63, zfd, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | rfl | h
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · have sc := z9d submask hop simple
        rcases hv_rel with e | e <;> rw [e]
        · rcases sc with c | c | c | c | c | c <;> rw [c]
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (by rw [z50]; exact Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (by rw [z50]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rcases sc with c | c | c | c | c | c <;> rw [c]
          · exact Or.inl (Or.inr (Or.inl (Nat.xor_zero m)))
          · exact Or.inl (Or.inl (Nat.xor_self m))
          · exact Or.inr (by rw [z50]; exact Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (by rw [z50]; exact Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (by rw [z50]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inl (by rw [z50]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · have fa : ¬zc0 m a := fun h => simple (Or.inl h)
      have fb : ¬zc0 m b := fun h => simple (Or.inr h)
      simp only [fa, fb, ite_false] at ca cb
      have ha_in : a &&& m ∈ z63 m (insert a (insert b u)) := by simp [z63, zfd]
      have hb_in : b &&& m ∈ z63 m (insert a (insert b u)) := by simp [z63, zfd]
      have hna_in : m ^^^ (m ^^^ (a &&& m)) ∈ z63 m (insert a (insert b u)) := by
        rwa [z50]
      have hnb_in : m ^^^ (m ^^^ (b &&& m)) ∈ z63 m (insert a (insert b u)) := by
        rwa [z50]
      have mkStep {a' b' : Word} {d : Bool}
          (ha' : a' ∈ z63 m (insert a (insert b u)) ∨ m ^^^ a' ∈ z63 m (insert a (insert b u)))
          (hb' : b' ∈ z63 m (insert a (insert b u)) ∨ m ^^^ b' ∈ z63 m (insert a (insert b u)))
          (heq : zf6 mask op a b &&& m = zea d a' b') :
          ∃ n', n' + (zeb m (insert a (insert b u))).card ≤ k + 1 ∧
            z8c m (goal &&& m) n' (z63 m (insert a (insert b u))) := by
        refine ⟨n + 1, by omega, Or.inr ⟨a', b', ha', hb', d, z86 ?_ built⟩⟩
        intro w hw
        simp only [z63, zfd, Finset.mem_insert] at hw ⊢
        rcases hw with rfl | rfl | rfl | h
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · rcases hv_rel with e | e
          · exact Or.inl (Or.inl (e.trans heq))
          · exact Or.inr (by rw [e, z50]; exact Or.inl heq)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · exact mkStep (d := false) (Or.inl ha_in) (Or.inl hb_in) (zd0 (op := 0) submask (by decide) a b)
      · exact mkStep (d := true) (Or.inl ha_in) (Or.inl hb_in) (zd0 (op := 1) submask (by decide) a b)
      · exact mkStep (d := false) (Or.inl ha_in) (Or.inr hnb_in) (zd0 (op := 2) submask (by decide) a b)
      · exact mkStep (d := false) (Or.inr hna_in) (Or.inl hb_in) (zd0 (op := 3) submask (by decide) a b)
def z99 (mask w : Word) : Word :=
  dagForceWord (mask ^^^ w) (fun c => if Nat.blt w c then w else c)
theorem z49 (mask w : Word) : z99 mask w = ze7 mask w := by
  simp [z99, ze7, z55, Nat.blt_eq]
def z60 (mask op x y : Word) : Word :=
  z99 mask (zf6 mask op x y)
theorem z2f (mask op x y : Word) : z60 mask op x y = zc2 mask op x y :=
  z49 mask (zf6 mask op x y)
def z51 (bank : List Word) (v : Word) : Bool :=
  v == 0 || bank.contains v
theorem z13 {mask : Word} {orig bank : List Word} {w : Word}
    (mw : zf5 mask w) (hbank : ∀ x ∈ bank, AvBin mask orig x)
    (h : z51 bank (ze7 mask w) = true) : AvBin mask orig w := by
  simp only [z51, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with hz | hm
  · rcases z61 mask w with e | e
    · exact Or.inl (e.symm.trans hz)
    · have : mask ^^^ w = 0 := e.symm.trans hz
      have h1 : w = mask := by
        have h2 := congrArg (fun z => mask ^^^ z) this
        rw [z50, Nat.xor_zero] at h2
        exact h2
      exact Or.inr (Or.inl h1)
  · have hav := hbank _ hm
    rcases z61 mask w with e | e
    · rwa [e] at hav
    · rw [e] at hav
      have := zce hav
      rwa [z50] at this
def z85 (mask : Word) (nstock needed : List Word) (word : Word) : List Word :=
  dagForceWord (z99 mask (word &&& mask)) (fun v =>
    if z51 nstock v || needed.contains v then needed else v :: needed)
def z4b (mask : Word) (nstock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (z85 mask nstock seen word)) words) []
def z30 (mask : Word) (nstock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (dagForceWord (z99 mask (out &&& mask)) (fun vo =>
        if seen.contains vo then
          z85 mask nstock (z85 mask nstock seen a) b else seen)))
    history start
def z31 (mask : Word) (nbank : List Word) (v ma mb : Word) : Bool :=
  z51 nbank (z99 mask ma) && z51 nbank (z99 mask mb) &&
    (v == z99 mask (ma &&& mb) || v == z99 mask (ma ||| mb) ||
     v == z99 mask (ma &&& (mask ^^^ mb)) || v == z99 mask ((mask ^^^ ma) &&& mb))
theorem zd {mask : Word} {orig nbank : List Word} {v ma mb : Word}
    (hma : zf5 mask ma) (hmb : zf5 mask mb)
    (hbank : ∀ x ∈ nbank, AvBin mask orig x)
    (h : z31 mask nbank v ma mb = true) : ze9 mask orig v := by
  simp only [z31, z49, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨ha, hb⟩, eq⟩ := h
  have havA := z13 hma hbank ha
  have havB := z13 hmb hbank hb
  rcases eq with ((rfl | rfl) | rfl) | rfl
  · exact z23 (op := 0) (by decide) hma hmb havA havB
  · exact z23 (op := 1) (by decide) hma hmb havA havB
  · exact z23 (op := 2) (by decide) hma hmb havA havB
  · exact z23 (op := 3) (by decide) hma hmb havA havB
def z32 (mask : Word) (needed : List Word) : List (Word × Word × Word) → List Word → List Word
  | [], _ => []
  | (w, a, b) :: rs, nbank =>
      dagForceWord (z99 mask (w &&& mask)) (fun v =>
        if needed.contains v && !z51 nbank v then
          dagForceWord (a &&& mask) (fun ma =>
            dagForceWord (b &&& mask) (fun mb =>
              if z31 mask nbank v ma mb then
                v :: z32 mask needed rs (v :: nbank)
              else z32 mask needed rs nbank))
        else z32 mask needed rs nbank)
theorem z8 (mask : Word) (needed : List Word) (recipes : List (Word × Word × Word))
    (orig nbank : List Word) (hbank : ∀ x ∈ nbank, AvBin mask orig x) :
    z69 mask orig (z32 mask needed recipes nbank) ∧
      ∀ x ∈ z32 mask needed recipes nbank, x ∈ z32 mask needed recipes nbank := by
  refine ⟨?_, fun _ h => h⟩
  induction recipes generalizing orig nbank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change z69 mask orig (dagForceWord (z99 mask (w &&& mask)) (fun v =>
      if needed.contains v && !z51 nbank v then
        dagForceWord (a &&& mask) (fun ma =>
          dagForceWord (b &&& mask) (fun mb =>
            if z31 mask nbank v ma mb then
              v :: z32 mask needed recipes (v :: nbank)
            else z32 mask needed recipes nbank))
      else z32 mask needed recipes nbank))
    simp only [z55, z49]
    split
    · split
      · rename_i h1 h2
        refine ⟨zd (z9b mask a) (z9b mask b) hbank h2, ?_⟩
        apply ih (ze7 mask (w &&& mask) :: orig) (ze7 mask (w &&& mask) :: nbank)
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
        · exact z89 (fun y hy => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hy)))) (hbank x hx)
      · exact ih orig nbank hbank
    · exact ih orig nbank hbank
def za (state : RowState) (bound : Bound) : Bool :=
  let (mask, nstock, lower, _) := bound
  let (fuel, ws, history) := state
  dagForceWord (fuel - zbb mask ws) (fun remaining =>
    if Nat.blt remaining lower then
      z70 (z4b mask nstock ws) (fun start =>
        if Nat.blt (start.length + remaining) lower then
          z70 (z30 mask nstock history start) (fun needed =>
            if Nat.blt (needed.length + remaining) lower then
              z70 (z32 mask needed history.reverse nstock) (fun replay =>
                Nat.blt (replay.length + remaining) lower &&
                  ws.all (fun w => dagForceWord (z99 mask (w &&& mask)) (fun v =>
                    z51 (replay ++ nstock) v)))
            else false)
        else false)
    else false)
def zb (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => za state bound || later) bounds
def z6 (target : Word) (bounds : List Bound) (cont : List Bound → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Bound → Bool) → Bool) (fun k => k [])
    (fun b _ next k =>
      dagForceWord b.1 (fun m' =>
        dagForceWord b.2.2.2 (fun g' =>
          if (target &&& m') == g' && g' != 0 && g' != m' then
            z70 (b.2.1.map (fun w => z99 m' w)) (fun nst' =>
              next (fun rest => k ((m', nst', b.2.2.1, g') :: rest)))
          else next k))) bounds) cont
theorem z2 (target : Word) (bounds : List Bound) (cont : List Bound → Bool) :
    z6 target bounds cont =
      cont ((bounds.filter (z37 target)).map (fun b => (b.1, b.2.1.map (ze7 b.1), b.2.2.1, b.2.2.2))) := by
  induction bounds generalizing cont with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨m, st, lo, g⟩ := b
    change dagForceWord m (fun m' => dagForceWord g (fun g' =>
      if (target &&& m') == g' && g' != 0 && g' != m' then
        z70 (st.map (fun w => z99 m' w)) (fun nst' =>
          z6 target bs (fun rest => cont ((m', nst', lo, g') :: rest)))
      else z6 target bs cont)) = _
    simp only [z55, z3e, List.filter_cons, z37]
    have hm : st.map (fun w => z99 m w) = st.map (ze7 m) := by
      congr 1; funext w; exact z49 m w
    by_cases hc : ((target &&& m) == g && g != 0 && g != m) = true
    · simp only [hc, ite_true, hm, List.map_cons]; exact ih _
    · simp only [Bool.not_eq_true] at hc; simp only [hc, Bool.false_eq_true, ite_false]; exact ih _
def ze (target : Word) (state : RowState) (bound : Bound) : Bool :=
  let (mask, nstock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - zbb mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        z70 (z4b mask nstock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            z70 (z30 mask nstock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                z70 (z32 mask needed history.reverse nstock) (fun replay =>
                  Nat.blt (replay.length + remaining) lower &&
                    ws.all (fun w => dagForceWord (z99 mask (w &&& mask)) (fun v =>
                      z51 (replay ++ nstock) v)))
              else false)
          else false)
      else false)
def z6a (mask : Word) (bank : List Word) (w : Word) : Bool :=
  w == 0 || w == mask || bank.contains w || bank.contains (mask ^^^ w)
theorem z1c {mask : Word} {bank : List Word} {v : Word} :
    z6a mask bank v = true ↔ AvBin mask bank v := by
  simp [z6a, AvBin, or_assoc]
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
def zcb (mask target : Word) (state : RowState) : Prop :=
  state.2.1.Nodup ∧ ∃ k, k ≤ state.1 ∧ LiveBin mask target k state.2.1.toFinset
theorem z4 {mask target : Word} {state : RowState} {bound : Bound}
    (known : BinLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : zcb mask target state) :
    ze target state (bound.1, bound.2.1.map (ze7 bound.1), bound.2.2.1, bound.2.2.2) = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveBin mask target k ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let nstock := stock.map (ze7 cut)
  let needed := z30 cut nstock history (z4b cut nstock ws)
  let replay := z32 cut needed history.reverse nstock
  simp only [ze, z55, z3e, z78, z49,
    Nat.blt_eq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  have hlen : replay.length + (fuel - zd6 cut ws) < minimum := Nat.blt_eq.mp length
  have pn : ¬zc0 cut target := by simpa [zc0, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := z5c live cut submask pn
  rw [← z77 cut nd] at hn
  change n + zd6 cut ws ≤ k at hn
  have hnst : ∀ x ∈ nstock, AvBin cut stock x := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    rcases z61 cut s with e | e
    · rw [e]; exact Or.inr (Or.inr (Or.inl hs))
    · rw [e]; exact Or.inr (Or.inr (Or.inr (by rwa [z50])))
  have hrep := (z8 cut needed history.reverse stock nstock hnst).1
  have hbank : ∀ x ∈ replay ++ nstock, AvBin cut (replay ++ stock) x := by
    intro x hx
    rcases List.mem_append.mp hx with hr | hs
    · exact Or.inr (Or.inr (Or.inl (List.mem_append_left stock hr)))
    · exact z89 (fun y hy => Or.inr (Or.inr (Or.inl (List.mem_append_right replay hy)))) (hnst x hs)
  have supply : ∀ w ∈ z63 cut ws.toFinset, AvBin cut (replay ++ stock) w := by
    intro w hw
    simp only [z63, z9e, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact z13 (z9b cut v) hbank (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := z29 build supply
  have both := z35 hrep built
  have hit : AvBin cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact z89 (fun v hv => Or.inr (Or.inr (Or.inl (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv)))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega
theorem z3 {mask target : Word} {bounds : List Bound} {state : RowState}
    (known : KnownBin bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hdr : ∀ b ∈ bounds, z37 target b = true)
    (viable : zcb mask target state) :
    zb (bounds.map (fun b => (b.1, b.2.1.map (ze7 b.1), b.2.2.1, b.2.2.2))) state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (za state (bound.1, bound.2.1.map (ze7 bound.1), bound.2.2.1, bound.2.2.2) ||
      zb (bounds.map (fun b => (b.1, b.2.1.map (ze7 b.1), b.2.2.1, b.2.2.2))) state) = false
    have h1 := z4 (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable
    have hh := hdr bound List.mem_cons_self
    have heq : za state (bound.1, bound.2.1.map (ze7 bound.1), bound.2.2.1, bound.2.2.2) =
        ze target state (bound.1, bound.2.1.map (ze7 bound.1), bound.2.2.1, bound.2.2.2) := by
      obtain ⟨f, ws, hist⟩ := state
      obtain ⟨m, st, lo, g⟩ := bound
      simp only [z37] at hh
      simp only [za, ze, hh, Bool.true_and]
    rw [heq, h1]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
      (fun b hb => hdr b (List.mem_cons_of_mem _ hb))
theorem z8d {m n : Word} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word}
    (supply : ∀ v ∈ roots, AvBin n bank (f v))
    {values : List Word} (h : z69 m roots values) :
    z69 n bank (values.map f) := by
  have av {bank roots : List Word} {v : Word}
      (src : ∀ v ∈ roots, AvBin n bank (f v))
      (h : AvBin m roots v) : AvBin n bank (f v) := by
    rcases h with rfl | rfl | hv | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
    · have h1 := src _ hv; rw [invert] at h1; simpa [z50] using zce h1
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
      · exact z89 (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (supply _ hw)
theorem zaf {m n : Word} (f : Word → Word)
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
    simpa using bound (values.map f) (z8d f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (Or.inl (List.mem_append_left _ (List.mem_map_of_mem hv))))
    · exact z89 (fun w hw => Or.inr (Or.inr (Or.inl (List.mem_append_right _ hw)))) (supply _ hr)
  · rcases List.mem_append.mp mem with hv | hr
    · have h1 : f (m ^^^ goal) ∈ values.map f ++ bank := List.mem_append_left _ (List.mem_map_of_mem hv)
      rw [invert] at h1
      exact Or.inr (Or.inr (Or.inr h1))
    · have h1 := supply _ hr
      rw [invert] at h1
      exact z89 (fun w hw => Or.inr (Or.inr (Or.inl (List.mem_append_right _ hw))))
        (by simpa [z50] using zce h1)
theorem z28 {oldMask : Word} {old new : List Word} {rename : Word → Word}
    (h : new.all (fun w => z6a oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvBin oldMask old (rename w) := by
  intro w hw
  exact z1c.mp (List.all_eq_true.mp h w hw)
def dagShiftCheckBin (width mask goal oldMask oldGoal : Word) (stock old : List Word) (move : WordMove) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && z57 mask move width 0 &&
    Nat.beq (ze2 mask move mask) oldMask && Nat.beq (ze2 mask move goal) oldGoal &&
    stock.all (fun w => z6a oldMask old (ze2 mask move w))
theorem dagShiftLowerBin {width mask goal oldMask oldGoal : Word} {stock old : List Word} {min : Nat}
    (move : WordMove) (origin : BinLower oldMask old oldGoal min)
    (ok : dagShiftCheckBin width mask goal oldMask oldGoal stock old move = true) :
    BinLower mask stock goal min := by
  simp only [dagShiftCheckBin, Bool.and_eq_true, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨bounded, unique⟩, masks⟩, goals⟩, supply⟩ := ok
  obtain ⟨andG, orG, xorG⟩ := z75 bounded unique
  have zero : ze2 mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr; rw [z56]; simp
  apply zaf (ze2 mask move) zero masks (fun w => by rw [xorG, masks]) andG orG (z28 supply)
  rwa [goals]
def z94 (a b op keep : Nat) : Nat := ((a * 64 + b) * 4 + op) * 4 + keep
theorem z24 {a b op keep : Nat} (hb : b < 64) (ho : op < 4) (hk : keep < 4) :
    z94 a b op keep % 4 = keep ∧
    z94 a b op keep / 4 % 4 = op ∧
    z94 a b op keep / (4 * 4 * 64) = a ∧
    z94 a b op keep / (4 * 4) % 64 = b := by
  unfold z94; omega
def normStock (mask : Word) (stock : List Word) : List Word :=
  List.rec [] (fun w _ rest => zbe (ze7 mask w) rest) stock
theorem z98 (mask : Word) (stock : List Word) :
    (normStock mask stock).toFinset = (stock.map (ze7 mask)).toFinset := by
  induction stock with
  | nil => simp [normStock]
  | cons w ws ih =>
    change (zbe (ze7 mask w) (normStock mask ws)).toFinset = _
    rw [z7b, ih]; simp
def z6e (mask token : Nat) (state : RowState) : Option RowState :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 4
  let a := token / (4 * 4 * 64)
  let b := (token / (4 * 4)) % 64
  if fuel == 0 || b ≥ ws.length || a ≥ b then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := zc2 mask op x y
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, zbe w rest, (w, x, y) :: history)
def z2d (mask : Word) (state : RowState) (a b op keep x y out : Nat) : Option RowState :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || a ≥ b then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    let rest := ze5 (keep.testBit 1) y (ze5 (keep.testBit 0) x ws)
    some (fuel - 1, zbe out rest, (out, x, y) :: history)
theorem z15 {mask a b op keep : Nat} {state : RowState}
    (hb : b < 64) (hop : op < 4) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    z2d mask state a b op keep x y (zc2 mask op x y) =
      z6e mask (z94 a b op keep) state := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨keepEq, opEq, aEq, bEq⟩ := z24 (a := a) hb hop hk
  simp only [z6e, z2d, ze5, keepEq, opEq, aEq, bEq]
def z42 (mask : Word) (m : WordMove) (ws : List Word) : List Word :=
  List.rec [] (fun w _ next => zbe (ze7 mask (zef m w)) next) ws
theorem z73 {mask : Word} {m : WordMove} {ws : List Word} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, zef m w = zf2 select w) :
    (z42 mask m ws).toFinset = ws.toFinset.image (fun w => ze7 mask (zf2 select w)) := by
  induction ws with
  | nil => simp [z42]
  | cons w ws ih =>
    change (zbe (ze7 mask (zef m w)) (z42 mask m ws)).toFinset = _
    rw [z7b, ih (fun u hu => agree _ (List.mem_cons_of_mem _ hu)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
def zd2 (mask : Word) (count : Nat) (states : Nat → Option RowState)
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
               | some m => saved.2.1 == z42 mask m state.2.1
theorem z25 {mask goal : Word} {select : Fin rows → Fin rows}
    (auto : ze8 mask goal select) (maskBounds : zf5 (fullMask rows) mask)
    {k : Nat} {S : Finset Word} (live : LiveBin mask goal k S)
    (masked : ∀ w ∈ S, zf5 mask w) :
    LiveBin mask goal k (S.image (fun w => ze7 mask (zf2 select w))) := by
  let g := zf2 select
  let f := fun w => ze7 mask (g w)
  have hmask : g mask = mask := auto.2.1
  have hxor (w : Word) : g (mask ^^^ w) = mask ^^^ g w := by dsimp only [g]; rw [zc8, auto.2.1]
  have fnrm (w : Word) : f (ze7 mask w) = f w := by
    rcases z61 mask w with h | h
    · rw [h]
    · simp only [f, h, hxor, z81]
  have injG {a b : Word} (ma : zf5 mask a) (mb : zf5 mask b) : g a = g b → a = b :=
    zc7 select auto.1 (zb0 maskBounds ma) (zb0 maskBounds mb)
  have injF {a b : Word} (ma : zf5 mask a) (mb : zf5 mask b)
      (na : ze7 mask a = a) (nb : ze7 mask b = b) (eq : f a = f b) : a = b := by
    have hrel : g a = g b ∨ g a = mask ^^^ g b := by
      rcases z61 mask (g a) with ea | ea <;> rcases z61 mask (g b) with eb | eb
      · left; exact ea.symm.trans (eq.trans eb)
      · right; exact ea.symm.trans (eq.trans eb)
      · right
        have h1 : mask ^^^ g a = g b := ea.symm.trans (eq.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1; rw [z50] at this; exact this
      · left
        have h1 : mask ^^^ g a = mask ^^^ g b := ea.symm.trans (eq.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1; rw [z50, z50] at this; exact this
    rcases hrel with h1 | h1
    · exact injG ma mb h1
    · rw [← hxor] at h1
      have h2 := injG ma (zc1 mb) h1
      rw [← na, h2, z81, nb]
  have properF {a : Word} (ma : zf5 mask a) (ha : zc3 mask a) : zc3 mask (f a) := by
    apply zb3
    exact ⟨fun eq => ha.1 (injG ma (by simp [zf5]) (eq.trans (zb4 select).symm)),
      fun eq => ha.2 (injG ma (by simp [zf5]) (eq.trans hmask.symm))⟩
  have freshImage {T : Finset Word} {v : Word} (hv : v ∉ T) (mv : zf5 mask v) (nv : ze7 mask v = v)
      (ms : ∀ w ∈ T, zf5 mask w) (ns : ∀ w ∈ T, ze7 mask w = w) : f v ∉ T.image f := by
    intro hw
    obtain ⟨w, hs, eq⟩ := Finset.mem_image.mp hw
    exact hv (injF (ms w hs) mv (ns w hs) nv eq ▸ hs)
  have opImage {a b : Word} (ma : zf5 mask a) (mb : zf5 mask b) {op : Nat} (hop : op < 4) :
      ∃ op', op' < 4 ∧ f (zc2 mask op a b) = zc2 mask op' (f a) (f b) := by
    have mfa : zf5 mask (f a) := zb1 (z5d hmask ma)
    have mfb : zf5 mask (f b) := zb1 (z5d hmask mb)
    have ga_rel : g a = f a ∨ g a = mask ^^^ f a := by
      rcases z61 mask (g a) with h | h
      · exact Or.inl h.symm
      · right; have := congrArg (fun z => mask ^^^ z) h; rw [z50] at this; exact this.symm
    have gb_rel : g b = f b ∨ g b = mask ^^^ f b := by
      rcases z61 mask (g b) with h | h
      · exact Or.inl h.symm
      · right; have := congrArg (fun z => mask ^^^ z) h; rw [z50] at this; exact this.symm
    have hstep : f (zc2 mask op a b) = ze7 mask (zf6 mask op (g a) (g b)) := by
      rw [zc2, fnrm]
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · simp [f, zf6, g, zc5]
      · simp [f, zf6, g, zdc]
      · simp [f, zf6, g, zc5, hxor]
      · simp [f, zf6, g, zc5, hxor]
    rw [hstep]
    have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
    rcases hcase with rfl | rfl | rfl | rfl <;> rcases ga_rel with hga | hga <;> rcases gb_rel with hgb | hgb
    · exact ⟨0, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨2, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨3, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨1, by decide, by rw [hga, hgb]; change ze7 mask ((mask ^^^ f a) &&& (mask ^^^ f b)) = _; rw [← za8 mfa mfb, z81]; rfl⟩
    · exact ⟨1, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨3, by decide, by
        rw [hga, hgb]; change ze7 mask (f a ||| (mask ^^^ f b)) = _
        have h1 : mask ^^^ ((mask ^^^ f a) &&& f b) = f a ||| (mask ^^^ f b) := by
          rw [z91 (zc1 mfa) mfb, z50]
        rw [← h1, z81]; rfl⟩
    · exact ⟨2, by decide, by
        rw [hga, hgb]; change ze7 mask ((mask ^^^ f a) ||| f b) = _
        have h1 : mask ^^^ (f a &&& (mask ^^^ f b)) = (mask ^^^ f a) ||| f b := by
          rw [z91 mfa (zc1 mfb), z50]
        rw [← h1, z81]; rfl⟩
    · exact ⟨0, by decide, by rw [hga, hgb]; change ze7 mask ((mask ^^^ f a) ||| (mask ^^^ f b)) = _; rw [← z91 mfa mfb, z81]; rfl⟩
    · exact ⟨2, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨0, by decide, by rw [hga, hgb]; change ze7 mask (f a &&& (mask ^^^ (mask ^^^ f b))) = _; rw [z50]; rfl⟩
    · exact ⟨1, by decide, by rw [hga, hgb]; change ze7 mask ((mask ^^^ f a) &&& (mask ^^^ f b)) = _; rw [← za8 mfa mfb, z81]; rfl⟩
    · exact ⟨3, by decide, by rw [hga, hgb]; change ze7 mask ((mask ^^^ f a) &&& (mask ^^^ (mask ^^^ f b))) = _; rw [z50]; rfl⟩
    · exact ⟨3, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨1, by decide, by rw [hga, hgb]; change ze7 mask ((mask ^^^ f a) &&& (mask ^^^ f b)) = _; rw [← za8 mfa mfb, z81]; rfl⟩
    · exact ⟨0, by decide, by rw [hga, hgb]; change ze7 mask ((mask ^^^ (mask ^^^ f a)) &&& f b) = _; rw [z50]; rfl⟩
    · exact ⟨2, by decide, by rw [hga, hgb]; change ze7 mask ((mask ^^^ (mask ^^^ f a)) &&& (mask ^^^ f b)) = _; rw [z50]; rfl⟩
  induction live using LiveBin.ind with
  | stop hp =>
    rw [Finset.image_singleton]
    have hfg : f (ze7 mask goal) = ze7 mask goal := by
      rw [fnrm]; simp only [f, g, auto.2.2]
    change LiveBin mask goal 0 {f (ze7 mask goal)}
    rw [hfg]
    exact LiveBin.stop hp
  | @step k U a b op hop pa pb ab na nb fresh tail ih =>
    let v := zc2 mask op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : zf5 mask v := by
      apply zb1
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · exact z5e (bank := [a, b]) (by simpa using And.intro ma mb)
          ⟨a, b, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inl rfl⟩
      · exact z5e (bank := [a, b]) (by simpa using And.intro ma mb)
          ⟨a, b, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inr rfl⟩
      · exact z5e (bank := [a, b]) (by simpa using And.intro ma mb)
          ⟨a, mask ^^^ b, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inr (by rw [z50]; simp))), Or.inl rfl⟩
      · exact z5e (bank := [a, b]) (by simpa using And.intro ma mb)
          ⟨mask ^^^ a, b, Or.inr (Or.inr (Or.inr (by rw [z50]; simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inl rfl⟩
    have hnew : ∀ w ∈ insert v U, zf5 mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have hns : ∀ w ∈ insert a (insert b U), ze7 mask w = w := fun w hw =>
      (z95 (LiveBin.step hop pa pb ab na nb fresh tail) w hw).2
    obtain ⟨op', hop', fve⟩ := opImage ma mb hop
    have ht := ih hnew
    have hf := freshImage fresh mv (z7f mask _) masked hns
    change LiveBin mask goal (k + 1) ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveBin mask goal k (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveBin.step hop' (properF ma pa) (properF mb pb)
      (fun h => ab (injF ma mb na nb h)) (z7f mask _) (z7f mask _) hf ht
theorem z8e {mask goal : Word} {width count : Nat} {states : Nat → Option RowState}
    {moves : Array WordMove} {links : DagLinks} {parent token : Nat} {state : RowState}
    (bounds : zf5 (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, zf5 mask w)
    (ok : zd2 mask count states moves links parent token state = true)
    {k : Nat} (live : LiveBin mask goal k state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveBin mask goal k saved.2.1.toFinset := by
  unfold zd2 at ok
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
          have same : saved.2.1 = z42 mask m state.2.1 := beq_iff_eq.mp last
          rw [same, z73 (fun w hw => agree w (masked w hw))]
          exact z25 hauto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
def z40 (mask goal ngoal negGoal : Word) (cut : CutCheck) (state : RowState) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 ||
    (!ws.contains ngoal &&
      (fuel == 0 || cut state || !z90 false ws goal negGoal))
def za7 (mask goal : Word) (cut : CutCheck) (state : RowState) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 ||
    (!ws.contains (ze7 mask goal) &&
      (fuel == 0 || cut state || !z90 false ws goal (mask ^^^ goal)))
theorem z1f (mask goal : Word) (cut : CutCheck) (state : RowState) :
    z40 mask goal (ze7 mask goal) (mask ^^^ goal) cut state =
      za7 mask goal cut state := rfl
theorem z41 {mask goal : Word} {cut : CutCheck} {state : RowState}
    (masked : zf5 mask goal) (viable : zcb mask goal state) (noCut : cut state = false) :
    za7 mask goal cut state = false := by
  obtain ⟨fuel, ws, history⟩ := state
  have ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := zae live
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨eq, _⟩ := live
    have hm : ze7 mask goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [za7, fit, hm]
  have sep := z18 masked live
  simp [za7, fit, hz, sep, noCut]
def z44 (n keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) - (if keep.testBit 1 then 0 else 1)) + 1
def z76 (n fuel token : Nat) : Bool :=
  z44 n (token % 4) > (fuel - 1) + 1
theorem z45 {mask token : Nat} {state child : RowState}
    (eval : z6e mask token state = some child)
    (wide : z76 state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 4
  let i := token / (4 * 4 * 64)
  let j := token / (4 * 4) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := zc2 mask op x y
  let a := keep.testBit 0
  let b := keep.testBit 1
  let rest := ze5 b y (ze5 a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || i ≥ j
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, zbe z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, zbe z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  rw [← eq]
  change (zbe z rest).length > fuel - 1 + 1
  rw [z3f]
  have h1 := z71 a x ws
  have h2 := z71 b y (ze5 a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega
def za0 (mask : Nat) (state child : RowState) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧ a < b ∧ b < state.2.1.length ∧ op < 4 ∧ keep < 4 ∧
    z6e mask (z94 a b op keep) state = some child
theorem z52 {mask fuel a b op : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x y : Word} {keep : Nat}
    (hop : op < 4) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : zc3 mask (zc2 mask op x y)) (fresh : zc2 mask op x y ∉ ws) :
    z6e mask (z94 a b op keep) (fuel, ws, history) =
      some (fuel - 1, zbe (zc2 mask op x y)
        (ze5 (keep.testBit 1) y (ze5 (keep.testBit 0) x ws)),
        (zc2 mask op x y, x, y) :: history) := by
  obtain ⟨ke, ope, aa, bb⟩ := z24 (a := a) hb64 hop hk
  simp only [z6e, ke, ope, aa, bb, hx, hy]
  simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, ze5, zc3]
theorem z4d {mask fuel k op : Nat} {x y target : Word} {U : Finset Word}
    {ws : List Word} {history : List (Word × Word × Word)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel) (hop : op < 4)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : zc2 mask op x y ∉ insert x (insert y U))
    (tail : LiveBin mask target k (insert (zc2 mask op x y) U)) :
    ∃ child, za0 mask (fuel, ws, history) child ∧ zcb mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := zec xm
  have hy : ws.getD b 0 = y := zec ym
  let v := zc2 mask op x y
  have p := (z95 tail v (Finset.mem_insert_self _ _)).1
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep; cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := ze5 saveY y (ze5 saveX x ws)
  let child : RowState := (fuel - 1, zbe v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, op, keep, ha, hab, hb, hop, keepLt, ?_⟩, ?_⟩
  · have eq := z52 (fuel := fuel) (history := history) hop hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨z47 (zd8 (zd8 nd saveX x) saveY y)
      (fun h => fn (zbf saveX x ws _ (zbf saveY y _ _ h))), k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveBin mask target k (zbe v rest).toFinset
    rw [z7b, zac nd xy he]
    exact tail
theorem z4f {mask target : Word} {state : RowState}
    (width : state.2.1.length ≤ 64) (h : zcb mask target state) :
    ze7 mask target ∈ state.2.1 ∨ ∃ child, za0 mask state child ∧ zcb mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨eq, _⟩ := live
    left
    change ws.toFinset = {ze7 mask target} at eq
    rw [← List.mem_toFinset, eq]; simp
  | succ k =>
    right
    obtain ⟨U, x, y, op, hop, eq, px, py, xy, nx, ny, fresh, tail⟩ := live
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same; apply xy; rw [← zec xm, same, zec ym]
    by_cases hord : ws.idxOf x < ws.idxOf y
    · exact z4d nd width cap hop eq xy hord fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : zc2 mask (zf3 op) y x ∉ insert y (insert x U) := by
        rw [z48 mask hop, Finset.insert_comm]; exact fresh
      have tail' : LiveBin mask target k (insert (zc2 mask (zf3 op) y x) U) := by
        rw [z48 mask hop]; exact tail
      exact z4d nd width cap (zc9 hop) eq' xy.symm (by omega) fresh' tail'
theorem z2a {mask token : Nat} {state child : RowState}
    (eval : z6e mask token state = some child)
    (masked : ∀ w ∈ state.2.1, zf5 mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, zf5 mask w := by
  obtain ⟨fuel, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 4
  let a := token / (4 * 4 * 64)
  let b := token / (4 * 4) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := zc2 mask op x y
  let rest := ze5 (keep.testBit 1) y (ze5 (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || a ≥ b
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, zbe z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, zbe z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega, ?_⟩
  have mx : zf5 mask x := z64 masked a
  have my : zf5 mask y := z64 masked b
  have hm : zf5 mask z := by
    apply zb1
    unfold zf6
    split
    · exact z5e (bank := [x, y]) (by simpa using And.intro mx my)
        ⟨x, y, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inl rfl⟩
    split
    · exact z5e (bank := [x, y]) (by simpa using And.intro mx my)
        ⟨x, y, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inr rfl⟩
    split
    · exact z5e (bank := [x, y]) (by simpa using And.intro mx my)
        ⟨x, mask ^^^ y, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inr (by rw [z50]; simp))), Or.inl rfl⟩
    · exact z5e (bank := [x, y]) (by simpa using And.intro mx my)
        ⟨mask ^^^ x, y, Or.inr (Or.inr (Or.inr (by rw [z50]; simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inl rfl⟩
  intro w hw
  rcases z7a.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply zbf (keep.testBit 0) x ws w
    exact zbf (keep.testBit 1) y _ w other
def z2b (mask : Word) (witnesses : List Witness) (ws : List Word) : Bool :=
  witnesses.all (fun entry => ws.contains (ze7 mask (zb5 entry)))
theorem z46 {rows : Nat} (bank : List (BitVec rows))
    (g : Gate)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or)
    (hlen : g.inputs.length ≤ 2) :
    z88 (fullMask rows) (bank.map BitVec.toNat) (zbd bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  have zeroAv : z68 (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : z68 (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) := Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact z19 (by simpa [zbd, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact z19 (by simpa [zbd] using z67 bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, z67 bank a, z67 bank b,
            Or.inl (by simp [zbd, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact z19 (by simpa [zbd] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact z19 (by simpa [zbd] using z67 bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, z67 bank a, z67 bank b,
            Or.inr (by simp [zbd, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
def zed : GateOp → Bool
  | GateOp.not => true
  | _ => false
def countNonNot : List Gate → Nat
  | [] => 0
  | g :: rest => (if zed g.op then 0 else 1) + countNonNot rest
theorem countNonNot_le_sub {gs : List Gate}
    (h : ∃ g ∈ gs, g.op = GateOp.not) :
    countNonNot gs + 1 ≤ gs.length := by
  induction gs with
  | nil => obtain ⟨_, hm, _⟩ := h; simp at hm
  | cons g gs ih =>
    have hle : ∀ l, countNonNot l ≤ l.length := by
      intro l; induction l with
      | nil => simp [countNonNot]
      | cons x xs ihx => simp only [countNonNot, List.length_cons]; cases zed x.op <;> simp <;> omega
    obtain ⟨g', hm, hop⟩ := h
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [countNonNot, hop, zed, ite_true, Nat.zero_add, List.length_cons]
      have := hle gs; omega
    · have := ih ⟨g', hm, hop⟩
      simp only [countNonNot, List.length_cons]
      cases zed g.op <;> simp <;> omega
theorem hcsBuildsBin {rows : Nat} (raw : List (BitVec rows)) (bank : List Word)
    (gs : List Gate)
    (sub0 : ∀ v ∈ raw, AvBin (fullMask rows) bank v.toNat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and,
      GateOp.or,
      GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length ≤ countNonNot gs ∧ z69 (fullMask rows) bank vs ∧
      ∀ v ∈ gs.foldl hcsStep raw, AvBin (fullMask rows) (vs ++ bank) v.toNat := by
  induction gs generalizing raw bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, fun v hv => sub0 v hv⟩
  | cons g gs ih =>
    let v := zbd raw g
    have hg := hfan g List.mem_cons_self
    have hop := hg.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have avRaw (i : Nat) : AvBin (fullMask rows) bank (raw.getD i 0).toNat := by
      rw [List.getD_eq_getElem?_getD]
      cases h : raw[i]? with
      | none => exact Or.inl rfl
      | some a => exact sub0 a (List.mem_of_getElem? h)
    rcases hop with h_and | h_or | h_not
    · have gm : z88 (fullMask rows) (raw.map BitVec.toNat) v.toNat :=
        z46 raw g (Or.inl h_and) hg.2
      have gbin : ze9 (fullMask rows) bank v.toNat := by
        rcases gm with ⟨a, b, ha, hb, eq⟩
        exact ⟨a, b, z89 (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (za1 ha),
          z89 (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (za1 hb), eq⟩
      have sub1 : ∀ u ∈ hcsStep raw g, AvBin (fullMask rows) (v.toNat :: bank) u.toNat := by
        intro u hu
        simp only [hcsStep, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact z89 (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (sub0 u hu)
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
      obtain ⟨xs, len, built, reach⟩ := ih (hcsStep raw g) (v.toNat :: bank) sub1 (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
      refine ⟨v.toNat :: xs, ?_, ⟨gbin, built⟩, fun u hu => ?_⟩
      · simp only [countNonNot, h_and, zed, Bool.false_eq_true, ite_false, List.length_cons]; omega
      · exact z89 (fun x hx => Or.inr (Or.inr (Or.inl (by
          simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hx)))) (reach u hu)
    · have gm : z88 (fullMask rows) (raw.map BitVec.toNat) v.toNat :=
        z46 raw g (Or.inr h_or) hg.2
      have gbin : ze9 (fullMask rows) bank v.toNat := by
        rcases gm with ⟨a, b, ha, hb, eq⟩
        exact ⟨a, b, z89 (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (za1 ha),
          z89 (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (za1 hb), eq⟩
      have sub1 : ∀ u ∈ hcsStep raw g, AvBin (fullMask rows) (v.toNat :: bank) u.toNat := by
        intro u hu
        simp only [hcsStep, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact z89 (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (sub0 u hu)
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
      obtain ⟨xs, len, built, reach⟩ := ih (hcsStep raw g) (v.toNat :: bank) sub1 (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
      refine ⟨v.toNat :: xs, ?_, ⟨gbin, built⟩, fun u hu => ?_⟩
      · simp only [countNonNot, h_or, zed, Bool.false_eq_true, ite_false, List.length_cons]; omega
      · exact z89 (fun x hx => Or.inr (Or.inr (Or.inl (by
          simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hx)))) (reach u hu)
    · have hv : AvBin (fullMask rows) bank v.toNat := by
        obtain ⟨op, ins⟩ := g
        simp only at h_not; subst op
        cases ins with
        | nil =>
          have : v.toNat = fullMask rows ^^^ 0 := by simpa [v, zbd] using zf9 (0 : BitVec rows)
          rw [this]; exact zce (Or.inl rfl)
        | cons a _ =>
          have : v.toNat = fullMask rows ^^^ (raw.getD a 0).toNat := by
            simpa [v, zbd] using zf9 (raw.getD a 0)
          rw [this]; exact zce (avRaw a)
      have sub1 : ∀ u ∈ hcsStep raw g, AvBin (fullMask rows) bank u.toNat := by
        intro u hu
        simp only [hcsStep, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact sub0 u hu
        · exact hv
      obtain ⟨xs, len, built, reach⟩ := ih (hcsStep raw g) bank sub1 (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
      refine ⟨xs, ?_, built, reach⟩
      simp only [countNonNot, h_not, zed, ite_true, Nat.zero_add]; exact len
def zfa (w p : Nat) : Nat := Nat.land 1 (Nat.shiftRight w p)
theorem z8a (w p : Nat) : zfa w p = (if w.testBit p then 1 else 0) := by
  change (1 &&& (w >>> p)) = if ((1 &&& (w >>> p)) != 0) = true then 1 else 0
  have hm : (1 &&& (w >>> p)) = (w >>> p) % 2 := by
    rw [Nat.and_comm]
    exact Nat.and_one_is_mod (w >>> p)
  rw [hm]
  have hc : (w >>> p) % 2 = 0 ∨ (w >>> p) % 2 = 1 := by omega
  rcases hc with h | h <;> simp [h]
def pairsValid (mask goal : Word) : List (Nat × Nat) → Bool
  | [] => true
  | (p, n) :: ps => goal.testBit p && mask.testBit n && !goal.testBit n && pairsValid mask goal ps
def zca (ps : List (Nat × Nat)) (w : Word) : Word × Word :=
  List.rec (0, 0) (fun pn _ ih =>
    (Nat.lor (Nat.shiftLeft ih.1 1) (zfa w pn.1),
     Nat.lor (Nat.shiftLeft ih.2 1) (zfa w pn.2))) ps
theorem z87 (u : Nat) (b : Bool) (j : Nat) :
    ((u <<< 1) ||| (if b then 1 else 0)).testBit j = (if j = 0 then b else u.testBit (j - 1)) := by
  cases j with
  | zero => cases b <;> simp
  | succ j =>
    have h1 : (1 : Nat).testBit (j + 1) = false := by
      rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp
    cases b <;> simp [Nat.testBit_or, Nat.testBit_shiftLeft, h1]
theorem z4e (ps : List (Nat × Nat)) (w : Word) :
    ∀ (j : Nat) (hj : j < ps.length),
      (zca ps w).1.testBit j = w.testBit (ps[j].1) ∧
      (zca ps w).2.testBit j = w.testBit (ps[j].2) := by
  induction ps with
  | nil => intro j hj; simp at hj
  | cons pn ps ih =>
    intro j hj
    rcases pn with ⟨p, n⟩
    change (((zca ps w).1 <<< 1) ||| zfa w p).testBit j = _ ∧
           (((zca ps w).2 <<< 1) ||| zfa w n).testBit j = _
    rw [z8a, z8a, z87, z87]
    cases j with
    | zero => simp
    | succ j => exact ih j (by simpa using hj)
theorem z4a {mask goal : Word} {ps : List (Nat × Nat)}
    (ok : pairsValid mask goal ps = true) :
    ∀ (j : Nat) (hj : j < ps.length),
      goal.testBit (ps[j].1) = true ∧ mask.testBit (ps[j].2) = true ∧ goal.testBit (ps[j].2) = false := by
  induction ps with
  | nil => intro j hj; simp at hj
  | cons pn ps ih =>
    intro j hj
    rcases pn with ⟨p, n⟩
    simp only [pairsValid, Bool.and_eq_true, Bool.not_eq_true'] at ok
    cases j with
    | zero => exact ⟨ok.1.1.1, ok.1.1.2, ok.1.2⟩
    | succ j => exact ih ok.2 j (by simpa using hj)
theorem z1 {x len : Nat}
    (hne : ((!Nat.beq (Nat.land x (fullMask len)) (fullMask len)) = true)) :
    ∃ j < len, x.testBit j = false := by
  have ne : x &&& fullMask len ≠ fullMask len := by
    intro eq
    have heq : Nat.beq (Nat.land x (fullMask len)) (fullMask len) = true := Nat.beq_eq.mpr eq
    rw [heq] at hne
    cases hne
  by_contra hall
  apply ne
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < len
  · have hxj : x.testBit j = true := by
      cases hx : x.testBit j
      · exact False.elim (hall ⟨j, hj, hx⟩)
      · rfl
    simp [hj, hxj]
  · simp [hj]
def z54 (ts : List (Word × Word)) : Word × Word × Word :=
  List.rec (0, 0, 0) (fun td _ cs =>
    let col := Nat.xor td.1 td.2
    (Nat.lor cs.1 col, Nat.lor cs.2.1 (Nat.land cs.1 col), Nat.lor cs.2.2 (Nat.land cs.2.1 col))) ts
def z9c (j : Nat) : List (Word × Word) → Nat
  | [] => 0
  | (u, d) :: ts => (if (u ^^^ d).testBit j then 1 else 0) + z9c j ts
theorem z14 (ts : List (Word × Word)) (j : Nat) :
    (z54 ts).1.testBit j = decide (1 ≤ z9c j ts) ∧
    (z54 ts).2.1.testBit j = decide (2 ≤ z9c j ts) ∧
    (z54 ts).2.2.testBit j = decide (3 ≤ z9c j ts) := by
  induction ts with
  | nil => simp [z54, z9c]
  | cons td ts ih =>
    rcases td with ⟨u, d⟩
    obtain ⟨h1, h2, h3⟩ := ih
    let col := u ^^^ d
    change ((z54 ts).1 ||| col).testBit j = _ ∧
           ((z54 ts).2.1 ||| ((z54 ts).1 &&& col)).testBit j = _ ∧
           ((z54 ts).2.2 ||| ((z54 ts).2.1 &&& col)).testBit j = _
    simp only [z9c, col, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
    by_cases hb : (u ^^^ d).testBit j = true
    · have hcases : z9c j ts = 0 ∨ z9c j ts = 1 ∨ z9c j ts = 2 ∨ 3 ≤ z9c j ts := by omega
      rcases hcases with c0 | c1 | c2 | c3
      · simp [hb, c0]
      · simp [hb, c1]
      · simp [hb, c2]
      · have p1 : 1 ≤ z9c j ts := by omega
        have p2 : 2 ≤ z9c j ts := by omega
        have p3 : 3 ≤ 1 + z9c j ts := by omega
        have p2' : 2 ≤ 1 + z9c j ts := by omega
        have p1' : 1 ≤ 1 + z9c j ts := by omega
        simp [hb, c3, p1, p2, p3, p2', p1']
    · have hbf : (u ^^^ d).testBit j = false := Bool.eq_false_iff.mpr hb
      simp [hbf]
def z84 (ps : List (Nat × Nat)) (j : Nat) : List Word → Nat
  | [] => 0
  | w :: ws =>
    let t := zca ps w
    (if (t.1 ^^^ t.2).testBit j then 1 else 0) + z84 ps j ws
theorem z1b (ps : List (Nat × Nat)) (j : Nat) (ws : List Word) :
    z9c j (ws.map (zca ps)) = z84 ps j ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [z9c, z84, ih]
theorem z66 (ps : List (Nat × Nat)) (j : Nat) :
    ∀ {ws : List Word} {x : Word}, x ∈ ws →
      z84 ps j (ws.erase x) + (if ((zca ps x).1 ^^^ (zca ps x).2).testBit j then 1 else 0) =
        z84 ps j ws := by
  intro ws
  induction ws with
  | nil => intro _ h; cases h
  | cons w ws ih =>
    intro x hx
    rw [List.erase_cons]
    by_cases hwx : w == x
    · have eq : w = x := beq_iff_eq.mp hwx
      subst eq
      simp [z84, Nat.add_comm]
    · simp only [hwx, Bool.false_eq_true, ite_false, z84]
      have hx' : x ∈ ws := (List.mem_cons.mp hx).resolve_left (fun e => by simp [e] at hwx)
      have step := ih hx'
      omega
theorem z33 (ps : List (Nat × Nat)) (j : Nat) {ws : List Word} {a b : Nat} {ka kb : Bool}
    (nd : ws.Nodup) (hab : a < b) (hb : b < ws.length) :
    z84 ps j (ze5 kb (ws.getD b 0) (ze5 ka (ws.getD a 0) ws)) +
      (if !ka && ((zca ps (ws.getD a 0)).1 ^^^ (zca ps (ws.getD a 0)).2).testBit j then 1 else 0) +
      (if !kb && ((zca ps (ws.getD b 0)).1 ^^^ (zca ps (ws.getD b 0)).2).testBit j then 1 else 0) =
      z84 ps j ws := by
  have ha : a < ws.length := Nat.lt_trans hab hb
  let x := ws.getD a 0
  let y := ws.getD b 0
  have hx : x ∈ ws := by simp [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
  have hy : y ∈ ws := by simp [y, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
  have hxy : x ≠ y := by
    intro same
    have eq1 : ws[a] = ws[b] := by
      simpa [x, y, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] using same
    exact Nat.ne_of_lt hab ((List.Nodup.getElem_inj_iff nd).mp eq1)
  have hy_in : y ∈ ze5 ka x ws := by
    cases ka with
    | true => exact hy
    | false => exact (List.mem_erase_of_ne hxy.symm).mpr hy
  have s1 : z84 ps j (ze5 ka x ws) +
      (if !ka && ((zca ps x).1 ^^^ (zca ps x).2).testBit j then 1 else 0) =
      z84 ps j ws := by
    cases ka with
    | true => simp [ze5]
    | false => simpa [ze5] using z66 ps j hx
  have s2 : z84 ps j (ze5 kb y (ze5 ka x ws)) +
      (if !kb && ((zca ps y).1 ^^^ (zca ps y).2).testBit j then 1 else 0) =
      z84 ps j (ze5 ka x ws) := by
    cases kb with
    | true => simp [ze5]
    | false => simpa [ze5] using z66 ps j hy_in
  dsimp only [x, y] at s1 s2
  omega
theorem zab {α β : Type} (f : α → β) (ws : List α) (d0 : α) (d1 : β) {i : Nat} (hi : i < ws.length) :
    (ws.map f).getD i d1 = f (ws.getD i d0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
theorem z0 {ps : List (Nat × Nat)} {ws : List Word} {a b j : Nat} {ka kb : Bool}
    (nd : ws.Nodup) (hab : a < b) (hb : b < ws.length)
    (hrest :
      (let tags := ws.map (zca ps)
       let cs := z54 tags
       let xs := tags.getD a (0, 0)
       let ys := tags.getD b (0, 0)
       let dx := if ka then 0 else (xs.1 ^^^ xs.2)
       let dy := if kb then 0 else (ys.1 ^^^ ys.2)
       cs.2.2 ||| (cs.2.1 ^^^ (cs.2.1 &&& dx &&& dy)) ||| (cs.1 ^^^ (cs.1 &&& (dx ||| dy)))).testBit j = false) :
    z84 ps j (ze5 kb (ws.getD b 0) (ze5 ka (ws.getD a 0) ws)) = 0 := by
  have ha : a < ws.length := Nat.lt_trans hab hb
  have hxa : (ws.map (zca ps)).getD a (0, 0) = zca ps (ws.getD a 0) :=
    zab (zca ps) ws 0 (0, 0) ha
  have hyb : (ws.map (zca ps)).getD b (0, 0) = zca ps (ws.getD b 0) :=
    zab (zca ps) ws 0 (0, 0) hb
  obtain ⟨hc1, hc2, hc3⟩ := z14 (ws.map (zca ps)) j
  rw [z1b] at hc1 hc2 hc3
  have hkp := z33 ps j (ka := ka) (kb := kb) nd hab hb
  dsimp only at hrest
  rw [hxa, hyb] at hrest
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, hc1, hc2, hc3] at hrest
  generalize hba_eq : ((zca ps (ws.getD a 0)).1 ^^^ (zca ps (ws.getD a 0)).2).testBit j = ba at hkp
  generalize hbb_eq : ((zca ps (ws.getD b 0)).1 ^^^ (zca ps (ws.getD b 0)).2).testBit j = bb at hkp
  have hdx : (if ka then 0 else (zca ps (ws.getD a 0)).1 ^^^ (zca ps (ws.getD a 0)).2).testBit j = (!ka && ba) := by
    cases ka
    · simpa using hba_eq
    · simp
  have hdy : (if kb then 0 else (zca ps (ws.getD b 0)).1 ^^^ (zca ps (ws.getD b 0)).2).testBit j = (!kb && bb) := by
    cases kb
    · simpa using hbb_eq
    · simp
  rw [hdx, hdy] at hrest
  have hsc : z84 ps j ws = 0 ∨ z84 ps j ws = 1 ∨ z84 ps j ws = 2 ∨ 3 ≤ z84 ps j ws := by omega
  rcases hsc with c0 | c1 | c2 | c3
  · omega
  · simp only [c1] at hrest hkp
    cases ka <;> cases kb <;> cases ba <;> cases bb <;> simp_all
  · simp only [c2] at hrest hkp
    cases ka <;> cases kb <;> cases ba <;> cases bb <;> simp_all
  · have p3 : decide (3 ≤ z84 ps j ws) = true := decide_eq_true c3
    simp [p3] at hrest
theorem z12 {ps : List (Nat × Nat)} {j : Nat} (hj : j < ps.length) :
    ∀ {ws : List Word}, z84 ps j ws = 0 →
      ∀ w ∈ ws, ze1 (ps[j].1) (ps[j].2) w := by
  intro ws
  induction ws with
  | nil => intro _ _ hw; cases hw
  | cons v vs ih =>
    intro h0 w hw
    simp only [z84] at h0
    have hv0 : ((zca ps v).1 ^^^ (zca ps v).2).testBit j = false := by
      cases h : ((zca ps v).1 ^^^ (zca ps v).2).testBit j <;> simp_all
    have hvs0 : z84 ps j vs = 0 := by omega
    rcases List.mem_cons.mp hw with rfl | hmem
    · obtain ⟨t1, t2⟩ := z4e ps w j hj
      rw [Nat.testBit_xor, t1, t2] at hv0
      unfold ze1
      by_cases b1 : w.testBit (ps[j].1) = true <;> by_cases b2 : w.testBit (ps[j].2) = true <;> simp_all
    · exact ih hvs0 w hmem
theorem z39 {mask : Word} {ps : List (Nat × Nat)} {x y : Word} {op j : Nat}
    (hop : op < 4) (hj : j < ps.length)
    (hmp : mask.testBit (ps[j].1) = true) (hmn : mask.testBit (ps[j].2) = true)
    (hout : ((zf6 (fullMask ps.length) op (zca ps x).1 (zca ps y).1) ^^^
             (zf6 (fullMask ps.length) op (zca ps x).2 (zca ps y).2)).testBit j = false) :
    ze1 (ps[j].1) (ps[j].2) (zc2 mask op x y) := by
  obtain ⟨xu, xd⟩ := z4e ps x j hj
  obtain ⟨yu, yd⟩ := z4e ps y j hj
  have hfj : (fullMask ps.length).testBit j = true := by
    rw [fullMask, Nat.testBit_two_pow_sub_one]; simp [hj]
  have hraw : (zf6 mask op x y).testBit (ps[j].1) = (zf6 mask op x y).testBit (ps[j].2) := by
    have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
    rcases hcase with rfl | rfl | rfl | rfl <;>
      simp only [zf6, beq_iff_eq] at hout ⊢ <;>
      simp only [ite_true, Nat.testBit_xor, Nat.testBit_and, xu, xd, yu, yd] at hout ⊢ <;>
      by_cases bx1 : x.testBit (ps[j].1) = true <;> by_cases bx2 : x.testBit (ps[j].2) = true <;>
      by_cases by1 : y.testBit (ps[j].1) = true <;> by_cases by2 : y.testBit (ps[j].2) = true <;>
      simp_all [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, hfj, hmp, hmn]
  unfold zc2 ze7 ze1
  split
  · exact hraw
  · simp [Nat.testBit_xor, hmp, hmn, hraw]
def zb8 (ps : List (Nat × Nat)) (ws : List Word) : List DagSignals :=
  List.rec [] (fun w _ tail => zca ps w :: tail) ws
theorem z72 (ps : List (Nat × Nat)) (ws : List Word) :
    zb8 ps ws = ws.map (zca ps) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change zca ps w :: zb8 ps ws = zca ps w :: ws.map (zca ps)
    rw [ih]
def z5 (mask goal : Word) (ps : List (Nat × Nat)) (cut : CutCheck)
    (fastRef slowRef : Nat → RowState → Bool) (state : RowState) : Bool :=
  let (fuel, ws, _) := state
  let n := ws.length
  dagForceWord (z99 mask goal) (fun ngoal =>
    dagForceWord (Nat.xor mask goal) (fun negGoal =>
      dagForceWord (fullMask ps.length) (fun full =>
        z6f (zb8 ps ws) (fun tags =>
          let cs0 := z54 tags
          dagForceWord cs0.1 (fun c1 =>
            dagForceWord cs0.2.1 (fun c2 =>
              dagForceWord cs0.2.2 (fun c3 =>
                (n ≤ 64) && !ws.contains ngoal &&
                treeBlock 0 n (fun a =>
                  let xs0 := tags.getD a (0, 0)
                  dagForceWord xs0.1 (fun xu =>
                    dagForceWord xs0.2 (fun xd =>
                      dagForceWord (Nat.xor xu xd) (fun xC =>
                        treeBlock (a + 1) (n - (a + 1)) (fun b =>
                          let ys0 := tags.getD b (0, 0)
                          dagForceWord ys0.1 (fun yu =>
                            dagForceWord ys0.2 (fun yd =>
                              dagForceWord (Nat.xor yu yd) (fun yC =>
                                treeBlock 0 4 (fun op =>
                                  dagForceWord (Nat.xor (zf6 full op xu yu) (zf6 full op xd yd)) (fun outC =>
                                    treeBlock 0 4 (fun keep =>
                                      let ka := Nat.beq (Nat.land keep 1) 1
                                      let kb := Nat.beq (Nat.land keep 2) 2
                                      let nAfter := n - (if ka then 0 else 1) - (if kb then 0 else 1) + 1
                                      if Nat.blt fuel nAfter then true
                                      else
                                        let dx := if ka then 0 else xC
                                        let dy := if kb then 0 else yC
                                        let rest := Nat.lor (Nat.lor c3 (Nat.xor c2 (Nat.land (Nat.land c2 dx) dy)))
                                          (Nat.xor c1 (Nat.land c1 (Nat.lor dx dy)))
                                        if !Nat.beq (Nat.land (Nat.lor rest outC) full) full then true
                                        else
                                          let x := ws.getD a 0
                                          let y := ws.getD b 0
                                          dagForceWord (z60 mask op x y) (fun out =>
                                            if Nat.beq out 0 || Nat.beq out mask || ws.contains out then true
                                            else match z2d mask state a b op keep x y out with
                                            | none => true
                                            | some (cf, cws, chist) =>
                                              z70 cws (fun forced =>
                                                let child := (cf, forced, chist)
                                                let tok := z94 a b op keep
                                                fastRef tok child ||
                                                  z40 mask goal ngoal negGoal cut child ||
                                                  slowRef tok child))))))))))))))))))))
theorem zad {keep : Nat} (hk : keep < 4) :
    Nat.beq (Nat.land keep 1) 1 = keep.testBit 0 ∧
    Nat.beq (Nat.land keep 2) 2 = keep.testBit 1 := by
  have h : keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide
theorem z16 {mask goal : Word} {ps : List (Nat × Nat)} {a b op keep : Nat}
    {state child : RowState}
    (masked : zf5 mask goal) (pvalid : pairsValid mask goal ps = true)
    (viable : zcb mask goal child) (nd : state.2.1.Nodup)
    (hab : a < b) (hb : b < state.2.1.length) (hop : op < 4)
    (eval : z2d mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0)
      (zc2 mask op (state.2.1.getD a 0) (state.2.1.getD b 0)) = some child) :
    (let ws := state.2.1
     let full := fullMask ps.length
     let tags := ws.map (zca ps)
     let cs := z54 tags
     let xs := tags.getD a (0, 0)
     let ys := tags.getD b (0, 0)
     let outC := Nat.xor (zf6 full op xs.1 ys.1) (zf6 full op xs.2 ys.2)
     let dx := if keep.testBit 0 then 0 else Nat.xor xs.1 xs.2
     let dy := if keep.testBit 1 then 0 else Nat.xor ys.1 ys.2
     let rest := Nat.lor (Nat.lor cs.2.2 (Nat.xor cs.2.1 (Nat.land (Nat.land cs.2.1 dx) dy)))
       (Nat.xor cs.1 (Nat.land cs.1 (Nat.lor dx dy)))
     !Nat.beq (Nat.land (Nat.lor rest outC) full) full) = false := by
  rcases state with ⟨fuel, ws, history⟩
  dsimp only at nd hb eval ⊢
  apply Bool.eq_false_iff.mpr
  intro killed
  obtain ⟨j, hj, hbit⟩ := z1 killed
  change (let tags := ws.map (zca ps)
          let cs := z54 tags
          let xs := tags.getD a (0, 0)
          let ys := tags.getD b (0, 0)
          let outC := (zf6 (fullMask ps.length) op xs.1 ys.1) ^^^ (zf6 (fullMask ps.length) op xs.2 ys.2)
          let dx := if keep.testBit 0 then 0 else (xs.1 ^^^ xs.2)
          let dy := if keep.testBit 1 then 0 else (ys.1 ^^^ ys.2)
          let rest := cs.2.2 ||| (cs.2.1 ^^^ (cs.2.1 &&& dx &&& dy)) ||| (cs.1 ^^^ (cs.1 &&& (dx ||| dy)))
          (rest ||| outC).testBit j) = false at hbit
  dsimp only at hbit
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at hbit
  obtain ⟨hrest, hout⟩ := hbit
  have ha : a < ws.length := Nat.lt_trans hab hb
  have hxa : (ws.map (zca ps)).getD a (0, 0) = zca ps (ws.getD a 0) :=
    zab (zca ps) ws 0 (0, 0) ha
  have hyb : (ws.map (zca ps)).getD b (0, 0) = zca ps (ws.getD b 0) :=
    zab (zca ps) ws 0 (0, 0) hb
  rw [hxa, hyb] at hout
  obtain ⟨hp, hmn, hn⟩ := z4a pvalid j hj
  have hmp : mask.testBit (ps[j].1) = true := z62 masked hp
  have h0 := z0 nd hab hb hrest
  have hall_rest := z12 hj h0
  have hout_ag := z39 (mask := mask) hop hj hmp hmn hout
  let x := ws.getD a 0
  let y := ws.getD b 0
  let out := zc2 mask op x y
  let bad : Bool := fuel == 0 || b ≥ ws.length || a ≥ b
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := ze5 (keep.testBit 1) y (ze5 (keep.testBit 0) x ws)
  change (if bad then none else if stale then none else
    some (fuel - 1, zbe out bank, (out, x, y) :: history)) = some child at eval
  by_cases hbad : bad = true
  · simp [hbad] at eval
  by_cases hst : stale = true
  · simp [hbad, hst] at eval
  have eqc : (fuel - 1, zbe out bank, (out, x, y) :: history) = child := by simpa [hbad, hst] using eval
  subst child
  obtain ⟨_, k, _, live⟩ := viable
  have hgoal := z7c live (hmp.trans hmn.symm) (fun w hw => by
    have hmem : w = out ∨ w ∈ bank := z7a.mp (List.mem_toFinset.mp hw)
    rcases hmem with rfl | hbmem
    · exact hout_ag
    · exact hall_rest w hbmem)
  unfold ze1 at hgoal
  rw [hp, hn] at hgoal
  exact Bool.noConfusion hgoal
theorem z2c {mask goal : Word} {ps : List (Nat × Nat)} {cut : CutCheck}
    {fastRef slowRef : Nat → RowState → Bool} {state child : RowState} {a b op keep : Nat}
    (checked : z5 mask goal ps cut fastRef slowRef state = true)
    (pvalid : pairsValid mask goal ps = true)
    (ha : a < state.2.1.length) (hab : a < b) (hb : b < state.2.1.length) (hop : op < 4) (hk : keep < 4)
    (eval : z6e mask (z94 a b op keep) state = some child)
    (masked : zf5 mask goal) (viable : zcb mask goal child) (nd : state.2.1.Nodup)
    (openChild : za7 mask goal cut child = false) :
    (fastRef (z94 a b op keep) child || slowRef (z94 a b op keep) child) = true := by
  have narrow : Nat.blt state.1 (state.2.1.length - (if keep.testBit 0 then 0 else 1) - (if keep.testBit 1 then 0 else 1) + 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hlt : state.1 < state.2.1.length - (if keep.testBit 0 then 0 else 1) - (if keep.testBit 1 then 0 else 1) + 1 := Nat.blt_eq.mp h
    have hb64 : b < 64 := by
      rcases state with ⟨_, sws, _⟩
      dsimp only at hb
      simp only [z5, z55, z3d, z72, z49, Bool.and_eq_true, decide_eq_true_eq] at checked
      omega
    obtain ⟨ke, _, _, _⟩ := z24 (a := a) hb64 hop hk
    have hpos : 0 < state.1 := by
      rcases state with ⟨sf, sws, shist⟩
      by_contra! hz
      have h0 : sf = 0 := by omega
      subst h0
      simp [z6e] at eval
    have hwide : z76 state.2.1.length state.1 (z94 a b op keep) = true := by
      simp only [z76, z44, ke, decide_eq_true_eq]
      omega
    have tooMany := z45 eval hwide
    obtain ⟨f, w, path⟩ := child
    simp [za7, tooMany] at openChild
  rcases state with ⟨sfuel, sws, shist⟩
  dsimp only at ha hb nd eval narrow ⊢
  simp only [z5, z55, z3d, z72, z49, z2f, Bool.and_eq_true, decide_eq_true_eq] at checked
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  have atB := treeBlock_at atA (i := b) (by omega) (by omega)
  have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
  have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
  obtain ⟨hka, hkb⟩ := zad hk
  have fields := z15 (mask := mask) (state := (sfuel, sws, shist)) (a := a) (b := b) (op := op)
    (keep := keep) (by omega) hop hk
  have direct := fields.trans eval
  have early := z16 (keep := keep) masked pvalid viable nd hab hb hop direct
  have notStale : (Nat.beq (zc2 mask op (sws.getD a 0) (sws.getD b 0)) 0 ||
      Nat.beq (zc2 mask op (sws.getD a 0) (sws.getD b 0)) mask ||
      sws.contains (zc2 mask op (sws.getD a 0) (sws.getD b 0))) = false := by
    apply Bool.eq_false_iff.mpr
    intro hs
    dsimp only [z2d] at hs direct
    change (zc2 mask op (sws.getD a 0) (sws.getD b 0) == 0 ||
      zc2 mask op (sws.getD a 0) (sws.getD b 0) == mask ||
      sws.contains (zc2 mask op (sws.getD a 0) (sws.getD b 0))) = true at hs
    by_cases hbad : (sfuel == 0 || b ≥ sws.length || a ≥ b) = true
    · simp only [hbad, ite_true] at direct; cases direct
    · simp only [Bool.not_eq_true] at hbad
      simp only [hbad, Bool.false_eq_true, ite_false, hs, ite_true] at direct
      cases direct
  rcases child with ⟨cf, cws, chist⟩
  dsimp only at atKeep early
  have hneg : Nat.xor mask goal = mask ^^^ goal := rfl
  simpa only [hka, hkb, hneg, narrow, early, z55, notStale, Bool.false_eq_true, ite_false, fields, eval,
    z3e, z1f, openChild, Bool.or_false, Bool.false_or] using atKeep
def z27 (mask : Word) : List Word → Bool
  | [] => true
  | [w] => Nat.beq (Nat.land w mask) w
  | a :: b :: rest => Nat.blt a b && Nat.beq (Nat.land a mask) a && z27 mask (b :: rest)
theorem z9 {mask : Word} : ∀ {ws : List Word},
    z27 mask ws = true → List.Pairwise (· < ·) ws ∧ ∀ w ∈ ws, zf5 mask w
  | [], _ => ⟨List.Pairwise.nil, fun _ h => False.elim (List.not_mem_nil h)⟩
  | [w], h => ⟨List.pairwise_singleton _ _, fun x hx => by
      rcases List.mem_singleton.mp hx with rfl; exact Nat.beq_eq.mp h⟩
  | a :: b :: rest, h => by
    simp only [z27, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨pw, hm⟩ := z9 h.2
    have hall : ∀ x ∈ b :: rest, a < x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact h.1.1
      · exact Nat.lt_trans h.1.1 ((List.pairwise_cons.mp pw).1 x hxr)
    refine ⟨List.pairwise_cons.mpr ⟨hall, pw⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxb
    · exact h.1.2
    · exact hm x hxb
theorem z10 {mask : Word} {ws : List Word} (ok : z27 mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, zf5 mask w := by
  obtain ⟨pw, hm⟩ := z9 ok
  exact ⟨pw.imp (fun h => Nat.ne_of_lt h), hm⟩
def z8f : Nat → RowState → Bool := fun _ _ => false
def z20 (mask goal : Word) (ps : List (Nat × Nat)) (cut : CutCheck) :
    Nat → Nat → RowState → Bool
  | 0, _, _ => false
  | d + 1, _, (fuel, ws, history) =>
    z70 ws (fun forced =>
      z27 mask forced &&
        z5 mask goal ps cut z8f
          (z20 mask goal ps cut d) (fuel, forced, history))
theorem z7 {mask goal : Word} {ps : List (Nat × Nat)} {cut : CutCheck}
    (goalMask : zf5 mask goal) (pvalid : pairsValid mask goal ps = true)
    (cutSound : ∀ s, zcb mask goal s → cut s = false) :
    ∀ d tok state, zcb mask goal state → z20 mask goal ps cut d tok state = false := by
  intro d
  induction d with
  | zero => intros; rfl
  | succ d ih =>
    intro tok s viable
    apply Bool.eq_false_iff.mpr
    intro checked
    rcases s with ⟨sf, sws, sh⟩
    simp only [z20, z3e, Bool.and_eq_true] at checked
    obtain ⟨nd, _⟩ := z10 checked.1
    have ok := checked.2
    have scanned := ok
    simp only [z5, z55, z3d, z72, z49, Bool.and_eq_true, decide_eq_true_eq] at scanned
    rcases z4f scanned.1.1 viable with hit | ⟨child, ⟨a, b, op, keep, ha, hab, hb, hop, hk, eval⟩, cv⟩
    · simpa [hit] using scanned.1.2
    · have r := z2c ok pvalid ha hab hb hop hk eval goalMask cv nd
        (z41 goalMask cv (cutSound _ cv))
      simp only [z8f, Bool.false_or] at r
      exact Bool.noConfusion ((ih _ _ cv).symm.trans r)
def dagCheckNodeFastBin (mask goal : Word) (ps : List (Nat × Nat)) (nodeBounds : Nat → List Bound)
    (count microDepth : Nat) (states : Nat → Option RowState) (moves : Array WordMove)
    (linkList : DagLinkList) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) =>
    dagForceWord goal (fun goal' =>
      z6 goal' (nodeBounds i) (fun activeBounds =>
        z38 (linkList (i + 1)) (fun nlinks =>
          z70 ws (fun forced =>
            let cut := zb activeBounds
            z27 mask forced && z5 mask goal' ps cut
              (zd2 mask count states moves (fun _ t => za6 nlinks t) 0)
              (z20 mask goal' ps cut microDepth)
              (fuel, forced, history)))))
theorem z1d {mask goal : Word} {ps : List (Nat × Nat)} {width count microDepth : Nat}
    {states : Nat → Option RowState} {nodeBounds : Nat → List Bound} {moves : Array WordMove}
    {linkList : DagLinkList}
    (maskBounds : zf5 (fullMask width) mask)
    (goalMask : zf5 mask goal)
    (pvalid : pairsValid mask goal ps = true)
    (cutSound : ∀ i s, zcb mask goal s →
      zb (((nodeBounds i).filter (z37 goal)).map
        (fun b => (b.1, b.2.1.map (ze7 b.1), b.2.2.1, b.2.2.2))) s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNodeFastBin mask goal ps nodeBounds count microDepth
      states moves linkList) = true) :
    ∀ cap i saved, i < count → states i = some saved →
      saved.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : RowState := (remaining, words, history)
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNodeFastBin mask goal ps nodeBounds count microDepth states moves linkList i = true at checked
    simp only [dagCheckNodeFastBin, stateEq, z55, z2, z1e,
      z3e, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := z10 checked.1
    have ok := checked.2
    have viable : zcb mask goal s := ⟨nd, k, sFuel ▸ kBound, live⟩
    have scanned := ok
    simp only [z5, z55, z3d, z72, z49, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases z4f wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a, b, op, keep, ha, hab, hb, hop, hk, eval⟩ := possible
    have r := z2c ok pvalid ha hab hb hop hk eval goalMask cv nd
      (z41 goalMask cv (cutSound i _ cv))
    rw [z7 goalMask pvalid (cutSound i) microDepth _ _ cv, Bool.or_false] at r
    have ⟨less, cm⟩ := z2a eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_, k', fits, clive⟩ := cv
    obtain ⟨j, dest, bound, restore, fuelEq, tail⟩ := z8e maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' fits tail
def dagCheckRootsFastBin (mask goal : Word) (rootBounds : List Bound)
    (witnesses : List Witness) (count : Nat) (states : Nat → Option RowState)
    (moves : Array WordMove) (linkList : DagLinkList) (nstock : List Word)
    (nsPow fuel : Nat) : Bool :=
  dagForceWord goal (fun goal' =>
    dagForceWord (z99 mask goal') (fun ngoal =>
      dagForceWord (Nat.xor mask goal') (fun negGoal =>
        z6 goal' rootBounds (fun activeBounds =>
          z38 (linkList 0) (fun rlinks =>
            let cut := zb activeBounds
            let ref := zd2 mask count states moves (fun _ t => za6 rlinks t) 0
            treeBlock 0 nsPow (fun tok =>
              let s := zdd nstock fuel tok
              !z2b mask witnesses s.2.1 ||
                z40 mask goal' ngoal negGoal cut s ||
                ref tok s))))))
theorem lowerDagFastBin {nsPow : Nat} {mask goal : Word} {ps : List (Nat × Nat)} {width fuel count microDepth : Nat}
    {stock : List Word} {states : Nat → Option RowState} {moves : Array WordMove} {linkList : DagLinkList}
    {bounds : List Bound} {nodeBounds : Nat → List Bound} {witnesses : List Witness}
    (hnp : nsPow = 2 ^ (normStock mask stock).length)
    (maskBounds : zf5 (fullMask width) mask)
    (goalMask : zf5 mask goal) (proper : zc3 mask goal)
    (pvalid : pairsValid mask goal ps = true)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, zf5 mask w)
    (nstockNd : (normStock mask stock).Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : KnownBin bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nodeSub : ∀ i b, b ∈ nodeBounds i → b ∈ bounds)
    (rootCheck : dagCheckRootsFastBin mask goal (nodeBounds count) witnesses count states moves linkList
      (normStock mask stock) nsPow fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNodeFastBin mask goal ps nodeBounds
      count microDepth states moves linkList) = true) :
    BinLower mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, S, hk, live, sub⟩ := z59 stockMasked build hit proper
  let nstock := normStock mask stock
  have included : S ⊆ nstock.toFinset := by
    intro w hw; rw [z98, List.mem_toFinset]; exact sub w hw
  obtain ⟨token, tokenBound, eq⟩ := zde nstock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := zdd nstock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : zcb mask goal state := ⟨(z4c nstock token).nodup nstockNd, k, by change k ≤ fuel; omega, by rwa [eq']⟩
  have nodeCutOpen (i : Nat) (s : RowState) (h : zcb mask goal s) :
      zb (((nodeBounds i).filter (z37 goal)).map
        (fun b => (b.1, b.2.1.map (ze7 b.1), b.2.2.1, b.2.2.2))) s = false :=
    z3
      (fun b hb => known b (nodeSub i b (List.mem_filter.mp hb).1))
      (fun b hb => submasks b (nodeSub i b (List.mem_filter.mp hb).1))
      (fun b hb => (List.mem_filter.mp hb).2) h
  have openRoot := z41 goalMask v (nodeCutOpen count _ v)
  have allowed : z2b mask witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr; intro entry mem; apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']; exact z11 (List.all_eq_true.mp essential entry mem) sub live
  unfold dagCheckRootsFastBin at rootCheck
  simp only [z55, z49, z2, z1e] at rootCheck
  have tokLt : token < 0 + nsPow := by change nsPow = 2 ^ nstock.length at hnp; omega
  have checked := treeBlock_at rootCheck (Nat.zero_le token) tokLt
  have hneg : Nat.xor mask goal = mask ^^^ goal := rfl
  rw [hneg, z1f] at checked
  change (!z2b mask witnesses state.2.1 ||
    za7 mask goal (zb (((nodeBounds count).filter (z37 goal)).map
      (fun b => (b.1, b.2.1.map (ze7 b.1), b.2.2.1, b.2.2.2)))) state ||
    zd2 mask count states moves (fun _ t => za6 (linkList 0) t) 0 token state) = true at checked
  simp only [allowed, openRoot, Bool.not_true, Bool.false_or] at checked
  have finish := z1d maskBounds goalMask pvalid nodeCutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveBin mask goal k state.2.1.toFinset := by rwa [eq']
  have nstockMasked : ∀ w ∈ nstock, zf5 mask w := by
    intro w hw
    have h1 : w ∈ nstock.toFinset := List.mem_toFinset.mpr hw
    rw [z98, List.mem_toFinset] at h1
    obtain ⟨orig, omem, rfl⟩ := List.mem_map.mp h1
    exact zb1 (stockMasked orig omem)
  have stateMask : ∀ w ∈ state.2.1, zf5 mask w := fun w hw => nstockMasked _ ((z4c nstock token).subset hw)
  obtain ⟨i, s, hi, restore, cap, plan⟩ := z8e maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k fits plan
inductive BTree (α : Type) where
  | leaf : BTree α
  | node : α → BTree α → BTree α → BTree α
def btreeGet {α : Type} : BTree α → Nat → Option α
  | .leaf, _ => none
  | .node v l r, i =>
    if Nat.beq i 0 then some v
    else if Nat.beq (Nat.land i 1) 1 then btreeGet l (Nat.shiftRight i 1)
    else btreeGet r (Nat.shiftRight (i - 1) 1)
def zcf {α β : Type} : BTree α → Nat → α → (BTree α → β) → β
  | .leaf, _, v, k => k (.node v .leaf .leaf)
  | .node w l r, i, v, k =>
    if Nat.beq i 0 then k (.node v l r)
    else if Nat.beq (Nat.land i 1) 1 then
      zcf l (Nat.shiftRight i 1) v (fun l' => k (.node w l' r))
    else
      zcf r (Nat.shiftRight (i - 1) 1) v (fun r' => k (.node w l r'))
def zaa {α : Type} (words : List Word) (cont : List Word → α) : α :=
  (List.rec (motive := fun _ => (List Word → α) → α) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem z79 {α : Type} (words : List Word) (cont : List Word → α) :
    zaa words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => zaa ws (fun rest => cont (v :: rest))) = _
    rw [z55, ih]
def z93 {α : Type} (bs : List Bound) (cont : List Bound → α) : α :=
  (List.rec (motive := fun _ => (List Bound → α) → α) (fun k => k [])
    (fun b _ next k =>
      dagForceWord b.1 (fun m' =>
        zaa b.2.1 (fun st' =>
          dagForceWord b.2.2.1 (fun lo' =>
            dagForceWord b.2.2.2 (fun g' =>
              next (fun rest => k ((m', st', lo', g') :: rest))))))) bs) cont
theorem z5a {α : Type} (bs : List Bound) (cont : List Bound → α) :
    z93 bs cont = cont bs := by
  induction bs generalizing cont with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨m, st, lo, g⟩
    change dagForceWord m (fun m' => zaa st (fun st' =>
      dagForceWord lo (fun lo' => dagForceWord g (fun g' =>
        z93 bs (fun rest => cont ((m', st', lo', g') :: rest)))))) = _
    rw [z55, z79, z55, z55, ih]
def z3a {α : Type} (mask : Word) (tok : Nat) (st : RowState) (k : Option RowState → α) : α :=
  let (fuel, ws, hist) := st
  let keep := Nat.land tok 3
  let op := Nat.land (Nat.shiftRight tok 2) 3
  let b := Nat.land (Nat.shiftRight tok 4) 63
  let a := Nat.shiftRight tok 10
  if Nat.beq fuel 0 || !Nat.blt b ws.length || !Nat.blt a b then k none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    dagForceWord (z60 mask op x y) (fun w =>
      if Nat.beq w 0 || Nat.beq w mask || ws.contains w then k none
      else
        let rest1 := if Nat.beq (Nat.land keep 1) 1 then ws else ws.erase x
        let rest2 := if Nat.beq (Nat.land keep 2) 2 then rest1 else rest1.erase y
        zaa (zbe w rest2) (fun cws =>
          dagForceWord (fuel - 1) (fun cf =>
            k (some (cf, cws, (w, x, y) :: hist)))))
def za5 (c : Nat) : Nat := Nat.shiftRight c 8 * 1024 + Nat.land c 255
def z8b {α : Type} (mask : Word) (nstock : List Word) (nsPow fuel pw fw : Nat) :
    Nat → Nat → Nat → BTree RowState → (BTree RowState → α) → α
  | 0, _, _, stT, k => k stT
  | rem + 1, j, fpk, stT, k =>
    let e := Nat.land fpk (fullMask fw)
    let par := Nat.land e (fullMask pw)
    dagForceWord (za5 (Nat.shiftRight e pw)) (fun ftok =>
      dagForceWord (Nat.shiftRight fpk fw) (fun fpk' =>
        if Nat.beq par 0 then
          if Nat.blt ftok nsPow then
            zaa (zdd nstock fuel ftok).2.1 (fun rws =>
              zcf stT j (fuel, rws, []) (fun stT' =>
                z8b mask nstock nsPow fuel pw fw rem (j + 1) fpk' stT' k))
          else z8b mask nstock nsPow fuel pw fw rem (j + 1) fpk' stT k
        else
          match btreeGet stT (par - 1) with
          | none => z8b mask nstock nsPow fuel pw fw rem (j + 1) fpk' stT k
          | some pst =>
            z3a mask ftok pst (fun optSt =>
              match optSt with
              | none => z8b mask nstock nsPow fuel pw fw rem (j + 1) fpk' stT k
              | some st =>
                zcf stT j st (fun stT' =>
                  z8b mask nstock nsPow fuel pw fw rem (j + 1) fpk' stT' k))))
def buildStRangeK {α : Type} (mask : Word) (nstock : List Word) (nsPow fuel pw fw : Nat) :
    Nat → Nat → Nat → Nat → BTree RowState → (BTree RowState → α) → α
  | 0, rem, j, fpk, stT, k => z8b mask nstock nsPow fuel pw fw rem j fpk stT k
  | fuelD + 1, rem, j, fpk, stT, k =>
    if Nat.ble rem 8 then
      z8b mask nstock nsPow fuel pw fw rem j fpk stT k
    else
      let h := rem / 2
      let wL := fw * h
      dagForceWord (Nat.land fpk (fullMask wL)) (fun fpkL =>
        dagForceWord (Nat.shiftRight fpk wL) (fun fpkR =>
          buildStRangeK mask nstock nsPow fuel pw fw fuelD h j fpkL stT (fun stT' =>
            buildStRangeK mask nstock nsPow fuel pw fw fuelD (rem - h) (j + h) fpkR stT' k)))
def ze0 {α β : Type} : BTree α → (BTree α → β) → β
  | .leaf, k => k .leaf
  | .node v l r, k => k (.node v l r)
theorem z9f {α β : Type} (t : BTree α) (k : BTree α → β) : ze0 t k = k t := by
  cases t <;> rfl
def runWithStCands {α : Type} (mask : Word) (nstock : List Word) (cands : List Bound)
    (nsPow fuel count pw fw fpk : Nat) (body : List Word → Array Bound → (Nat → Option RowState) → α) : α :=
  zaa nstock (fun fn =>
    z93 cands (fun fc =>
      ze0 (buildStRangeK mask fn nsPow fuel pw fw 16 count 0 fpk .leaf id) (fun stT =>
        body fn (Array.mk fc) (btreeGet stT))))
theorem runWithStCands_eq {α : Type} (mask : Word) (nstock : List Word) (cands : List Bound)
    (nsPow fuel count pw fw fpk : Nat) (body : List Word → Array Bound → (Nat → Option RowState) → α) :
    runWithStCands mask nstock cands nsPow fuel count pw fw fpk body =
      body nstock cands.toArray (btreeGet (buildStRangeK mask nstock nsPow fuel pw fw 16 count 0 fpk .leaf id)) := by
  unfold runWithStCands
  rw [z79, z5a, z9f]
def zc (mask goal : Word) (entry : DagMoveRecord 256) : Bool :=
  let (move, select, inverse) := entry
  Nat.beq (mask &&& fullMask 256) mask &&
  Nat.beq (goal &&& mask) goal &&
  Nat.beq (zef move mask) mask &&
  Nat.beq (zef move goal) goal &&
  treeBlock 0 256 (fun k =>
    dagForceWord k (fun fk =>
      let i : Fin 256 := Fin.ofNat 256 fk
      Nat.beq (inverse (select i)).val fk &&
      Nat.beq (select (inverse i)).val fk &&
      (!mask.testBit fk || Nat.beq (zef move (Nat.shiftLeft 1 fk)) (Nat.shiftLeft 1 (inverse i).val))))
theorem zf {mask goal : Word} {entry : DagMoveRecord 256}
    (ok : zc mask goal entry = true) : z21 (width := 256) mask goal entry := by
  rcases entry with ⟨move, select, inverse⟩
  simp only [zc, Bool.and_eq_true, Nat.beq_eq] at ok
  rcases ok with ⟨⟨⟨⟨hm, hg⟩, mm⟩, mg⟩, hall⟩
  have atI (i : Fin 256) :
      (inverse (select i)).val = i.val ∧
      (select (inverse i)).val = i.val ∧
      ((!mask.testBit i.val || Nat.beq (zef move (Nat.shiftLeft 1 i.val)) (Nat.shiftLeft 1 (inverse i).val)) = true) := by
    have hi := treeBlock_at hall (Nat.zero_le i.val) (by omega)
    simp only [z55] at hi
    have hfin : (Fin.ofNat 256 i.val : Fin 256) = i := by
      ext; simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
    rw [hfin] at hi
    simp only [Bool.and_eq_true, Nat.beq_eq] at hi
    exact ⟨hi.1.1, hi.1.2, hi.2⟩
  refine ⟨?_, ?_, hm, hg, ?_, mm, mg⟩
  · intro i; exact Fin.ext (atI i).1
  · intro i; exact Fin.ext (atI i).2.1
  · intro i hbit
    have h3 := (atI i).2.2
    simp only [hbit, Bool.not_true, Bool.false_or, Nat.beq_eq] at h3
    simpa [Nat.shiftLeft_eq] using h3
theorem dagMovesOfFastCheck {mask goal : Word} {cert : List (DagMoveRecord 256)}
    (ok : cert.all (zc mask goal) = true) :
    DagMovesOK mask goal 256 (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move, select, inverse⟩
    obtain ⟨left, right, bm, gm, basis, mm, mg⟩ :=
      zf (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, z3c left right bm gm basis mm mg⟩
end PEqualNP.Outside.L_meta_122908.Contraction
namespace PEqualNP.Outside.L_meta_122908.Cert
open PEqualNP.Outside.L_meta_122908.Contraction
def f0 : WordMoveStep := ([(0x5555555555555555555555555555555555555555555555555555555555555555,0)],[(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1)])
def f1 : WordMoveStep := ([(0x3333333333333333333333333333333333333333333333333333333333333333,0)],[(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,2)])
def f2 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,0)],[(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4)])
def f3 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff,0)],[(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,8)])
def f4 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff,0)],[(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,16)])
def f5 : WordMoveStep := ([(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff,0)],[(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,32)])
def f6 : WordMoveStep := ([(0xffffffffffffffff0000000000000000ffffffffffffffff,0)],[(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,64)])
def f7 : WordMoveStep := ([(0xffffffffffffffffffffffffffffffff,0)],[(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,128)])
def s01 : WordMoveStep := ([(0x9999999999999999999999999999999999999999999999999999999999999999,0),(0x2222222222222222222222222222222222222222222222222222222222222222,1)],[(0x4444444444444444444444444444444444444444444444444444444444444444,1)])
def s02 : WordMoveStep := ([(0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5,0),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3)],[(0x5050505050505050505050505050505050505050505050505050505050505050,3)])
def s03 : WordMoveStep := ([(0xaa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55,0),(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa,7)],[(0x5500550055005500550055005500550055005500550055005500550055005500,7)])
def s04 : WordMoveStep := ([(0xaaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555,0),(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa,15)],[(0x5555000055550000555500005555000055550000555500005555000055550000,15)])
def s05 : WordMoveStep := ([(0xaaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555,0),(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa,31)],[(0x5555555500000000555555550000000055555555000000005555555500000000,31)])
def s06 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555,0),(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa,63)],[(0x5555555555555555000000000000000055555555555555550000000000000000,63)])
def s07 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa55555555555555555555555555555555,0),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,127)],[(0x5555555555555555555555555555555500000000000000000000000000000000,127)])
def s12 : WordMoveStep := ([(0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3,0),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2)],[(0x3030303030303030303030303030303030303030303030303030303030303030,2)])
def s13 : WordMoveStep := ([(0xcc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33,0),(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc,6)],[(0x3300330033003300330033003300330033003300330033003300330033003300,6)])
def s14 : WordMoveStep := ([(0xcccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333,0),(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)],[(0x3333000033330000333300003333000033330000333300003333000033330000,14)])
def s15 : WordMoveStep := ([(0xcccccccc33333333cccccccc33333333cccccccc33333333cccccccc33333333,0),(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc,30)],[(0x3333333300000000333333330000000033333333000000003333333300000000,30)])
def s16 : WordMoveStep := ([(0xcccccccccccccccc3333333333333333cccccccccccccccc3333333333333333,0),(0xcccccccccccccccc0000000000000000cccccccccccccccc,62)],[(0x3333333333333333000000000000000033333333333333330000000000000000,62)])
def s17 : WordMoveStep := ([(0xcccccccccccccccccccccccccccccccc33333333333333333333333333333333,0),(0xcccccccccccccccccccccccccccccccc,126)],[(0x3333333333333333333333333333333300000000000000000000000000000000,126)])
def s23 : WordMoveStep := ([(0xf00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f,0),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4)],[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f00,4)])
def s24 : WordMoveStep := ([(0xf0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f,0),(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0,12)],[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000,12)])
def s25 : WordMoveStep := ([(0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f,0),(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0,28)],[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f00000000,28)])
def s26 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f,0),(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0,60)],[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0000000000000000,60)])
def s27 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,124)],[(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000000000000000000,124)])
def s34 : WordMoveStep := ([(0xff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff,0),(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00,8)],[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff0000,8)])
def s35 : WordMoveStep := ([(0xff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ff,0),(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00,24)],[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00000000,24)])
def s36 : WordMoveStep := ([(0xff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff,0),(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00,56)],[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff0000000000000000,56)])
def s37 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ff,0),(0xff00ff00ff00ff00ff00ff00ff00ff00,120)],[(0xff00ff00ff00ff00ff00ff00ff00ff00000000000000000000000000000000,120)])
def s45 : WordMoveStep := ([(0xffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff,0),(0xffff000000000000ffff000000000000ffff000000000000ffff0000,16)],[(0xffff000000000000ffff000000000000ffff000000000000ffff00000000,16)])
def s46 : WordMoveStep := ([(0xffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff,0),(0xffff0000ffff00000000000000000000ffff0000ffff0000,48)],[(0xffff0000ffff00000000000000000000ffff0000ffff0000000000000000,48)])
def s47 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff,0),(0xffff0000ffff0000ffff0000ffff0000,112)],[(0xffff0000ffff0000ffff0000ffff00000000000000000000000000000000,112)])
def s56 : WordMoveStep := ([(0xffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff,0),(0xffffffff000000000000000000000000ffffffff00000000,32)],[(0xffffffff000000000000000000000000ffffffff0000000000000000,32)])
def s57 : WordMoveStep := ([(0xffffffff00000000ffffffff0000000000000000ffffffff00000000ffffffff,0),(0xffffffff00000000ffffffff00000000,96)],[(0xffffffff00000000ffffffff00000000000000000000000000000000,96)])
def s67 : WordMoveStep := ([(0xffffffffffffffff00000000000000000000000000000000ffffffffffffffff,0),(0xffffffffffffffff0000000000000000,64)],[(0xffffffffffffffff00000000000000000000000000000000,64)])
def qBase : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def qGoal : Word := 0xffffffffffffffffffffffffffffffeefffffffefffffefefffeffeefefeee00
def r6 (x : Word) : Word := x * 0x1000000000000000100000000000000010000000000000001
def r8 (x : Word) : Word := x * 0x100000000000000000000000000000001
def tM (s m n : Nat) (f : Nat → Bool) := @treeBlock_merge s m n f
abbrev tB := @treeBlock
abbrev Rk (s l : Nat) (f : Nat → Bool) : Prop := treeBlock s l f = true
abbrev dM := @dagMovesOfFastCheck
abbrev MvOK (m g : Word) (mv : Array WordMove) : Prop := DagMovesOK m g 256 mv
def pS (m : Word) (ix : List Nat) : List Word := projectDAGStock m qBase ix
def sF (m g : Word) (ix : List Nat) (l : Nat) : Bound := (m, pS m ix, l, g &&& m)
abbrev Bnd (b : Bound) : Prop := BinLower b.1 b.2.1 b.2.2.2 b.2.2.1
theorem dSB {b : Bound} {om og : Word} {o : List Word} (mv : WordMove) (h : BinLower om o og b.2.2.1) (ok : dagShiftCheckBin 256 b.1 b.2.2.2 om og b.2.1 o mv = true := by decide +kernel) : Bnd b := dagShiftLowerBin (width := 256) mv h ok
theorem nilK : KnownBin [] := fun _ h => False.elim (List.not_mem_nil h)
theorem eK {b : Bound} {bs : List Bound} (nw : Bnd b) (old : KnownBin bs) : KnownBin (b :: bs) := extendKnownBin old nw
def bsh (r i j : Nat) : Nat := Nat.shiftLeft (Nat.land (Nat.shiftRight r i) 1) j
def pX (p : Nat) (i : Fin 256) : Fin 256 := Fin.ofNat 256 (Nat.lor (Nat.lor (Nat.lor (bsh i.val 0 (p &&& 7)) (bsh i.val 1 ((p >>> 3) &&& 7))) (Nat.lor (bsh i.val 2 ((p >>> 6) &&& 7)) (bsh i.val 3 ((p >>> 9) &&& 7)))) (Nat.lor (Nat.lor (bsh i.val 4 ((p >>> 12) &&& 7)) (bsh i.val 5 ((p >>> 15) &&& 7))) (Nat.lor (bsh i.val 6 ((p >>> 18) &&& 7)) (bsh i.val 7 ((p >>> 21) &&& 7)))))
def M_3 := fullMask 8
def W_3 := pS M_3 [0,1,2]
def N_3 := normStock M_3 W_3
def M_4 := fullMask 16
def W_4 := pS M_4 [0,1,2,3]
def N_4 := normStock M_4 W_4
def M_5 := fullMask 32
def W_5 := pS M_5 [0,1,2,3,4]
def N_5 := normStock M_5 W_5
def M_6 := fullMask 64
def W_6 := pS M_6 [0,1,2,3,4,5]
def N_6 := normStock M_6 W_6
def M_7 := fullMask 128
def W_7 := pS M_7 [0,1,2,3,4,5,6]
def N_7 := normStock M_7 W_7
def M_8 := fullMask 256
def W_8 := pS M_8 [0,1,2,3,4,5,6,7]
def N_8 := normStock M_8 W_8
def unpP (k : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, pk => (pk &&& fullMask k, (pk >>> k) &&& fullMask k) :: unpP k n (pk >>> (2 * k))
def palB (cands : Array Bound) (np pi pd pb iw sb cb i : Nat) : List Bound := dagNodeBounds cands pi pd iw sb cb (unpack np pb i)
theorem nbMem {c : List Bound} {np pi pd pb iw sb cb : Nat} : ∀ i b, b ∈ palB c.toArray np pi pd pb iw sb cb i → b ∈ c := fun _ b hb => dagNodeBounds_mem b hb
def expTok (c : Nat) : Nat := (c >>> 8) * 1024 + (c &&& 255)
def treeLStr (pw fw : Nat) : Nat → Nat → Nat → List (Nat × Nat × Nat)
  | 0, _, _ => []
  | n + 1, j, cur => dagForceWord (expTok ((cur &&& fullMask fw) >>> pw)) (fun tk => dagForceWord (cur >>> fw) (fun nxt => (tk, j, 0) :: treeLStr pw fw n (j + 1) nxt))
def unpXStr (w tb db tm dm : Nat) : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, cur => let c := cur &&& fullMask w; dagForceWord (expTok (c &&& tm)) (fun tk => dagForceWord (cur >>> w) (fun nxt => (tk, (c >>> tb) &&& dm, c >>> (tb + db)) :: unpXStr w tb db tm dm n nxt))
def extLB (pw fw fpk tix xix xd tiw tsb xiw xsb tb db ab : Nat) : DagLinkList :=
  fun p =>
    let te := unpack tix tiw p
    let xe := unpack xix xiw p
    let toff := te >>> tsb
    let tsz := te &&& fullMask tsb
    let xsz := xe &&& fullMask xsb
    let xw := tb + db + ab
    dagForceWord ((fpk >>> (fw * toff)) &&& fullMask (fw * tsz)) (fun fcur => dagForceWord ((xd >>> (xw * (xe >>> xsb))) &&& fullMask (xw * xsz)) (fun xcur => treeLStr pw fw tsz toff fcur ++ unpXStr xw tb db (fullMask tb) (fullMask db) xsz xcur))
abbrev RootOK (np : Nat) (m g : Word) (nb : Nat → List Bound) (cnt : Nat) (st : Nat → Option RowState) (mv : Array WordMove) (l : DagLinkList) (e : List Witness) (n : List Word) (fl : Nat) : Prop :=
  dagCheckRootsFastBin m g (nb cnt) e cnt st mv l n np fl = true
def dagSideOK (np : Nat) (mask goal : Word) (stock : List Word) (ps : List (Nat × Nat)) (witnesses : List Witness) (bounds : List Bound) : Bool :=
  (np == 2 ^ (normStock mask stock).length) && (mask &&& fullMask 256 == mask) && (goal &&& mask == goal) && (goal != 0 && goal != mask) &&
  pairsValid mask goal ps && stock.all (fun w => w &&& mask == w) &&
  ((normStock mask stock).dedup.length == (normStock mask stock).length) &&
  witnesses.all (essentialB mask goal stock) && bounds.all (fun b => mask &&& b.1 == b.1)
def stOf (m : Word) (n : List Word) (np fl cnt pw fw fpk : Nat) : Nat → Option RowState := btreeGet (buildStRangeK m n np fl pw fw 16 cnt 0 fpk .leaf id)
theorem ofRR {m g : Word} {n : List Word} {c : List Bound} {np fl cnt pw fw fpk : Nat} (nf : Array Bound → Nat → List Bound) {mv : Array WordMove} {l : DagLinkList} {e : List Witness} (h : runWithStCands m n c np fl cnt pw fw fpk (fun fn cf st => dagCheckRootsFastBin m g (nf cf cnt) e cnt st mv l fn np fl) = true := by decide +kernel) : RootOK np m g (nf c.toArray) cnt (stOf m n np fl cnt pw fw fpk) mv l e n fl := by rw [runWithStCands_eq] at h; exact h
theorem ofRk {m g : Word} {p : List (Nat × Nat)} {n : List Word} {c : List Bound} {np fl cnt md pw fw fpk : Nat} (nf : Array Bound → Nat → List Bound) {mv : Array WordMove} {l : DagLinkList} (s ln : Nat) (h : runWithStCands m n c np fl cnt pw fw fpk (fun _ cf st => treeBlock s ln (dagCheckNodeFastBin m g p (nf cf) cnt md st mv l)) = true := by decide +kernel) : Rk s ln (dagCheckNodeFastBin m g p (nf c.toArray) cnt md (stOf m n np fl cnt pw fw fpk) mv l) := by rw [runWithStCands_eq] at h; exact h
theorem mkDagLower {np : Nat} {mask goal : Word} (ps : List (Nat × Nat)) (nodeBounds : Nat → List Bound) (microDepth : Nat) {fuel count : Nat} {stock : List Word} {states : Nat → Option RowState} {moves : Array WordMove} {linkList : DagLinkList}
    {bounds : List Bound} {witnesses : List Witness}
    (autos : DagMovesOK mask goal 256 moves) (known : KnownBin bounds)
    (nodeCheck : Rk 0 count (dagCheckNodeFastBin mask goal ps nodeBounds count microDepth states moves linkList))
    (rootCheck : RootOK np mask goal nodeBounds count states moves linkList witnesses (normStock mask stock) fuel)
    (nodeSub : ∀ i b, b ∈ nodeBounds i → b ∈ bounds)
    (side : dagSideOK np mask goal stock ps witnesses bounds = true := by decide +kernel) : BinLower mask stock goal (fuel + 1) := by
  simp only [dagSideOK, Bool.and_eq_true] at side
  rcases side with ⟨⟨⟨⟨⟨⟨⟨⟨hnp, hm⟩, hg⟩, hp1, hp2⟩, hs⟩, hst⟩, hnd⟩, hess⟩, hsub⟩
  unfold RootOK at rootCheck
  exact lowerDagFastBin (beq_iff_eq.mp hnp) (beq_iff_eq.mp hm) (beq_iff_eq.mp hg) ⟨bne_iff_ne.mp hp1, bne_iff_ne.mp hp2⟩ hs autos
    (stockMaskedOfCheck hst) (List.nodup_iff_length_dedup_eq.mpr (beq_iff_eq.mp hnd)) hess known
    (fun x hx => beq_iff_eq.mp (List.all_eq_true.mp hsub x hx)) nodeSub rootCheck nodeCheck
def U_0 : DagMoveRecord 256 := ([s12],pX 0xfac650,pX 0xfac650)
def U_1 : DagMoveRecord 256 := ([s23],pX 0xfac4c8,pX 0xfac4c8)
def U_2 : DagMoveRecord 256 := ([s01,s13,s23],pX 0xfac419,pX 0xfac2c2)
def U_3 : DagMoveRecord 256 := ([s01,s23],pX 0xfac4c1,pX 0xfac4c1)
def U_4 : DagMoveRecord 256 := ([s02,s13],pX 0xfac21a,pX 0xfac21a)
def U_5 : DagMoveRecord 256 := ([s13,s23],pX 0xfac458,pX 0xfac2d0)
def U_6 : DagMoveRecord 256 := ([s34],pX 0xfab888,pX 0xfab888)
def U_7 : DagMoveRecord 256 := ([s01],pX 0xfac681,pX 0xfac681)
def U_8 : DagMoveRecord 256 := ([s12,s23],pX 0xfac2d0,pX 0xfac458)
def U_9 : DagMoveRecord 256 := ([s12,s34],pX 0xfab850,pX 0xfab850)
def U_a : DagMoveRecord 256 := ([s01,s12],pX 0xfac611,pX 0xfac642)
def U_b : DagMoveRecord 256 := ([s01,s34],pX 0xfab881,pX 0xfab881)
def U_c : DagMoveRecord 256 := ([s02,s12,s23],pX 0xfac2c2,pX 0xfac419)
def U_d : DagMoveRecord 256 := ([s03],pX 0xfac08b,pX 0xfac08b)
def U_e : DagMoveRecord 256 := ([s12,s45],pX 0xfa5650,pX 0xfa5650)
def U_f : DagMoveRecord 256 := ([s13],pX 0xfac298,pX 0xfac298)
def U_g : DagMoveRecord 256 := ([s45],pX 0xfa5688,pX 0xfa5688)
def G0 : Word := 0xe8
def F0 : Bound := (M_3,W_3,4,G0)
def E0 := unpackWitnesses W_3 [1538,263681,526849]
def C0 : List Bound := []
def P0 := unpP 3 16 0x1ce5639d73c51835a694d2d3
def D0 : Nat := 0xe
def L0 := extLB 1 4 D0 0x1 0x0 0x0 1 1 0 0 1 1 0
def S0 := stOf M_3 N_3 8 3 1 1 4 D0
def V0 := dagMoves ([] : List (DagMoveRecord 256))
theorem A0 : MvOK M_3 G0 V0 := dM (by decide +kernel)
def Q0 (c : Array Bound) : Nat → List Bound := palB c 0x0 0x0 0x0 1 2 1 1
def J0 := Q0 C0.toArray
def X0 := dagCheckNodeFastBin M_3 G0 P0 J0 1 0 S0 V0 L0
theorem R0 : RootOK 8 M_3 G0 J0 1 S0 V0 L0 E0 N_3 3 := ofRR Q0
theorem Y0 : Rk 0 1 X0 := ofRk Q0 0 1
theorem K0 : KnownBin C0 := nilK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H0 : Bnd F0 := mkDagLower P0 J0 0 A0 K0 Y0 R0 nbMem
def G1 : Word := 0xffe8
def F1 : Bound := (M_4,W_4,5,G1)
def E1 := unpackWitnesses W_4 [1538,263681,526849,790528]
def C1 : List Bound := [F0]
def P1 := unpP 4 44 0x4f2f0d1c0b1a49291f070e162c254a434d2b4e091b182e0a471d28270c17054806034c2a1926464508151323
def D1 : Nat := 0x0
def L1 := extLB 1 2 D1 0x0 0x0 0x0 0 0 0 0 1 1 0
def S1 := stOf M_4 N_4 16 4 0 1 2 D1
def V1 := dagMoves ([] : List (DagMoveRecord 256))
theorem A1 : MvOK M_4 G1 V1 := dM (by decide +kernel)
def Q1 (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J1 := Q1 C1.toArray
def X1 := dagCheckNodeFastBin M_4 G1 P1 J1 0 0 S1 V1 L1
theorem R1 : RootOK 16 M_4 G1 J1 0 S1 V1 L1 E1 N_4 4 := ofRR Q1
theorem Y1 : Rk 0 0 X1 := rfl
theorem K1 : KnownBin C1 := (eK H0 nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H1 : Bnd F1 := mkDagLower P1 J1 0 A1 K1 Y1 R1 nbMem
def G2 : Word := 0xfee8
def F3 := sF 0xf0f G2 [0,1,3] 4
theorem H3 : Bnd F3 := dSB [s23] H0
def F4 := sF 0x3333 G2 [0,2,3] 4
theorem H4 : Bnd F4 := dSB [s12,s23] H0
def F5 := sF 0x5555 G2 [1,2,3] 4
theorem H5 : Bnd F5 := dSB [s01,s12,s23] H0
def F2 : Bound := (M_4,W_4,7,G2)
def E2 := unpackWitnesses W_4 [1538,263681,526849,791041]
def C2 : List Bound := [F3,F0,F4,F5]
def P2 := unpP 4 50 0x8f4f2f0d1c0b1a4929071f160e852c254a8386438d4d8b8e2b4e091b472e0a271d17050c06034c8c8a892a26464519151323
def D2 : Nat := 0x46144c69920f90648132078
def L2 := extLB 3 13 D2 0x320aaca1 0x2d140 0x16484323248a1231391085063372999948d88664423 5 2 6 3 10 3 4
def S2 := stOf M_4 N_4 16 6 7 3 13 D2
def V2 := dagMoves ([U_1,U_0,U_5,U_7,U_3,U_a,U_2,U_4] : List (DagMoveRecord 256))
theorem A2 : MvOK M_4 G2 V2 := dM (by decide +kernel)
def Q2 (c : Array Bound) : Nat → List Bound := palB c 0x57 0x40 0xe4 1 4 3 2
def J2 := Q2 C2.toArray
def X2 := dagCheckNodeFastBin M_4 G2 P2 J2 7 0 S2 V2 L2
theorem R2 : RootOK 16 M_4 G2 J2 7 S2 V2 L2 E2 N_4 6 := ofRR Q2
theorem Y2 : Rk 0 7 X2 := ofRk Q2 0 7
theorem K2 : KnownBin C2 := (eK H3 (eK H0 (eK H4 (eK H5 nilK))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H2 : Bnd F2 := mkDagLower P2 J2 0 A2 K2 Y2 R2 nbMem
def G6 : Word := 0xd4
def F6 : Bound := (M_3,W_3,4,G6)
def E6 := unpackWitnesses W_3 [1027,263168,526336]
def C6 : List Bound := []
def P6 := unpP 3 16 0x1ce72ab9e3cc18a7efb0409a
def D6 : Nat := 0xe
def L6 := extLB 1 4 D6 0x1 0x0 0x0 1 1 0 0 1 1 0
def S6 := stOf M_3 N_3 8 3 1 1 4 D6
def V6 := dagMoves ([] : List (DagMoveRecord 256))
theorem A6 : MvOK M_3 G6 V6 := dM (by decide +kernel)
def Q6 (c : Array Bound) : Nat → List Bound := palB c 0x0 0x0 0x0 1 2 1 1
def J6 := Q6 C6.toArray
def X6 := dagCheckNodeFastBin M_3 G6 P6 J6 1 0 S6 V6 L6
theorem R6 : RootOK 8 M_3 G6 J6 1 S6 V6 L6 E6 N_3 3 := ofRR Q6
theorem Y6 : Rk 0 1 X6 := ofRk Q6 0 1
theorem K6 : KnownBin C6 := nilK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H6 : Bnd F6 := mkDagLower P6 J6 0 A6 K6 Y6 R6 nbMem
def G7 : Word := 0xe4
def F7 : Bound := (M_3,W_3,3,G7)
def E7 := unpackWitnesses W_3 [1027,263168,526849]
def C7 : List Bound := []
def P7 := unpP 3 16 0x1ce3e719e74588a7e694d09a
def D7 : Nat := 0xe
def L7 := extLB 1 4 D7 0x1 0x0 0x0 1 1 0 0 1 1 0
def S7 := stOf M_3 N_3 8 2 1 1 4 D7
def V7 := dagMoves ([] : List (DagMoveRecord 256))
theorem A7 : MvOK M_3 G7 V7 := dM (by decide +kernel)
def Q7 (c : Array Bound) : Nat → List Bound := palB c 0x0 0x0 0x0 1 2 1 1
def J7 := Q7 C7.toArray
def X7 := dagCheckNodeFastBin M_3 G7 P7 J7 1 0 S7 V7 L7
theorem R7 : RootOK 8 M_3 G7 J7 1 S7 V7 L7 E7 N_3 2 := ofRR Q7
theorem Y7 : Rk 0 1 X7 := ofRk Q7 0 1
theorem K7 : KnownBin C7 := nilK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H7 : Bnd F7 := mkDagLower P7 J7 0 A7 K7 Y7 R7 nbMem
def G8 : Word := 0xfed4
def F9 := sF 0x3333 G8 [0,2,3] 3
theorem H9 : Bnd F9 := dSB [s12,s23] H7
def Fa := sF 0xf0f G8 [0,1,3] 3
theorem Ha : Bnd Fa := dSB [s23] H7
def F8 : Bound := (M_4,W_4,6,G8)
def E8 := unpackWitnesses W_4 [1027,263168,526336,791041]
def C8 : List Bound := [F6,F9,Fa]
def P8 := unpP 4 50 0x8f5e3e0d1c0b1f1a0e073d165b3486528d5f5c8e8b1b3a3f0a091d39560c17365906148482125d8c8a893b37575419040232
def D8 : Nat := 0x9e79e50c49ca98a9d99999191d1078
def L8 := extLB 3 12 D8 0x92020b900a8601 0x320002b102840 0x90e0c241448b47358c691dce33 7 3 5 2 10 4 1
def S8 := stOf M_4 N_4 16 5 10 3 12 D8
def V8 := dagMoves ([U_0] : List (DagMoveRecord 256))
theorem A8 : MvOK M_4 G8 V8 := dM (by decide +kernel)
def Q8 (c : Array Bound) : Nat → List Bound := palB c 0x1f 0x18 0x24 1 3 2 2
def J8 := Q8 C8.toArray
def X8 := dagCheckNodeFastBin M_4 G8 P8 J8 10 0 S8 V8 L8
theorem R8 : RootOK 16 M_4 G8 J8 10 S8 V8 L8 E8 N_4 5 := ofRR Q8
theorem Y8 : Rk 0 10 X8 := ofRk Q8 0 10
theorem K8 : KnownBin C8 := (eK H6 (eK H9 (eK Ha nilK)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H8 : Bnd F8 := mkDagLower P8 J8 0 A8 K8 Y8 R8 nbMem
def Gb : Word := 0xfffeeac0
def Fc := sF 0x550055 Gb [1,2,4] 4
theorem Hc : Bnd Fc := dSB [s01,s12,s24,s34] H0
def Fd := sF 0x3030303 Gb [0,3,4] 4
theorem Hd : Bnd Fd := dSB [s13,s24] H0
def Fe := sF 0x555500 Gb [1,2,3] 4
theorem He : Bnd Fe := dSB [f4,s03] H6
def Ff := sF 0xa500a5 Gb [0,1,4] 4
theorem Hf : Bnd Ff := dSB [f2,s24,s34] H0
def Fg := sF 0xc030c03 Gb [0,1,4] 4
theorem Hg : Bnd Fg := dSB [f3,s24,s34] H0
def Fb : Bound := (M_5,W_5,8,Gb)
def Eb := unpackWitnesses W_5 [4616,265220,527362,791041,1057281]
def Cb : List Bound := [Fc,Fd,Fe,Ff,Fg]
def Pb := unpP 5 60 0x234561c50b2f4352bc4b27014439891ecb1239491686f0ac090e44e1a4870602d09c47650a9618a654946018666715a460b52521885212844732b54e6398d1486b19ca752c310a44621909
def Db : Nat := 0x932419405513e34c8e32217083e248c41f104c41f0
def Lb := extLB 4 14 Db 0xb400000267931c1 0xd3b2920900 0x4c1886084383a614e2ea116908a09d4f438721934cf109f8443641fb10cd105e8423 6 2 8 4 10 4 3
def Sb := stOf M_5 N_5 32 7 12 4 14 Db
def Vb := dagMoves ([U_0,U_3,U_c,U_2,U_4,U_d] : List (DagMoveRecord 256))
theorem Ab : MvOK M_5 Gb Vb := dM (by decide +kernel)
def Qb (c : Array Bound) : Nat → List Bound := palB c 0x34f 0x50 0x28c8 1 4 3 3
def Jb := Qb Cb.toArray
def Xb := dagCheckNodeFastBin M_5 Gb Pb Jb 12 0 Sb Vb Lb
theorem Rb : RootOK 32 M_5 Gb Jb 12 Sb Vb Lb Eb N_5 7 := ofRR Qb
theorem Yb : Rk 0 12 Xb := ofRk Qb 0 12
theorem Kb : KnownBin Cb := (eK Hc (eK Hd (eK He (eK Hf (eK Hg nilK)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Hb : Bnd Fb := mkDagLower Pb Jb 0 Ab Kb Yb Rb nbMem
def Gh : Word := 0xfffceac0
def Fi := sF 0xaa00aa Gh [1,2,4] 4
theorem Hi : Bnd Fi := dSB [f0,s01,s12,s24,s34] H0
def Fj := sF 0x21212121 Gh [0,3,4] 4
theorem Hj : Bnd Fj := dSB [f2,s13,s24] H0
def Fk := sF 0x9090909 Gh [0,3,4] 4
theorem Hk : Bnd Fk := dSB [f1,s13,s24] H0
def Fh : Bound := (M_5,W_5,7,Gh)
def Eh := unpackWitnesses W_5 [4616,265220,527362,791041,1057794]
def Ch : List Bound := [Fc,Fi,Fj,Fk]
def Ph := unpP 5 60 0x1dc1242c9c158af12c7b0d50e6245a0508e524391bc2b024181386921d940b42711d522a58629a29518061999c569188e6358ccb586214848942b54e6398d1cc6b19ca752c520a44621909
def Dh : Nat := 0x1328cd0bd08d07c
def Lh := extLB 2 12 Dh 0x44e1 0x8 0x37f73 5 2 2 2 6 2 1
def Sh := stOf M_5 N_5 32 6 5 2 12 Dh
def Vh := dagMoves ([U_0] : List (DagMoveRecord 256))
theorem Ah : MvOK M_5 Gh Vh := dM (by decide +kernel)
def Qh (c : Array Bound) : Nat → List Bound := palB c 0xf 0x40 0x78 1 4 3 2
def Jh := Qh Ch.toArray
def Xh := dagCheckNodeFastBin M_5 Gh Ph Jh 5 0 Sh Vh Lh
theorem Rh : RootOK 32 M_5 Gh Jh 5 Sh Vh Lh Eh N_5 6 := ofRR Qh
theorem Yh : Rk 0 5 Xh := ofRk Qh 0 5
theorem Kh : KnownBin Ch := (eK Hc (eK Hi (eK Hj (eK Hk nilK))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Hh : Bnd Fh := mkDagLower Ph Jh 0 Ah Kh Yh Rh nbMem
def Gl : Word := 0xfffafcc0
def Fm := sF 0x99999999 Gl [0,2,3,4] 7
theorem Hm : Bnd Fm := dSB [f1,s12,s23,s34] H2
def Fl : Bound := (M_5,W_5,7,Gl)
def El := unpackWitnesses W_5 [8720,265220,527362,791554,1057281]
def Cl : List Bound := [Fm]
def Pl := unpP 5 60 0x4b0561c4ac2f4354bd0b270142bc4b1ecb14392a1686f2386a0e44e0ac870602d028474c40c09ca692a46018664e65a95918862142d4ad4b52b2508c4310a1cc6b19ca794c311284621a11
def Dl : Nat := 0x0
def Ll := extLB 1 2 Dl 0x0 0x0 0x0 0 0 0 0 1 1 0
def Sl := stOf M_5 N_5 32 6 0 1 2 Dl
def Vl := dagMoves ([] : List (DagMoveRecord 256))
theorem Al : MvOK M_5 Gl Vl := dM (by decide +kernel)
def Ql (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def Jl := Ql Cl.toArray
def Xl := dagCheckNodeFastBin M_5 Gl Pl Jl 0 0 Sl Vl Ll
theorem Rl : RootOK 32 M_5 Gl Jl 0 Sl Vl Ll El N_5 6 := ofRR Ql
theorem Yl : Rk 0 0 Xl := rfl
theorem Kl : KnownBin Cl := (eK Hm nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Hl : Bnd Fl := mkDagLower Pl Jl 0 Al Kl Yl Rl nbMem
def Gn : Word := 0xffffffeefff8f888
def Fo := sF 0x44444444 Gn [2,3,4] 4
theorem Ho : Bnd Fo := dSB [f1,s02,s13,s24,s34] H0
def Fp := sF 0x22222222 Gn [2,3,4] 4
theorem Hp : Bnd Fp := dSB [f0,s02,s13,s24,s34] H0
def Fq := sF 0xf0000000f0 Gn [0,1,5] 4
theorem Hq : Bnd Fq := dSB [f2,s25,s35,s45] H0
def Fr := sF 0xf0000000f Gn [0,1,5] 4
theorem Hr : Bnd Fr := dSB [s25,s35,s45] H0
def Fs := sF 0xf0f0f0f0f0f0f0f Gn [0,1,3,4,5] 8
theorem Hs : Bnd Fs := dSB [s13,s24,s45] Hb
def Ft := sF 0xffff0000ffff Gn [0,1,2,3,5] 7
theorem Ht : Bnd Ft := dSB [s02,s12,s45] Hh
def Fu := sF 0x101010101010101 Gn [3,4,5] 4
theorem Hu : Bnd Fu := dSB [s03,s14,s25] H0
def Fv := sF 0x3333333333333333 Gn [0,2,3,4,5] 7
theorem Hv : Bnd Fv := dSB [s12,s23,s34,s45] Hl
def Fw := sF 0xff00ff0000 Gn [0,1,2,4] 6
theorem Hw : Bnd Fw := dSB [f5,s04,s14,s24,s34] H8
def Fx := sF 0xff00ff00ff00ff Gn [0,1,2,4,5] 7
theorem Hx : Bnd Fx := dSB [s02,s12,s34,s45] Hh
def Fy := sF 0x5555555555555555 Gn [1,2,3,4,5] 7
theorem Hy : Bnd Fy := dSB [s01,s12,s23,s34,s45] Hl
def Fz := sF 0xff0000ff00 Gn [0,1,2,3] 6
theorem Hz : Bnd Fz := dSB [f5,s03,s13,s23] H8
def F10 := sF 0xf0f0f0f00f0f0f0f Gn [0,1,2,3,4] 8
theorem H10 : Bnd F10 := dSB [f5,s13,s24] Hb
def Fn : Bound := (M_6,W_6,10,Gn)
def En := unpackWitnesses W_6 [1538,263681,530440,792580,1058820,1327617]
def Cn : List Bound := [Fo,Fp,Fq,Fr,Fs,Ft,Fu,Fv,Fw,Fx,Fy,Fz,F10]
def Pn := unpP 6 60 0x4834a205908e44328346101804d24318391490c00c1430034b247143093492c2aa83082826929a49a4969269252282594594558228211a621841841445349316519618e28e24b28b0a215514d24d14718706111410c20c043083
def Dn : Nat := 0x689629948a71073127d04b0f2b0f298f4b8e246d27c8ac6729872926246646650d850803282228028a612861246109e10861062103e1026107e0
def Ln := extLB 5 16 Dn 0x70401b1000032581a9d06620000000012181389840058a483001 0xe10000d9bcaaa1990000000091007469003e00000700 0x6c6c34a65517ea0a6544f2821978c8b264df58263e1148e70df34631c2f8d14d7c92ad3e5499a94c85a5c292312916794d3c871d538a2fc414d105e8423 9 4 8 3 10 5 2
def Sn := stOf M_6 N_6 64 9 29 5 16 Dn
def Vn := dagMoves ([U_6,U_7,U_b] : List (DagMoveRecord 256))
theorem An : MvOK M_6 Gn Vn := dM (by decide +kernel)
def Qn (c : Array Bound) : Nat → List Bound := palB c 0x550585868748233885771635254 0x2c599a156d9563d89602400 0xa5320297560c95407214082a9754a95140c5b420b51840a72 4 10 4 4
def Jn := Qn Cn.toArray
def Xn := dagCheckNodeFastBin M_6 Gn Pn Jn 29 0 Sn Vn Ln
theorem Rn : RootOK 64 M_6 Gn Jn 29 Sn Vn Ln En N_6 9 := ofRR Qn
theorem Yn : Rk 0 29 Xn := ofRk Qn 0 29
theorem Kn : KnownBin Cn := (eK Ho (eK Hp (eK Hq (eK Hr (eK Hs (eK Ht (eK Hu (eK Hv (eK Hw (eK Hx (eK Hy (eK Hz (eK H10 nilK)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Hn : Bnd Fn := mkDagLower Pn Jn 0 An Kn Yn Rn nbMem
def G11 : Word := 0xfffefee8
def F12 := sF 0xff00ff G11 [0,1,2,4] 7
theorem H12 : Bnd F12 := dSB [s34] H2
def F13 := sF 0xf0f0f0f G11 [0,1,3,4] 7
theorem H13 : Bnd F13 := dSB [s23,s34] H2
def F14 := sF 0x33333333 G11 [0,2,3,4] 7
theorem H14 : Bnd F14 := dSB [s12,s23,s34] H2
def F15 := sF 0xf000f G11 [0,1,4] 4
theorem H15 : Bnd F15 := dSB [s24,s34] H0
def F16 := sF 0x55555555 G11 [1,2,3,4] 7
theorem H16 : Bnd F16 := dSB [s01,s12,s23,s34] H2
def F17 := sF 0x330033 G11 [0,2,4] 4
theorem H17 : Bnd F17 := dSB [s12,s24,s34] H0
def F18 := sF 0x11111111 G11 [2,3,4] 4
theorem H18 : Bnd F18 := dSB [s02,s13,s24,s34] H0
def F11 : Bound := (M_5,W_5,10,G11)
def E11 := unpackWitnesses W_5 [1538,263681,526849,791041,1057281]
def C11 : List Bound := [F0,F12,F13,F14,F2,F3,F15,F16,F17,Fd,F18]
def P11 := unpP 5 60 0x865198549586a1346853858112590d870332351c0490b1590e12c3523809270140ac871684e028470e42d09c050600c018034621885212844942310c429091484a11886214310a42508c43
def D11 : Nat := 0x1a44a68112283d690d9a8358a0d12733060ca282a684a498284809ca8234a0800e1b0a868161903865a9176805da1966905629146bc51a9148a44d2f132a44ca0130bc4e28116a04628102a03c360e0583a290c4a431200c2bc30a90c2a02daf0a6a428290a0d82416092a4202f080ba202e080aa20290803a201c878a61921064601a298549c1421058a41129042a4102f040a41229832840c278309c0c21830840da182264081f02066081902026040f80
def L11 := extLB 7 18 D11 0x271000000000000269000000000000000984000000000000002599464990639000000000000000002318a621864000000084400002090000000000805f97a800769d1725b3634005e9715a55a001354a513408cf304ab24c6d0f81502401 0x1fa10000000000000fc0fd0800000000000000000000007c87d0bd88e34ef17704000db0ec0f5c3aa2d1200000000000000000000000cc2e41308d821be18000000000bd0800000176200000000016c5b220002c4348d995c3c9f92f827b0bc0ddc2ea2731390595ac055d1ad0d5c6a2639c153c9883e716484b4012000 0x27140126b40066a40026940a6005c8233409e3250620a303229408a2850824b4e8233427e4a4e7e32426e494e6e314266484e663042722a50222a40620a306e29501e29405e09306628501628405a08301202344a59500659404658500258404a515046505012023802525c0249507e21400241307e21409a205006394e7e214202384e7a20420a3350121b40023250061a408a0850522b500a2b40061a4046195006224e061a4202214e02194246104e4608420a22304e1b500a1b40461a500a12502a0c500a0b50a6005c41f84c11f83c05f82c01f81ca6005c42004c12003c06002c05f03c75e36025e35081534069e26019e2507d524001d2309149603149505cf94089486029485058f84019e4527daa5e7d52523582312142306da95e6d51521d814131414065985e65485271924e717a4371424221923e217a332142326d914e6d79436d41421d913e1d79331d413265904e65784365404215903e15783315403245c26c01c25c01b24c49a96005a9507d394045a86001a85079384049a15245a05279385205835001825001715001685c11014c41005c056a5041005005583c555360115350113340495260055250053240455160015150013140a4f86040f85001184c00d040094b5209434045105e44f85201284d112b50052a5040c85040cb4d11125205115240c95c11004c05003c40fc5210fb5204fa5240c84d10c83d04c82d84bd6280bc6280a36e80636268ba622cb2500cb2403c8a32205a3064b96228b15008b1403889321c593064a06e64606214885140585000884110584038c03e3868320068310038304cb35208b34244b2526c915e6c81536c59521c914e1c81431c594264905e64805364585214904e148043145842449a5e489152049142449052448c6248836204835244826244796244706e446862545b52105b42485a52045a4244595244505f44485e444053443852583453443353682a52182a42042a3264295214294264205e64185364105214204e141843141042a00b43940a43380a338c09432c09330c0923880843280833080823 10 3 13 5 11 7 6
def S11 := stOf M_5 N_5 32 9 79 7 18 D11
def V11 := dagMoves ([U_6,U_1,([s24,s34],pX 0xfab508,pX 0xfaa8c8),([s23,s34],pX 0xfaa8c8,pX 0xfab508),U_0,U_9,U_5,([s14,s24,s34],pX 0xfab460,pX 0xfa98d0),([s13,s23,s34],pX 0xfaa858,pX 0xfab310),U_8,([s12,s24,s34],pX 0xfab310,pX 0xfaa858),U_f,([s14,s34],pX 0xfab2a0,pX 0xfa9898),([s13,s24],pX 0xfaa318,pX 0xfaa318),([s14,s23,s34],pX 0xfaa2e0,pX 0xfa9518),([s12,s23,s34],pX 0xfa98d0,pX 0xfab460),U_7,U_b,U_3,([s01,s24,s34],pX 0xfab501,pX 0xfaa8c1),([s01,s23,s34],pX 0xfaa8c1,pX 0xfab501),([s02,s12],pX 0xfac642,pX 0xfac611),([s03,s13,s23],pX 0xfac443,pX 0xfac0d1),([s04,s14,s24,s34],pX 0xfab444,pX 0xfa88d1),U_a,([s01,s12,s34],pX 0xfab811,pX 0xfab842),U_2,([s01,s14,s24,s34],pX 0xfab421,pX 0xfa98c2),([s01,s13,s23,s34],pX 0xfaa819,pX 0xfab302),U_4,([s02,s14,s34],pX 0xfab222,pX 0xfa981a),([s03,s14,s23,s34],pX 0xfaa223,pX 0xfa911a),([s03,s14,s23],pX 0xfa9423,pX 0xfa90e2),([s01,s12,s23],pX 0xfac0d1,pX 0xfac443),([s01,s12,s24,s34],pX 0xfab111,pX 0xfaa843),([s01,s13],pX 0xfac099,pX 0xfac283),([s01,s13,s24],pX 0xfaa119,pX 0xfaa303),([s02,s13,s23],pX 0xfac05a,pX 0xfac213),([s02,s14,s24,s34],pX 0xfab062,pX 0xfa9813),([s02,s13,s24,s34],pX 0xfa911a,pX 0xfaa223),([s01,s12,s23,s34],pX 0xfa88d1,pX 0xfab444)] : List (DagMoveRecord 256))
theorem A11 : MvOK M_5 G11 V11 := dM (by decide +kernel)
def Q11 (c : Array Bound) : Nat → List Bound := palB c 0xb00ba00900a0a009a0960a00990809689a98060a9aaa08a0a0008a5727486686a7664a43542144 0x804e99a32e650c898e31661ee21c04000 0x60063971a39850a19230a853206521037350210732419704321165732065073421 4 11 4 4
def J11 := Q11 C11.toArray
def X11 := dagCheckNodeFastBin M_5 G11 P11 J11 79 0 S11 V11 L11
theorem R11 : RootOK 32 M_5 G11 J11 79 S11 V11 L11 E11 N_5 9 := ofRR Q11
theorem Y11 : Rk 0 79 X11 := ofRk Q11 0 79
theorem K11 : KnownBin C11 := (eK H0 (eK H12 (eK H13 (eK H14 (eK H2 (eK H3 (eK H15 (eK H16 (eK H17 (eK Hd (eK H18 nilK)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H11 : Bnd F11 := mkDagLower P11 J11 0 A11 K11 Y11 R11 nbMem
def G19 : Word := 0xfffffffafffafcc0
def F1a := sF 0x9999999999999999 G19 [0,2,3,4,5] 10
theorem H1a : Bnd F1a := dSB [f1,s12,s23,s34,s45] H11
def F19 : Bound := (M_6,W_6,10,G19)
def E19 := unpackWitnesses W_6 [8720,265220,527362,791554,1057281,1327617]
def C19 : List Bound := [F1a]
def P19 := unpP 6 60 0xf301804d04b1070b225100c00a08707188a88604714603048a4860060c64b28b28aa8a643083082882426925949a49622821841841416515514d24d24b8a312411410c20c20a8210e30d30cb0c714749306105108a086106411
def D19 : Nat := 0x0
def L19 := extLB 1 2 D19 0x0 0x0 0x0 0 0 0 0 1 1 0
def S19 := stOf M_6 N_6 64 9 0 1 2 D19
def V19 := dagMoves ([] : List (DagMoveRecord 256))
theorem A19 : MvOK M_6 G19 V19 := dM (by decide +kernel)
def Q19 (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J19 := Q19 C19.toArray
def X19 := dagCheckNodeFastBin M_6 G19 P19 J19 0 0 S19 V19 L19
theorem R19 : RootOK 64 M_6 G19 J19 0 S19 V19 L19 E19 N_6 9 := ofRR Q19
theorem Y19 : Rk 0 0 X19 := rfl
theorem K19 : KnownBin C19 := (eK H1a nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H19 : Bnd F19 := mkDagLower P19 J19 0 A19 K19 Y19 R19 nbMem
def G1b : Word := 0xfffffffefffeeac0
def F1c := sF 0x55005500550055 G1b [1,2,4,5] 7
theorem H1c : Bnd F1c := dSB [s01,s12,s24,s35] H2
def F1d := sF 0x303030303030303 G1b [0,3,4,5] 7
theorem H1d : Bnd F1d := dSB [s13,s24,s35,s45] H2
def F1e := sF 0xffff0000ffff G1b [0,1,2,3,5] 8
theorem H1e : Bnd F1e := dSB [s45] Hb
def F1f := sF 0x5500005500 G1b [1,2,3] 4
theorem H1f : Bnd F1f := dSB [f5,s03] H6
def F1g := sF 0x5500000055 G1b [1,2,5] 4
theorem H1g : Bnd F1g := dSB [s01,s12,s25,s35,s45] H0
def F1h := sF 0x3000300030003 G1b [0,4,5] 4
theorem H1h : Bnd F1h := dSB [s14,s25,s34,s45] H0
def F1i := sF 0xa500a500a500a5 G1b [0,1,4,5] 7
theorem H1i : Bnd F1i := dSB [f2,s24,s35] H2
def F1j := sF 0xc030c030c030c03 G1b [0,1,4,5] 7
theorem H1j : Bnd F1j := dSB [f3,s24,s35] H2
def F1k := sF 0x30300000303 G1b [0,3,5] 4
theorem H1k : Bnd F1k := dSB [s13,s25,s45] H0
def F1l := sF 0x30300003030 G1b [0,2,3] 4
theorem H1l : Bnd F1l := dSB [f5,s02,s12,s23] H6
def F1m := sF 0x3033030 G1b [0,2,3] 4
theorem H1m : Bnd F1m := dSB [f4,s02,s12,s23] H6
def F1b : Bound := (M_6,W_6,11,G1b)
def E1b := unpackWitnesses W_6 [4616,265220,527362,791041,1057281,1327617]
def C1b : List Bound := [F1c,Fc,F1d,Fb,F1e,F1f,F1g,F1h,Fd,F1i,Fe,F1j,F1k,F1l,F1m]
def P1b := unpP 6 60 0x4b0090f305908e0c91070b201804d0470870713141493061460302922860060c643083032c31c2aa29a2282181651558288248228211241144184144124110e30d314d28e30e30d0a20920cb0c714728b061051049086106209
def D1b : Nat := 0x1ae6d06b91ae5f681741e572895920530b945ae492510da13a6a0e5a738684e11837498d83633098cc1e33464c81ab2680c4902f460ba362d4a0ada72a684a9212a8d8a1aea76b89d262647a94a2248a08da8238a084a11f09c7c211f0d874161d68469a9996a0603e180b859a7156845417144624c17134724919928a0449c8f2423d188d05c35a10c29c32290b0f82c2f0b0982c990a07c281c8a06a28190a68425210946024a70928425af086a420a908280202f0849e1d27074861d21078a41929062bc18a9060fa183e060bc18290609a19a1050da14360509e142705084141e850521011846840d21834620c27030860c210305c0c118368608990207e081f02066081902466041181026041f80
def L1b := extLB 7 18 D1b 0x3c0800000000000000000000077100000000000ec2003a880000000000000e83cc400000e4200388800000000000000000038080000000000000de20000000000000000000001b8768eb2d43a4400000cc790b18800c4384700800be370c005b1b25606b8d61a8400298800a060027100000134660ca20012463946188508a088007e4001e93b26e8c956aa854886e4a392215011809801 0x3c85e210000003b860000007684001d810000000000000ea10003a420000000000000000000000000000000000000000000007407984000e50f204001c61e208000000000df1ef07743b62d916c04001a27cf165931c976c0005d06d89606ae1558ea454e2a60d20a8c33e49e0ce0a68400095280024c4000901c68e30316100045062050c28223e19e08de96e08001ac6d226712c3d3d286c3e29a28c084e92038558014000 0xee901398400ea0f47b2300ec4c0380300ea9003823c1e6900399400e41b0351305de94077a400ca4c0319300c4080309300dc1f03685c0d6130b73520d6d00b635e2d6d4972a501ca90134a5c5c8940722404c8540321404ac1402b0400cc0f13407c4ce17031a401c28c12a8410ba0f470a304c25016e04d0b80f4f124e3c29087123e1c28c8b114e2c25083113e0c24c9af84f6a810d2f83f4a80cd30a401bc8c02f1304b0170240305ba9406ea404ba5402e94048e140238404bad406e2402bcd78aeb522b89482c3484b09712ba500908f12bb4d4aed7023b4c4ae9346ab500aa9402995008e5302907c08ed002887c4a05b02807c3a4948692422a4548a885e2a01492787c19c0f02686d0961342383d29ad48a505e094138a645308ed012486c290d78a3b5258690461a315849446124106c488190220829045f2310624881e02e07408c0d02217c9001813047c1400a82037e978df25217e9385f24205e4c09f85e27c1481f84e07c1081701247c9041692202a0889e3522765789d4622701b958a501629005b23215a8c118950062500169304461450d0500461040d0400560f41203c0380c40a830262d489825225c5789695265417d9105345413d110430520f49636e256d880db4d35498855252152900951622501b9908624421480d84102810093a5f24c97892a532489480a23d247188d1362144d48912622425b8901620365340a14c23a1b88e062234d488b85f22c1788a852522504489311264a449123118485088410220c40602101204c88b5222094c0412221c178868532181480202291358e04c63212d4ec4262710949442421108ca8416261054904142a0e1be8306ea0a18e8206260e17d8305e60a14d8205240e13d0304e40a10d0204290714e01b5320690ec115370450d4113310448e8105360410d01033 11 4 13 5 11 7 4
def S1b := stOf M_6 N_6 64 10 121 7 18 D1b
def V1b := dagMoves ([U_g,U_0,U_e,U_3,([s01,s23,s45],pX 0xfa54c1,pX 0xfa54c1),U_c,([s02,s12,s23,s45],pX 0xfa52c2,pX 0xfa5419),U_2,U_4,U_d,([s03,s45],pX 0xfa508b,pX 0xfa508b)] : List (DagMoveRecord 256))
theorem A1b : MvOK M_6 G1b V1b := dM (by decide +kernel)
def Q1b (c : Array Bound) : Nat → List Bound := palB c 0xb8000bc80f04800955e0782978526fabe5203ecf7de727d40f7c9e07800f7d2d54d0d43a1099d25192a3663d2b2c10f4d64f79de73baf391e2939d089b9124a923155a1ab52839ce449ce7 0x8858357e57867266d56856265d55765164b64563f63963362d62671f7187108088008000 0x71b900a5432a814a2c61741d5203615053ed24c7120c83204d2106687215b937c1e5c120834107714302351240614230c1432073a561206154320ec514320a563204187154320 5 12 4 4
def J1b := Q1b C1b.toArray
def X1b := dagCheckNodeFastBin M_6 G1b P1b J1b 121 0 S1b V1b L1b
theorem R1b : RootOK 64 M_6 G1b J1b 121 S1b V1b L1b E1b N_6 10 := ofRR Q1b
theorem T1b_0 : Rk 0 96 X1b := ofRk Q1b 0 96
theorem T1b_1 : Rk 96 25 X1b := ofRk Q1b 96 25
theorem Y1b : Rk 0 121 X1b := (tM 0 96 25 X1b T1b_0 T1b_1)
theorem K1b : KnownBin C1b := (eK H1c (eK Hc (eK H1d (eK Hb (eK H1e (eK H1f (eK H1g (eK H1h (eK Hd (eK H1i (eK He (eK H1j (eK H1k (eK H1l (eK H1m nilK)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H1b : Bnd F1b := mkDagLower P1b J1b 0 A1b K1b Y1b R1b nbMem
def G1n : Word := 0xfffffffcfffceac0
def F1o := sF 0xaa00aa00aa00aa G1n [1,2,4,5] 7
theorem H1o : Bnd F1o := dSB [f0,s01,s12,s24,s35] H2
def F1p := sF 0x909090909090909 G1n [0,3,4,5] 7
theorem H1p : Bnd F1p := dSB [f1,s13,s24,s35,s45] H2
def F1q := sF 0x2121212121212121 G1n [0,3,4,5] 7
theorem H1q : Bnd F1q := dSB [f2,s13,s24,s35,s45] H2
def F1r := sF 0xffff0000ffff G1n [0,1,2,3,5] 7
theorem H1r : Bnd F1r := dSB [s45] Hh
def F1s := sF 0x212100002121 G1n [0,3,5] 4
theorem H1s : Bnd F1s := dSB [f2,s13,s25,s45] H0
def F1t := sF 0x90900000909 G1n [0,3,5] 4
theorem H1t : Bnd F1t := dSB [f1,s13,s25,s45] H0
def F1n : Bound := (M_6,W_6,10,G1n)
def E1n := unpackWitnesses W_6 [4616,265220,527362,791041,1057794,1328130]
def C1n : List Bound := [F1o,F1c,Fu,F1p,Fh,F1q,F1r,Fk,Fj,F1s,F1t]
def P1n := unpP 6 60 0x8e0c91070b229204d0470870718491493061460304492860060c647187143083032c31c8698658632aa29a82882482222821845945545316515541841441212411414d28e30e30d0e30d30cb0c714728b0a2092049086106209
def D1n : Nat := 0x6a17b50b228511424261124084a83b141a4a0d04c542a2958128a0824140a49e4c4f482682e362918578c0a4606c2c2e1714894a44a4024af1254892a0435e1da90e14870d8345214a90a17850ba285c142a8a148509a2c520d298690432a4185e0c2986148305c18230e2984508209e104e082184108268608330409820fc0
def L1n := extLB 6 17 D1n 0xec400003a10000000391000000038100371d840000000d4400003320000000000c871100301002e2b0800a8a7394800815f170db14e0002a44604c01 0x2f9da5b04002b8d610015440000000000291d0294c00248800000000000008e40000000000114a208007ccda17baa552200131800000728c99722a4504988c71440dc01800 0x384c2d120740c1ea41b94bad122390b8d0227a942cd3037080d93039140e25076902d05076902d95077939da4237538d942b513acc42b6941d25034542c85c31132c85c30945ae412f5409122290b868226ed41ae50ae5808d3099482ac60590c050206ed49b25e6b948b952224c0b05e2b14aba51a74ba6522270b864222104aae51204885022e498192506090291602454081409a18068501d13050409c17a64521f1357e50131404f4d5c5484d5c5994b49515250531319214448410c0c42413084881022c894922428854a1c5f8617a14538414b0943424ce0843 10 4 11 4 10 6 2
def S1n := stOf M_6 N_6 64 9 60 6 17 D1n
def V1n := dagMoves ([U_g,U_0,U_e] : List (DagMoveRecord 256))
theorem A1n : MvOK M_6 G1n V1n := dM (by decide +kernel)
def Q1n (c : Array Bound) : Nat → List Bound := palB c 0xb0b0b000ba0bbbbb000b0b4a9a9a989909a00a6976696678544328144 0xfe73b3d6e9f439bcae3b8fc0e00 0x6207631402659872136402a72064874602714306165430a754103a7364201736240 4 9 3 4
def J1n := Q1n C1n.toArray
def X1n := dagCheckNodeFastBin M_6 G1n P1n J1n 60 0 S1n V1n L1n
theorem R1n : RootOK 64 M_6 G1n J1n 60 S1n V1n L1n E1n N_6 9 := ofRR Q1n
theorem Y1n : Rk 0 60 X1n := ofRk Q1n 0 60
theorem K1n : KnownBin C1n := (eK H1o (eK H1c (eK Hu (eK H1p (eK Hh (eK H1q (eK H1r (eK Hk (eK Hj (eK H1s (eK H1t nilK)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H1n : Bnd F1n := mkDagLower P1n J1n 0 A1n K1n Y1n R1n nbMem
def G1u : Word := 0xffd4
def F1u : Bound := (M_4,W_4,5,G1u)
def E1u := unpackWitnesses W_4 [1027,263168,526336,790528]
def C1u : List Bound := [F6]
def P1u := unpP 4 44 0x5e3e0d1c0b1a58381f070e163d345b525c3a5f091b183f0a561d39360c17145906125d3b1937575408040232
def D1u : Nat := 0x0
def L1u := extLB 1 2 D1u 0x0 0x0 0x0 0 0 0 0 1 1 0
def S1u := stOf M_4 N_4 16 4 0 1 2 D1u
def V1u := dagMoves ([] : List (DagMoveRecord 256))
theorem A1u : MvOK M_4 G1u V1u := dM (by decide +kernel)
def Q1u (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J1u := Q1u C1u.toArray
def X1u := dagCheckNodeFastBin M_4 G1u P1u J1u 0 0 S1u V1u L1u
theorem R1u : RootOK 16 M_4 G1u J1u 0 S1u V1u L1u E1u N_4 4 := ofRR Q1u
theorem Y1u : Rk 0 0 X1u := rfl
theorem K1u : KnownBin C1u := (eK H6 nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H1u : Bnd F1u := mkDagLower P1u J1u 0 A1u K1u Y1u R1u nbMem
def G1v : Word := 0xfdd4
def F1w := sF 0xf0f G1v [0,1,3] 4
theorem H1w : Bnd F1w := dSB [s23] H6
def F1x := sF 0xaaaa G1v [1,2,3] 4
theorem H1x : Bnd F1x := dSB [f0,s01,s12,s23] H0
def F1y := sF 0x3333 G1v [0,2,3] 4
theorem H1y : Bnd F1y := dSB [s12,s23] H6
def F1v : Bound := (M_4,W_4,7,G1v)
def E1v := unpackWitnesses W_4 [1027,263168,526336,790528]
def C1v : List Bound := [F6,F1w,F1x,F1y]
def P1v := unpP 4 50 0x9e5e3e0d1c0b1a5838071f160e943d345b9297529c5c9a9f3a5f181b563f0a361d17140c06125d9d9b983b37575408040232
def D1v : Nat := 0x24898c203c711124930b8d4a24c884a211883e20c883b104c40f0
def L1v := extLB 4 14 D1v 0x38e9c2000599478501 0xc20000000000006c88200 0x393055a4a84c84244a43e4c1906088c4945e32851d924ed8a468423 7 3 7 3 10 4 3
def S1v := stOf M_4 N_4 16 6 15 4 14 D1v
def V1v := dagMoves ([U_1,U_0,U_5,U_8] : List (DagMoveRecord 256))
theorem A1v : MvOK M_4 G1v V1v := dM (by decide +kernel)
def Q1v (c : Array Bound) : Nat → List Bound := palB c 0x65cf 0x40 0xe4 1 4 3 2
def J1v := Q1v C1v.toArray
def X1v := dagCheckNodeFastBin M_4 G1v P1v J1v 15 0 S1v V1v L1v
theorem R1v : RootOK 16 M_4 G1v J1v 15 S1v V1v L1v E1v N_4 6 := ofRR Q1v
theorem Y1v : Rk 0 15 X1v := ofRk Q1v 0 15
theorem K1v : KnownBin C1v := (eK H6 (eK H1w (eK H1x (eK H1y nilK))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H1v : Bnd F1v := mkDagLower P1v J1v 0 A1v K1v Y1v R1v nbMem
def G1z : Word := 0xfee4
def F1z : Bound := (M_4,W_4,6,G1z)
def E1z := unpackWitnesses W_4 [1027,263168,526849,791041]
def C1z : List Bound := [F4,Fa,F7]
def P1z := unpP 4 50 0x8f4f3e0d1c0b1f1a0e493d074a1686858e4e8d1b4d0a8b393a170906473f35361d82050c42124c8c8a893b37464519150232
def D1z : Nat := 0x230da040f2680c2c71910ec8664132078
def L1z := extLB 3 13 D1z 0x12403a5400601 0xc40500000080 0x122cc4e6d3140e4c319cee533 7 3 6 3 9 4 1
def S1z := stOf M_4 N_4 16 5 10 3 13 D1z
def V1z := dagMoves ([U_1] : List (DagMoveRecord 256))
theorem A1z : MvOK M_4 G1z V1z := dM (by decide +kernel)
def Q1z (c : Array Bound) : Nat → List Bound := palB c 0x1f 0x18 0x24 1 3 2 2
def J1z := Q1z C1z.toArray
def X1z := dagCheckNodeFastBin M_4 G1z P1z J1z 10 0 S1z V1z L1z
theorem R1z : RootOK 16 M_4 G1z J1z 10 S1z V1z L1z E1z N_4 5 := ofRR Q1z
theorem Y1z : Rk 0 10 X1z := ofRk Q1z 0 10
theorem K1z : KnownBin C1z := (eK H4 (eK Ha (eK H7 nilK)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H1z : Bnd F1z := mkDagLower P1z J1z 0 A1z K1z Y1z R1z nbMem
def G20 : Word := 0xf6
def F20 : Bound := (M_3,W_3,4,G20)
def E20 := unpackWitnesses W_3 [512,262659,526336]
def C20 : List Bound := []
def P20 := unpP 3 12 0x1dc19e7457c2684641
def D20 : Nat := 0x120e510a510a1942281c
def L20 := extLB 2 11 D20 0xc69301 0xd00 0xb20d28 6 3 2 1 9 3 0
def S20 := stOf M_3 N_3 8 3 7 2 11 D20
def V20 := dagMoves ([] : List (DagMoveRecord 256))
theorem A20 : MvOK M_3 G20 V20 := dM (by decide +kernel)
def Q20 (c : Array Bound) : Nat → List Bound := palB c 0x0 0x0 0x0 1 2 1 1
def J20 := Q20 C20.toArray
def X20 := dagCheckNodeFastBin M_3 G20 P20 J20 7 0 S20 V20 L20
theorem R20 : RootOK 8 M_3 G20 J20 7 S20 V20 L20 E20 N_3 3 := ofRR Q20
theorem Y20 : Rk 0 7 X20 := ofRk Q20 0 7
theorem K20 : KnownBin C20 := nilK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H20 : Bnd F20 := mkDagLower P20 J20 0 A20 K20 Y20 R20 nbMem
def G21 : Word := 0xfffefed4
def F22 := sF 0xf0f0f0f G21 [0,1,3,4] 6
theorem H22 : Bnd F22 := dSB [s23,s34] H1z
def F23 := sF 0x33333333 G21 [0,2,3,4] 6
theorem H23 : Bnd F23 := dSB [s12,s23,s34] H1z
def F24 := sF 0xff00ff G21 [0,1,2,4] 6
theorem H24 : Bnd F24 := dSB [s34] H8
def F25 := sF 0x5500aa G21 [0,1,2] 4
theorem H25 : Bnd F25 := dSB [f4] H6
def F26 := sF 0x55aa G21 [0,1,2] 4
theorem H26 : Bnd F26 := dSB [f3] H6
def F27 := sF 0x3033030 G21 [0,2,3] 4
theorem H27 : Bnd F27 := dSB [f4,s12,s23] H20
def F28 := sF 0xf00f0 G21 [0,1,2] 4
theorem H28 : Bnd F28 := dSB [f4,s12] H20
def F29 := sF 0xff0 G21 [0,1,2] 4
theorem H29 : Bnd F29 := dSB [f3,s12] H20
def F2a := sF 0x3030c0c G21 [0,1,3] 4
theorem H2a : Bnd F2a := dSB [f4,s23] H20
def F2b := sF 0x3300330 G21 [0,2,4] 4
theorem H2b : Bnd F2b := dSB [f3,s12,s24,s34] H20
def F2c := sF 0x3300cc G21 [0,1,2] 4
theorem H2c : Bnd F2c := dSB [f4] H20
def F2d := sF 0x33cc G21 [0,1,2] 4
theorem H2d : Bnd F2d := dSB [f3] H20
def F2e := sF 0x30c030c G21 [0,1,4] 4
theorem H2e : Bnd F2e := dSB [f3,s24,s34] H20
def F21 : Bound := (M_5,W_5,9,G21)
def E21 := unpackWitnesses W_5 [1027,263168,526336,791041,1057281]
def C21 : List Bound := [F6,Fd,F8,F22,F23,F24,F25,Fj,Fa,Fk,F26,F27,F28,F29,F2a,F2b,F2c,F2d,F2e]
def P21 := unpP 5 60 0x8703384d1c048721dc71044352bd0d0510e2b0b10ad0b1bc0a1a82d1a4092f40c09ca61eca9018660e6048082406104408224621885212844b52b50c429091cc6b19ca7290310a40400862
def D21 : Nat := 0x4791f49915498f68b0e6284df698de6b8dc698d66a0cc6b8cb698c5698be8b0b76b8b26b8b06a0ae498ad49cac49aac498ac48aac49caa47aaa6b0a94b0a94a0a96a0a86b8a76b8a46a0a2492a1482a12909d6a0946909269c8f4728f8b08e6a08e4988d6b08b4a08a6a0888a08768486680854607b8a0776a071680706b86b4706b2a0676a0646806324061240606b85f6a05d4605d6b85b4925848258066504784f6b84e6a84e8b24d09c4d0924b072458b2438a24309c43058428b4418b0410724147840052400523f6b83e6bc3d6ba3d6b83d6aa3d4723d2743d6bc3b69a3b4723b2643b8d03a6d03a6c03a8d0378b2368a236484362b236252368c0350b835058356b2336a2336b8316bc306ba306b8306aa30472306bc2e69a2e4722e2742e8d02d6d02d6c02d49c2b8c0288b2278a2276a42768427484272b2272a227252276b2266a2266b2256a22507c254962449224486244822446624246246b2236a22307c236b2226a22207c220482269021290208b21f8a21f69c1f4721f2741f8b41e6a41e8c01d4981d8c01c2501c8a01b8b2198a2196a4196a019684194b2194a2194621929c1927a1925c196a41868018462186921729217242170b417098166a21548415464152a21506415058148a413242130b4132b4120bc120ac126a411684114b411084116b81027010070100700f6b20d6a20d4a40d4a00d27c0d6a40c6840c4a40c4840c4600c2bc0c29c0c6b20b6a20b2640b07c0b6b20a6a20a07c0a0380a6a4090bc090ac098b6088b20849c0849a084980848a0805608052088b6078b2078a6078a20749e0749c074860747a070560705207046076b4064b4064a4066b6056b2056a6056a205686054b6054b20507e0507c050660505e0505c05046056b6046b2046a6046a204686044b6044b2044a6044a20407e0407c0405c0405a040580404a0403a048b6038a6036a403684034b6034a60348603462032b403284030bc030b4030ac030a40309c030840305c036b6026a602686022a402264020b4020a402064024960148601466010960108601046010260103e00
def L21 := extLB 9 20 D21 0x990400000000000000000000000000000009884000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002601000000000000000000000000000000000000000000000000000025e100000000000000000000097065a100025810000000000000000025610000000000000000000000000000000254194840000000000000000094040000000000000000000024e10000000000000000000009304000000000000024a10002481000246191063c400023828c8e3018b8400000022c100022a1898800000000008904000000000000000000000000000222100022010000000870a18285840008506121000210183860c182840000000000000000000000000000000820400000000008184000000000000000008106021000000000000007f8800000000007f040000001fa17e040007d85f417c840007b880007b040000001e820000000000000000000000001e617905e0277080007684000000000000000007604000748dd01728dc627105c216d980006b91a83000000069859c5658c0006488000640586500017e45e0c0005d8400000017415921602568d4e6520d4044f853c14c952e24a89262490400043ad0834010fe13d14f213b0ce633790d8335840003314be72d90ae42a0c98820ac7c318b44300844108009c001 0x2270c4c100000000000000000000000000000089420000000000088c4000000044228802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008784000000043a186490c0400042e1000000021608000854200000000000844800020d20000000106060b0c14181c7000400040c181430206030c04180430005fe100000000fe840003f810000fd8400000000000fd05f813ee17d82f79ded13d817ac2f50400000007a04f309e50800078c4f1040003c21000000000003c0100000001df0800077820001dd0bb437642eb89d6080007504e9080003a2173c40001cd1398172c20001ca0b92172020001c70b8a270c4e105c0100006fc2df05bc100006e080001b7080006d82000000000006d42d89000000000000d804000000000000001af0800000000001ae0b5a10000000000000006b02d584000000069c8d30400000000000d28400034240000cf899e080000000cc9400000000000cb8800000006544c988000322200000000000320162cac2997f32eaa5b8eb609644000057ca00015740000544c00014c2a942514aa1893c3a6c64b52950d214a3c345528814000210841c2820c000000040080000fd19e4b3b8871acde28000364a6c04d329a0333846510c7198452f4a5d0cb7196452a1451189e21382264648248c210c6214200000000000210200000000fe51e0e3a106f28dc11a0c321000009f50ee817b01d9020d0384039c0038000 0x2640b39802c6609319824ce608f19802c262070988246600b09801c25c56196949650504968492501049615825ed4095158a245439794965e4e69784925e0e59594964e5049584924e1048b150a20540961382520b87c82222c0749534c21e4c09514821c5008a84ca1a54295b5ca1854086140a1214185a402540b08404022c5609102c2420b09002c2004889282e2480b48f82c22e0947b02222c07693b5c23c0b07f93023a0b08e02ca4c1708d82ca4ed708d02c2320b09182c22a0709335022a1607f0206229009184c238d408db422349088e23d238d608ca422304c68dc585ea0b08a01c5e80b08981c2280908a84c2260928a349a26d0488158224d408395021e5608715821a5608615820c5007c1202040f0859581fa4c0889281f84c086b50218d008185c218d088494e2104b87c122214d007b93020cd0282146a024b8820462020b87d8202080c0818581f408081258202101802502005407c8581ec1417fa505fa9037f24e5fc8fa7f14e1fc4f87ea501f01607e2405f69397d23e1f65387d13e1ee1297c2401f05017a82c1ea0717a02c1e80727ab499e8d0473b501ccd43779495de4a6778491de0a57015958e5474f9411c01646385193e1056f95958c545789291be164630511e20a57094b5bc5256414358a505799331c212c6f04919010c628410dc04e7224c5ba565621515e04a46e859188144780291d8d306d9689db144763521cad096e2595869446595a0da488360225da5254e9315d64a44e8311d60a74e151dd45254e1315d44a64e0519d41244e0311d40a56d1595845454d9211b4164610511360856c959582545761391b21646085117e5804c9405b0965602515348c64f1420d60886b96816e1316b15957c5474c1415ca4e46b05917c1464c0419c89316a95957a545719291aa1645e8515a85655e151d2e5054b9315c44a46a0591781464b84112e0c46cc60146580659381ad1486ab521b2d36489529a41786984d1940b82f0221460746cc68144580479401a8d494b241920548471409a2178668411920b82e8221440766b56891a540469400ea4c06803cd18d4946342d9e97967a4e9185484614299e1786784e1105015d95152a4c64484299516664c5190e10843832183180519681580b05f45217ad4860b4d0d448a5c85e1620b85782d1560b0530250b40885181d1831a05116816e1305502c178d494a2410d248a5c05e1741345802e15c0b45482c14a0942c8221440765f56896c1705b04c16a0f05402cd16d4945b4297697a5a05e16813834130d6697959a4e0ce4c25985e1661385682c1480905081c1421683301296316658451d2690949a3295f1665745195a13a5634b956d2655343952d065393394d16652c519481392b82c14007251c599451465084e13ad804c3501225a04e36012ed004816890c5403c05c12ed084b2591289444795a11c560431420ca4883e8560e40b82b0221249044695a10a500321220f81583882e514d00461680b84803803c1165a031930508d02421500c44c14535a508d0940a5e4ee9384515a108508309301021783b84e0b84884005e0ec1383a84290d14a422418f455a3792e0f41583782e0c00482f8124d498136a380d45802f0680b418134a604ca900349600ca5002e8680b21802b040cc8941322408c8540321408d516634c51cc690931a328cc5382e05a8bd1662ec51cb89092e2328b850a2d84e8b51662cc518b01392b82c89714e25451088d482034207e9082223d47a56d1e15946054d17951c4050d2692b4984a50a92107a16c1e05906014c1785184010c0a82101e04c2235a07c9091d95b4745651715345a5470f94343c4c52192b4844a5209234264841d85b0741641705305a1460f84303c0c40982101c04e2045a47256d16153c3a5050e9314224841c85b05814e0e84103a0c40882101a04e1ec5b8791661dc5387514515a534549470e2434388cc109528305080c13286c13e1a84e86810e0a84202a0c8050220420761845b85f1661745385b1470da434368cc1095a01848a1384f84c13a098420260c8048220164880402281f16e0745341894b05a424168ca0594281010a03b4b80cd0d0214b40650f0113340448e01033 14 5 15 5 11 9 2
def S21 := stOf M_5 N_5 32 8 307 9 20 D21
def V21 := dagMoves ([U_6,U_0,U_9] : List (DagMoveRecord 256))
theorem A21 : MvOK M_5 G21 V21 := dM (by decide +kernel)
def Q21 (c : Array Bound) : Nat → List Bound := palB c 0xd00000000000000000d34000cc0000000000000000000033000cf3033000000000033cc0cc0cc0000033cc0000b00000000ae7cc0000cf3cddceb033cf2af2cb2032cb2000ac0cb2cb1000c40031c7100002b00002bc7102a000031031c71c71671000c40000031c71ab1031c67c30c00c28030c25befaaabef0295a9bc0beeb80baebaebad000b6d000b6d02db40b40b6996db1d95a7ecb19b2c000b0002c02c9e308b2cb99e4d36c59929a67918a89882dd7076ce11b41c94f92068a66238e92461804a28a9e38578499167d58d73603285288140df7c65152ca2ca28928a 0x14129db4d5a5ed29691b475a2ed11685b4159fecf9679b3b59cece166db35599ecc9661b2f596ecb1655b29593ec99649b23590ec8163db1d58dec69631b1758aec51625b11587ec38718b8a9c4501a80940264012000 0x14834004120924180a520c0111c4008d0900c413198101d670984a02846010272900308809428c93b9a601c2c72d003212708924080e9020ca29406531074a1cb0a04628c234356209507208066b983019b03886e6a4a31110730c4648c070b1cd1890172883101cf30c46520e1105cd62d0b4a0c01b1420980f59c814bd670112a48d661292261c7061825545aa100c81882c3a06202cc438ca2094c220c0040d81128c349c01524a440c49389460824f72c69386306b04a301cd60c4b0822e4946201c316a883104c0 6 13 4 5
def J21 := Q21 C21.toArray
def X21 := dagCheckNodeFastBin M_5 G21 P21 J21 307 0 S21 V21 L21
theorem R21 : RootOK 32 M_5 G21 J21 307 S21 V21 L21 E21 N_5 8 := ofRR Q21
theorem T21_0 : Rk 0 96 X21 := ofRk Q21 0 96
theorem T21_1 : Rk 96 96 X21 := ofRk Q21 96 96
theorem T21_2 : Rk 192 96 X21 := ofRk Q21 192 96
theorem T21_3 : Rk 288 19 X21 := ofRk Q21 288 19
theorem Y21 : Rk 0 307 X21 := (tM 0 192 115 X21 (tM 0 96 96 X21 T21_0 T21_1) (tM 192 96 19 X21 T21_2 T21_3))
theorem K21 : KnownBin C21 := (eK H6 (eK Hd (eK H8 (eK H22 (eK H23 (eK H24 (eK H25 (eK Hj (eK Ha (eK Hk (eK H26 (eK H27 (eK H28 (eK H29 (eK H2a (eK H2b (eK H2c (eK H2d (eK H2e nilK)))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H21 : Bnd F21 := mkDagLower P21 J21 0 A21 K21 Y21 R21 nbMem
def G2f : Word := 0xfffefdd4
def F2g := sF 0xf0f0f0f G2f [0,1,3,4] 6
theorem H2g : Bnd F2g := dSB [s23,s34] H8
def F2h := sF 0x33333333 G2f [0,2,3,4] 6
theorem H2h : Bnd F2h := dSB [s12,s23,s34] H8
def F2i := sF 0xf000f G2f [0,1,4] 3
theorem H2i : Bnd F2i := dSB [s24,s34] H7
def F2j := sF 0x5555aaaa G2f [0,1,2,3] 7
theorem H2j : Bnd F2j := dSB [f4] H1v
def F2k := sF 0x3030303 G2f [0,3,4] 3
theorem H2k : Bnd F2k := dSB [s13,s24] H7
def F2l := sF 0x330033 G2f [0,2,4] 3
theorem H2l : Bnd F2l := dSB [s12,s24,s34] H7
def F2f : Bound := (M_5,W_5,9,G2f)
def E2f := unpackWitnesses W_5 [1027,263168,526336,790528,1057281]
def C2f : List Bound := [F1x,F24,F2g,F1v,F6,F2h,F2i,F2j,F2k,F2l]
def P2f := unpP 5 60 0x2de13858724f4330461c0492c1dc712b0354bd2a2f4142bc6a1ecb10ac280e46f028a60602d09c664c40c0182482204808224e61885212844b52b52d4ad281cc6b19ca7290310200400862
def D2f : Nat := 0x1a06f289a8966368189a44f4b1322c4a8b111a044288fd183d8a0e12c386b0dc963649cc4ae30278c1272f290b9242d290b5ac2c49cad1eab6b0a9a02a298a4ae28278a1212729c9ca6a72989ca2a725a9c9e252589628246a890ac244b08cac230a8891c216b081181f6b0782a1d09876341a8b26527192b8609e186bc5e2c9649c58a41549050a4148b24e28936b44dac1349c4d1e936b449a0122b8449e118b242289048440a71029a40a61028a4096906a23c990f27838960e8a435ab0d2b4352d0b2b42cab0b6b2289f0a27e249f09266249f088b21e28874b41d2c074841cad072b21cac072ac1ca88729c1ca1070321dac8646418990607c1819066b615ac8527e149f0526615ac8427c122d838a60d2d034840cad832b40cab032a60ca7032860ca10329608a48228208918202608a581286049181094040f80
def L2f := extLB 7 18 D2f 0x8c10000000000008b10000000000000000008a18910000000000000000000000000000000000000000000000000000008810000008710008610000000000000008420000000000008310008210000000000008027f17e10000000000007d17b27a17917727617427227116f26960006726436226116015f15e15d15b20000005a15825625515325215024a64824623e83c23a23730003433222f32e121d1c51751520ab055014001 0x2083031000000000000081080000000000000000000fa100000000010117f1800000000000000000000007d98000000fa17c8be040000007b1000000000000000000000000003d45e82f317908001e22f01778bb49d64e83738b985c0cdf16f0b6cda8ed31690b408000cf1670b345964c746308000000c516192fd17a4bc15d12dcc000b43598ac495a8ac155129194440004eaa68c0009914b1a54528293148900011e48e100000000008a440c9f8ceee7523919bcccb45f62cb14d8a244c524991c88a40002118f1865430215309542fc13408181a800c000 0x4604811612045048718d01c634851892046148914530c593c1164b24514c914d1245340914530c513c50e5403e8580f81603d858b10d403d0580f2160c43580f01623f14c0ee160c335070ad013f9501025703b05830ed39c2b4210e93942a421005383f9420ea1603a058708d0142a580e6161c234a704d194224a5049184214a1045183904a0e01603785830ad4042a500dc160368580d81603884a0d61223f14c3064f04192c0d4160348580d01623f14c0ce1623f344302960409580cc1623f3500ca120320584ff160318588fc530bf13c0c41603b2400f68e0bd94c2f6d603a2402d2501bca422d28f53a9422c00c4b4a4c6f0d09bba426e6d41b73404e6941372408c6540311402f0d203315c2e6d09372420c8538319422be0c539c584dc960371582de530b73420c4508b493d0cf170b414c2c896231c582c6d602fa400ba1302f13009a9002b2382ac5301986869f149acb5e68ad4927a52098900ad23a4b2579229520b45342524027c500188688ab144ab35a6a49089f23d4965081905a0601609f24c05e1a1a7452688d492a15e6a2d09a824205c160a7b68692d41a1b4009e9a124a504869002296886c5401a94005a1a0a73682a2d20272680885a01c95c0581a0a4b424869081b94e06c5081585a05416124c5a4869691e2560865681e156052168a314c04e1a0a1b4206a5089f13d050168130580751749e23204a1289d94c0481a09ba5a04616a1b45a26cd681105a46716515a420568c91914e4505081413265ad0d152420548c91894f4605391794344c5081313284010c90033658d0d1714e256d6895358252d088f83103e0840e0114411650fa4243c5090e84e4381090dc5b4351660b45122cd458a3434249080923243253d0c14e42e50d0794201e4c80485a0101610b459626d0d0a94e00e1608935a222d080305a812d2e0434980ed0484a4b21092483a4160c8cd0313380a0cc82823808d2e01b4320892c81a436048cd01133 12 4 13 4 11 8 3
def S2f := stOf M_5 N_5 32 8 141 7 18 D2f
def V2f := dagMoves ([U_1,U_0,U_5,U_8,U_f] : List (DagMoveRecord 256))
theorem A2f : MvOK M_5 G2f V2f := dM (by decide +kernel)
def Q2f (c : Array Bound) : Nat → List Bound := palB c 0xcc000000c000c00cc00a0c000000000000000cca000ccc0cc00cc00c92cba2aaaba0ab0a0aaa000a0babb2b9a9b9bba90abb098aab2282682252422752712222623222 0x4457cce19932c64cc818d31461cc21804000 0x5017263705292514035140247621039861565421075310696135273521006521398652103 4 11 4 4
def J2f := Q2f C2f.toArray
def X2f := dagCheckNodeFastBin M_5 G2f P2f J2f 141 0 S2f V2f L2f
theorem R2f : RootOK 32 M_5 G2f J2f 141 S2f V2f L2f E2f N_5 8 := ofRR Q2f
theorem T2f_0 : Rk 0 96 X2f := ofRk Q2f 0 96
theorem T2f_1 : Rk 96 45 X2f := ofRk Q2f 96 45
theorem Y2f : Rk 0 141 X2f := (tM 0 96 45 X2f T2f_0 T2f_1)
theorem K2f : KnownBin C2f := (eK H1x (eK H24 (eK H2g (eK H1v (eK H6 (eK H2h (eK H2i (eK H2j (eK H2k (eK H2l nilK))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H2f : Bnd F2f := mkDagLower P2f J2f 0 A2f K2f Y2f R2f nbMem
def G2m : Word := 0xfffffffefffefdd4
def F2n := sF 0x3333333333333333 G2m [0,2,3,4,5] 9
theorem H2n : Bnd F2n := dSB [s12,s23,s34,s45] H21
def F2o := sF 0xf0f0f0f0f0f0f0f G2m [0,1,3,4,5] 9
theorem H2o : Bnd F2o := dSB [s23,s34,s45] H21
def F2p := sF 0xff00ff00ff00ff G2m [0,1,2,4,5] 9
theorem H2p : Bnd F2p := dSB [s34,s45] H21
def F2q := sF 0xffff0000ffff G2m [0,1,2,3,5] 9
theorem H2q : Bnd F2q := dSB [s45] H2f
def F2m : Bound := (M_6,W_6,11,G2m)
def E2m := unpackWitnesses W_6 [1027,263168,526336,790528,1057281,1327617]
def C2m : List Bound := [F1v,F2n,F2o,F2p,F2q,F2f]
def P2m := unpP 6 60 0x24a0db15104b0ca2790590cf00a04817501804d0471460f325100c0060c607180880480204403040840440204243083082882482282126925941841441241116515514d24d24b2480e30d30cb0c71471440610510080040020c2
def D2m : Nat := 0x7e
def L2m := extLB 1 7 D2m 0x1 0x0 0x0 1 1 0 0 1 1 0
def S2m := stOf M_6 N_6 64 10 1 1 7 D2m
def V2m := dagMoves ([] : List (DagMoveRecord 256))
theorem A2m : MvOK M_6 G2m V2m := dM (by decide +kernel)
def Q2m (c : Array Bound) : Nat → List Bound := palB c 0x1 0x60 0x2c688 1 4 3 3
def J2m := Q2m C2m.toArray
def X2m := dagCheckNodeFastBin M_6 G2m P2m J2m 1 0 S2m V2m L2m
theorem R2m : RootOK 64 M_6 G2m J2m 1 S2m V2m L2m E2m N_6 10 := ofRR Q2m
theorem Y2m : Rk 0 1 X2m := ofRk Q2m 0 1
theorem K2m : KnownBin C2m := (eK H1v (eK H2n (eK H2o (eK H2p (eK H2q (eK H2f nilK))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H2m : Bnd F2m := mkDagLower P2m J2m 0 A2m K2m Y2m R2m nbMem
def G2r : Word := 0xfffffffffffffffcfffffffcffeaeac0
def F2s := sF 0xf0f0f0f0 G2r [0,1,3,4] 5
theorem H2s : Bnd F2s := dSB [f2,s13,s24] H1
def F2t := sF 0xaa000000aa000000aa000000aa G2r [1,2,5,6] 7
theorem H2t : Bnd F2t := dSB [f0,s01,s12,s25,s36,s45,s56] H2
def F2u := sF 0x3030303030303030 G2r [0,3,4,5] 5
theorem H2u : Bnd F2u := dSB [f2,s13,s24,s35,s45] H1
def F2v := sF 0x303030300000000030303030 G2r [0,3,4,6] 5
theorem H2v : Bnd F2v := dSB [f2,s13,s24,s36,s46,s56] H1
def F2w := sF 0x55000000550000005500000055 G2r [1,2,5,6] 7
theorem H2w : Bnd F2w := dSB [s01,s12,s25,s36,s45,s56] H2
def F2x := sF 0x1010101010101010101010101010101 G2r [3,4,5,6] 7
theorem H2x : Bnd F2x := dSB [s03,s14,s25,s36,s46,s56] H2
def F2y := sF 0xcccccccc G2r [0,2,3,4] 5
theorem H2y : Bnd F2y := dSB [f1,s13,s24,s34] H1
def F2z := sF 0xc0c0c0c0c0c0c0c G2r [0,3,4,5] 5
theorem H2z : Bnd F2z := dSB [f1,s13,s24,s35,s45] H1
def F30 := sF 0xff0000000000ff0000 G2r [0,1,2,4] 6
theorem H30 : Bnd F30 := dSB [f6,s04,s34] H8
def F31 := sF 0xffffffffffffffff G2r [0,1,2,3,4,5] 10
theorem H31 : Bnd F31 := dSB [s01,s12] Hn
def F32 := sF 0xffffffff00000000ffffffff G2r [0,1,2,3,4,6] 10
theorem H32 : Bnd F32 := dSB [s01,s12,s56] Hn
def F33 := sF 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f G2r [0,1,3,4,5,6] 10
theorem H33 : Bnd F33 := dSB [s25,s36,s46,s56] H19
def F34 := sF 0x55555555555555555555555555555555 G2r [1,2,3,4,5,6] 11
theorem H34 : Bnd F34 := dSB [s01,s13,s24,s34,s45,s56] H1b
def F35 := sF 0xffff0000ffff0000ffff0000ffff G2r [0,1,2,3,5,6] 10
theorem H35 : Bnd F35 := dSB [s45,s56] H1n
def F36 := sF 0xc0c0c0c000000000c0c0c0c G2r [0,3,4,6] 5
theorem H36 : Bnd F36 := dSB [f1,s13,s24,s36,s46,s56] H1
def F37 := sF 0x5555555555555555 G2r [1,2,3,4,5] 8
theorem H37 : Bnd F37 := dSB [s01,s13,s24,s34,s45] Hb
def F38 := sF 0x33333333333333333333333333333333 G2r [0,2,3,4,5,6] 10
theorem H38 : Bnd F38 := dSB [s12,s25,s36,s46,s56] H19
def F39 := sF 0x909000009090000090900000909 G2r [0,3,5,6] 7
theorem H39 : Bnd F39 := dSB [f1,s13,s25,s36,s46] H2
def F3a := sF 0xff00ff00ff00ff00ff00ff00ff00ff G2r [0,1,2,4,5,6] 10
theorem H3a : Bnd F3a := dSB [s34,s45,s56] H1n
def F3b := sF 0x555555550000000055555555 G2r [1,2,3,4,6] 8
theorem H3b : Bnd F3b := dSB [s01,s13,s24,s34,s46,s56] Hb
def F3c := sF 0x101000001010000010100000101 G2r [3,5,6] 4
theorem H3c : Bnd F3c := dSB [s03,s15,s26,s45,s56] H0
def F3d := sF 0x5000000050000000500000005 G2r [1,5,6] 4
theorem H3d : Bnd F3d := dSB [s01,s15,s26,s35,s46] H0
def F3e := sF 0x90909090000000009090909 G2r [0,3,4,6] 7
theorem H3e : Bnd F3e := dSB [f1,s13,s24,s36,s46,s56] H2
def F3f := sF 0xffff000000000000ffff G2r [0,1,2,3,6] 7
theorem H3f : Bnd F3f := dSB [s46,s56] Hh
def F3g := sF 0xff00ff0000 G2r [0,1,2,4] 6
theorem H3g : Bnd F3g := dSB [f5,s04,s34] H8
def F3h := sF 0xff000000000000ff00 G2r [0,1,2,3] 6
theorem H3h : Bnd F3h := dSB [f6,s03] H8
def F3i := sF 0xff0000ff00 G2r [0,1,2,3] 6
theorem H3i : Bnd F3i := dSB [f5,s03] H8
def F3j := sF 0x550000000000000055 G2r [1,2,6] 4
theorem H3j : Bnd F3j := dSB [s01,s12,s26,s36,s46,s56] H0
def F3k := sF 0xff00ff00ff00ff G2r [0,1,2,4,5] 7
theorem H3k : Bnd F3k := dSB [s34,s45] Hh
def F3l := sF 0x2121000021210000212100002121 G2r [0,3,5,6] 7
theorem H3l : Bnd F3l := dSB [f2,s13,s25,s36,s46] H2
def F3m := sF 0x212121210000000021212121 G2r [0,3,4,6] 7
theorem H3m : Bnd F3m := dSB [f2,s13,s24,s36,s46,s56] H2
def F3n := sF 0x90009000900090009000900090009 G2r [0,4,5,6] 7
theorem H3n : Bnd F3n := dSB [f1,s14,s25,s36] H2
def F3o := sF 0xff00ff0000000000ff00ff G2r [0,1,2,4,6] 7
theorem H3o : Bnd F3o := dSB [s34,s46,s56] Hh
def F3p := sF 0x210021002100210021002100210021 G2r [0,4,5,6] 7
theorem H3p : Bnd F3p := dSB [f2,s14,s25,s36] H2
def F3q := sF 0x55550000000055550000 G2r [1,2,3,4] 5
theorem H3q : Bnd F3q := dSB [f6,s04] H1u
def F3r := sF 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a G2r [0,1,3,4,5,6] 11
theorem H3r : Bnd F3r := dSB [f2,s25,s36,s46,s56] H2m
def F3s := sF 0x55005555005500 G2r [1,2,3,4] 5
theorem H3s : Bnd F3s := dSB [f5,s03,s34] H1u
def F2r : Bound := (M_7,W_7,13,G2r)
def E2r := unpackWitnesses W_7 [4616,265220,527362,791041,1057281,1328130,1606658]
def C2r : List Bound := [F2s,Fd,F2t,F2u,F2v,F2w,F2x,F2y,F2z,F30,F31,F32,F33,F34,F1p,F35,F36,F1r,F37,F1g,F38,F39,F3a,F3b,F3c,F3d,F3e,F3f,F3g,F1q,F3h,F3i,F3j,F3k,F3l,F3m,F3n,F3o,F3p,F3q,F3r,F3s]
def P2r := unpP 7 60 0x83460c925489328142048214083042c50a983160c3193062c40c10288112042152852a1870a1c42950a3285444810a051a246902440889130b142a510608182458a16204424408902950a3450e183860d070c1a3064c18b061c287142c142048809102241060818409
def D2r : Nat := 0x1192f2ce17347cb923e5bd582d9ae96ad60b3ab1583582be0d35e178aed3e5749e2b96f95c574a813c5411629c8e945a7ca20bc5021e2816813f9209f5184f88c27bac13c37c9dd3e4e35d26e49d363589ad3e4d69626b68130a40986284be1fa52ac72886e943394979c2496bd225609053cc832323f8a71f1798e9c6472e32384f31b48c8d629c68e3233ac516a8c8b338454e322a7191435e89e3444ce32266d1136708773842118a06ac5006707fe283fed01fe8a0fec537eb383e79c1eb8a6f3c6277a29bbb58dd7ac6ea85f756b13a29e1d10f2e8e7073dc639ed79ce6f8e6a8c73119b96e31ca686e4b4e6fda737d589bd464de3426ed28375189b88a6dbc626d51cb67589af2dcd79626be29b5d589ac4dcd62626b229b57611a5310d2888695af3471a1a2718d136868a2c3411659f684cfb40679a4b3a5819c240ce26066d183368c19949ccc24c649ac320961908b0c7b4d63a3ab1b1d18d8dcc6c626351eb16a318a466c4a88620c431114186460c234060da0304e3181684c02426011830053980284c01325feb12f79c179718bcb435e1462eee31764f8bab8c5d1c62e68cd726bcb8c685c1c62e0da170492b7a335be292cf141656c0b1c58585a02c0901608a0af350579a12ba5095d8a0ad360569302b3161580f8abb60558be2a91894d8a6a645352da1297581444929e5634d029a680b9340469a4724b639256d7925ac490a79487c02372711b8dc8d48c466b0a2f181176c08bb5e45f3822ce3116ce08ac53451b0228939138c28924e44946222d0d0f6868749c435c621914d0a6c08534342138210525078a28135e3ff391fce30fe4667ed603eda19f7270fa6867cb593e1a19f15c8f449279b4e3c2319dd178e68bc72e72393381c7148e368471452385b01c15c8deac66ed7236db71b2d88d94726ce72362391b1180d86e46c27e361391b158cd7ac66b35235a311a9140d46dc6a3623511c9a914cd368469e7234a391a5180d28a0693723493f1a49c8d2ac668c52345a01a2d24ca4e065472320c018edc0c1ce45d2722e8bf1745c8baac65cd632e23f16d1c8b6ce45a3722d13f1689c8b4ac659b402ceb19615c8ae8c656b4e2b6b195958caaac654c522a5a9152d00a9ce653462298c014a5c0a4ac64f97827c3c93e1e09f6bc4eb5e27339136e309bac04d343269a9932d0c994664c140261a192e940978a24b15025ab912918c9369c49d6324ab112318c918a248b62245a8122d08914dc48a622452712358c906a4483402422991ed0c8f692471202392811a8c08dac6461522309011958c8b4a445a3022db0114d888968044b5e21e3410ce70866d043359215a190b1648468442260211211088c08429c42142211ac9064c8834924058c1fe2c8fe9387f49e3f24e1f9218fd5f87dae43eb5a1f5ac0faa307d4b43ea581f5198f85807c9383dc521e9a90f4d007a4bc3d2521e9210f2d0c782643c0701e1af0ecd7875ce43a38c1d2b00e6d0c734c039a331c9a18e28cc7068637b431b82e0dcd646d686368641b6288d89406928033c6c195270c8500608a42f36017a280bad885d6a02ea6216e2c8b4d085a2842d452165290b25f059ac02bc50159310ac588550dc2a862155310a85b8542c42a57214a318a2d3851ac62856313e2909ed484f68027a4013db909c1f84e6922686c132b189758c4a8a223361115ac88a1644549c2182910db70840e4428c620451101b10801b84009c2002e1002f07f14c3d0d21ea6e0f1310780a43c8e41d37e0e9b90748e43aac61cb530e5af06e8e437ac61b4620d9b706cd88366bc1b2390db3906ae30356c01ae720d23986918434ce019c530ce3186514c32ac018b510c5a18629c4314a218a610c12c8608cc302e2181590c0a086114c2f686172710b92885c0f82e05c174510b53705a9382d2e2169510b49485a1782cac415b510ada18565b82b27c158620ae298541f02a0d8155720a23f0511c8284921446309e2884edb8276c413b4e09d1c84f58c266a4136730963104b9c824ae61256109239049180248a4123720913f0489c8244bc1267308e3104714023ac61145308ab1842d48214a610a310849704358c206a410340081298408c4208dc0fb6307da483e9881f2e20f94907c9083f1c81e5000f07e07a3183b1441d6c40ea710752883a8c41d0dc0e8620742703a0b81dac60e35e070a98384e41c2420e67306e3103758c1a4a60d2310682f0341481a05c0d56306629832d48196840c95e064a703210819ce60c462061400301b8180980c57305a3902cd7816ce60ab8c056b1028d8c146a20a34305131028940142dc0a1620509f02958c138a609b5204da10269481348409a3004caf0265481329c0994204d3102490812ac608b59041a182058010264080800423e81f1b80f8c407a4b03d2481e8cc0f0c407c530392101c6000e0f807562035b181ad440d686069620343701a1b40d0d8068650343101a1740d07c06b8c031af0185480c280060800313e8169780b4a405a4f02d270169080b08405c52029310149480a30205180028b70145880a2bc05153028a90141780a0a40556302629812d4809684049420242f812178090a40484e024210120f4098c603c5101db100e9b8074c603a6201d2700e90c070520382301eb180c9f0064a403563015a980a0b805ac402363011a8808d0c044e20226301128808588040dc02063010310080f8040660202e0101180958c038a601b5200da10069c4034a601a4300d188065c0032840185e00c298061480309c0184300c210060b80304601d63009a9804d0c022a401132008388041c0020be0105e008298041480207e0103e008198040c8028a600a43005198021840108600823004098021fc00
def L2r := extLB 10 21 D2r 0x1880400000000000000000000000000000000000000001878400061c1000000000000000000186840000000000000030c08000000000030b080000000000000000000001850400000000000000000000000000000000000000000000309080000001840400060e1c1838287040e061000000000000000000000000000000000000000000000000000000000000000000000000000000000000006022000000000006001000000000000000000000000000000000000000000000000000000000000bfc200000005fc100000000000000000000002fc10000bec20002fa0df21be0200000005ee1bd820000000000000000002f50800000017a040005e61bc060000000000000000000000000000000002ee10000bb420000000000000000000000000000000000000000000017606eb0dd41000000000000000ba420002e808000000000000005ce100000002e510000b9037184000000000017106e10dc0100016f86de0dba1b7020000000000000000002db0db4100016c080005ae1b583698c000000000000000000000000000002d208000000000000000000000000000000000000000000005a210000000000000000000000000000000001680400000000000000000059e1b3456606cb08000000165040000000000000000000000b24200000000000000000000000000b20200000000000b1c20000000000000000000000000000016306c508000000000000000000b1020002c21000000000002bf18000af455e06bb0d741ae435c06b708000000000000000000000000000000000ad835a86b40d661ac8358840005601abc20002ae08000ab4200000000000aa87548400054c3a9420000000000000000002a218000a8434f0c00053a1a6c54d06990d2e2a5440002940d261000000000000000000149040005202a3c347068a20000a2434406870d0a2000142040005061a0834086800cf659e82000000000009e4200027714ec19d433a06730ce419c4338066f0cd839a84000000000000000000000000009a420002680800099c20002660cc820001310a601000000012f0a5d0cb8196c32d040004b2100000000000000000000002580cae1954400000000000000000000004a81000000000000000000000000004a610000000000000000000000000049e4000000000000000000000024e08000934200000000000000000024c08000000000024a100000000000000000009205238646080009089200a3f0c7a28f031d0a39080008e031b86360c6a10001198800046228c02000000000000001178400000008b83160a2b080008a451406270c4a200000000000448188c200000004441000110840000000000000000000000000110061f0c3c187050d861a0c32100010c06170800085820002131c1a68303050800040a580c4fe1df9180000000000000000000000fb880003ec17d420000000000000000001f4080000000000000000000000f811ef0bdc10000f6080003d04798400000003ca10000f205e213c210000f005dc200000000ed09d90bb0100000000000000075080001d30ba417404e709cc139427204e30800038a170c4e105b94b6c36d04d909b0135a36a86d485a7100006982d18da1133476604000000032e16506c88d8a3b10261c2c115810afc30000be857c0af425dc6bb05750ae815cc2b8896e1ada1000000016c080005ac200016a0ad21000000000002d010000b30963180005882af8d5c1800056c2ac89561aa630000a90550129e1528aa409470a8c15142a20400000000000a18540180004f849e0800026c64d4200013312603000096112a100004a0491191f1a38346848c09132a1a64302839501320013e8c7b8c0001e643b4c7588e911bea37066d08d529a05324e630cbc516e52d445798a8394650000500c9e112a92296440887090451ece3b906b60cc517ce29b048580000f941d8c381852f05e4043c0138001 0xe8810000000000000000000000000000000000000000e842e7e30000e7260000e6c30000e6a10000e681e661e62200000000e6010000e5e1000000000000000000000000e5c100000000e5a1e581000000000000000000000000000000000000e52300000000e4a4e443e421e401e3c20000e306e2e10000e2a20000000000000000000000000000000000000000000000000000000000000000000000000000e243e22100000000e20100000000e1e1e1c100000000000000000000000000000000000000000000000000000000e1a10000000000000000e1810000e161e141e121e101e0e1e0c1e0a1e043e002df460000df210000dee2dec1dea10000000000000000de62de220000de01dde1ddc1dda1dd62dd41dd2100000000000000000000dd01dce1dca20000dc81000000000000000000000000000000000000000000000000dbc600000000dba100000000db81daa7da24d9a4d8a8d881d7a70000000000000000d689d5c6d582d5230000000000000000d4c30000d4a10000d405d3c2000000000000000000000000d382d3420000d3210000d2e20000d2a2d2810000d2610000d241d221d201d1a3d105d0e1d0a2d062d041cfe3cf83cf61000000000000cf4100000000000000000000000000000000ce860000000000000000cd880000cd4200000000cce3000000000000cc83cc610000cc410000000000000000cc020000cbe1cbc10000cba100000000cb620000cb41cb21cae2000000000000cac10000caa10000ca81ca61000000000000000000000000c8cdc806c708c6e1c6a2c681c5a7c4c7c4a1c4620000c349c2c40000c2250000c2010000c1e1c1a2c162c0a6c043000000000000c021bfa4bf62bf220000bec30000be44bda5bd81bd61000000000000bce4bcc1bc44bba5bb81bb04bac20000ba44b9e3b926b8a4b843b7e3b764b703b684b642b602b5460000b52100000000b4e20000b483b442b402b3e1b3c1b3a1b362b3410000b2e3b2c1b2a1b2810000b223b1a4b143b067b041b002afe1aec9ae82ae2300000000adc3acc8aca1ac810000000000000000ac42ac020000aba3ab62ab41000000000000000000000000aae3aa64a9a60000a9240000a8e2a8a20000a843a821a7c30000a74400000000000000000000000000000000a7020000a6c2a682a661a6410000a6210000000000000000000000000000000000000000a566000000000000a5220000a4e20000000000000000a3c9a325000000000000a2c3a2a1a281a261a222a201a1460000a121a1010000a0e1a045a0219eea9daa00009d439d219d019c849b889b619a87992b0000980997c297829761000096a69662000096410000954894e394c10000000094630000000000009441000000009402000093c200000000000093820000936192a69281926192229166914190e390838fe58fa28e898e618e4100008d678d228ce28c838c048b658ae48a4589a58981886987e487838669860385278466844183c483a1822c812880287fe27f83000000007f4200007f2100007f017ee17ec100000000000000007ea17e817e6100000000000000007da600007d8100007d617d4100007c487c217c010000000000007ba37b627b417b21000000007ae27ac17aa17a24000000007966790377e9757473cd730672a37224708d70426e126dc26d636d416c296b666ac5698a68a7678964d6000000006425636662e46226000061095f6d5f035ec25e445e025de15da25d435d025c6500005b0b5aa35a2459855923000059015808000000000000000057c257a15781000000000000000057615741000000000000000000000000000055cc552554850000542353c35363000000005303526551c5512550c3506350224fe20000000000000000000000004d364b6e493248090000464e4548000044a5000042cf420640e93f8b3ec63e253cac3aee398b37ce366b35683370322a31850000308830420000300200002db32bcf29d028a927e626e8258b235222a5218921610000210320a320811fc61f631f221cf21af017d9162d144f12500000114810860fc60f060e840e040d270c660a70087006ec05aa046a03680151000a0000 0x18805418797018493018413097b92037b830187a69386a5198612e97b92218602e17b822187360386a6097b130183020182820182130186b6018193018606018637c185150185360185450b84a70384a60382250184a78184260381a5097b86018316e18216218085d183b6018437c381a50981960382a5e381a5218295e18195297f05e97b052182940981a60181a5038125018115017a050380a6078025018025018035017a45c17f16017e87c17e07c17d86c17d06c17c86c17c06c37ea7817da4037ca3057784037ca3057c94037d23e37ca3217d13e17c93217c06057703257ca4037ba6017b96017bb7c17b26097a86c17885c97a86c17a85c17986417906417886417806417934217824257945817695017796c17716c377a40177940176b50b74a71374a6136fa5116212217582e16182297507e173960174a7917426136f25117316016092216d82e13c82217297216013017107e16f87217448c15f13093c12033c03037236036f26097217015e93093b92096f07033b83013882015e13037236237026e36f26217216215d93017006e16f06217337c36ea6176925136924136423196c92e93c12216c82e13c02297226117225196c12e93b92216c02e13b822768b52368b42171b7036ea7093b13017095917014115d01215c82096f26116f25115c12216e02e13882216eb7015b93016db8c16c87016d16e16c06216cb4316b87c16a06c16ac52169b5256ad68d6815016815015b13015a93016937016795015a13016945216897016715216485e164052166950166140159920165950159130158920158130d2c12032c03015793052b92032b830157130168b70d68249168239d6312ed2c12216302e12c022967a61167a51165a41363a3156292e52b92216282e12b822167c50167370166b6216626e165a62165340363a4052b13052a930156820164a70156020155810155020154820164370154130153920153130163b40152930163050162840162b40963362362288b60a70360a6035c25016218896097016096015c15016188893c87013c86014505c138850b6026236025295186f94306315185f143053b5fb7235fb6295fa7215fa6295117e94297215116e14296296106f15e26035b23035aa30160b8c15f27035ba6075a25035a24035423093c07015ea6215da5015d16e15c16294406e93b86214f85d15f34335ba6095b97035ca6e35ba6215c96e15b96294386e93b06253485113484112d03115c95075994035993035392095ba7015ba60759250359240353230758950157230158250d2c05095b26215aa5095a27015a260159250157a40352a3052b84015a34215614e154142158a4e159a6e15926214d85d53404115593e15393215514e153142157b40352a3055294094d05f94205314d04f142043354a3e352a3215493e15293252b03252a84015692095617015616015515015492014c05d94b85f94185314b84f141843954270154260153250552a40152a3014b05d94a85f94105314a84f14104353395213394294a16e94096214a15e140952350a6015096013786035026074ea5015016054e950137060533050351a8834fa6014f96013686034f26014f16013606015045214f35274e25255056874da5034da4034b23014eb5014e26014ca3014da6014d24034aa3053284014c14e14b14234aa3054a94034ba3e34aa3214b93e14a93214a07053203254aa40148b42148242147b5014934854925c137d6c549458147350544a50544b4d544b5c145a8c548c5814528c13756c136c5d34416214406213656c544a4d14397034338813696c14007c14235034134053195013f87c34134054125013f07c341b4e341342141a4e14124214097053114213e86c13e07c54135013d87c13d07c73fa5033fa4033da3053f95013f94013d93053085013084012c83013d07053004273d24233d23253d14213cb8c33c27013c17033ba6213b96213a86e13a06d13986c13906513886213685d13c34313b27093807c13506c93807c13806c137452136352135864537568135074535b49134b6033435012f95013397012f15212e85e12d05293436213435293296e93196213295e13195293216e93116213215e13115213335012e05c332a40132940331b50131a5013097c13017c33024212d84e12c842b2fb6232fb5292fa6212fa5232c25012c15032ba4012b94012bb4012b24092c36212aa4092ab52b26161326151311121926061126051111021f11a51310a31327271712243329179b2596132595131a94112907992586112585111a8410eb813b252633252530eb1229288630ea02292724912723912682e10a93010a140109940505842105832105040123a613102319211700e992211e07c0be82212297012216012196030fa311211620e912211702e0be02251805e125b8c124a7131a26170f25130f2412f5a311209700e892211682e0bd8221242631232511201620e812211c86e11b06311a86211602e1140230bd02270935230934211f970308b50308350124c530e79308bc9202bc83031f37031a27091f1800e71308bc12091a0802bc0300b90200e693031f37231ba7e31a27211f1720e613011b87e11a072521c51121b51120b4311fa61319a5170ea4330ea3391512e8bc92211502e0bc82291f27111f26170e25130e2412f523191492e8bc12211482e0bc022707b52307b42319a608bb93051dc6911c16911b95170d94130d9312f49210e58127072423072320e502091a27111a26170d25130d2412f42310e492211902e0b9022706b52306b4211883c0e413070c9511179290e38120e3020116b4311506011597e11487211388c11287c51345991225911224910b2310e29220f202e0a9022503940503150911c7250295010c251110a391049500e21220f182e0a882210415010a9701039320f683310a1701031420f604391026310fa510e19220f102e0a802210997010294290f27110f26110d25110ba412f3a311021400e11220f082e0a782210194030634010f45210eb701091801011520e09300f985e0f58525009600e01305001600df9301089801009520df13010ca5e1081701001520de93010e37210da7e10d2720ff9500de1301079800ff1520f905e0f50521071800fe9420dd9200f884e0f48421069800fe1520dd1300f805e0f40520dc92010bc502fdb402f3a404fd9500dc1304a71204f38502a70300a20204fd1500db9304a69202a60300db1304a59202a58303063802fdb422f724e2f3a421061800fd9420da9300f704e0f38422fd3500fd1500da13010a350909271109261106a5110623110592e0ed823908a631082512fa23110512e8fb0630ed0232fa240afba6eafa2622fba5e2fa2529053625034501033501023409012711012610fe2514fda410fda314ef92e4a71220ef82e0a7022101b40900a631002514fd2414ef12e4a69220ee82e0a6022901b528ffa530ffa432f32314ee12e4a59220ee02e0a5822500d725005608fd4622f32404a51300fc1210d98120fba300d90200fb2800fa87e0fa3400d89300d81308f99710f99610f81510f79390f71210d78120d70200d68200f64608f5a710f5a610f42514f3a410f3a310d61220f282e0a20220d59300d51300f0b420f014e0ef8428f1b720ef0500ee8420ee0408ef4628eeb620eda900ed2808ed4728ec87e0ec86e0ec04cee22602e2240ce21600e2140ca88600a88406e2a524e29524a9052ae9a722e92602e1a308e99720e91600e19308be8720be0600a80300ebb9cae8a802e8a702e4a606e12502e12402d62308e89800e89700e49604e11500e11400d61308bd8800bd8700c786c0b90604a78500a78400a20302eb278ae82622e82528e81620e81528d206f8c606e8c38638bd0620d205f0c605e0c38530bd0520e8b430e7a602e42506e0a422e0a328bc8600e6a606e02522df2406dfa522dea402d8a304e395e0e72720e62606de2502de2402d5a300e597e0e49728c487e8bc0720d086d4b38510b38410aa8312e42508e41604e6c532e525e2e42526e324e6d8a422e323e2d8a320e515e0e41524e314e4d89420e313e0d89320d48618c405e8bb8524b30430b30336dd9322dd9228e42606dd2422dd2326dc9420e13428e0a700e0a600dd2500dc2420daa300d794e0d61424a70428e23728e02720dfa606dba500da2304a60508df2620dea500dba422d82304a68428de2620de2520db2402d52308cf86f8c30630cf85f0c30534b28414a58402d82300d89500d714e0d59420d40710cf05d4b2043edbc626dbc528dbb622d52304d51408ce86f8c28630ce85f0c28538da353ad925ead82522d924e2d82422d6a3e2d52328d915e8d81520d914e0d81420d693e0d51320d38618ce05f8c20530ce04f0c20434b603f4b403e4b18334a50328d71628cd86f8c18630cd85f0c18538d5a624d52408cd06f8c10630cd05f0c10536d43522d43424b11520b11428d43728cc17e8c09720cc16e0c09620b594c0d2c520d1b522d12606d02520d11604d01520cc8800b80604b08524d2d682d0a706cfa502cfa402cd2300d09704cf9500cf9400cd1300b78704b00500b00400aa0304d14596cf2422cf2320cc0804af8424ccc596cc2422cc2324cc1424cb3490cb2490c82334cbb490c7a330b856c0c73420c5a420c6b420c52420b7d6d4c745a4c6c582c49720c48726c33602c33502c13404c32600c32500c12400b797c4af1600af1500a99400c008c0c09804ae9520bf87c6c0b522c0b424c0a520bf07c6bfa422bfa324bf9424ae0420ae0320bdb432bca600bc9604b685e2bc2720bc1720bb07e0ba87d0ba07c0b98750b90720b786d8b886c0b705c8b886c4b84590b58702b5a40ab3b722b3b622b2b508b3a720b3a620b2a508b017e8af1720b016e0af1620ad9510ad1502b23520b11800ac9520ac05e0aa8528b23728af97e8ae9720af96e0ae962ab13722b13628b12722afa420ab84e0aa0422aeb520ab05e0a9852aacb722acb628aca72aac2722ac2628ac1728ab87e8ab072aaab722aab628aaa728aa17e8a99720a7b422a72420a71420a284e0a20428a8b722a6a500a69502a62420a61428a486f2a5a400a59408a6c628a63624a1d60ca146c8a1b700a127c098a40e93971293961e79151e9d949e6294127913129d929262921c93871093861c79051c9d849c6284107903109d8290628210510134a1d620a1b6267895169d14966214127893129d12926212147885149d04946204107883109d0290620218a1c61297971a9316129315167b143a9c939a6193129c92926192109787189306109305147b04389c83986183109c8290618210508132971712a015929294167a93327812109707109284147a833078021098a42296971a9216129215167a14327793129f12925f12109687189206109205147a04307783105f021a9496329195129e139277121894863091851077021050013296271a94263291251679a43276a3109a28c098a50a9097129096128595167614127613125a12189087109086108585147604107603105a02104f813299969a9015329014389005309004304f01328f95167594127593129812925812108f851475841075831058021496c51096b51a8f27128f26128525167524327523346c94206c93209582e043822a8ea7328e261274a4126123106c14009502ec9546349545389536346a84206a832492451092351090b4308f27108da61284a5167424327423308b96004e92207f82e03b022493d6109346009236008ea8108ca61673a53272a4188b17004e12208907c46285206184005f03003a82208fb5208e271673253272241260a3108b16204d92248305e46205207f02e03a02208d27308c261671a51271a41259a3108a97204d12208807e08607308587205803007e82e07c82303982248ed7348e56166bb5226bb4208a17208787e08507248185e46105208184e061042289b60284a6088997004c93083912088487023903003682048cd63289b62286a6e284a6268125e660a5228124e260a4208996204c13008686e08486248105e46085208104e060842c8b46148b45188b361889a6167124327123387d12e83912207d02e039022489361488b5967093327092304b812884a6167024327023304b12248404e45f04205f03203682266f94304a81247f45147d94e07a451077b5007634207528187427107426107025106f24306da3106c98006a14204a12205f05005d84e05b04305a04205702e053823029022879372078b60075b40873a7307326166ea5106d23146995004992286707e86287206206005804005682e028822075b42074a71872a6307225106ea4326023106c17006994204912286606e86406386186205a84305602e053023028022875b62871a63071a5306e24125923106914004892205582e027822874c7226b34086587e86107206586e06106226024006b98006895204813006086005c85e059852025820e6ed7266ed6286ec7226834025924046815004793042712045905022703002482086d46326b370268342a64a6ea60262264a5e26025225ba4e25924206b17006814204713086486e86006206485e06005205b84e05904286c36286ba63863863063853052823c69c62469c52869b62868a6346824145412e42712205402e02702204681204612205804202582285d36e85c96304581285ac72859a6345924104512285886e858062024822856c6385636285516e85347285207e04fb43a4ea7024ea6024b25064a24224a23284e97004e96004b15044a14204a13204388083b07003b06003f85c036850429042029032a4e27224da60649a5224924024623084e17204d96044995204914004613083a87203a06042885202804003183c025830a4d27224d262648a50248a4024523084d17204d16244895004894004513084287f83e07e83d07383987204286f03e06e03d06303986242f05142785002f04102784003003c02983102483044e46344dc5164824224823244a94e44614204613204487183d86e83906204205d42e84302e833849c6384936284826284696e84616204407184186f83c86304185f03c85343404f42f84e42e04342704203383da44b72244b62644352244342844a7244425284117e83c17204116e03c16243315e42d95342d15203314e02d94302d142443459242260641a42241a3244194203606042c84202c83203645d43f34b43eb49431b41031a4123d96263cb5223cb4243ca5203616c42c15202c14243ac6343a45123926243584e425842025832234252233a4042b85202404083226e831a6202423d22f942a2eb7222eb6222e35282ea7282c97e82c17202414c828c6382836222724282686f82606e82586242134102124101ea3321d171a1b96121b95121694161413321412301d07181b86101b85101684141403301402300b01301da4221c971a1b16321a95161394321313121f92921f12320e12101c87181b06301a85141384301303100e02100a81381da62a1a16321a15361294121293120c92181a06301a05341284101283100c82100a013c1cc6341cc5381cb63a19a63219a5361224321223341014201013200802241b46341ac51611a43211a3300992241604e41584340e04200e032006022813c63813362811a6300912280f06e80e86380e062004022c0ac6340ac5380ab63a09a62209a5260924220923280996240914280786f80706e80686380606240584f40504e404843404042c03353403343803253202161a01953201943601133201123801853401033 15 5 16 5 11 10 3
def S2r := stOf M_7 N_7 128 12 785 10 21 D2r
def V2r := dagMoves ([([s56],pX 0xf74688,pX 0xf74688),U_6,([s34,s56],pX 0xf73888,pX 0xf73888),U_0,([s12,s56],pX 0xf74650,pX 0xf74650),U_9,([s12,s34,s56],pX 0xf73850,pX 0xf73850)] : List (DagMoveRecord 256))
theorem A2r : MvOK M_7 G2r V2r := dM (by decide +kernel)
def Q2r (c : Array Bound) : Nat → List Bound := palB c 0xe100000000dd00e1e1000000e1e10000e1000000dde1dde1e100000000000000e100e000dde0e0e0d6d5e000dc00e0e000e0d5e0e000d500000000e000d5bfe0dcdcd5d4dce0d4d4d4d4dcdce00000bedbbbe0d3bddf70dfd4dbdbdfdbdfdbbebebedbdfdfdfd3dfdfdfd3bddfdfdfdedededadedebebaded3ded3bcdededad2dededebddedadddddadadd44d3d3d3daddd9d9d9d9d9ddd2ddd200ddd20000d90000dd00d9d2d9d2bcddd2d1bcd0ddddd9ddd1dd00bad8d0d0d8bcd1d098bb86bbd053d0ba85bad8cf7da7cfb9a18497b97ab8d8cfcfb97070ce97ce36b8ced7d7cdceb9b836b8b9b8d7ceb8b8a0cc5ab7cd84b7ccd7cdb7b7b6ccb548b56bb66bb6cd438c8392cdb673cb82b4d7b39f65ccccd7cb7b4ca0b5ccccb5cbcbcbcbcbcbcab4caca6bb5ca4cb4b4cab4cab4d7b4b455ca5ab3c939595959b39dc97261846b327070c836b26992b24ab2c8c9b1c99a47adc8b1b18358b151b08f8e8db03781b07f578caf56807fb04ec8c8aac8c6af9fc7c7d77643d7ddd7d796d77a65c69633d67eadad7d6c44afafaeac6daeae95acc77d36ad7084ad7cadadadd6c7add6abc6d6d669ac9e559e5450c6abc6abab43884ac58fc6c582c6abaac5aac5c54caa4c4cc5a9c5c4c5a99dc4c4c37bd6c4899cc39cd6a963c33959c3a8a8a8c3c3c38c967ba7a7c2c28531a6727da6a695c261946b197a7930958bc2a479957070612f3c36693693c193d66967c136a479368e3b78496092a5529c77a591482e5d7496a5538491666b9a427c71439b90835243514890504f7675094e4d8194a488c1c1808f9977c0a3c0c0c08e8d87a2648d48bf39644f75372d744cd6a237435573558a37864326379abf2c4b4a72333671a3183b4970369b6f6e4847175e2b8f8d372a8c29bf466d356f68bf7a8ba328167a086c8c35366ba2078b70496a36365b69688aa2a198bf789e9789bf69156c276845674469886e1413436626424c65929a6442bf2541408799127e6387623933045c3f5c613e3d113c3b10243461233a6260223906215f5f025e20330f385d035f370e5f86361f1e1d1c0d33350c0b056a1b010a341a335c34335b5b 0x3ad3f528e951d0a39d47328e551c8a38d47128e151c0a37d46f28dd51b8a36d46d28d951b0a35d46b28d551a8a34d46928d151a0a33d46728cd5198a32d46528c95190a31d46328c55188a30d46128c15180a2fd45f28bd5178a2ed45d28b95170a2dd45b28b55168a2cd45928b15160a2bd45728ad5158a2ad45528a95150a29d45328a55148a28d45128a15140a27d44f289d5138a26d44d28995130a25d44b28955128a24d44928915120a23d447288d5118a22d44528895110a21d44328855108a20d44128815100a1fd43f287d50f8a1ed43d287950f0a1dd43b287550e8a1cd439287150e0a1bd437286d50d8a1ad435286950d0a19d433286550c8a18d431286150c0a17d42f285d50b8a16d42d285950b0a15d42b285550a8a14d429285150a0a13d427284d5098a12d42528495090a11d42328455088a10d42128415080a0fd41f283d507864ec49cf938d26f64da49ab934526664c8498792fd25d64b6496392b525464a4493f926d24b6492491b9225242647fd0f5a1d7438686bd0cda18742e6857d0a5a1374246843d07da0e741a682f5853b09160f6c195826c035803740068000 0xe2894cc18244b24608730e2c900704a65f44a4c93000941545510803063c689508030b4cb1c32414004cc3c650e2824463c124201b1423008ce60764f88c04014214f0844c16002893c60870150c230700f18940830501408130b3c628500214009e4c640350c5420406070101881c308474e24204f0061262420434c001588824308764625104c0800c918708c0402423c60031c15d104f0122428114822cf0063c12405591426d41c308c04000210364c1d81190c75150802036440021871c10c62040802470c62000840cc149180081a6030744500218281350b28c4540811cc0093ce0198069d344908a3ce0060c004268e18b58f18908100724318744c0023000814436473062c41420400c90863074c01890c27070087c10c83090800dc2513020017c44c024c08a31114050e08150e44f5d20810d41c058f1815011834420252551415001820935491cc7001c13061420191850193080831906019821081152830060811d944330008114e0809881139881003cd08124600315c08128904708354444c61f0904c078301124508114f48278184071501818408320360240101971125e2cf08109100604d2430c82625460181414cc9ca08614174e2891820d21d400b2822004061c40810c23c68c710e05e7c81443821533060022034462029811c39415110cc0020517dc6c21001442c12430803453cb24408030b5d44800813025903c31810c02857090815491c029e0421c46d315f2420c734b1822952d36d430d44900c82918b2820cf1c13801827cc1c94824c081e31324008678545431c24210c2857c201e41130a24500254b28750530251a38c2ca18220f18304b28225c30700221850a1c058f0460cf1c610b38209a3ce2c60403913091820c80543112d22427a130944018244c40018a0890881d13064c038f30b2820060cf1422041c10d63cb1c41815d13093c200119f40750908034f14c0172825d444e08f0011502021870c10963cb2833417c91c501e04219229b5d108179b4553c50810d920750908078f1c23062407141c330a2427245450c201911114e0c254029d58e3c01810563c83462ce15125430a2c215494c4427c941538008644918d49430b28205650f30b28d44c2071820098139d430b28244714050c2422c714050c7825d430a1c00421c050c15324215e50c1c00894491d004c0805111c030a0894081d47090800062d130904271b2543112c215428c7932427dc18031e08950b1c03027093101026080c170a1c91950801963cb2803411d030944608028714050c24230a6d134f0816d11c02ca0426d444f1420016d13cc14200150700c18a0899151050c60028953180900c650330b28600288c38b3c608835538f18a0840065cc28b0815a33ce20418134b20f18108e30944f2c22867cd30b10219185444530225330b58a3c0181a0b3163ca3413963cc34b2864543cd30b2823c714a0405ce09c14811529800274f38a20304219d3ce24100a1827071544492825614d130900a0863050901265480cd45c50c6c94822ca1c501430225150c48700b04250f14b28730205115430701e0896d11c824c18200c1c099540308674e2880d63c119d38b04a58f0066963863cb34005435531128218050c7116cb34928b1d530a3c60803c700d50c2ca08e28058f30d2c13512543123cb08700f18b34a08150d54f30b28609a3ce1c60012ca08f28714638030b09f40d3113c90020543c714c0062ca09b44701430528908701f15431e2890a04c701430528226261530b28f08018f20500e30b18a09a39618f00b34a06144550a31e4c90a14532c550c28909750c1c048b2820421d43163cb28d05a50e29630f00d05b4495053cc2ca09c44c1497945530026943ce30a14118201a3ce1cc1802ca0427d414c91128918009a38018b28c58f3419155042ca0cc14600255138d2c930f18a0847da40c44f24a1802c205b5113cc24700d2ca081 8 15 4 6
def J2r := Q2r C2r.toArray
def X2r := dagCheckNodeFastBin M_7 G2r P2r J2r 785 0 S2r V2r L2r
theorem R2r : RootOK 128 M_7 G2r J2r 785 S2r V2r L2r E2r N_7 12 := ofRR Q2r
theorem T2r_0 : Rk 0 96 X2r := ofRk Q2r 0 96
theorem T2r_1 : Rk 96 96 X2r := ofRk Q2r 96 96
theorem T2r_2 : Rk 192 96 X2r := ofRk Q2r 192 96
theorem T2r_3 : Rk 288 96 X2r := ofRk Q2r 288 96
theorem T2r_4 : Rk 384 96 X2r := ofRk Q2r 384 96
theorem T2r_5 : Rk 480 96 X2r := ofRk Q2r 480 96
theorem T2r_6 : Rk 576 96 X2r := ofRk Q2r 576 96
theorem T2r_7 : Rk 672 96 X2r := ofRk Q2r 672 96
theorem T2r_8 : Rk 768 17 X2r := ofRk Q2r 768 17
theorem Y2r : Rk 0 785 X2r := (tM 0 480 305 X2r (tM 0 288 192 X2r (tM 0 192 96 X2r (tM 0 96 96 X2r T2r_0 T2r_1) T2r_2) (tM 288 96 96 X2r T2r_3 T2r_4)) (tM 480 192 113 X2r (tM 480 96 96 X2r T2r_5 T2r_6) (tM 672 96 17 X2r T2r_7 T2r_8)))
set_option maxRecDepth 100000 in
theorem K2r : KnownBin C2r := (eK H2s (eK Hd (eK H2t (eK H2u (eK H2v (eK H2w (eK H2x (eK H2y (eK H2z (eK H30 (eK H31 (eK H32 (eK H33 (eK H34 (eK H1p (eK H35 (eK H36 (eK H1r (eK H37 (eK H1g (eK H38 (eK H39 (eK H3a (eK H3b (eK H3c (eK H3d (eK H3e (eK H3f (eK H3g (eK H1q (eK H3h (eK H3i (eK H3j (eK H3k (eK H3l (eK H3m (eK H3n (eK H3o (eK H3p (eK H3q (eK H3r (eK H3s nilK))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H2r : Bnd F2r := mkDagLower P2r J2r 0 A2r K2r Y2r R2r nbMem
def G3t : Word := 0xffffffffffffffffffffffffffffffeefffffffefffffefefffeffeefefeee00
def F3u := sF ((r6 0x5555555555555555)) G3t [1,2,3,4,5,6,7] 13
theorem H3u : Bnd F3u := dSB [s02,s13,s25,s34,s46,s56,s67] H2r
def F3t : Bound := (M_8,W_8,14,G3t)
def E3t := unpackWitnesses W_8 [4616,267272,534544,791041,1057281,1327617,1606145,1901057]
def C3t : List Bound := [F3u]
def P3t := unpP 8 60 0xc2c0c1c242c4042404108880747082807172028303230310787064607270616070f6064242624250686054506260515060e484c202220210585044405250414050d4044181a18190383034303230313030b3034101210110282024202220212020a181c0c0e0c0d018101410121011101091014080a0809
def D3t : Nat := 0x0
def L3t := extLB 1 2 D3t 0x0 0x0 0x0 0 0 0 0 1 1 0
def S3t := stOf M_8 N_8 256 13 0 1 2 D3t
def V3t := dagMoves ([] : List (DagMoveRecord 256))
theorem A3t : MvOK M_8 G3t V3t := dM (by decide +kernel)
def Q3t (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J3t := Q3t C3t.toArray
def X3t := dagCheckNodeFastBin M_8 G3t P3t J3t 0 0 S3t V3t L3t
theorem R3t : RootOK 256 M_8 G3t J3t 0 S3t V3t L3t E3t N_8 13 := ofRR Q3t
theorem Y3t : Rk 0 0 X3t := rfl
theorem K3t : KnownBin C3t := (eK H3u nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H3t : Bnd F3t := mkDagLower P3t J3t 0 A3t K3t Y3t R3t nbMem
theorem binLowerEq {m m2 : Word} {s s2 : List Word} {t t2 : Word} {k : Nat}
    (hm : m = m2) (hs : s = s2) (ht : t = t2) (h : BinLower m s t k) : BinLower m2 s2 t2 k := by
  subst hm; subst hs; subst ht; exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootLower : BinLower (fullMask 256) qBase qGoal 14 :=
  binLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) H3t

end PEqualNP.Outside.L_meta_122908.Cert

namespace PEqualNP.Outside.L_meta_122908
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_122908.Contraction

def upperGates : List Gate := [⟨.or, [1, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [14, 11]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [19, 17]⟩, ⟨.or, [20, 18]⟩]
def graphList : List Nat := [0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7]
def edgeValue (s : List Bool) : Bool := decide (∃ i < graphList.length / 2,
  s.getD (graphList.getD (2*i) 0) false = true ∧ s.getD (graphList.getD (2*i+1) 0) false = true)
theorem upper_shape : ∀ g ∈ upperGates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g h
  simp only [upperGates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr rfl, by decide⟩
def edgeAt (s : List Bool) (i : Nat) : Bool :=
  s.getD (graphList.getD (2 * i) 0) false && s.getD (graphList.getD (2 * i + 1) 0) false
def edgeBool (s : List Bool) : Bool :=
  (List.range (graphList.length / 2)).any (edgeAt s)
theorem edgeValue_eq (s : List Bool) : edgeValue s = edgeBool s := by
  unfold edgeValue edgeBool edgeAt
  cases h : (List.range (graphList.length / 2)).any
    (fun i => s.getD (graphList.getD (2 * i) 0) false && s.getD (graphList.getD (2 * i + 1) 0) false)
  · simp only [List.any_eq_false, List.mem_range, Bool.and_eq_true, not_and] at h
    exact decide_eq_false (fun ⟨i, hi, h1, h2⟩ => h i hi h1 h2)
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
    exact decide_eq_true h
def bits8 (n : Nat) : List Bool :=
  [n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3, n.testBit 4, n.testBit 5, n.testBit 6, n.testBit 7]
theorem ofFn_bits8 (n : Nat) : List.ofFn (fun k : Fin 8 => n.testBit k.val) = bits8 n := by
  simp [List.ofFn_succ, List.ofFn_zero, bits8]
def checkUpper : Nat → List Bool → Bool
  | 0, s => Circuit.eval ⟨upperGates, 21⟩ s == edgeBool s
  | k + 1, s => checkUpper k (false :: s) && checkUpper k (true :: s)
set_option maxHeartbeats 0 in
theorem checkUpper_ok : checkUpper 8 [] = true := by decide +kernel
theorem checkUpper_at : ∀ (k : Nat) (s : List Bool), checkUpper k s = true →
    ∀ (t : List Bool), t.length = k → Circuit.eval ⟨upperGates, 21⟩ (t.reverse ++ s) = edgeBool (t.reverse ++ s)
  | 0, s, h, [], _ => beq_iff_eq.mp h
  | k + 1, s, h, b :: t, hl => by
    simp only [checkUpper, Bool.and_eq_true] at h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [List.reverse_cons, List.append_assoc]
    cases b
    · exact checkUpper_at k (false :: s) h.1 t hl
    · exact checkUpper_at k (true :: s) h.2 t hl
theorem upper_sem (x : Fin 8 → Bool) :
    Circuit.eval ⟨upperGates, 21⟩ (List.ofFn x) = edgeValue (List.ofFn x) := by
  rw [edgeValue_eq]
  have hlen : (List.ofFn x).reverse.length = 8 := by simp
  simpa using checkUpper_at 8 [] checkUpper_ok (List.ofFn x).reverse hlen
def truthInputs : List (BitVec 256) := Cert.qBase.map (BitVec.ofNat 256)
def truthGoal : BitVec 256 := BitVec.ofNat 256 Cert.qGoal
set_option maxHeartbeats 0 in
theorem hbankB : treeBlock 0 256 (fun i => truthInputs.map (fun v => v.getLsbD i) == bits8 i) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem hgraphB : treeBlock 0 256 (fun i => truthGoal.getLsbD i == edgeBool (bits8 i)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem countBinary (lb : BinLower (fullMask 256) Cert.qBase Cert.qGoal 14)
    (gates : List Gate) (o : Nat) (hfan : FanInTwo ⟨gates, o⟩)
    (he : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates,o⟩ (List.ofFn x) = edgeValue (List.ofFn x)) :
    14 ≤ countNonNot gates := by
  let eb := gates.foldl hcsStep truthInputs
  have same : eb.getD o 0 = truthGoal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let x : Fin 8 → Bool := fun k => j.testBit k.val
    have hbank : truthInputs.map (fun v => v.getLsbD j) = List.ofFn x := by
      dsimp only [x]; rw [ofFn_bits8]
      have hb0 := treeBlock_at hbankB (Nat.zero_le j) (by omega)
      exact beq_iff_eq.mp hb0
    have hgraph : truthGoal.getLsbD j = edgeValue (List.ofFn x) := by
      dsimp only [x]; rw [ofFn_bits8, edgeValue_eq]
      have hg0 := treeBlock_at hgraphB (Nat.zero_le j) (by omega)
      exact beq_iff_eq.mp hg0
    have bits := hcsFoldBits truthInputs ⟨j,hj⟩ gates hfan
    calc
      (eb.getD o 0).getLsbD j = (eb.map fun v => v.getLsbD j).getD o false := hcsGetDBit eb j o
      _ = edgeValue (List.ofFn x) := by
        dsimp only [eb]
        rw [bits, hbank]
        exact he x
      _ = truthGoal.getLsbD j := hgraph.symm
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
    refine ⟨upperGates,21,upper_shape,?_,upper_sem⟩
    change 14 ≤ gates.length
    omega
  · refine ⟨gates,o,?_,Nat.le_refl _,he⟩
    intro g h
    obtain ⟨hop, len⟩ := hg g h
    refine ⟨?_,len⟩
    rcases hop with h₁ | h₂ | h₃
    · exact Or.inl h₁
    · exact Or.inr h₂
    · exact (hn ⟨g,h,h₃⟩).elim

end PEqualNP.Outside.L_meta_122908

theorem PEqualNP.Outside.L_meta_122908 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hg _ hu
  apply PEqualNP.Outside.L_meta_122908.finish _ gates o hg hu
  exact PEqualNP.Outside.L_meta_122908.Cert.rootLower
