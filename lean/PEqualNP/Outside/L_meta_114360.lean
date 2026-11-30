import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114360

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def isAONB : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | GateOp.not => true
  | _ => false

def mask (n : ℕ) : ℕ := 2 ^ (2 ^ n) - 1

theorem testBit_mask {n k : ℕ} (hk : k < 2 ^ n) : (mask n).testBit k = true := by
  simp [mask, Nat.testBit_two_pow_sub_one, hk]

def gateCol (n : ℕ) (g : Gate) (cs : List ℕ) : ℕ :=
  match g.op with
  | GateOp.and => (g.inputs.map fun a => cs.getD a 0).foldr (· &&& ·) (mask n)
  | GateOp.or => (g.inputs.map fun a => cs.getD a 0).foldr (· ||| ·) 0
  | GateOp.not => mask n ^^^ (g.inputs.map fun a => cs.getD a 0).headD 0
  | _ => 0

def aonB (C : Circuit) : Bool :=
  C.gates.all fun g => isAONB g.op

def Agree (k : ℕ) (cs : List ℕ) (w : List Bool) : Prop :=
  cs.length = w.length ∧ ∀ j, (cs.getD j 0).testBit k = w.getD j false

theorem agree_snoc {k : ℕ} {cs : List ℕ} {w : List Bool} {c : ℕ} {v : Bool}
    (h : Agree k cs w) (hv : c.testBit k = v) : Agree k (cs ++ [c]) (w ++ [v]) := by
  refine ⟨by simp [h.1], fun j => ?_⟩
  rcases lt_trichotomy j cs.length with hj | hj | hj
  · rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ (h.1 ▸ hj)]
    exact h.2 j
  · subst hj
    rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ h.1.symm.le]
    simp [h.1, hv]
  · have hl := h.1
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp

theorem testBit_foldr_and {k : ℕ} {n : ℕ} (hk : k < 2 ^ n) (l : List ℕ) :
    (l.foldr (· &&& ·) (mask n)).testBit k = (l.map fun c => c.testBit k).all id := by
  induction l with
  | nil => simp [testBit_mask hk]
  | cons c l ih => simp [ih]

theorem testBit_foldr_or {k : ℕ} (l : List ℕ) :
    (l.foldr (· ||| ·) 0).testBit k = (l.map fun c => c.testBit k).any id := by
  induction l with
  | nil => simp
  | cons c l ih => simp [ih]

theorem gateCol_spec {n k : ℕ} (hk : k < 2 ^ n) {cs : List ℕ} {w : List Bool}
    (h : Agree k cs w) (g : Gate) (hg : isAONB g.op = true) :
    (gateCol n g cs).testBit k = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  have hmap : ((g.inputs.map fun a => cs.getD a 0).map fun c => c.testBit k)
      = g.inputs.map fun i => w.getD i false := by
    rw [List.map_map]; exact List.map_congr_left (fun a _ => h.2 a)
  cases hop : g.op with
  | and => simp only [gateCol, hop, GateOp.eval]; rw [testBit_foldr_and hk, hmap]
  | or => simp only [gateCol, hop, GateOp.eval]; rw [testBit_foldr_or, hmap]
  | not =>
    simp only [gateCol, hop, GateOp.eval]
    rw [Nat.testBit_xor, testBit_mask hk, ← hmap]
    cases g.inputs <;> simp
  | mod m => rw [hop] at hg; simp [isAONB] at hg
  | maj => rw [hop] at hg; simp [isAONB] at hg

theorem agree_foldl {n k : ℕ} (hk : k < 2 ^ n) :
    ∀ (gs : List Gate) (cs : List ℕ) (w : List Bool), (∀ g ∈ gs, isAONB g.op = true) →
      Agree k cs w →
      Agree k (gs.foldl (fun cs g => cs ++ [gateCol n g cs]) cs)
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w) := by
  intro gs
  induction gs with
  | nil => intro cs w _ h; exact h
  | cons g gs ih =>
    intro cs w hg h
    exact ih _ _ (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
      (agree_snoc h (gateCol_spec hk h g (hg g List.mem_cons_self)))

def lcol (m : ℕ) : ℕ → ℕ
  | 0 => 2 ^ m - 1
  | j + 1 => 2 ^ m * lcol m j

def rcol (m v : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ v + 2 ^ m * rcol m v k

def tcol (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => r + 2 ^ m * tcol m rs

def inCols (n m : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin n => lcol m i) ++ List.ofFn (fun j : Fin m => rcol m j n)

def pcols (N : ℕ) (C : Circuit) (n m : ℕ) : List ℕ :=
  C.gates.foldl (fun cs g => cs ++ [gateCol N g cs]) (inCols n m)

theorem lt_two_pow_of_lt {a b c : ℕ} (h : a < 2 ^ b) (hbc : b ≤ c) : a < 2 ^ c :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hbc)

theorem bit_lcol {m v : ℕ} (hv : v < m) : ∀ (j u : ℕ), (lcol m j).testBit (u * m + v) = decide (u = j) := by
  intro j
  induction j with
  | zero =>
    intro u
    cases u with
    | zero => simp [lcol, hv]
    | succ u =>
      simp only [lcol, Nat.testBit_two_pow_sub_one]
      have : m ≤ (u + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos u)
      simp; omega
  | succ j ih =>
    intro u
    rw [lcol, Nat.testBit_two_pow_mul]
    cases u with
    | zero => simp; omega
    | succ u =>
      have e : (u + 1) * m + v - m = u * m + v := by rw [Nat.succ_mul]; omega
      have g : (u + 1) * m + v ≥ m := by rw [Nat.succ_mul]; omega
      simp only [ge_iff_le, g, decide_true, Bool.true_and, e, ih u]
      simp

theorem bit_rcol {m v v' : ℕ} (hv : v < m) (hv' : v' < m) :
    ∀ (n u : ℕ), (rcol m v n).testBit (u * m + v') = decide (u < n ∧ v' = v) := by
  intro n
  induction n with
  | zero => intro u; simp [rcol]
  | succ n ih =>
    intro u
    have hlt : 2 ^ v < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) hv
    rw [rcol, Nat.add_comm, Nat.two_pow_add_eq_or_of_lt hlt, Nat.testBit_or, Nat.testBit_two_pow_mul,
      Nat.testBit_two_pow]
    cases u with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [show decide (v' ≥ m) = false from decide_eq_false (by omega), Bool.false_and, Bool.false_or]
      by_cases h : v' = v
      · subst h; simp
      · simp only [Nat.succ_pos, true_and, h, decide_false]
        exact decide_eq_false (fun e => h e.symm)
    | succ u =>
      have e : (u + 1) * m + v' - m = u * m + v' := by rw [Nat.succ_mul]; omega
      have g : (u + 1) * m + v' ≥ m := by rw [Nat.succ_mul]; omega
      have ne : v ≠ (u + 1) * m + v' := by rw [Nat.succ_mul]; omega
      simp only [g, decide_true, Bool.true_and, e, ih u, ne, decide_false, Bool.or_false]
      simp

theorem bit_tcol {m v : ℕ} (hv : v < m) :
    ∀ (rows : List ℕ), (∀ r ∈ rows, r < 2 ^ m) → ∀ u : ℕ,
      (tcol m rows).testBit (u * m + v) = (rows.getD u 0).testBit v := by
  intro rows
  induction rows with
  | nil => intro _ u; simp [tcol]
  | cons r rs ih =>
    intro hr u
    have hr0 : r < 2 ^ m := hr r List.mem_cons_self
    rw [tcol, Nat.add_comm, Nat.two_pow_add_eq_or_of_lt hr0, Nat.testBit_or, Nat.testBit_two_pow_mul]
    cases u with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [show decide (v ≥ m) = false from decide_eq_false (by omega), Bool.false_and, Bool.false_or]
      simp
    | succ u =>
      have e : (u + 1) * m + v - m = u * m + v := by rw [Nat.succ_mul]; omega
      have g : (u + 1) * m + v ≥ m := by rw [Nat.succ_mul]; omega
      have hz : r.testBit ((u + 1) * m + v) = false :=
        Nat.testBit_lt_two_pow (lt_two_pow_of_lt hr0 (by rw [Nat.succ_mul]; omega))
      simp only [g, decide_true, Bool.true_and, e, ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)) u, hz,
        Bool.or_false, List.getD_cons_succ]

theorem agree_oneEach {n m : ℕ} (u : Fin n) (v : Fin m) :
    Agree (u.val * m + v.val) (inCols n m) (oneEach u v) := by
  refine ⟨by simp [inCols, oneEach], fun j => ?_⟩
  by_cases hj : j < n
  · rw [inCols, oneEach, List.getD_append _ _ _ _ (by simpa using hj), List.getD_append _ _ _ _ (by simpa using hj)]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj)]
    simp only [List.getElem_ofFn]
    rw [bit_lcol v.isLt j u.val]
    simp [Fin.ext_iff, eq_comm]
  · by_cases hj2 : j < n + m
    · have h1 : (List.ofFn (fun i : Fin n => lcol m i)).length ≤ j := by simp; omega
      have h2 : (List.ofFn (fun i : Fin n => decide (i = u))).length ≤ j := by simp; omega
      rw [inCols, oneEach, List.getD_append_right _ _ _ _ h1, List.getD_append_right _ _ _ _ h2]
      simp only [List.length_ofFn]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_ofFn]
      rw [bit_rcol (by omega) v.isLt n u.val]
      simp only [u.isLt, true_and]
      simp [Fin.ext_iff]; omega
    · rw [List.getD_eq_default _ _ (by simp [inCols]; omega), List.getD_eq_default _ _ (by simp [oneEach]; omega)]
      simp

theorem represents_of_pcols {n m N : ℕ} (hN : n * m ≤ 2 ^ N) (C : Circuit) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ m) (hg : aonB C = true)
    (h : ((pcols N C n m).getD C.output 0 == tcol m rows) = true) :
    Represents (fun (u : Fin n) (v : Fin m) => (rows.getD u.val 0).testBit v.val) C := by
  intro u v
  have hk : u.val * m + v.val < 2 ^ N := by
    have : u.val * m + v.val < (u.val + 1) * m := by rw [Nat.succ_mul]; omega
    have : (u.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m u.isLt
    omega
  have hg' : ∀ g ∈ C.gates, isAONB g.op = true := fun g hg2 => List.all_eq_true.mp hg g hg2
  have hA := agree_foldl hk C.gates _ _ hg' (agree_oneEach u v)
  have := hA.2 C.output
  rw [show C.gates.foldl _ (inCols n m) = pcols N C n m from rfl, beq_iff_eq.mp h,
    bit_tcol v.isLt rows hrows u.val] at this
  exact this.symm

-- Tree-stored wire columns, adapted from the merged PEqualNP.Library.Helpers.PromiseColTree and written out here, because this unit lists only PEqualNP.Defs.
/-- A binary tree of numbers. -/
inductive BT where
  | leaf (v : ℕ)
  | node (l r : BT)

/-- Read index `i` in a tree of depth `d` (lowest bit chooses the side). -/
def BT.get : ℕ → BT → ℕ → ℕ
  | _, BT.leaf v, _ => v
  | 0, BT.node _ _, _ => 0
  | d + 1, BT.node l r, i => if i % 2 = 0 then BT.get d l (i / 2) else BT.get d r (i / 2)

/-- Write `v` at index `i` in a tree of depth `d`. -/
def BT.set : ℕ → BT → ℕ → ℕ → BT
  | _, BT.leaf _, _, v => BT.leaf v
  | 0, BT.node l r, _, _ => BT.node l r
  | d + 1, BT.node l r, i, v => if i % 2 = 0 then BT.node (BT.set d l (i / 2) v) r else BT.node l (BT.set d r (i / 2) v)

/-- The tree of depth `d` with every leaf `0`. -/
def BT.zeros : ℕ → BT
  | 0 => BT.leaf 0
  | d + 1 => BT.node (BT.zeros d) (BT.zeros d)

/-- Full shape of depth `d`: leaves exactly at depth `d`. -/
def BT.WF : ℕ → BT → Prop
  | 0, BT.leaf _ => True
  | 0, BT.node _ _ => False
  | _ + 1, BT.leaf _ => False
  | d + 1, BT.node l r => BT.WF d l ∧ BT.WF d r

/-- A guarded read: `0` at or past `2 ^ d`. -/
def BT.rd (d : ℕ) (t : BT) (i : ℕ) : ℕ := if i < 2 ^ d then t.get d i else 0

theorem wf_zeros : ∀ d, BT.WF d (BT.zeros d)
  | 0 => trivial
  | d + 1 => ⟨wf_zeros d, wf_zeros d⟩

theorem get_zeros : ∀ d i, (BT.zeros d).get d i = 0
  | 0, _ => rfl
  | d + 1, i => by simp only [BT.zeros, BT.get]; split <;> exact get_zeros d _

theorem wf_set : ∀ d t i v, BT.WF d t → BT.WF d (BT.set d t i v)
  | 0, BT.leaf _, _, _, _ => trivial
  | 0, BT.node _ _, _, _, h => h.elim
  | _ + 1, BT.leaf _, _, _, h => h.elim
  | d + 1, BT.node l r, i, v, h => by
    simp only [BT.set]; split
    · exact ⟨wf_set d l _ v h.1, h.2⟩
    · exact ⟨h.1, wf_set d r _ v h.2⟩

theorem get_set : ∀ d t i j v, BT.WF d t → i < 2 ^ d → j < 2 ^ d →
    (BT.set d t i v).get d j = if i = j then v else t.get d j
  | 0, BT.leaf _, i, j, v, _, hi, hj => by
    have : i = 0 := by simpa using hi
    have : j = 0 := by simpa using hj
    subst_vars; simp [BT.set, BT.get]
  | 0, BT.node _ _, _, _, _, h, _, _ => h.elim
  | _ + 1, BT.leaf _, _, _, _, h, _, _ => h.elim
  | d + 1, BT.node l r, i, j, v, h, hi, hj => by
    have hi2 : i / 2 < 2 ^ d := by rw [pow_succ] at hi; omega
    have hj2 : j / 2 < 2 ^ d := by rw [pow_succ] at hj; omega
    by_cases hpi : i % 2 = 0 <;> by_cases hpj : j % 2 = 0
    · simp only [BT.set, hpi, if_true, BT.get, hpj, get_set d l _ _ v h.1 hi2 hj2]
      by_cases e : i = j
      · simp [e]
      · have : i / 2 ≠ j / 2 := by omega
        simp [e, this]
    · simp only [BT.set, hpi, if_true, BT.get, hpj, if_false]
      have : i ≠ j := by omega
      simp [this]
    · simp only [BT.set, hpi, if_false, BT.get, hpj, if_true]
      have : i ≠ j := by omega
      simp [this]
    · simp only [BT.set, hpi, if_false, BT.get, hpj, get_set d r _ _ v h.2 hi2 hj2]
      by_cases e : i = j
      · simp [e]
      · have : i / 2 ≠ j / 2 := by omega
        simp [e, this]

/-- The state of the fold: the tree and the number of wires written. -/
def push (D : ℕ) (st : BT × ℕ) (c : ℕ) : BT × ℕ := (st.1.set D st.2 c, st.2 + 1)

/-- The column of a gate, reading the tree (the tree twin of `ReplayCol.gateCol`). -/
def gateColT (N D : ℕ) (g : Gate) (t : BT) : ℕ :=
  match g.op with
  | GateOp.and => (g.inputs.map fun a => t.rd D a).foldr (· &&& ·) (mask N)
  | GateOp.or => (g.inputs.map fun a => t.rd D a).foldr (· ||| ·) 0
  | GateOp.not => mask N ^^^ (g.inputs.map fun a => t.rd D a).headD 0
  | _ => 0

/-- All wire columns of `C` on the promise rows, in a tree of depth `D`. -/
def tcols (N D : ℕ) (C : Circuit) (n m : ℕ) : BT × ℕ :=
  C.gates.foldl (fun st g => push D st (gateColT N D g st.1)) ((inCols n m).foldl (push D) (BT.zeros D, 0))

/-- The invariant: the tree reads what the list holds, the counter is the list's length, the tree is well formed. -/
def Inv (D : ℕ) (st : BT × ℕ) (cs : List ℕ) : Prop :=
  BT.WF D st.1 ∧ st.2 = cs.length ∧ ∀ j, st.1.rd D j = cs.getD j 0

theorem inv_push {D : ℕ} {st : BT × ℕ} {cs : List ℕ} (h : Inv D st cs) (c : ℕ) (hl : cs.length < 2 ^ D) :
    Inv D (push D st c) (cs ++ [c]) := by
  obtain ⟨hw, hn, hr⟩ := h
  refine ⟨wf_set D _ _ _ hw, by simp [push, hn], fun j => ?_⟩
  simp only [push, BT.rd]
  by_cases hj : j < 2 ^ D
  · rw [if_pos hj, get_set D _ _ _ _ hw (hn ▸ hl) hj]
    rcases lt_trichotomy j cs.length with h1 | h1 | h1
    · have : st.2 ≠ j := by omega
      rw [if_neg this, List.getD_append _ _ _ _ h1]
      have := hr j; simp only [BT.rd, if_pos hj] at this; exact this
    · subst h1; rw [if_pos hn]; simp
    · have : st.2 ≠ j := by omega
      rw [if_neg this, List.getD_eq_default _ _ (by simp; omega)]
      have := hr j; simp only [BT.rd, if_pos hj] at this
      rw [this, List.getD_eq_default _ _ (by omega)]
  · rw [if_neg hj, List.getD_eq_default _ _ (by simp; omega)]

theorem inv_inputs {D : ℕ} : ∀ (l : List ℕ) (st : BT × ℕ) (cs : List ℕ), Inv D st cs → cs.length + l.length ≤ 2 ^ D →
    Inv D (l.foldl (push D) st) (cs ++ l) := by
  intro l
  induction l with
  | nil => intro st cs h _; simpa using h
  | cons c l ih =>
    intro st cs h hl
    have := ih (push D st c) (cs ++ [c]) (inv_push h c (by simp at hl; omega)) (by simp at hl ⊢; omega)
    simpa using this

theorem gateColT_eq {N D : ℕ} {st : BT × ℕ} {cs : List ℕ} (h : Inv D st cs) (g : Gate) :
    gateColT N D g st.1 = gateCol N g cs := by
  have e : (g.inputs.map fun a => st.1.rd D a) = (g.inputs.map fun a => cs.getD a 0) :=
    List.map_congr_left (fun a _ => h.2.2 a)
  unfold gateColT gateCol; rw [e]

theorem inv_gates {N D : ℕ} : ∀ (gs : List Gate) (st : BT × ℕ) (cs : List ℕ), Inv D st cs →
    cs.length + gs.length ≤ 2 ^ D →
    Inv D (gs.foldl (fun st g => push D st (gateColT N D g st.1)) st)
      (gs.foldl (fun cs g => cs ++ [gateCol N g cs]) cs) := by
  intro gs
  induction gs with
  | nil => intro st cs h _; exact h
  | cons g gs ih =>
    intro st cs h hl
    simp only [List.foldl_cons]
    rw [gateColT_eq h g]
    exact ih _ _ (inv_push h _ (by simp at hl; omega)) (by simp at hl ⊢; omega)

/-- The tree gives the list's column for every wire, when the circuit has at most `2 ^ D` wires. -/
theorem tcols_eq_pcols {N D n m : ℕ} (C : Circuit) (hsz : n + m + C.gates.length ≤ 2 ^ D) (o : ℕ) :
    (tcols N D C n m).1.rd D o = (pcols N C n m).getD o 0 := by
  have h0 : Inv D (BT.zeros D, 0) [] := ⟨wf_zeros D, rfl, fun j => by simp [BT.rd, get_zeros]⟩
  have hin := inv_inputs (inCols n m) _ [] h0 (by simp [inCols]; omega)
  simp only [List.nil_append] at hin
  have := inv_gates (N := N) C.gates _ _ hin (by simp [inCols]; omega)
  exact this.2.2 o

/-- Soundness in the tree form. -/
theorem represents_of_tcols {n m N D : ℕ} (hN : n * m ≤ 2 ^ N) (C : Circuit) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ m) (hg : aonB C = true) (hsz : n + m + C.gates.length ≤ 2 ^ D)
    (h : ((tcols N D C n m).1.rd D C.output == tcol m rows) = true) :
    Represents (fun (u : Fin n) (v : Fin m) => (rows.getD u.val 0).testBit v.val) C := by
  rw [tcols_eq_pcols C hsz] at h
  exact represents_of_pcols hN C rows hrows hg h


def tab : List ℕ := [0x0650c16f3fa4242a5a95d09c81a28695, 0x20c9e05026fb41fc80230c7648146d40, 0x0230e178464025a11ec4a3d880c385bc, 0x1ee01731633b061b5299ea78a3a3be12, 0x26850870804560132e828869106d6009, 0x1b1ac0034653a6c90c30204934020620, 0x164028a4101f2e3375271218b9204501, 0x0048080a008905300441881c86403489, 0x2623f89917533b28fe56b7f686ea940c, 0x2c400060021901020021085800209600, 0xc10026340097dd81a326ea68ba47ac82, 0x5c2053a6981f2b2d5d0df8997a0ec96f, 0xb5fbac173e1a96ddb247aa5b6c86269d, 0xe777f8e41b8b2aa005f55a4eb8078829, 0x99a8000c890e0585230048d8f0822007, 0x1070a13b2c1d075cf8b368d9600e80b5, 0x9246adc828a500658116a4ee92bdbc94, 0x90402910148d665d26e2c010c8842411, 0xcb4966df39baf83b5f8879843b192fbd, 0x0a08084e2aa56021402e5da228060c68, 0x1410c21b0e1d341193536ccd0c5b8090, 0xf13b4288070d2811ea012a2902c32a20, 0x12de405e2ebe232a5871190a60268930, 0x1538205ca51125c1a20c094170796789, 0x021a422120b7e41c82b13000000282c0, 0xb19020402036d41842200a5823ac0c00, 0x7113f4438f4f0715842b297c3fe09c38, 0x3f79244b009b0d793e2a69503b0026cc, 0x974c7035bb3a032e726300ba55262707, 0xabef655696cdfe7a9a37bf66fd5acd0d, 0x4e0bc6473eb1ac804a137963120ebee0, 0xaa40004718b02810646041008b001001, 0x62402440940600fc12200048c0ae000f, 0x0040c001150710fc9a42244847ae9306, 0x180041520c580ea80e32c7e13c420408, 0xaf54ce206b1a233402df1dfe9f462d02, 0xf374e25c25dd2198cd641b7178d74790, 0x0810000824014c304004480881008008, 0x00a24119276d0cb05a45a2b8c91389c9, 0xce6841535d5a66e3466aaabf2e6e2d28, 0x7f1650571e5302eb960c0be428232441, 0x89d54250b2d9c01094787b6034486081, 0x4545d414060149216016f064f9082000, 0x6bfae259249e6a6de3055879f5ff380a, 0x06484204a48b400818e012091008c108, 0x716a08d01ea2004090618023e1db280d, 0x280d825224975389a0c3a44b26aeb100, 0x00baf85b2d2d23b1d9b61ff4785f2cb9, 0x190e080c988803072201104ad202a089, 0x4841201000934410032409003b400820, 0x1b28e64971b242f94c0f6a497311074c, 0x4000081a988740a1322a8088a28220cf, 0x11544444063100f8cc3422683f290400, 0xcf012c4c16998cf0c006636b8f08b684, 0x910421d804542104810c892130c52605, 0x3a9e405f38ba2b1a6e511052d0429d98, 0xba9063884676200594a4d82971c14264, 0x97aff5890747af7d1d5dd93fbb8f9ebe, 0x8beb7103a56b96b5081ba7273d6a740b, 0x131000240c130244002130623522800a, 0x1128201a2e0962073ed0a81c04092c83, 0x6ced7912b3ca0fb1db77fbbfee595d2f, 0x9018060a490823124e99009800412499, 0x5430818b3507008c5a17c09f008a8487, 0xfd2ed185b67b0f747c468b7bdfca9799, 0x0aa418513be24a29104bf86e390ab54c, 0xb119e4013b33d4f10663a89d3700aec4, 0xa0934441267008086222447698a01000, 0x20000048024901009820089061420008, 0xb512e5868b2f05340645ac1f75ea440d, 0x2250d8140cff2e21063373c13d4284c8, 0x8b50e82c80ba9b3403137558ff0dacc3, 0x7318bc7d0a5f0fa4b9377bff3d0680ab, 0xc8a081209180200b1ee0684ca003848d, 0x73fb4cc92cf3084ae66bec7dafffbcc9, 0xd27ac00b9c038561d87900a9a6a09359, 0x3a12c40b0500c699481e682520428608, 0xa18b220922af571933d324d4b4dbc8fb, 0x31bcf05c0e796f31673c63df7f4f7f8a, 0xc11004059009808190ae2b20ac400029, 0xd430cad31c9f7239dc7b7cc7340a8541, 0x36fd6c30123f6d3b64ffd856a06666cc, 0xb55ea62021fe479e2ba3341e30a68407, 0x3890206a02330104c03838402002f251, 0x08108a100a154221200390621003b28a, 0x4025a0b23b1a4b845e63381a465b29a0, 0x880280122d20428016400c9f382a2090, 0xa80f29483e17660346e6dd6fbeaf0e38, 0x363f2ceb8e7c2f715b8148f88966829d, 0x3e92665b6e7befb95f3f4e59bb03ce48, 0x8908c2040219812090207b0275460020, 0x3db4c3a3287c092d1307fff83cc48ccc, 0x3309cecc48a60b7504096069c76c248a, 0xc14a6617fbaad73c018d0c1e75601605, 0x18964015150902624200000061220a04, 0xb5b07ad01a2fa25090608312e740404e, 0x6669785cc6cf60218d251bbf385b6d28, 0xb2b76af45ff72af9d56e4668a86fd421, 0xb7f4c0e46862217b47412239d7e40420, 0xd0700404040300c08444aa252c292400, 0x008c40000260080002093102080e90e0, 0x9150028a160f855cf7300360f5470192, 0x8ac1c004d0d725b1a7606168cbe2d027, 0x92724875141b84448078ba233422220d, 0x9338204809920401a20a28d8210022c1, 0x1cf4102b25720b5d5138789c6a1f3012, 0x4372a640c6150270806928413fabb495, 0x20230080810422020e81020001230011, 0x3aa58c342136689bde8f6a0c2b8ba48f, 0x04201000000002001000001002000002, 0x676ccaa2bb0e2ce157b5786fd85f918b, 0x7b33e7b6950c27b432a6a371f5c3069f, 0x6530304b2e0422075e8a607c2e6d800b, 0x05100017aa0d4925162b25b1744c6cc9, 0xc8ff2258b4d7423ad6a1082731ef6fb0, 0xd86f44d09e360e425a71602987668930, 0x0147840026124c8042736860128a2809, 0xa20906112e9e0f08f73b6470f1571c8a, 0x01d4000802452828083928f03c0a1008, 0x8068130329370f6367e889e5b4e724da, 0x22b0804f2da02089424b787a58d38198, 0x0478e17a804125a1012727c51859549d, 0xc4643002041127007b142071b2096003, 0xff5237388717661a53c5c86db9a3d69b, 0x77b7d931b1682310d1b22873704f6ca6, 0x2af7a1a081d62a10d1af2b402b2a50f4, 0xb092f41b0f68061ddfbb2dbe74738c3a, 0x61fb729203a72c30c9052a442a425861]

def asGate (t : Bool × Nat × Nat) : Gate := ⟨if t.1 then .or else .and, [t.2.1,t.2.2]⟩

set_option maxRecDepth 100000 in
def codes : List (Bool × Nat × Nat) := [
(true,15,246),(true,89,256),(true,257,120),(true,172,258),(true,37,259),(true,0,63),(true,260,261),(true,156,208),(true,263,74),(true,264,181),(true,262,265),(true,266,226),
(true,112,249),(true,169,211),(true,268,269),(true,267,270),(true,190,227),(true,13,221),(true,103,273),(true,244,29),(true,274,275),(true,272,276),(true,96,163),(true,70,278),
(true,279,6),(true,277,280),(true,44,143),(true,281,282),(true,36,218),(true,174,284),(true,283,285),(false,271,286),(true,224,207),(true,12,249),(true,15,289),(true,17,111),
(true,290,291),(true,72,292),(true,293,241),(true,137,238),(true,294,295),(true,288,296),(true,28,180),(true,298,6),(true,82,202),(true,299,300),(true,297,301),(true,89,164),
(true,5,303),(true,75,103),(true,177,189),(true,30,237),(true,306,307),(true,305,308),(true,24,309),(true,304,310),(true,311,201),(true,252,57),(true,312,313),(true,76,128),
(true,315,211),(true,314,316),(false,302,317),(true,287,318),(true,123,219),(true,98,320),(true,145,0),(true,212,3),(true,322,323),(true,324,301),(true,325,9),(true,326,160),
(true,327,174),(true,321,328),(true,228,329),(true,115,138),(true,78,70),(true,163,332),(true,34,333),(true,257,334),(true,149,193),(true,336,229),(true,335,337),(true,331,338),
(true,339,20),(true,72,176),(true,250,341),(true,340,342),(false,330,343),(true,319,344),(true,86,173),(true,346,20),(true,152,347),(true,348,289),(true,57,177),(true,64,157),
(true,134,351),(true,350,352),(true,349,353),(true,354,106),(true,120,215),(true,209,356),(true,355,357),(true,36,358),(true,65,132),(true,74,239),(true,125,155),(true,362,135),
(true,361,363),(true,364,218),(true,360,365),(true,145,171),(true,367,50),(true,70,71),(true,368,369),(true,182,370),(true,366,371),(true,27,104),(true,372,373),(false,359,374),
(true,345,375),(true,92,187),(true,72,35),(true,203,378),(true,58,133),(true,379,380),(true,111,190),(true,382,139),(true,383,59),(true,381,384),(true,377,385),(true,386,254),
(true,28,173),(true,387,388),(true,43,153),(true,389,390),(true,154,194),(true,127,129),(true,61,393),(true,394,11),(true,18,395),(true,396,21),(true,201,165),(true,249,398),
(true,397,399),(true,30,248),(true,85,401),(true,400,402),(true,115,152),(true,403,404),(true,392,405),(false,391,406),(true,376,407),(true,213,81),(true,80,196),(true,11,410),
(true,313,190),(true,411,412),(true,409,413),(true,414,22),(true,29,169),(true,415,416),(true,118,163),(true,390,152),(true,418,419),(true,417,420),(true,98,195),(true,78,351),
(true,3,205),(true,25,424),(true,210,52),(true,176,426),(true,425,427),(true,423,428),(true,108,197),(true,429,430),(true,422,431),(true,368,432),(false,421,433),(true,408,434),
(true,240,2),(true,22,237),(true,351,437),(true,115,438),(true,44,439),(true,139,263),(true,38,441),(true,440,442),(true,133,33),(true,443,444),(true,436,445),(true,75,209),
(true,446,447),(true,77,182),(true,187,218),(true,449,450),(true,114,238),(true,87,143),(true,452,453),(true,451,454),(true,455,57),(true,456,278),(true,13,457),(true,26,136),
(true,188,459),(true,458,460),(true,461,49),(false,448,462),(true,435,463),(true,236,61),(true,186,465),(true,3,138),(true,466,467),(true,468,218),(true,91,469),(true,14,168),
(true,73,253),(true,108,214),(true,472,473),(true,471,474),(true,470,475),(true,65,105),(true,238,477),(true,476,478),(true,26,126),(true,171,480),(true,8,192),(true,481,482),
(true,40,247),(true,483,484),(true,485,423),(true,251,174),(true,486,487),(true,245,488),(true,489,279),(false,479,490),(true,464,491),(true,117,244),(true,493,217),(true,61,248),
(true,43,154),(true,496,96),(true,495,497),(true,494,498),(true,29,45),(true,499,500),(true,501,265),(true,502,1),(true,503,173),(true,118,52),(true,41,505),(true,106,191),
(true,139,165),(true,507,508),(true,176,243),(true,113,215),(true,510,511),(true,509,512),(true,506,513),(true,148,514),(true,78,253),(true,5,66),(true,516,517),(true,515,518),
(false,504,519),(true,492,520),(true,33,246),(true,522,128),(true,523,14),(true,524,140),(true,525,510),(true,32,51),(true,526,527),(true,528,300),(true,529,102),(true,530,225),
(true,531,430),(true,532,63),(true,447,145),(true,534,151),(true,394,535),(true,110,185),(true,536,537),(true,538,121),(true,93,199),(true,539,540),(true,541,7),(true,58,130),
(true,210,543),(true,542,544),(false,533,545),(true,521,546),(true,38,151),(true,195,221),(true,275,303),(true,549,550),(true,37,551),(true,253,6),(true,64,553),(true,552,554),
(true,247,555),(true,57,185),(true,53,557),(true,556,558),(true,548,559),(true,25,196),(true,43,208),(true,74,562),(true,563,67),(true,159,202),(true,197,203),(true,565,566),
(true,12,152),(true,567,568),(true,91,98),(true,569,570),(true,564,571),(true,561,572),(true,120,178),(true,573,574),(false,560,575),(true,547,576),(true,51,131),(true,113,119),
(true,578,579),(true,40,182),(true,80,581),(true,580,582),(true,583,535),(true,11,19),(true,585,128),(true,584,586),(true,587,248),(true,241,588),(true,45,179),(true,74,225),
(true,69,192),(true,591,592),(true,593,352),(true,590,594),(true,595,320),(true,116,197),(true,77,597),(true,596,598),(true,12,167),(true,599,600),(false,589,601),(true,577,602),
(true,53,223),(true,604,92),(true,605,48),(true,606,71),(true,607,16),(true,608,264),(true,609,578),(true,7,142),(true,610,611),(true,147,250),(true,160,613),(true,612,614),
(true,11,227),(true,141,616),(true,23,153),(true,617,618),(true,619,159),(true,620,278),(true,621,44),(true,622,135),(true,623,4),(true,69,153),(true,624,625),(true,626,511),
(true,121,235),(true,627,628),(false,615,629),(true,603,630),(true,47,131),(true,632,379),(true,633,369),(true,174,186),(true,634,635),(true,179,234),(true,636,637),(true,80,13),
(true,138,639),(true,638,640),(true,641,240),(true,642,84),(true,92,57),(true,81,197),(true,645,361),(true,646,27),(true,493,647),(true,108,201),(true,648,649),(true,18,166),
(true,651,156),(true,650,652),(true,644,653),(true,172,235),(true,654,655),(false,643,656),(true,631,657),(true,123,209),(true,123,200),(true,127,660),(true,659,661),(true,72,242),
(true,13,201),(true,663,664),(true,662,665),(true,42,161),(true,666,667),(true,668,581),(true,669,112),(true,459,221),(true,670,671),(true,85,254),(true,351,248),(true,673,674),
(true,675,162),(true,28,155),(true,676,677),(true,22,55),(true,679,166),(true,678,680),(true,681,46),(true,35,465),(true,682,683),(false,672,684),(true,658,685),(true,60,206),
(true,481,687),(true,688,625),(true,689,181),(true,690,139),(true,691,112),(true,85,202),(true,693,185),(true,692,694),(true,12,93),(true,212,696),(true,695,697),(true,217,25),
(true,66,699),(true,10,700),(true,701,392),(true,116,237),(true,702,703),(true,164,219),(true,704,705),(true,225,89),(true,87,707),(true,706,708),(true,39,709),(true,49,163),
(true,710,711),(false,698,712),(true,686,713),(true,659,84),(true,237,715),(true,716,674),(true,717,83),(true,9,718),(true,719,204),(true,30,53),(true,720,721),(true,722,467),
(true,207,255),(true,723,724),(true,143,208),(true,140,726),(true,651,701),(true,71,251),(true,728,729),(true,730,137),(true,697,731),(true,58,732),(true,727,733),(false,725,734),
(true,714,735),(true,230,651),(true,60,737),(true,62,237),(true,738,739),(true,198,73),(true,108,741),(true,4,197),(true,130,268),(true,743,744),(true,742,745),(true,740,746),
(true,107,234),(true,747,748),(true,29,53),(true,27,50),(true,128,751),(true,750,752),(true,753,183),(true,88,193),(true,754,755),(true,756,187),(true,32,186),(true,205,758),
(true,757,759),(true,760,185),(true,16,144),(true,106,762),(true,761,763),(false,749,764),(true,736,765),(true,16,592),(true,179,63),(true,767,768),(true,54,350),(true,769,770),
(true,771,224),(true,772,165),(true,131,150),(true,773,774),(true,56,173),(true,11,776),(true,91,777),(true,775,778),(true,175,232),(true,780,194),(true,781,39),(true,782,26),
(true,112,252),(true,783,784),(true,126,231),(true,786,76),(true,785,787),(true,788,544),(true,789,79),(true,790,574),(false,779,791),(true,766,792),(true,102,146),(true,794,31),
(true,41,177),(true,170,796),(true,797,508),(true,97,221),(true,798,799),(true,17,800),(true,795,801),(true,73,219),(true,802,803),(true,640,804),(true,16,220),(true,128,181),
(true,806,807),(true,808,511),(true,809,635),(true,810,35),(true,19,87),(true,812,47),(true,811,813),(true,117,255),(true,182,815),(true,814,816),(true,817,91),(false,805,818),
(true,793,819),(true,77,212),(true,821,156),(true,113,261),(true,822,823),(true,72,166),(true,88,138),(true,826,38),(true,825,827),(true,15,195),(true,828,829),(true,824,830),
(true,187,252),(true,832,186),(true,831,833),(true,36,135),(true,835,55),(true,427,224),(true,836,837),(true,34,188),(true,839,304),(true,838,840),(true,841,752),(true,842,167),
(false,834,843),(true,820,844),(true,238,211),(true,79,846),(true,383,847),(true,848,73),(true,527,849),(true,75,158),(true,110,247),(true,851,852),(true,850,853),(true,241,854),
(true,61,228),(true,855,856),(true,43,159),(true,220,254),(true,632,126),(true,124,860),(true,859,861),(true,807,223),(true,862,863),(true,864,94),(true,188,679),(true,38,181),
(true,866,867),(true,865,868),(true,858,869),(false,857,870),(true,845,871),(true,0,137),(true,135,873),(true,874,307),(true,245,19),(true,120,876),(true,877,31),(true,875,878),
(true,244,252),(true,18,880),(true,881,202),(true,882,680),(true,879,883),(true,78,373),(true,409,289),(true,885,886),(true,887,23),(true,219,230),(true,888,889),(true,890,88),
(true,891,215),(true,225,205),(true,892,893),(true,111,226),(true,894,895),(false,884,896),(true,872,897),(true,87,119),(true,899,7),(true,252,66),(true,900,901),(true,224,212),
(true,903,99),(true,902,904),(true,60,250),(true,188,906),(true,905,907),(true,908,593),(true,154,12),(true,27,89),(true,910,911),(true,912,186),(true,913,582),(true,826,162),
(true,914,915),(true,20,175),(true,916,917),(true,91,171),(true,208,919),(true,918,920),(false,909,921),(true,898,922),(true,449,628),(true,924,917),(true,806,130),(true,925,926),
(true,927,105),(true,928,18),(true,929,860),(true,161,228),(true,930,931),(true,227,360),(true,61,144),(true,934,103),(true,933,935),(true,95,162),(true,45,937),(true,148,938),
(true,936,939),(true,81,184),(true,940,941),(true,942,482),(true,943,600),(false,932,944),(true,923,945),(true,210,233),(true,96,205),(true,948,99),(true,507,563),(true,949,950),
(true,951,45),(true,947,952),(true,244,452),(true,122,196),(true,954,955),(true,953,956),(true,95,254),(true,36,127),(true,97,246),(true,960,141),(true,21,245),(true,24,144),
(true,160,218),(true,963,964),(true,962,965),(true,147,20),(true,966,967),(true,961,968),(true,959,969),(true,970,80),(true,958,971),(false,957,972),(true,946,973),(true,77,145),
(true,161,975),(true,172,976),(true,471,133),(true,977,978),(true,243,794),(true,119,217),(true,10,101),(true,981,982),(true,117,983),(true,984,122),(true,980,985),(true,979,986),
(true,100,255),(true,30,988),(true,90,184),(true,565,812),(true,22,200),(true,991,992),(true,825,993),(true,189,557),(true,994,995),(true,990,996),(true,989,997),(false,987,998),
(true,974,999),(true,23,54),(true,103,161),(true,859,614),(true,1003,40),(true,1002,1004),(true,106,1005),(true,1006,83),(true,104,138),(true,796,1008),(true,1007,1009),(true,1001,1010),
(true,141,212),(true,230,124),(true,1012,1013),(true,80,171),(true,1014,1015),(true,1016,128),(true,191,351),(true,1018,39),(true,61,1019),(true,1017,1020),(true,768,1021),(true,1022,721),
(false,1011,1023),(true,1000,1024),(true,92,212),(true,246,1026),(true,1027,42),(true,1028,78),(true,1029,90),(true,1030,336),(true,1031,980),(true,382,69),(true,98,181),(true,1033,1034),
(true,1032,1035),(true,39,158),(true,404,119),(true,1037,1038),(true,388,226),(true,452,1040),(true,1039,1041),(true,1042,646),(true,992,1043),(false,1036,1044),(true,1025,1045),(true,46,156),
(true,1047,200),(true,1,242),(true,402,1049),(true,1048,1050),(true,901,116),(true,12,1052),(true,1051,1053),(true,146,184),(true,1055,473),(true,1054,1056),(true,1012,770),(true,36,239),
(true,1058,1059),(true,124,240),(true,78,1061),(true,1060,1062),(true,82,176),(true,1063,1064),(true,1065,199),(true,1066,570),(true,1067,221),(false,1057,1068),(true,1046,1069),(true,125,211),
(true,1071,97),(true,1072,78),(true,1073,243),(true,660,774),(true,1075,303),(true,6,1076),(true,955,1077),(true,1078,835),(true,1074,1079),(true,88,178),(true,205,1081),(true,821,47),
(true,1082,1083),(true,941,1084),(true,739,611),(true,190,1086),(true,1085,1087),(true,55,351),(true,1088,1089),(false,1080,1090),(true,1070,1091),(true,835,454),(true,776,1093),(true,213,123),
(true,134,1095),(true,1096,21),(true,1094,1097),(true,1098,54),(true,557,176),(true,1099,1100),(true,91,227),(true,989,137),(true,66,165),(true,1103,1104),(true,1102,1105),(true,1106,369),
(true,1107,548),(true,1108,965),(false,1101,1109),(true,1092,1110),(true,11,145),(true,1112,729),(true,28,113),(true,1114,225),(true,1115,540),(true,1116,351),(true,1117,964),(true,1113,1118),
(true,14,48),(true,201,1120),(true,1119,1121),(true,1037,194),(true,1123,5),(true,86,58),(true,1125,223),(true,34,1126),(true,1124,1127),(true,316,895),(true,1128,1129),(true,1130,1048),
(false,1122,1131),(true,1111,1132),(true,68,245),(true,1059,825),(true,232,130),(true,1135,1136),(true,26,173),(true,1138,229),(true,1137,1139),(true,1140,27),(true,1141,9),(true,1134,1142),
(true,135,89),(true,1,1144),(true,1143,1145),(true,472,200),(true,920,1147),(true,2,181),(true,1148,1149),(true,1150,121),(true,15,1151),(true,1152,1013),(true,111,164),(true,1071,1154),
(true,1153,1155),(false,1146,1156),(true,1133,1157),(true,82,787),(true,1033,1159),(true,220,659),(true,1160,1161),(true,66,1162),(true,211,186),(true,460,1164),(true,1163,1165),(true,85,110),
(true,411,1167),(true,1168,157),(true,1169,101),(true,1170,216),(true,234,1171),(true,1172,882),(true,554,1173),(false,1166,1174),(true,1158,1175),(true,960,1124),(true,198,218),(true,1177,1178),
(true,1179,422),(true,96,2),(true,196,1181),(true,1182,794),(true,1180,1183),(true,1184,56),(true,759,222),(true,214,1186),(true,1187,17),(true,163,1188),(true,1189,1),(true,1190,101),
(true,105,192),(true,1192,290),(true,1191,1193),(true,444,1194),(false,1185,1195),(true,1176,1196),(true,93,652),(true,1198,46),(true,219,1199),(true,24,1200),(true,282,114),(true,1064,1202),
(true,1201,1203),(true,131,1204),(true,977,1205),(true,8,201),(true,273,1207),(true,409,1208),(true,322,1209),(true,110,224),(true,216,42),(true,1211,1212),(true,683,1213),(true,1210,1214),
(true,13,97),(true,755,1216),(true,1217,537),(false,1215,1218),(true,1219,206),(true,48,55),(true,1221,233),(true,1220,1222),(true,65,183),(true,357,1224),(true,549,1225),(true,59,1226),
(true,1227,243),(true,1223,1228),(true,84,1229),(false,1206,1230),(true,1197,1231),(true,452,797),(true,1233,113),(true,155,85),(true,1235,738),(true,1234,1236),(true,86,181),(true,1237,1238),
(true,473,1239),(true,186,121),(true,147,74),(true,1241,1242),(true,1243,1145),(true,799,1244),(true,67,228),(true,1246,206),(true,141,1247),(true,1245,1248),(true,839,1249),(false,1240,1250),
(true,1232,1251),(true,29,1015),(true,114,229),(true,1253,1254),(true,249,1255),(true,235,39),(true,205,1257),(true,1256,1258),(true,1259,1049),(true,1260,96),(true,1224,1261),(true,1262,516),
(true,743,1013),(true,1264,136),(true,1265,931),(true,1266,108),(true,1267,35),(true,1268,645),(true,1269,915),(true,1270,1220),(false,1263,1271),(true,1252,1272),(true,35,210),(true,14,208),
(true,1275,192),(true,66,1276),(true,677,1008),(true,1277,1278),(true,62,1279),(true,1274,1280),(true,1281,1258),(true,1282,1238),(true,216,97),(true,141,1284),(true,185,1285),(true,1286,167),
(true,1287,813),(true,280,1288),(true,17,255),(true,1290,705),(true,1289,1291),(false,1283,1292),(true,1273,1293),(true,727,61),(true,1295,1167),(true,120,149),(true,1297,50),(true,1296,1298),
(true,1299,191),(true,1300,548),(true,1301,618),(true,1302,1059),(true,102,199),(true,216,245),(true,1305,763),(true,1304,1306),(true,851,1307),(true,46,33),(true,8,1309),(true,1310,148),
(true,1308,1311),(true,1312,671),(false,1303,1313),(true,1294,1314),(true,190,97),(true,40,1316),(true,253,52),(true,1317,1318),(true,23,1319),(true,140,203),(true,1320,1321),(true,189,1322),
(true,94,1323),(true,59,159),(true,1325,103),(true,904,1326),(true,1324,1327),(true,149,226),(true,1329,564),(true,31,1330),(true,1331,1089),(true,1178,1332),(true,880,8),(true,1334,117),
(true,1333,1335),(false,1328,1336),(true,1315,1337),(true,10,241),(true,1339,1218),(true,1340,220),(true,1341,1113),(true,1342,665),(true,174,203),(true,1344,163),(true,87,155),(true,1346,40),
(true,1345,1347),(true,1348,94),(true,1349,29),(true,1350,1254),(true,115,143),(true,1351,1352),(true,1055,1353),(true,1354,1221),(false,1343,1355),(true,1338,1356),(true,716,852),(true,1358,253),
(true,1359,111),(true,1360,1096),(true,1361,142),(true,1362,984),(true,144,393),(true,1364,156),(true,83,81),(true,1365,1366),(true,1367,947),(true,1368,1145),(true,1369,975),(true,56,165),
(true,1371,95),(true,1370,1372),(false,1363,1373),(true,1357,1374),(true,71,253),(true,1376,795),(true,1377,125),(true,1378,27),(true,1379,147),(true,1380,149),(true,1381,711),(true,1382,737),
(true,1383,1274),(true,1027,112),(true,4,46),(true,1386,251),(true,1385,1387),(true,1388,168),(true,1389,1346),(true,1390,419),(true,1391,561),(true,1392,32),(false,1384,1393),(true,1375,1394),
(true,786,1376),(true,1396,1305),(true,1397,1062),(true,1398,169),(true,241,1399),(true,3,1400),(true,1401,117),(true,1402,975),(true,60,1403),(true,139,21),(true,1216,1405),(true,1364,1406),
(true,180,1407),(true,1408,107),(true,1409,1155),(true,1410,173),(true,1411,1207),(false,1404,1412),(true,1395,1413),(true,51,162),(true,667,409),(true,1290,1416),(true,1417,156),(true,1418,84),
(true,1419,170),(true,1386,1420),(true,1339,149),(true,1421,1422),(true,1415,1423),(true,93,208),(true,126,1248),(true,1426,767),(true,1427,306),(true,1425,1428),(true,1429,1125),(true,82,175),
(true,1430,1431),(false,1424,1432),(true,1414,1433),(true,341,1207),(true,1435,1182),(true,68,1436),(true,118,233),(true,222,1438),(true,827,1439),(true,1437,1440),(true,1441,637),(true,62,217),
(true,377,145),(true,1444,3),(true,1445,93),(true,50,131),(true,167,106),(true,303,1448),(true,1447,1449),(true,227,1450),(true,1446,1451),(true,1443,1452),(true,35,214),(true,1453,1454),
(false,1442,1455),(true,1434,1456),(true,382,217),(true,1458,285),(true,1459,1001),(true,1460,8),(true,121,436),(true,165,1462),(true,47,1463),(true,1461,1464),(true,1465,203),(true,1466,234),
(true,150,168),(true,1468,331),(true,703,1469),(true,1082,721),(true,1470,1471),(true,1472,1246),(true,42,200),(true,1473,1474),(true,1475,117),(false,1467,1476),(true,1457,1477),(true,209,160),
(true,198,1479),(true,579,334),(true,239,1481),(true,1482,91),(true,495,243),(true,1483,1484),(true,482,1485),(true,1480,1486),(true,1468,496),(true,1488,566),(true,1489,600),(true,1490,644),
(true,1491,517),(true,537,1492),(true,1493,1447),(false,1487,1494),(true,1478,1495),(true,150,196),(true,1216,1497),(true,1464,1498),(true,52,484),(true,214,223),(true,1501,89),(true,1500,1502),
(true,1503,142),(true,1499,1504),(true,1264,1304),(true,1506,934),(true,1507,416),(true,1508,954),(true,58,178),(true,41,1510),(true,1509,1511),(false,1505,1512),(true,1496,1513),(true,604,1422),
(true,1515,79),(true,72,132),(true,1516,1517),(true,1518,427),(true,1519,568),(true,1520,99),(true,1521,649),(true,362,114),(true,169,1523),(true,115,123),(true,1525,226),(true,199,1526),
(true,1527,1081),(true,1528,1138),(true,1529,507),(true,1530,748),(true,1524,1531),(false,1522,1532),(true,1514,1533),(true,852,69),(true,1535,967),(true,1536,88),(true,1537,126),(true,1538,21),
(true,1539,1235),(true,242,179),(true,1540,1541),(true,1542,1321),(true,1543,1454),(true,477,1073),(true,1545,100),(true,150,217),(true,1546,1547),(true,367,1548),(true,1549,418),(true,1550,1100),
(false,1544,1551),(true,1534,1552),(true,141,1215),(true,3,298),(true,478,1510),(true,981,1556),(true,159,124),(true,162,1558),(true,1557,1559),(true,172,1560),(true,250,1561),(true,47,1562),
(true,1555,1563),(false,1554,1564),(true,1553,1565),(true,933,1555),(true,1567,1335),(true,1317,1568),(true,225,1569),(true,660,1570),(true,83,105),(true,101,228),(true,1572,1573),(true,1574,829),
(true,1575,399),(true,1576,866),(true,1577,1443),(true,1578,534),(false,1571,1579),(true,1566,1580),(true,1253,487),(true,20,1582),(true,1583,822),(true,71,1584),(true,1310,1585),(true,1586,238),
(true,233,172),(true,1587,1588),(true,30,90),(true,147,1590),(true,797,1591),(true,778,1592),(true,1593,143),(true,1594,651),(true,496,1595),(true,1596,204),(false,1589,1597),(true,1581,1598),
(true,450,315),(true,1600,37),(true,1601,562),(true,1602,708),(true,1603,123),(true,50,147),(true,180,1605),(true,1604,1606),(true,1607,876),(true,1582,632),(true,1609,15),(true,122,63),
(true,1610,1611),(true,1612,272),(true,1613,1510),(true,687,1614),(false,1608,1615),(true,1599,1616),(true,1284,1444),(true,1618,1352),(true,422,1619),(true,938,1620),(true,826,1621),(true,1622,361),
(true,159,261),(true,1159,1624),(true,742,1625),(true,150,1626),(true,213,1627),(true,889,1628),(true,1629,313),(false,1623,1630),(true,1617,1631),(true,959,10),(true,1633,49),(true,1634,168),
(true,1635,1425),(true,1636,269),(true,1637,724),(true,1638,498),(true,750,215),(true,1640,237),(true,1641,150),(true,1642,958),(true,1511,171),(true,1643,1644),(true,1645,1573),(true,1646,79),
(true,1647,990),(false,1639,1648),(true,1632,1649),(true,867,183),(true,1651,839),(true,1652,919),(true,1653,1020),(true,1654,275),(true,1655,380),(true,780,1371),(true,1657,861),(true,1658,15),
(true,1659,847),(true,1660,1524),(false,1656,1661),(true,1650,1662),(true,154,90),(true,1664,101),(true,1665,816),(true,1666,1134),(true,1667,1372),(true,1668,1480),(true,1669,500),(true,188,99),
(true,1671,1547),(true,1672,1034),(true,1673,305),(true,1674,1039),(true,1675,1018),(false,1670,1676),(true,1663,1677),(true,522,0),(true,1679,242),(true,1680,94),(true,1681,1104),(true,1682,388),
(true,1683,1198),(true,1684,1606),(true,122,152),(true,1686,295),(true,1687,926),(true,1688,1213),(true,1689,597),(true,1690,506),(false,1685,1691),(true,1678,1692),(true,151,24),(true,1517,1694),
(true,1326,1572),(true,1696,694),(true,1697,183),(true,1695,1698),(true,1431,1699),(true,1700,232),(true,659,173),(true,1702,229),(true,1703,291),(true,1704,172),(true,1705,324),(true,1706,1149),
(true,1707,899),(true,194,1708),(false,1701,1709),(true,1693,1710),(true,617,1192),(true,1712,95),(true,1713,122),(true,1714,784),(true,1715,109),(true,1716,1484),(true,1717,995),(true,164,236),
(true,1719,962),(true,1720,885),(true,1721,129),(true,1722,618),(true,1121,1723),(true,1724,907),(false,1718,1725),(true,1711,1726)]

def witness : Circuit := ⟨codes.map asGate, 1727⟩

theorem mono : Monotone2 witness := by
  intro g hg
  obtain ⟨⟨o,a,b⟩,_,rfl⟩ := List.mem_map.mp (show g ∈ codes.map asGate from hg)
  cases o <;> simp [asGate]

theorem hrows : ∀ r ∈ tab, r < 2 ^ 128 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hg : aonB witness = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hcol : ((tcols 14 11 witness 128 128).1.rd 11 witness.output == tcol 128 tab) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hsz : 128 + 128 + witness.gates.length ≤ 2 ^ 11 := by decide +kernel

theorem rep : Represents (fun (u : Fin 128) (v : Fin 128) => (tab.getD u.val 0).testBit v.val) witness :=
  represents_of_tcols (n := 128) (m := 128) (N := 14) (D := 11) (by norm_num) witness tab hrows hg hsz hcol
end PEqualNP.Outside.L_meta_114360

open PEqualNP.Outside.L_meta_114360 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_114360 : (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 128 => (([0x0650c16f3fa4242a5a95d09c81a28695, 0x20c9e05026fb41fc80230c7648146d40, 0x0230e178464025a11ec4a3d880c385bc, 0x1ee01731633b061b5299ea78a3a3be12, 0x26850870804560132e828869106d6009, 0x1b1ac0034653a6c90c30204934020620, 0x164028a4101f2e3375271218b9204501, 0x0048080a008905300441881c86403489, 0x2623f89917533b28fe56b7f686ea940c, 0x2c400060021901020021085800209600, 0xc10026340097dd81a326ea68ba47ac82, 0x5c2053a6981f2b2d5d0df8997a0ec96f, 0xb5fbac173e1a96ddb247aa5b6c86269d, 0xe777f8e41b8b2aa005f55a4eb8078829, 0x99a8000c890e0585230048d8f0822007, 0x1070a13b2c1d075cf8b368d9600e80b5, 0x9246adc828a500658116a4ee92bdbc94, 0x90402910148d665d26e2c010c8842411, 0xcb4966df39baf83b5f8879843b192fbd, 0x0a08084e2aa56021402e5da228060c68, 0x1410c21b0e1d341193536ccd0c5b8090, 0xf13b4288070d2811ea012a2902c32a20, 0x12de405e2ebe232a5871190a60268930, 0x1538205ca51125c1a20c094170796789, 0x021a422120b7e41c82b13000000282c0, 0xb19020402036d41842200a5823ac0c00, 0x7113f4438f4f0715842b297c3fe09c38, 0x3f79244b009b0d793e2a69503b0026cc, 0x974c7035bb3a032e726300ba55262707, 0xabef655696cdfe7a9a37bf66fd5acd0d, 0x4e0bc6473eb1ac804a137963120ebee0, 0xaa40004718b02810646041008b001001, 0x62402440940600fc12200048c0ae000f, 0x0040c001150710fc9a42244847ae9306, 0x180041520c580ea80e32c7e13c420408, 0xaf54ce206b1a233402df1dfe9f462d02, 0xf374e25c25dd2198cd641b7178d74790, 0x0810000824014c304004480881008008, 0x00a24119276d0cb05a45a2b8c91389c9, 0xce6841535d5a66e3466aaabf2e6e2d28, 0x7f1650571e5302eb960c0be428232441, 0x89d54250b2d9c01094787b6034486081, 0x4545d414060149216016f064f9082000, 0x6bfae259249e6a6de3055879f5ff380a, 0x06484204a48b400818e012091008c108, 0x716a08d01ea2004090618023e1db280d, 0x280d825224975389a0c3a44b26aeb100, 0x00baf85b2d2d23b1d9b61ff4785f2cb9, 0x190e080c988803072201104ad202a089, 0x4841201000934410032409003b400820, 0x1b28e64971b242f94c0f6a497311074c, 0x4000081a988740a1322a8088a28220cf, 0x11544444063100f8cc3422683f290400, 0xcf012c4c16998cf0c006636b8f08b684, 0x910421d804542104810c892130c52605, 0x3a9e405f38ba2b1a6e511052d0429d98, 0xba9063884676200594a4d82971c14264, 0x97aff5890747af7d1d5dd93fbb8f9ebe, 0x8beb7103a56b96b5081ba7273d6a740b, 0x131000240c130244002130623522800a, 0x1128201a2e0962073ed0a81c04092c83, 0x6ced7912b3ca0fb1db77fbbfee595d2f, 0x9018060a490823124e99009800412499, 0x5430818b3507008c5a17c09f008a8487, 0xfd2ed185b67b0f747c468b7bdfca9799, 0x0aa418513be24a29104bf86e390ab54c, 0xb119e4013b33d4f10663a89d3700aec4, 0xa0934441267008086222447698a01000, 0x20000048024901009820089061420008, 0xb512e5868b2f05340645ac1f75ea440d, 0x2250d8140cff2e21063373c13d4284c8, 0x8b50e82c80ba9b3403137558ff0dacc3, 0x7318bc7d0a5f0fa4b9377bff3d0680ab, 0xc8a081209180200b1ee0684ca003848d, 0x73fb4cc92cf3084ae66bec7dafffbcc9, 0xd27ac00b9c038561d87900a9a6a09359, 0x3a12c40b0500c699481e682520428608, 0xa18b220922af571933d324d4b4dbc8fb, 0x31bcf05c0e796f31673c63df7f4f7f8a, 0xc11004059009808190ae2b20ac400029, 0xd430cad31c9f7239dc7b7cc7340a8541, 0x36fd6c30123f6d3b64ffd856a06666cc, 0xb55ea62021fe479e2ba3341e30a68407, 0x3890206a02330104c03838402002f251, 0x08108a100a154221200390621003b28a, 0x4025a0b23b1a4b845e63381a465b29a0, 0x880280122d20428016400c9f382a2090, 0xa80f29483e17660346e6dd6fbeaf0e38, 0x363f2ceb8e7c2f715b8148f88966829d, 0x3e92665b6e7befb95f3f4e59bb03ce48, 0x8908c2040219812090207b0275460020, 0x3db4c3a3287c092d1307fff83cc48ccc, 0x3309cecc48a60b7504096069c76c248a, 0xc14a6617fbaad73c018d0c1e75601605, 0x18964015150902624200000061220a04, 0xb5b07ad01a2fa25090608312e740404e, 0x6669785cc6cf60218d251bbf385b6d28, 0xb2b76af45ff72af9d56e4668a86fd421, 0xb7f4c0e46862217b47412239d7e40420, 0xd0700404040300c08444aa252c292400, 0x008c40000260080002093102080e90e0, 0x9150028a160f855cf7300360f5470192, 0x8ac1c004d0d725b1a7606168cbe2d027, 0x92724875141b84448078ba233422220d, 0x9338204809920401a20a28d8210022c1, 0x1cf4102b25720b5d5138789c6a1f3012, 0x4372a640c6150270806928413fabb495, 0x20230080810422020e81020001230011, 0x3aa58c342136689bde8f6a0c2b8ba48f, 0x04201000000002001000001002000002, 0x676ccaa2bb0e2ce157b5786fd85f918b, 0x7b33e7b6950c27b432a6a371f5c3069f, 0x6530304b2e0422075e8a607c2e6d800b, 0x05100017aa0d4925162b25b1744c6cc9, 0xc8ff2258b4d7423ad6a1082731ef6fb0, 0xd86f44d09e360e425a71602987668930, 0x0147840026124c8042736860128a2809, 0xa20906112e9e0f08f73b6470f1571c8a, 0x01d4000802452828083928f03c0a1008, 0x8068130329370f6367e889e5b4e724da, 0x22b0804f2da02089424b787a58d38198, 0x0478e17a804125a1012727c51859549d, 0xc4643002041127007b142071b2096003, 0xff5237388717661a53c5c86db9a3d69b, 0x77b7d931b1682310d1b22873704f6ca6, 0x2af7a1a081d62a10d1af2b402b2a50f4, 0xb092f41b0f68061ddfbb2dbe74738c3a, 0x61fb729203a72c30c9052a442a425861] : List ℕ).getD u.val 0).testBit v.val) 1472) := by
  exact ⟨witness, mono, by decide +kernel, rep⟩
