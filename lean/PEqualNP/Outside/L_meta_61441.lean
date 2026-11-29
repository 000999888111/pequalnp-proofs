import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61441_aux

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private lemma fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide

private lemma fin3_one_ne_zero : (1 : Fin 3) ≠ 0 := by decide

private lemma fin3_zero_ne_one : (0 : Fin 3) ≠ 1 := by decide

private lemma fin3_two_ne_zero : (2 : Fin 3) ≠ 0 := by decide

private lemma fin37_33_ne_34 : (33 : Fin 37) ≠ 34 := by decide

private lemma fin37_35_ne_36 : (35 : Fin 37) ≠ 36 := by decide

private lemma fin2_cases (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) (b : Fin 2) : P b := by
  fin_cases b
  · exact h0
  · exact h1

private lemma fin3_cases (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (c : Fin 3) : P c := by
  fin_cases c
  · exact h0
  · exact h1
  · exact h2

private lemma fin3_eq_one_of_ne (c : Fin 3) (h0 : c ≠ 0) (h2 : c ≠ 2) : c = 1 := by
  revert h0 h2
  fin_cases c <;> decide

private lemma fin3_eq_of_iff (a b : Fin 3) (h0 : a = 0 ↔ b = 0) (h1 : a = 1 ↔ b = 1) : a = b := by
  revert h0 h1
  fin_cases a <;> fin_cases b <;> decide

private def bCol : Bool → Fin 3
  | false => 0
  | true => 1

private def shift1Val (w : Fin 3) : Fin 3 :=
  match w with
  | 0 => 1
  | 1 => 2
  | 2 => 0

private def shift2Val (w : Fin 3) : Fin 3 :=
  match w with
  | 0 => 2
  | 1 => 0
  | 2 => 1

private def fillIsZero (w : Fin 3) : Fin 2 → Fin 3 :=
  match w with
  | 0 => ![2, 1]
  | 1 => ![2, 0]
  | 2 => ![1, 0]

private def fillNotOne (w : Fin 3) : Fin 2 → Fin 3 :=
  match w with
  | 0 => ![2, 1]
  | 1 => ![2, 0]
  | 2 => ![0, 1]

private def fillAnd (a b : Bool) : Fin 4 → Fin 3 :=
  match a, b with
  | false, false => ![1, 2, 2, 0]
  | false, true => ![1, 2, 2, 0]
  | true, false => ![2, 1, 0, 0]
  | true, true => ![2, 0, 0, 1]

private def fillShift1 (w : Fin 3) : Fin 6 → Fin 3 :=
  match w with
  | 0 => ![2, 1, 0, 0, 2, 1]
  | 1 => ![1, 0, 2, 1, 0, 2]
  | 2 => ![1, 0, 2, 1, 1, 0]

private lemma isZero_spec : ∀ (w c0 c1 : Fin 3),
    ((0 : Fin 3) ≠ c0 ∧ w ≠ c0 ∧ (2 : Fin 3) ≠ c1 ∧ w ≠ c1 ∧ c0 ≠ c1) ↔
      (c0 = fillIsZero w 0 ∧ c1 = fillIsZero w 1) := by
  decide

private lemma isZero_out : ∀ w : Fin 3, fillIsZero w 1 = bCol (decide (w = 0)) := by
  decide

private lemma notOne_spec : ∀ (w c0 c1 : Fin 3),
    ((1 : Fin 3) ≠ c0 ∧ w ≠ c0 ∧ (2 : Fin 3) ≠ c1 ∧ w ≠ c1 ∧ c0 ≠ c1) ↔
      (c0 = fillNotOne w 0 ∧ c1 = fillNotOne w 1) := by
  decide

private lemma notOne_out : ∀ w : Fin 3, fillNotOne w 1 = bCol (decide (w ≠ 1)) := by
  decide

private lemma not_spec : ∀ (b : Bool) (c : Fin 3),
    (bCol b ≠ c ∧ (2 : Fin 3) ≠ c) ↔ c = bCol (!b) := by
  decide

private lemma and_spec : ∀ (a b : Bool) (c0 c1 c2 c3 : Fin 3),
    ((0 : Fin 3) ≠ c0 ∧ bCol a ≠ c0 ∧ bCol b ≠ c1 ∧ c0 ≠ c1 ∧
      (1 : Fin 3) ≠ c2 ∧ bCol a ≠ c2 ∧ c0 ≠ c2 ∧
      (2 : Fin 3) ≠ c3 ∧ c0 ≠ c3 ∧ c1 ≠ c3) ↔
      (c0 = fillAnd a b 0 ∧ c1 = fillAnd a b 1 ∧ c2 = fillAnd a b 2 ∧ c3 = fillAnd a b 3) := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

private lemma and_out : ∀ (a b : Bool), fillAnd a b 3 = bCol (a && b) := by
  decide

private lemma shift1_spec : ∀ (w c0 c1 c2 c3 c4 c5 : Fin 3),
    ((0 : Fin 3) ≠ c0 ∧ (2 : Fin 3) ≠ c1 ∧ w ≠ c1 ∧ c0 ≠ c1 ∧
      (1 : Fin 3) ≠ c2 ∧ c0 ≠ c2 ∧ c1 ≠ c2 ∧
      (2 : Fin 3) ≠ c3 ∧ c1 ≠ c3 ∧
      w ≠ c4 ∧ c2 ≠ c4 ∧
      w ≠ c5 ∧ c0 ≠ c5 ∧ c3 ≠ c5 ∧ c4 ≠ c5) ↔
      (c0 = fillShift1 w 0 ∧ c1 = fillShift1 w 1 ∧ c2 = fillShift1 w 2 ∧
        c3 = fillShift1 w 3 ∧ c4 = fillShift1 w 4 ∧ c5 = fillShift1 w 5) := by
  intro w c0 c1
  fin_cases w <;> fin_cases c0 <;> fin_cases c1 <;> decide

private lemma shift1_out : ∀ w : Fin 3, fillShift1 w 5 = shift1Val w := by
  decide

private lemma sh2_spec : ∀ (w c : Fin 3), (w ≠ c ∧ shift1Val w ≠ c) ↔ c = shift2Val w := by
  decide

private lemma sh1_copy_spec : ∀ (w c : Fin 3), (w ≠ c ∧ shift2Val w ≠ c) ↔ c = shift1Val w := by
  decide

private lemma force_zero_spec : ∀ b : Bool, bCol b ≠ (1 : Fin 3) ↔ b = false := by
  decide

private lemma force_one_spec : ∀ b : Bool, bCol b ≠ (0 : Fin 3) ↔ b = true := by
  decide

private lemma recover_from_shifts : ∀ (w c : Fin 3),
    (shift1Val w ≠ c ∧ shift2Val w ≠ c) ↔ c = w := by
  decide

private lemma shift1Val_ne_self : ∀ c : Fin 3, shift1Val c ≠ c := by
  decide

private def notGad {V : Type*} (p2 inp out u v : V) : Prop :=
  (u = inp ∧ v = out) ∨ (u = p2 ∧ v = out)

private def isZeroGad {V : Type*} (p0 p2 w z0 z1 u v : V) : Prop :=
  (u = p0 ∧ v = z0) ∨ (u = w ∧ v = z0) ∨ (u = p2 ∧ v = z1) ∨ (u = w ∧ v = z1) ∨ (u = z0 ∧ v = z1)

private def notOneGad {V : Type*} (p1 p2 w z0 z1 u v : V) : Prop :=
  (u = p1 ∧ v = z0) ∨ (u = w ∧ v = z0) ∨ (u = p2 ∧ v = z1) ∨ (u = w ∧ v = z1) ∨ (u = z0 ∧ v = z1)

private def andGad {V : Type*} (p0 p1 p2 ia ib v0 v1 v2 v3 u v : V) : Prop :=
  (u = p0 ∧ v = v0) ∨ (u = ia ∧ v = v0) ∨ (u = ib ∧ v = v1) ∨ (u = v0 ∧ v = v1) ∨
  (u = p1 ∧ v = v2) ∨ (u = ia ∧ v = v2) ∨ (u = v0 ∧ v = v2) ∨
  (u = p2 ∧ v = v3) ∨ (u = v0 ∧ v = v3) ∨ (u = v1 ∧ v = v3)

private def shift1Gad {V : Type*} (p0 p1 p2 w s0 s1 s2 s3 s4 s5 u v : V) : Prop :=
  (u = p0 ∧ v = s0) ∨ (u = p2 ∧ v = s1) ∨ (u = w ∧ v = s1) ∨ (u = s0 ∧ v = s1) ∨
  (u = p1 ∧ v = s2) ∨ (u = s0 ∧ v = s2) ∨ (u = s1 ∧ v = s2) ∨
  (u = p2 ∧ v = s3) ∨ (u = s1 ∧ v = s3) ∨
  (u = w ∧ v = s4) ∨ (u = s2 ∧ v = s4) ∨
  (u = w ∧ v = s5) ∨ (u = s0 ∧ v = s5) ∨ (u = s3 ∧ v = s5) ∨ (u = s4 ∧ v = s5)

private def tri2Gad {V : Type*} (a b out u v : V) : Prop :=
  (u = a ∧ v = out) ∨ (u = b ∧ v = out)

private lemma forall_notGad {V : Type*} (x : V → Fin 3) (p2 inp out : V) :
    (∀ u v, notGad p2 inp out u v → x u ≠ x v) ↔ (x inp ≠ x out ∧ x p2 ≠ x out) := by
  unfold notGad
  aesop

private lemma forall_tri2Gad {V : Type*} (x : V → Fin 3) (a b out : V) :
    (∀ u v, tri2Gad a b out u v → x u ≠ x v) ↔ (x a ≠ x out ∧ x b ≠ x out) := by
  unfold tri2Gad
  aesop

private lemma forall_isZeroGad {V : Type*} (x : V → Fin 3) (p0 p2 w z0 z1 : V) :
    (∀ u v, isZeroGad p0 p2 w z0 z1 u v → x u ≠ x v) ↔
      (x p0 ≠ x z0 ∧ x w ≠ x z0 ∧ x p2 ≠ x z1 ∧ x w ≠ x z1 ∧ x z0 ≠ x z1) := by
  unfold isZeroGad
  aesop

private lemma forall_notOneGad {V : Type*} (x : V → Fin 3) (p1 p2 w z0 z1 : V) :
    (∀ u v, notOneGad p1 p2 w z0 z1 u v → x u ≠ x v) ↔
      (x p1 ≠ x z0 ∧ x w ≠ x z0 ∧ x p2 ≠ x z1 ∧ x w ≠ x z1 ∧ x z0 ≠ x z1) := by
  unfold notOneGad
  aesop

private lemma forall_andGad {V : Type*} (x : V → Fin 3) (p0 p1 p2 ia ib v0 v1 v2 v3 : V) :
    (∀ u v, andGad p0 p1 p2 ia ib v0 v1 v2 v3 u v → x u ≠ x v) ↔
      (x p0 ≠ x v0 ∧ x ia ≠ x v0 ∧ x ib ≠ x v1 ∧ x v0 ≠ x v1 ∧
        x p1 ≠ x v2 ∧ x ia ≠ x v2 ∧ x v0 ≠ x v2 ∧
        x p2 ≠ x v3 ∧ x v0 ≠ x v3 ∧ x v1 ≠ x v3) := by
  unfold andGad
  aesop

private lemma forall_shift1Gad {V : Type*} (x : V → Fin 3) (p0 p1 p2 w s0 s1 s2 s3 s4 s5 : V) :
    (∀ u v, shift1Gad p0 p1 p2 w s0 s1 s2 s3 s4 s5 u v → x u ≠ x v) ↔
      (x p0 ≠ x s0 ∧ x p2 ≠ x s1 ∧ x w ≠ x s1 ∧ x s0 ≠ x s1 ∧
        x p1 ≠ x s2 ∧ x s0 ≠ x s2 ∧ x s1 ≠ x s2 ∧
        x p2 ≠ x s3 ∧ x s1 ≠ x s3 ∧
        x w ≠ x s4 ∧ x s2 ≠ x s4 ∧
        x w ≠ x s5 ∧ x s0 ≠ x s5 ∧ x s3 ≠ x s5 ∧ x s4 ≠ x s5) := by
  unfold shift1Gad
  aesop

private def coreK (q t : ℕ) : ℕ := 3 + 37 * q * t

private lemma coreK_le (q t : ℕ) : coreK q t ≤ 40 * (q * t + 1) := by
  unfold coreK
  nlinarith

private lemma zero_lt_of_three_le {q : ℕ} (hq : 3 ≤ q) : 0 < q := by
  omega

private def bOff (q : ℕ) {t : ℕ} (a : Fin t) (i : Fin q) : ℕ :=
  3 + 37 * (a.val * q + i.val)

private lemma bOff_lt {q t : ℕ} (a : Fin t) (i : Fin q) (r : ℕ) (hr : r < 37) :
    bOff q a i + r < coreK q t := by
  unfold bOff coreK
  have ha := a.isLt
  have hi := i.isLt
  have h1 : a.val * q + i.val + 1 ≤ t * q := by
    calc a.val * q + i.val + 1 ≤ a.val * q + q := by omega
      _ = (a.val + 1) * q := by ring
      _ ≤ t * q := Nat.mul_le_mul_right q ha
  have h2 : 37 * (a.val * q + i.val) + r < 37 * (t * q) := by
    calc 37 * (a.val * q + i.val) + r < 37 * (a.val * q + i.val) + 37 := by omega
      _ = 37 * (a.val * q + i.val + 1) := by ring
      _ ≤ 37 * (t * q) := Nat.mul_le_mul_left 37 h1
  have h3 : 37 * (t * q) = 37 * q * t := by ring
  omega

private def palNode (q t : ℕ) (c : Fin 3) : Fin (coreK q t) :=
  ⟨c.val, by unfold coreK; omega⟩

private def bNode {q t : ℕ} (a : Fin t) (i : Fin q) (r : Fin 37) : Fin (coreK q t) :=
  ⟨bOff q a i + r.val, bOff_lt a i r.val r.isLt⟩

private lemma bNode_inj {q t : ℕ} {a1 a2 : Fin t} {i1 i2 : Fin q} {r1 r2 : Fin 37}
    (h : bNode a1 i1 r1 = bNode a2 i2 r2) : a1 = a2 ∧ i1 = i2 ∧ r1 = r2 := by
  have hv : bOff q a1 i1 + r1.val = bOff q a2 i2 + r2.val := congrArg Fin.val h
  unfold bOff at hv
  have hr1 := r1.isLt
  have hr2 := r2.isLt
  have hq_pos : 0 < q := Nat.zero_lt_of_lt i1.isLt
  have hm : a1.val * q + i1.val = a2.val * q + i2.val := by omega
  have hr : r1.val = r2.val := by omega
  have hi1 := i1.isLt
  have hi2 := i2.isLt
  have ha : a1.val = a2.val := by
    have hdiv1 : (a1.val * q + i1.val) / q = a1.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt hi1, zero_add]
    have hdiv2 : (a2.val * q + i2.val) / q = a2.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt hi2, zero_add]
    calc a1.val = (a1.val * q + i1.val) / q := hdiv1.symm
      _ = (a2.val * q + i2.val) / q := by rw [hm]
      _ = a2.val := hdiv2
  have hi : i1.val = i2.val := by
    rw [ha] at hm
    omega
  exact ⟨Fin.ext ha, Fin.ext hi, Fin.ext hr⟩

private lemma palNode_ne_bNode {q t : ℕ} (c : Fin 3) (a : Fin t) (i : Fin q) (r : Fin 37) :
    palNode q t c ≠ bNode a i r := by
  intro h
  have hv := congrArg Fin.val h
  simp only [palNode, bNode, bOff] at hv
  have := c.isLt
  omega

private def inS1Node {q t : ℕ} (a : Fin t) (i : Fin q) : Fin (coreK q t) :=
  if h : i.val = 0 then palNode q t 0
  else bNode a ⟨i.val - 1, by omega⟩ 20

private def inS2Node {q t : ℕ} (a : Fin t) (i : Fin q) : Fin (coreK q t) :=
  if h : i.val = 0 then palNode q t 0
  else bNode a ⟨i.val - 1, by omega⟩ 27

private def blockDir {q t : ℕ} (a : Fin t) (i : Fin q) (u v : Fin (coreK q t)) : Prop :=
  let p0 := palNode q t 0
  let p1 := palNode q t 1
  let p2 := palNode q t 2
  let bn := bNode a i
  (i.val = 0 ∧ (u = p1 ∧ v = bn 0 ∨ u = p2 ∧ v = bn 0)) ∨
  isZeroGad p0 p2 (bn 0) (bn 1) (bn 2) u v ∨
  notOneGad p1 p2 (bn 0) (bn 3) (bn 4) u v ∨
  notGad p2 (bn 4) (bn 5) u v ∨
  notGad p2 (bn 2) (bn 6) u v ∨
  andGad p0 p1 p2 (bn 6) (bn 4) (bn 7) (bn 8) (bn 9) (bn 10) u v ∨
  notGad p2 (inS1Node a i) (bn 11) u v ∨
  andGad p0 p1 p2 (bn 11) (bn 10) (bn 12) (bn 13) (bn 14) (bn 15) u v ∨
  (u = p1 ∧ v = bn 15) ∨
  andGad p0 p1 p2 (bn 11) (bn 4) (bn 16) (bn 17) (bn 18) (bn 19) u v ∨
  notGad p2 (bn 19) (bn 20) u v ∨
  notGad p2 (inS2Node a i) (bn 21) u v ∨
  notGad p2 (bn 10) (bn 22) u v ∨
  andGad p0 p1 p2 (bn 21) (bn 22) (bn 23) (bn 24) (bn 25) (bn 26) u v ∨
  notGad p2 (bn 26) (bn 27) u v ∨
  (i.val + 1 = q ∧ u = p0 ∧ v = bn 27) ∨
  shift1Gad p0 p1 p2 (bn 0) (bn 28) (bn 29) (bn 30) (bn 31) (bn 32) (bn 33) u v ∨
  tri2Gad (bn 0) (bn 33) (bn 34) u v ∨
  tri2Gad (bn 0) (bn 34) (bn 35) u v ∨
  tri2Gad (bn 0) (bn 33) (bn 36) u v

private def palDir (q t : ℕ) (u v : Fin (coreK q t)) : Prop :=
  (u = palNode q t 0 ∧ v = palNode q t 1) ∨
  (u = palNode q t 0 ∧ v = palNode q t 2) ∨
  (u = palNode q t 1 ∧ v = palNode q t 2)

private def coreDir (q t : ℕ) (u v : Fin (coreK q t)) : Prop :=
  palDir q t u v ∨ ∃ (a : Fin t) (i : Fin q), blockDir a i u v

private lemma blockDir_lt {q t : ℕ} (a : Fin t) (i : Fin q) (u v : Fin (coreK q t))
    (h : blockDir a i u v) : u.val < v.val := by
  have hboff : 3 ≤ bOff q a i := by unfold bOff; omega
  have hpal_lt : ∀ (c : Fin 3) (r : Fin 37), (palNode q t c).val < (bNode a i r).val := by
    intro c r
    change c.val < bOff q a i + r.val
    have := c.isLt
    omega
  have hin1 : (inS1Node a i).val < bOff q a i := by
    unfold inS1Node
    split_ifs with h0
    · simp [palNode]; omega
    · simp only [bNode, bOff]
      have : a.val * q + (i.val - 1) + 1 ≤ a.val * q + i.val := by omega
      have hmul : 37 * (a.val * q + (i.val - 1)) + 37 ≤ 37 * (a.val * q + i.val) := by
        calc 37 * (a.val * q + (i.val - 1)) + 37 = 37 * (a.val * q + (i.val - 1) + 1) := by ring
          _ ≤ 37 * (a.val * q + i.val) := Nat.mul_le_mul_left 37 this
      omega
  have hin1_lt : ∀ r : Fin 37, (inS1Node a i).val < (bNode a i r).val := by
    intro r
    change (inS1Node a i).val < bOff q a i + r.val
    omega
  have hin2 : (inS2Node a i).val < bOff q a i := by
    unfold inS2Node
    split_ifs with h0
    · simp [palNode]; omega
    · simp only [bNode, bOff]
      have : a.val * q + (i.val - 1) + 1 ≤ a.val * q + i.val := by omega
      have hmul : 37 * (a.val * q + (i.val - 1)) + 37 ≤ 37 * (a.val * q + i.val) := by
        calc 37 * (a.val * q + (i.val - 1)) + 37 = 37 * (a.val * q + (i.val - 1) + 1) := by ring
          _ ≤ 37 * (a.val * q + i.val) := Nat.mul_le_mul_left 37 this
      omega
  have hin2_lt : ∀ r : Fin 37, (inS2Node a i).val < (bNode a i r).val := by
    intro r
    change (inS2Node a i).val < bOff q a i + r.val
    omega
  have hbn_lt : ∀ {r1 r2 : Fin 37}, r1 < r2 → (bNode a i r1).val < (bNode a i r2).val := by
    intro r1 r2 hr
    exact Nat.add_lt_add_left hr (bOff q a i)
  unfold blockDir isZeroGad notOneGad notGad andGad shift1Gad tri2Gad at h
  rcases h with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ |
      h | h | h | h | h | h | ⟨_, rfl, rfl⟩ | h | h | h | h
  all_goals
    repeat' (rcases h with h | h)
  all_goals
    try rcases h with ⟨_, _⟩
  all_goals
    subst_vars
    first | exact hpal_lt _ _ | exact hin1_lt _ | exact hin2_lt _ | (apply hbn_lt; decide)

private lemma coreDir_ne {q t : ℕ} {u v : Fin (coreK q t)} (h : coreDir q t u v) : u ≠ v := by
  rcases h with hpal | ⟨a, i, hb⟩
  · rcases hpal with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      intro heq <;> have := congrArg Fin.val heq <;> simp [palNode] at this
  · intro heq
    subst heq
    exact Nat.lt_irrefl u.val (blockDir_lt a i u u hb)

private abbrev PairQ (q : ℕ) := {p : Fin q × Fin q // p.1 < p.2}
private abbrev JIdx (q t : ℕ) := Fin t × PairQ q
private abbrev EIdx (q t : ℕ) := JIdx q t × Fin 2

private def crossEdge (q t : ℕ) (u : Fin (coreK q t)) (e : EIdx q t) : Prop :=
  if e.2 = 0 then
    u = bNode e.1.1 e.1.2.val.1 33 ∨ u = bNode e.1.1 e.1.2.val.1 34
  else
    u = bNode e.1.1 e.1.2.val.2 35 ∨ u = bNode e.1.1 e.1.2.val.2 36

private def fullGraph (q t : ℕ) : SimpleGraph (Fin (coreK q t) ⊕ EIdx q t) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => coreDir q t u v ∨ coreDir q t v u
    | Sum.inl u, Sum.inr e => crossEdge q t u e
    | Sum.inr e, Sum.inl u => crossEdge q t u e
    | Sum.inr e1, Sum.inr e2 => e1.1 = e2.1 ∧ e1.2 ≠ e2.2
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl u =>
      rcases h with h1 | h1 <;> exact coreDir_ne h1 rfl
    | inr e =>
      exact h.2 rfl⟩

private def coreSide (q t : ℕ) (u : Fin (coreK q t)) : Bool :=
  decide (3 ≤ u.val ∧ ((u.val - 3) % 37 = 33 ∨ (u.val - 3) % 37 = 34))

private lemma coreSide_bNode {q t : ℕ} (a : Fin t) (i : Fin q) (r : Fin 37) :
    coreSide q t (bNode a i r) = decide (r.val = 33 ∨ r.val = 34) := by
  unfold coreSide bNode bOff
  have hr := r.isLt
  have h1 : 3 ≤ 3 + 37 * (a.val * q + i.val) + r.val := by omega
  have h2 : (3 + 37 * (a.val * q + i.val) + r.val - 3) % 37 = r.val := by
    have : 3 + 37 * (a.val * q + i.val) + r.val - 3 = r.val + 37 * (a.val * q + i.val) := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  simp [h1, h2]

private lemma coreSide_33 {q t : ℕ} (a : Fin t) (i : Fin q) :
    coreSide q t (bNode a i 33) = true := by
  rw [coreSide_bNode]; decide

private lemma coreSide_34 {q t : ℕ} (a : Fin t) (i : Fin q) :
    coreSide q t (bNode a i 34) = true := by
  rw [coreSide_bNode]; decide

private lemma coreSide_35 {q t : ℕ} (a : Fin t) (i : Fin q) :
    coreSide q t (bNode a i 35) = false := by
  rw [coreSide_bNode]; decide

private lemma coreSide_36 {q t : ℕ} (a : Fin t) (i : Fin q) :
    coreSide q t (bNode a i 36) = false := by
  rw [coreSide_bNode]; decide

private lemma shore_prop (q t : ℕ) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let loc := fun v : EIdx q t => (Sum.inr v : Fin (coreK q t) ⊕ EIdx q t)
    let shore := Sum.elim (coreSide q t) (fun v : EIdx q t => decide (v.2 = 1))
    ∀ i (j : EIdx q t), (fullGraph q t).Adj i (loc j) → shore i ≠ shore (loc j) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  dsimp only
  intro i j hadj
  rcases j with ⟨jj, jb⟩
  revert hadj
  refine fin2_cases (fun b => (fullGraph q t).Adj i (Sum.inr (jj, b)) →
      Sum.elim (coreSide q t) (fun v : EIdx q t => decide (v.2 = 1)) i ≠
      Sum.elim (coreSide q t) (fun v : EIdx q t => decide (v.2 = 1)) (Sum.inr (jj, b))) ?_ ?_ jb
  · intro hadj
    have hrhs : decide (((jj, (0 : Fin 2)).2) = 1) = false := decide_eq_false fin2_zero_ne_one
    cases i with
    | inl u =>
      change crossEdge q t u (jj, 0) at hadj
      dsimp only [crossEdge] at hadj
      rw [if_pos rfl] at hadj
      dsimp only [Sum.elim_inl, Sum.elim_inr]
      rw [hrhs]
      rcases hadj with rfl | rfl
      · rw [coreSide_33]; exact Bool.false_ne_true.symm
      · rw [coreSide_34]; exact Bool.false_ne_true.symm
    | inr e =>
      rcases e with ⟨je, eb⟩
      change je = jj ∧ eb ≠ 0 at hadj
      revert hadj
      refine fin2_cases (fun b => je = jj ∧ b ≠ 0 →
          Sum.elim (coreSide q t) (fun v : EIdx q t => decide (v.2 = 1)) (Sum.inr (je, b)) ≠
          Sum.elim (coreSide q t) (fun v : EIdx q t => decide (v.2 = 1)) (Sum.inr (jj, 0))) ?_ ?_ eb
      · intro h; exact absurd rfl h.2
      · intro _
        dsimp only [Sum.elim_inr]
        rw [decide_eq_true rfl, hrhs]
        exact Bool.false_ne_true.symm
  · intro hadj
    have hrhs : decide (((jj, (1 : Fin 2)).2) = 1) = true := decide_eq_true rfl
    cases i with
    | inl u =>
      change crossEdge q t u (jj, 1) at hadj
      dsimp only [crossEdge] at hadj
      rw [if_neg fin2_one_ne_zero] at hadj
      dsimp only [Sum.elim_inl, Sum.elim_inr]
      rw [hrhs]
      rcases hadj with rfl | rfl
      · rw [coreSide_35]; exact Bool.false_ne_true
      · rw [coreSide_36]; exact Bool.false_ne_true
    | inr e =>
      rcases e with ⟨je, eb⟩
      change je = jj ∧ eb ≠ 1 at hadj
      revert hadj
      refine fin2_cases (fun b => je = jj ∧ b ≠ 1 →
          Sum.elim (coreSide q t) (fun v : EIdx q t => decide (v.2 = 1)) (Sum.inr (je, b)) ≠
          Sum.elim (coreSide q t) (fun v : EIdx q t => decide (v.2 = 1)) (Sum.inr (jj, 1))) ?_ ?_ eb
      · intro _
        dsimp only [Sum.elim_inr]
        rw [decide_eq_false fin2_zero_ne_one, hrhs]
        exact Bool.false_ne_true
      · intro h; exact absurd rfl h.2

private lemma degree_loc (q t : ℕ) (v : EIdx q t) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (fullGraph q t).degree (Sum.inr v) = 3 := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  rcases v with ⟨j, b⟩
  refine fin2_cases (fun b => (fullGraph q t).degree (Sum.inr (j, b)) = 3) ?_ ?_ b
  · let n1 : Fin (coreK q t) ⊕ EIdx q t := Sum.inl (bNode j.1 j.2.val.1 33)
    let n2 : Fin (coreK q t) ⊕ EIdx q t := Sum.inl (bNode j.1 j.2.val.1 34)
    let n3 : Fin (coreK q t) ⊕ EIdx q t := Sum.inr (j, 1)
    have hset : (fullGraph q t).neighborFinset (Sum.inr (j, 0)) = {n1, n2, n3} := by
      ext z
      rw [SimpleGraph.mem_neighborFinset]
      cases z with
      | inl u =>
        change crossEdge q t u (j, 0) ↔ Sum.inl u ∈ ({n1, n2, n3} : Finset _)
        dsimp only [crossEdge, n1, n2, n3]
        rw [if_pos rfl]
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false]
      | inr e =>
        rcases e with ⟨j', b'⟩
        refine fin2_cases (fun b' => (fullGraph q t).Adj (Sum.inr (j, 0)) (Sum.inr (j', b')) ↔
            Sum.inr (j', b') ∈ ({n1, n2, n3} : Finset _)) ?_ ?_ b'
        · change (j = j' ∧ (0 : Fin 2) ≠ 0) ↔ Sum.inr (j', 0) ∈ ({n1, n2, n3} : Finset _)
          simp only [ne_eq, not_true_eq_false, and_false, n1, n2, n3, Finset.mem_insert,
            Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
            fin2_zero_ne_one, and_false, or_self]
        · change (j = j' ∧ (0 : Fin 2) ≠ 1) ↔ Sum.inr (j', 1) ∈ ({n1, n2, n3} : Finset _)
          simp only [ne_eq, fin2_zero_ne_one, not_false_eq_true, and_true, n1, n2, n3,
            Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
            Prod.mk.injEq, and_true, false_or, eq_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset]
    have h12 : n1 ≠ n2 := fun h => fin37_33_ne_34 (bNode_inj (Sum.inl.inj h)).2.2
    have h13 : n1 ≠ n3 := by simp [n1, n3]
    have h23 : n2 ≠ n3 := by simp [n2, n3]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]),
        Finset.card_singleton]
  · let n1 : Fin (coreK q t) ⊕ EIdx q t := Sum.inl (bNode j.1 j.2.val.2 35)
    let n2 : Fin (coreK q t) ⊕ EIdx q t := Sum.inl (bNode j.1 j.2.val.2 36)
    let n3 : Fin (coreK q t) ⊕ EIdx q t := Sum.inr (j, 0)
    have hset : (fullGraph q t).neighborFinset (Sum.inr (j, 1)) = {n1, n2, n3} := by
      ext z
      rw [SimpleGraph.mem_neighborFinset]
      cases z with
      | inl u =>
        change crossEdge q t u (j, 1) ↔ Sum.inl u ∈ ({n1, n2, n3} : Finset _)
        dsimp only [crossEdge, n1, n2, n3]
        rw [if_neg fin2_one_ne_zero]
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false]
      | inr e =>
        rcases e with ⟨j', b'⟩
        refine fin2_cases (fun b' => (fullGraph q t).Adj (Sum.inr (j, 1)) (Sum.inr (j', b')) ↔
            Sum.inr (j', b') ∈ ({n1, n2, n3} : Finset _)) ?_ ?_ b'
        · change (j = j' ∧ (1 : Fin 2) ≠ 0) ↔ Sum.inr (j', 0) ∈ ({n1, n2, n3} : Finset _)
          simp only [n1, n2, n3, Finset.mem_insert, Finset.mem_singleton,
            reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, and_true, false_or]
          exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, fin2_one_ne_zero⟩⟩
        · change (j = j' ∧ (1 : Fin 2) ≠ 1) ↔ Sum.inr (j', 1) ∈ ({n1, n2, n3} : Finset _)
          simp only [ne_eq, not_true_eq_false, and_false, n1, n2, n3, Finset.mem_insert,
            Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
            fin2_one_ne_zero, and_false, or_self]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset]
    have h12 : n1 ≠ n2 := fun h => fin37_35_ne_36 (bNode_inj (Sum.inl.inj h)).2.2
    have h13 : n1 ≠ n3 := by simp [n1, n3]
    have h23 : n2 ≠ n3 := by simp [n2, n3]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]),
        Finset.card_singleton]

private def seen1 {q : ℕ} (w : Fin q → Fin 3) (m : ℕ) : Bool :=
  decide (∃ j : Fin q, j.val < m ∧ w j = 1)

private def seen2 {q : ℕ} (w : Fin q → Fin 3) (m : ℕ) : Bool :=
  decide (∃ j : Fin q, j.val < m ∧ w j = 2)

private lemma seen1_zero {q : ℕ} (w : Fin q → Fin 3) : seen1 w 0 = false := by
  simp [seen1]

private lemma seen2_zero {q : ℕ} (w : Fin q → Fin 3) : seen2 w 0 = false := by
  simp [seen2]

private lemma seen1_iff {q : ℕ} (w : Fin q → Fin 3) (m : ℕ) :
    seen1 w m = true ↔ ∃ j : Fin q, j.val < m ∧ w j = 1 := by
  simp [seen1]

private lemma seen2_iff {q : ℕ} (w : Fin q → Fin 3) (m : ℕ) :
    seen2 w m = true ↔ ∃ j : Fin q, j.val < m ∧ w j = 2 := by
  simp [seen2]

private lemma seen1_succ {q : ℕ} (w : Fin q → Fin 3) (i : Fin q) :
    seen1 w (i.val + 1) = (seen1 w i.val || decide (w i = 1)) := by
  unfold seen1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hw⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
    · exact Or.inl ⟨j, hlt, hw⟩
    · rw [Fin.ext heq] at hw
      exact Or.inr hw
  · rintro (⟨j, hj, hw⟩ | hw)
    · exact ⟨j, by omega, hw⟩
    · exact ⟨i, by omega, hw⟩

private lemma seen2_succ {q : ℕ} (w : Fin q → Fin 3) (i : Fin q) :
    seen2 w (i.val + 1) = (seen2 w i.val || decide (w i = 2)) := by
  unfold seen2
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hw⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
    · exact Or.inl ⟨j, hlt, hw⟩
    · rw [Fin.ext heq] at hw
      exact Or.inr hw
  · rintro (⟨j, hj, hw⟩ | hw)
    · exact ⟨j, by omega, hw⟩
    · exact ⟨i, by omega, hw⟩

private def IsCanon {q : ℕ} (hq : 3 ≤ q) (w : Fin q → Fin 3) : Prop :=
  w ⟨0, by omega⟩ = 0 ∧
  (∀ i : Fin q, w i = 2 → seen1 w i.val = true) ∧
  seen2 w q = true

private def blockFill (s1 s2 : Bool) (w : Fin 3) : Fin 37 → Fin 3 := fun r =>
  let b0 := decide (w = 0)
  let nb1 := decide (w ≠ 1)
  let b1 := !nb1
  let nb0 := !b0
  let b2 := nb0 && nb1
  let ns1 := !s1
  let ns2 := !s2
  let nb2 := !b2
  match r.val with
  | 0 => w
  | 1 => fillIsZero w 0
  | 2 => fillIsZero w 1
  | 3 => fillNotOne w 0
  | 4 => fillNotOne w 1
  | 5 => bCol b1
  | 6 => bCol nb0
  | 7 => fillAnd nb0 nb1 0
  | 8 => fillAnd nb0 nb1 1
  | 9 => fillAnd nb0 nb1 2
  | 10 => fillAnd nb0 nb1 3
  | 11 => bCol ns1
  | 12 => fillAnd ns1 b2 0
  | 13 => fillAnd ns1 b2 1
  | 14 => fillAnd ns1 b2 2
  | 15 => fillAnd ns1 b2 3
  | 16 => fillAnd ns1 nb1 0
  | 17 => fillAnd ns1 nb1 1
  | 18 => fillAnd ns1 nb1 2
  | 19 => fillAnd ns1 nb1 3
  | 20 => bCol (!(ns1 && nb1))
  | 21 => bCol ns2
  | 22 => bCol nb2
  | 23 => fillAnd ns2 nb2 0
  | 24 => fillAnd ns2 nb2 1
  | 25 => fillAnd ns2 nb2 2
  | 26 => fillAnd ns2 nb2 3
  | 27 => bCol (!(ns2 && nb2))
  | 28 => fillShift1 w 0
  | 29 => fillShift1 w 1
  | 30 => fillShift1 w 2
  | 31 => fillShift1 w 3
  | 32 => fillShift1 w 4
  | 33 => fillShift1 w 5
  | 34 => shift2Val w
  | 35 => shift1Val w
  | _ => shift2Val w

private lemma blockFill_20 (s1 s2 : Bool) (w : Fin 3) :
    blockFill s1 s2 w 20 = bCol (!((!s1) && decide (w ≠ 1))) := rfl

private lemma blockFill_27 (s1 s2 : Bool) (w : Fin 3) :
    blockFill s1 s2 w 27 = bCol (!((!s2) && !((!decide (w = 0)) && decide (w ≠ 1)))) := rfl

private lemma blockFill_33 (s1 s2 : Bool) (w : Fin 3) :
    blockFill s1 s2 w 33 = fillShift1 w 5 := rfl

private lemma blockFill_34 (s1 s2 : Bool) (w : Fin 3) :
    blockFill s1 s2 w 34 = shift2Val w := rfl

private lemma blockFill_35 (s1 s2 : Bool) (w : Fin 3) :
    blockFill s1 s2 w 35 = shift1Val w := rfl

private lemma blockFill_36 (s1 s2 : Bool) (w : Fin 3) :
    blockFill s1 s2 w 36 = shift2Val w := rfl

private lemma bool_is2_eq : ∀ w : Fin 3,
    ((!decide (w = 0)) && decide (w ≠ 1)) = decide (w = 2) := by
  decide

private lemma bool_or_s1_eq : ∀ (s1 : Bool) (w : Fin 3),
    (!((!s1) && decide (w ≠ 1))) = (s1 || decide (w = 1)) := by
  decide

private lemma bool_or_s2_eq : ∀ (s2 : Bool) (w : Fin 3),
    (!((!s2) && !((!decide (w = 0)) && decide (w ≠ 1)))) = (s2 || decide (w = 2)) := by
  decide

private lemma bool_bad_eq : ∀ (s1 : Bool) (w : Fin 3),
    (((!s1) && ((!decide (w = 0)) && decide (w ≠ 1))) = false) ↔ (w = 2 → s1 = true) := by
  decide

private lemma first_zero_spec : ∀ w : Fin 3, ((1 : Fin 3) ≠ w ∧ (2 : Fin 3) ≠ w) ↔ w = 0 := by
  decide

private lemma blockDir_iff {q t : ℕ} (a : Fin t) (i : Fin q) (x : Fin (coreK q t) → Fin 3)
    (hp0 : x (palNode q t 0) = 0) (hp1 : x (palNode q t 1) = 1) (hp2 : x (palNode q t 2) = 2)
    (s1 s2 : Bool) (hs1 : x (inS1Node a i) = bCol s1) (hs2 : x (inS2Node a i) = bCol s2) :
    (∀ u v, blockDir a i u v → x u ≠ x v) ↔
      ((i.val = 0 → x (bNode a i 0) = 0) ∧
       (x (bNode a i 0) = 2 → s1 = true) ∧
       (i.val + 1 = q → (s2 || decide (x (bNode a i 0) = 2)) = true) ∧
       ∀ r : Fin 37, x (bNode a i r) = blockFill s1 s2 (x (bNode a i 0)) r) := by
  set w := x (bNode a i 0)
  have hsplit : (∀ u v, blockDir a i u v → x u ≠ x v) ↔
      ((i.val = 0 → ((1 : Fin 3) ≠ w ∧ (2 : Fin 3) ≠ w)) ∧
       (∀ u v, isZeroGad (palNode q t 0) (palNode q t 2) (bNode a i 0) (bNode a i 1) (bNode a i 2) u v → x u ≠ x v) ∧
       (∀ u v, notOneGad (palNode q t 1) (palNode q t 2) (bNode a i 0) (bNode a i 3) (bNode a i 4) u v → x u ≠ x v) ∧
       (∀ u v, notGad (palNode q t 2) (bNode a i 4) (bNode a i 5) u v → x u ≠ x v) ∧
       (∀ u v, notGad (palNode q t 2) (bNode a i 2) (bNode a i 6) u v → x u ≠ x v) ∧
       (∀ u v, andGad (palNode q t 0) (palNode q t 1) (palNode q t 2) (bNode a i 6) (bNode a i 4) (bNode a i 7) (bNode a i 8) (bNode a i 9) (bNode a i 10) u v → x u ≠ x v) ∧
       (∀ u v, notGad (palNode q t 2) (inS1Node a i) (bNode a i 11) u v → x u ≠ x v) ∧
       (∀ u v, andGad (palNode q t 0) (palNode q t 1) (palNode q t 2) (bNode a i 11) (bNode a i 10) (bNode a i 12) (bNode a i 13) (bNode a i 14) (bNode a i 15) u v → x u ≠ x v) ∧
       ((1 : Fin 3) ≠ x (bNode a i 15)) ∧
       (∀ u v, andGad (palNode q t 0) (palNode q t 1) (palNode q t 2) (bNode a i 11) (bNode a i 4) (bNode a i 16) (bNode a i 17) (bNode a i 18) (bNode a i 19) u v → x u ≠ x v) ∧
       (∀ u v, notGad (palNode q t 2) (bNode a i 19) (bNode a i 20) u v → x u ≠ x v) ∧
       (∀ u v, notGad (palNode q t 2) (inS2Node a i) (bNode a i 21) u v → x u ≠ x v) ∧
       (∀ u v, notGad (palNode q t 2) (bNode a i 10) (bNode a i 22) u v → x u ≠ x v) ∧
       (∀ u v, andGad (palNode q t 0) (palNode q t 1) (palNode q t 2) (bNode a i 21) (bNode a i 22) (bNode a i 23) (bNode a i 24) (bNode a i 25) (bNode a i 26) u v → x u ≠ x v) ∧
       (∀ u v, notGad (palNode q t 2) (bNode a i 26) (bNode a i 27) u v → x u ≠ x v) ∧
       (i.val + 1 = q → (0 : Fin 3) ≠ x (bNode a i 27)) ∧
       (∀ u v, shift1Gad (palNode q t 0) (palNode q t 1) (palNode q t 2) (bNode a i 0) (bNode a i 28) (bNode a i 29) (bNode a i 30) (bNode a i 31) (bNode a i 32) (bNode a i 33) u v → x u ≠ x v) ∧
       (∀ u v, tri2Gad (bNode a i 0) (bNode a i 33) (bNode a i 34) u v → x u ≠ x v) ∧
       (∀ u v, tri2Gad (bNode a i 0) (bNode a i 34) (bNode a i 35) u v → x u ≠ x v) ∧
       (∀ u v, tri2Gad (bNode a i 0) (bNode a i 33) (bNode a i 36) u v → x u ≠ x v)) := by
    unfold blockDir
    constructor
    · intro H
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hi0; exact ⟨by rw [← hp1]; exact H _ _ (Or.inl ⟨hi0, Or.inl ⟨rfl, rfl⟩⟩),
                          by rw [← hp2]; exact H _ _ (Or.inl ⟨hi0, Or.inr ⟨rfl, rfl⟩⟩)⟩
      · intro u v h; exact H u v (Or.inr (Or.inl h))
      · intro u v h; exact H u v (Or.inr (Or.inr (Or.inl h)))
      · intro u v h; exact H u v (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · intro u v h; exact H u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · intro u v h; exact H u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · intro u v h; exact H u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · intro u v h; exact H u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · rw [← hp1]; exact H _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))
      · intro u v h; exact H u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
      · intro u v h; exact H u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
      · intro u v h; exact H u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
      · intro u v h; exact H u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
      · intro u v h; exact H u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
      · intro u v h; exact H u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))
      · intro hiq; rw [← hp0]; exact H _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hiq, rfl, rfl⟩))))))))))))))))
      · intro u v h; exact H u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))
      · intro u v h; exact H u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))
      · intro u v h; exact H u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))
      · intro u v h; exact H u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))))))))
    · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ u v H
      rcases H with ⟨hi0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | H | H | H | H | H | H | H | ⟨rfl, rfl⟩ |
          H | H | H | H | H | H | ⟨hiq, rfl, rfl⟩ | H | H | H | H
      · rw [hp1]; exact (h0 hi0).1
      · rw [hp2]; exact (h0 hi0).2
      · exact h1 u v H
      · exact h2 u v H
      · exact h3 u v H
      · exact h4 u v H
      · exact h5 u v H
      · exact h6 u v H
      · exact h7 u v H
      · rw [hp1]; exact h8
      · exact h9 u v H
      · exact h10 u v H
      · exact h11 u v H
      · exact h12 u v H
      · exact h13 u v H
      · exact h14 u v H
      · rw [hp0]; exact h15 hiq
      · exact h16 u v H
      · exact h17 u v H
      · exact h18 u v H
      · exact h19 u v H
  rw [hsplit]
  simp only [forall_isZeroGad, forall_notOneGad, forall_notGad, forall_andGad, forall_shift1Gad,
    forall_tri2Gad, hp0, hp1, hp2, hs1, hs2]
  constructor
  · rintro ⟨h_first, h_iz, h_no, h_n5, h_n6, h_a10, h_n11, h_a15, h_f15, h_a19, h_n20,
      h_n21, h_n22, h_a26, h_n27, h_f27, h_sh1, h_t34, h_t35, h_t36⟩
    obtain ⟨e1, e2⟩ := (isZero_spec w _ _).mp h_iz
    obtain ⟨e3, e4⟩ := (notOne_spec w _ _).mp h_no
    have e2b : x (bNode a i 2) = bCol (decide (w = 0)) := e2.trans (isZero_out w)
    have e4b : x (bNode a i 4) = bCol (decide (w ≠ 1)) := e4.trans (notOne_out w)
    rw [e4b] at h_n5
    have e5 := (not_spec _ _).mp h_n5
    rw [e2b] at h_n6
    have e6 := (not_spec _ _).mp h_n6
    rw [e6, e4b] at h_a10
    obtain ⟨e7, e8, e9, e10⟩ := (and_spec _ _ _ _ _ _).mp h_a10
    have e10b := e10.trans (and_out _ _)
    have e11 := (not_spec _ _).mp h_n11
    rw [e11, e10b] at h_a15
    obtain ⟨e12, e13, e14, e15⟩ := (and_spec _ _ _ _ _ _).mp h_a15
    have e15b := e15.trans (and_out _ _)
    have hbad : w = 2 → s1 = true := by
      apply (bool_bad_eq s1 w).mp
      exact (force_zero_spec _).mp (by rw [← e15b]; exact h_f15.symm)
    rw [e11, e4b] at h_a19
    obtain ⟨e16, e17, e18, e19⟩ := (and_spec _ _ _ _ _ _).mp h_a19
    have e19b := e19.trans (and_out _ _)
    rw [e19b] at h_n20
    have e20 := (not_spec _ _).mp h_n20
    have e21 := (not_spec _ _).mp h_n21
    rw [e10b] at h_n22
    have e22 := (not_spec _ _).mp h_n22
    rw [e21, e22] at h_a26
    obtain ⟨e23, e24, e25, e26⟩ := (and_spec _ _ _ _ _ _).mp h_a26
    have e26b := e26.trans (and_out _ _)
    rw [e26b] at h_n27
    have e27 := (not_spec _ _).mp h_n27
    have hlast : i.val + 1 = q → (s2 || decide (w = 2)) = true := by
      intro hiq
      rw [← bool_or_s2_eq]
      exact (force_one_spec _).mp (by rw [← e27]; exact (h_f27 hiq).symm)
    obtain ⟨e28, e29, e30, e31, e32, e33⟩ := (shift1_spec w _ _ _ _ _ _).mp h_sh1
    have e33b := e33.trans (shift1_out w)
    rw [e33b] at h_t34 h_t36
    have e34 := (sh2_spec w _).mp h_t34
    rw [e34] at h_t35
    have e35 := (sh1_copy_spec w _).mp h_t35
    have e36 := (sh2_spec w _).mp h_t36
    refine ⟨fun hi0 => (first_zero_spec w).mp (h_first hi0), hbad, hlast, fun r => ?_⟩
    fin_cases r
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11
    · exact e12
    · exact e13
    · exact e14
    · exact e15
    · exact e16
    · exact e17
    · exact e18
    · exact e19
    · exact e20
    · exact e21
    · exact e22
    · exact e23
    · exact e24
    · exact e25
    · exact e26
    · exact e27
    · exact e28
    · exact e29
    · exact e30
    · exact e31
    · exact e32
    · exact e33
    · exact e34
    · exact e35
    · exact e36
  · rintro ⟨h_first, hbad, hlast, hr⟩
    have e1 := hr 1; have e2 := hr 2; have e3 := hr 3; have e4 := hr 4
    have e5 := hr 5; have e6 := hr 6; have e7 := hr 7; have e8 := hr 8
    have e9 := hr 9; have e10 := hr 10; have e11 := hr 11; have e12 := hr 12
    have e13 := hr 13; have e14 := hr 14; have e15 := hr 15; have e16 := hr 16
    have e17 := hr 17; have e18 := hr 18; have e19 := hr 19; have e20 := hr 20
    have e21 := hr 21; have e22 := hr 22; have e23 := hr 23; have e24 := hr 24
    have e25 := hr 25; have e26 := hr 26; have e27 := hr 27; have e28 := hr 28
    have e29 := hr 29; have e30 := hr 30; have e31 := hr 31; have e32 := hr 32
    have e33 := hr 33; have e34 := hr 34; have e35 := hr 35; have e36 := hr 36
    simp only [blockFill] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
    simp only [blockFill] at e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24
    simp only [blockFill] at e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36
    have e2b : x (bNode a i 2) = bCol (decide (w = 0)) := e2.trans (isZero_out w)
    have e4b : x (bNode a i 4) = bCol (decide (w ≠ 1)) := e4.trans (notOne_out w)
    have e10b : x (bNode a i 10) = bCol ((!decide (w = 0)) && decide (w ≠ 1)) := e10.trans (and_out _ _)
    have e15b : x (bNode a i 15) = bCol ((!s1) && ((!decide (w = 0)) && decide (w ≠ 1))) := e15.trans (and_out _ _)
    have e19b : x (bNode a i 19) = bCol ((!s1) && decide (w ≠ 1)) := e19.trans (and_out _ _)
    have e26b : x (bNode a i 26) = bCol ((!s2) && !((!decide (w = 0)) && decide (w ≠ 1))) := e26.trans (and_out _ _)
    have e33b : x (bNode a i 33) = shift1Val w := e33.trans (shift1_out w)
    refine ⟨fun hi0 => (first_zero_spec w).mpr (h_first hi0),
      (isZero_spec w _ _).mpr ⟨e1, e2⟩,
      (notOne_spec w _ _).mpr ⟨e3, e4⟩,
      by rw [e4b]; exact (not_spec _ _).mpr e5,
      by rw [e2b]; exact (not_spec _ _).mpr e6,
      by rw [e6, e4b]; exact (and_spec _ _ _ _ _ _).mpr ⟨e7, e8, e9, e10⟩,
      (not_spec _ _).mpr e11,
      by rw [e11, e10b]; exact (and_spec _ _ _ _ _ _).mpr ⟨e12, e13, e14, e15⟩,
      by rw [e15b]; exact ((force_zero_spec _).mpr ((bool_bad_eq s1 w).mpr hbad)).symm,
      by rw [e11, e4b]; exact (and_spec _ _ _ _ _ _).mpr ⟨e16, e17, e18, e19⟩,
      by rw [e19b]; exact (not_spec _ _).mpr e20,
      (not_spec _ _).mpr e21,
      by rw [e10b]; exact (not_spec _ _).mpr e22,
      by rw [e21, e22]; exact (and_spec _ _ _ _ _ _).mpr ⟨e23, e24, e25, e26⟩,
      by rw [e26b]; exact (not_spec _ _).mpr e27,
      fun hiq => by rw [e27, bool_or_s2_eq]; exact ((force_one_spec _).mpr (hlast hiq)).symm,
      (shift1_spec w _ _ _ _ _ _).mpr ⟨e28, e29, e30, e31, e32, e33⟩,
      by rw [e33b]; exact (sh2_spec w _).mpr e34,
      by rw [e34]; exact (sh1_copy_spec w _).mpr e35,
      by rw [e33b]; exact (sh2_spec w _).mpr e36⟩

private def buildAnchored {q t : ℕ} (W : Fin t → Fin q → Fin 3) (u : Fin (coreK q t)) : Fin 3 :=
  if hu : u.val < 3 then ⟨u.val, hu⟩
  else
    let idx := (u.val - 3) / 37
    let r : Fin 37 := ⟨(u.val - 3) % 37, Nat.mod_lt _ (by decide)⟩
    let a_val := idx / q
    let i_val := idx % q
    if ha : a_val < t then
      if hi : i_val < q then
        blockFill (seen1 (W ⟨a_val, ha⟩) i_val) (seen2 (W ⟨a_val, ha⟩) i_val) (W ⟨a_val, ha⟩ ⟨i_val, hi⟩) r
      else 0
    else 0

private lemma buildAnchored_pal {q t : ℕ} (W : Fin t → Fin q → Fin 3) (c : Fin 3) :
    buildAnchored W (palNode q t c) = c := by
  unfold buildAnchored palNode
  simp [c.isLt]

private lemma buildAnchored_bNode {q t : ℕ} (W : Fin t → Fin q → Fin 3)
    (a : Fin t) (i : Fin q) (r : Fin 37) :
    buildAnchored W (bNode a i r) = blockFill (seen1 (W a) i.val) (seen2 (W a) i.val) (W a i) r := by
  have hr := r.isLt
  have ha := a.isLt
  have hi := i.isLt
  have hq_pos : 0 < q := Nat.zero_lt_of_lt hi
  have hnot : ¬ (3 + 37 * (a.val * q + i.val) + r.val < 3) := by omega
  have hsub : 3 + 37 * (a.val * q + i.val) + r.val - 3 = r.val + (a.val * q + i.val) * 37 := by omega
  have hdiv : (3 + 37 * (a.val * q + i.val) + r.val - 3) / 37 = a.val * q + i.val := by
    rw [hsub, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hr, zero_add]
  have hmod : (3 + 37 * (a.val * q + i.val) + r.val - 3) % 37 = r.val := by
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have ha_eq : ((3 + 37 * (a.val * q + i.val) + r.val - 3) / 37) / q = a.val := by
    rw [hdiv, Nat.add_comm, Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt hi, zero_add]
  have hi_eq : ((3 + 37 * (a.val * q + i.val) + r.val - 3) / 37) % q = i.val := by
    rw [hdiv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  dsimp only [buildAnchored, bNode, bOff]
  simp only [hnot, ha_eq, hi_eq, hmod, ha, hi, ↓reduceDIte, Fin.eta]

private lemma anchored_core_iff {q t : ℕ} (hq : 3 ≤ q) (x : Fin (coreK q t) → Fin 3)
    (hp0 : x (palNode q t 0) = 0) (hp1 : x (palNode q t 1) = 1) (hp2 : x (palNode q t 2) = 2) :
    (∀ u v, (fullGraph q t).Adj (Sum.inl u) (Sum.inl v) → x u ≠ x v) ↔
      ((∀ a : Fin t, IsCanon hq (fun i => x (bNode a i 0))) ∧
       x = buildAnchored (fun a i => x (bNode a i 0))) := by
  have hadj_iff : (∀ u v, (fullGraph q t).Adj (Sum.inl u) (Sum.inl v) → x u ≠ x v) ↔
      (∀ a : Fin t, ∀ i : Fin q, ∀ u v, blockDir a i u v → x u ≠ x v) := by
    constructor
    · intro H a i u v hb
      exact H u v (Or.inl (Or.inr ⟨a, i, hb⟩))
    · intro H u v huv
      have hdir : ∀ u' v', coreDir q t u' v' → x u' ≠ x v' := by
        intro u' v' hc
        rcases hc with hpal | ⟨a, i, hb⟩
        · rcases hpal with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hp0, hp1, hp2]
        · exact H a i u' v' hb
      rcases huv with h1 | h1
      · exact hdir u v h1
      · exact (hdir v u h1).symm
  rw [hadj_iff]
  set W : Fin t → Fin q → Fin 3 := fun a i => x (bNode a i 0)
  constructor
  · intro H
    have hstep : ∀ (a : Fin t) (m : ℕ) (hm : m < q),
        let i : Fin q := ⟨m, hm⟩
        x (inS1Node a i) = bCol (seen1 (W a) m) ∧
        x (inS2Node a i) = bCol (seen2 (W a) m) ∧
        (m = 0 → W a i = 0) ∧
        (W a i = 2 → seen1 (W a) m = true) ∧
        (m + 1 = q → seen2 (W a) q = true) ∧
        ∀ r : Fin 37, x (bNode a i r) = blockFill (seen1 (W a) m) (seen2 (W a) m) (W a i) r := by
      intro a m
      induction m with
      | zero =>
        intro hm
        let i0 : Fin q := ⟨0, hm⟩
        have hs1 : x (inS1Node a i0) = bCol (seen1 (W a) 0) := by
          simp [inS1Node, i0, hp0, seen1_zero, bCol]
        have hs2 : x (inS2Node a i0) = bCol (seen2 (W a) 0) := by
          simp [inS2Node, i0, hp0, seen2_zero, bCol]
        obtain ⟨hf, hb, hl, hr⟩ := (blockDir_iff a i0 x hp0 hp1 hp2 _ _ hs1 hs2).mp (H a i0)
        refine ⟨hs1, hs2, hf, hb, ?_, hr⟩
        intro hq1
        omega
      | succ m ih =>
        intro hm
        obtain ⟨_, _, _, _, _, hr_prev⟩ := ih (by omega)
        let im : Fin q := ⟨m, by omega⟩
        let is : Fin q := ⟨m + 1, hm⟩
        have hs1 : x (inS1Node a is) = bCol (seen1 (W a) (m + 1)) := by
          have hne : is.val ≠ 0 := by simp [is]
          have heq : (⟨is.val - 1, by omega⟩ : Fin q) = im := Fin.ext (by simp [is, im])
          unfold inS1Node
          simp only [hne, ↓reduceDIte, heq]
          rw [hr_prev 20]
          simp only [blockFill, bool_or_s1_eq]
          rw [seen1_succ (W a) im]
          rfl
        have hs2 : x (inS2Node a is) = bCol (seen2 (W a) (m + 1)) := by
          have hne : is.val ≠ 0 := by simp [is]
          have heq : (⟨is.val - 1, by omega⟩ : Fin q) = im := Fin.ext (by simp [is, im])
          unfold inS2Node
          simp only [hne, ↓reduceDIte, heq]
          rw [hr_prev 27]
          simp only [blockFill, bool_or_s2_eq]
          rw [seen2_succ (W a) im]
          rfl
        obtain ⟨hf, hb, hl, hr⟩ := (blockDir_iff a is x hp0 hp1 hp2 _ _ hs1 hs2).mp (H a is)
        refine ⟨hs1, hs2, hf, hb, ?_, hr⟩
        intro hmq
        have hseen := hl hmq
        have : seen2 (W a) q = seen2 (W a) (is.val + 1) := by simp [is, hmq]
        rw [this, seen2_succ (W a) is]
        exact hseen
    refine ⟨fun a => ?_, ?_⟩
    · refine ⟨(hstep a 0 (by omega)).2.2.1 rfl,
              fun i => (hstep a i.val i.isLt).2.2.2.1,
              (hstep a (q - 1) (by omega)).2.2.2.2.1 (by omega)⟩
    · funext u
      by_cases hu : u.val < 3
      · have h3 : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by omega
        rcases h3 with h0 | h1 | h2
        · have : u = palNode q t 0 := Fin.ext h0; rw [this, hp0, buildAnchored_pal]
        · have : u = palNode q t 1 := Fin.ext h1; rw [this, hp1, buildAnchored_pal]
        · have : u = palNode q t 2 := Fin.ext h2; rw [this, hp2, buildAnchored_pal]
      · have hq_pos : 0 < q := by omega
        let idx := (u.val - 3) / 37
        let r : Fin 37 := ⟨(u.val - 3) % 37, Nat.mod_lt _ (by decide)⟩
        have hidx : idx < t * q := by
          have hlt : u.val < 3 + 37 * q * t := u.isLt
          have hlt2 : u.val - 3 < 37 * (t * q) := by
            have : 37 * q * t = 37 * (t * q) := by ring
            omega
          exact Nat.div_lt_of_lt_mul hlt2
        let a : Fin t := ⟨idx / q, (Nat.div_lt_iff_lt_mul hq_pos).mpr hidx⟩
        let i : Fin q := ⟨idx % q, Nat.mod_lt _ hq_pos⟩
        have hu_eq : u = bNode a i r := by
          apply Fin.ext
          simp only [bNode, bOff, a, i, r, idx]
          have h1 : (idx / q) * q + idx % q = idx := by
            have := Nat.div_add_mod idx q; linarith
          rw [h1]
          have h2 := Nat.div_add_mod (u.val - 3) 37
          omega
        rw [hu_eq, buildAnchored_bNode]
        exact (hstep a i.val i.isLt).2.2.2.2.2 r
  · rintro ⟨hcan, hx_eq⟩ a i
    have hs1 : x (inS1Node a i) = bCol (seen1 (W a) i.val) := by
      unfold inS1Node
      split_ifs with hi0
      · rw [hi0, seen1_zero, hp0, bCol]
      · let ip : Fin q := ⟨i.val - 1, by omega⟩
        have hip : i.val = ip.val + 1 := by simp [ip]; omega
        change x (bNode a ip 20) = bCol (seen1 (W a) i.val)
        rw [hx_eq, buildAnchored_bNode, blockFill_20, bool_or_s1_eq, hip, seen1_succ (W a) ip]
    have hs2 : x (inS2Node a i) = bCol (seen2 (W a) i.val) := by
      unfold inS2Node
      split_ifs with hi0
      · rw [hi0, seen2_zero, hp0, bCol]
      · let ip : Fin q := ⟨i.val - 1, by omega⟩
        have hip : i.val = ip.val + 1 := by simp [ip]; omega
        change x (bNode a ip 27) = bCol (seen2 (W a) i.val)
        rw [hx_eq, buildAnchored_bNode, blockFill_27, bool_or_s2_eq, hip, seen2_succ (W a) ip]
    apply (blockDir_iff a i x hp0 hp1 hp2 _ _ hs1 hs2).mpr
    obtain ⟨hc0, hc1, hc2⟩ := hcan a
    refine ⟨?_, hc1 i, ?_, fun r => ?_⟩
    · intro hi0
      have : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [show x (bNode a i 0) = W a i from rfl, this]
      exact hc0
    · intro hiq
      rw [← seen2_succ (W a) i, hiq]
      exact hc2
    · conv_lhs => rw [hx_eq, buildAnchored_bNode]

private def thirdCol (c0 c1 : Fin 3) : Fin 3 :=
  ⟨(3 - (c0.val + c1.val) % 3) % 3, by omega⟩

private lemma thirdCol_ne : ∀ c0 c1 : Fin 3, c0 ≠ c1 →
    c0 ≠ thirdCol c0 c1 ∧ c1 ≠ thirdCol c0 c1 := by
  decide

private noncomputable def permOf3 (c0 c1 c2 : Fin 3)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) : Equiv.Perm (Fin 3) :=
  let f : Fin 3 → Fin 3 := ![c0, c1, c2]
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

private lemma permOf3_apply0 (c0 c1 c2 : Fin 3) (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    permOf3 c0 c1 c2 h01 h02 h12 0 = c0 := rfl

private lemma permOf3_apply1 (c0 c1 c2 : Fin 3) (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    permOf3 c0 c1 c2 h01 h02 h12 1 = c1 := rfl

private lemma permOf3_apply2 (c0 c1 c2 : Fin 3) (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    permOf3 c0 c1 c2 h01 h02 h12 2 = c2 := rfl

private lemma card_perm_fin3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

private lemma card_canon_eq_image_pat {q : ℕ} (hq : 3 ≤ q)
    (pred : (Fin q → Fin 3) → Prop)
    (hinv : ∀ (σ : Equiv.Perm (Fin 3)) (w : Fin q → Fin 3), pred (σ ∘ w) ↔ pred w) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let pat := fun (w : Fin q → Fin 3) (i j : Fin q) => decide (w i = w j)
    let onto := (Finset.univ : Finset (Fin q → Fin 3)).filter Function.Surjective
    ((Finset.univ : Finset (Fin q → Fin 3)).filter (fun w => IsCanon hq w ∧ pred w)).card =
      ((onto.filter pred).image pat).card := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  dsimp only
  set pat := fun (w : Fin q → Fin 3) (i j : Fin q) => decide (w i = w j)
  set onto := (Finset.univ : Finset (Fin q → Fin 3)).filter Function.Surjective
  have hq0 : 0 < q := zero_lt_of_three_le hq
  refine Finset.card_bij (fun w _ => pat w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨⟨hw0, hw1, hw2⟩, hpw⟩ := hw
    refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hpw⟩, rfl⟩
    intro c
    obtain ⟨i2, _, hi2⟩ := (seen2_iff w q).mp hw2
    obtain ⟨i1, _, hi1⟩ := (seen1_iff w i2.val).mp (hw1 i2 hi2)
    exact fin3_cases (fun c => ∃ a, w a = c) ⟨⟨0, hq0⟩, hw0⟩ ⟨i1, hi1⟩ ⟨i2, hi2⟩ c
  · intro w1 hw1 w2 hw2 hpat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    obtain ⟨⟨h1_0, h1_1, h1_2⟩, _⟩ := hw1
    obtain ⟨⟨h2_0, h2_1, _⟩, _⟩ := hw2
    have hiff : ∀ i j : Fin q, w1 i = w1 j ↔ w2 i = w2 j := by
      intro i j
      have := congrFun (congrFun hpat i) j
      simpa [pat] using this
    let z0 : Fin q := ⟨0, hq0⟩
    have hz0 : ∀ j : Fin q, w1 j = 0 ↔ w2 j = 0 := by
      intro j
      calc w1 j = 0 ↔ w1 j = w1 z0 := by rw [h1_0]
        _ ↔ w2 j = w2 z0 := hiff j z0
        _ ↔ w2 j = 0 := by rw [h2_0]
    let S1 := (Finset.univ : Finset (Fin q)).filter (fun j => w1 j ≠ 0)
    have hS1_ne : S1.Nonempty := by
      obtain ⟨i2, _, hi2⟩ := (seen2_iff w1 q).mp h1_2
      exact ⟨i2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi2]; exact fin3_two_ne_zero⟩⟩
    let i1 := S1.min' hS1_ne
    have hi1_mem : i1 ∈ S1 := Finset.min'_mem S1 hS1_ne
    have hi1_ne0 : w1 i1 ≠ 0 := (Finset.mem_filter.mp hi1_mem).2
    have hi1_w1 : w1 i1 = 1 := by
      have hne2 : w1 i1 ≠ 2 := by
        intro he2
        obtain ⟨j, hjlt, hj1⟩ := (seen1_iff w1 i1.val).mp (h1_1 i1 he2)
        have hjmem : j ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hj1]; exact fin3_one_ne_zero⟩
        have hle : i1 ≤ j := Finset.min'_le S1 j hjmem
        exact Nat.not_lt.mpr hle hjlt
      exact fin3_eq_one_of_ne (w1 i1) hi1_ne0 hne2
    have hi1_w2 : w2 i1 = 1 := by
      have hw2_ne0 : w2 i1 ≠ 0 := fun h0 => hi1_ne0 ((hz0 i1).mpr h0)
      have hne2 : w2 i1 ≠ 2 := by
        intro he2
        obtain ⟨j, hjlt, hj1⟩ := (seen1_iff w2 i1.val).mp (h2_1 i1 he2)
        have hj_w1_ne0 : w1 j ≠ 0 := fun h0 => by
          have := (hz0 j).mp h0
          rw [hj1] at this
          exact fin3_one_ne_zero this
        have hjmem : j ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_w1_ne0⟩
        have hle : i1 ≤ j := Finset.min'_le S1 j hjmem
        exact Nat.not_lt.mpr hle hjlt
      exact fin3_eq_one_of_ne (w2 i1) hw2_ne0 hne2
    have hz1 : ∀ j : Fin q, w1 j = 1 ↔ w2 j = 1 := by
      intro j
      calc w1 j = 1 ↔ w1 j = w1 i1 := by rw [hi1_w1]
        _ ↔ w2 j = w2 i1 := hiff j i1
        _ ↔ w2 j = 1 := by rw [hi1_w2]
    funext j
    exact fin3_eq_of_iff (w1 j) (w2 j) (hz0 j) (hz1 j)
  · intro Pmat hPmat
    obtain ⟨u, hu_mem, rfl⟩ := Finset.mem_image.mp hPmat
    obtain ⟨hu_onto, hpu⟩ := Finset.mem_filter.mp hu_mem
    have hsurj : Function.Surjective u := (Finset.mem_filter.mp hu_onto).2
    let z0 : Fin q := ⟨0, hq0⟩
    let c0 := u z0
    let S := (Finset.univ : Finset (Fin q)).filter (fun j => u j ≠ c0)
    have hS_ne : S.Nonempty := by
      obtain ⟨j, hj⟩ := hsurj (shift1Val c0)
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [hj]
      exact shift1Val_ne_self c0
    let i1 := S.min' hS_ne
    have hi1_ne : c0 ≠ u i1 := ((Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2).symm
    let c1 := u i1
    let c2 := thirdCol c0 c1
    obtain ⟨h02, h12⟩ := thirdCol_ne c0 c1 hi1_ne
    let π := permOf3 c0 c1 c2 hi1_ne h02 h12
    let w : Fin q → Fin 3 := π.symm ∘ u
    have hπ0 : π.symm c0 = 0 := by
      change π.symm (π 0) = 0
      exact π.symm_apply_apply 0
    have hπ1 : π.symm c1 = 1 := by
      change π.symm (π 1) = 1
      exact π.symm_apply_apply 1
    have hπ2 : π.symm c2 = 2 := by
      change π.symm (π 2) = 2
      exact π.symm_apply_apply 2
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, (hinv π.symm u).mpr hpu⟩⟩, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · show π.symm (u z0) = 0
        exact hπ0
      · intro j hj2
        have huj : u j = c2 := by
          have h1 : π (π.symm (u j)) = π 2 := congrArg π hj2
          rw [π.apply_symm_apply] at h1
          exact h1
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [huj]; exact h02.symm⟩
        have hle : i1 ≤ j := Finset.min'_le S j hjS
        have hne_ij : i1 ≠ j := by
          intro heq
          have : c1 = c2 := by dsimp only [c1]; rw [heq, huj]
          exact h12 this
        have hlt : i1.val < j.val := Nat.lt_of_le_of_ne hle (Fin.val_ne_of_ne hne_ij)
        exact (seen1_iff w j.val).mpr ⟨i1, hlt, hπ1⟩
      · obtain ⟨i2, hi2⟩ := hsurj c2
        exact (seen2_iff w q).mpr ⟨i2, i2.isLt, by show π.symm (u i2) = 2; rw [hi2]; exact hπ2⟩
    · funext a b
      simp only [pat, w, Function.comp_apply, Equiv.apply_eq_iff_eq]

private lemma main_thm :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ K : ℕ, ∀ q t : ℕ, 3 ≤ q → 0 < t →
      let C := Fin 3
      let P := {p : Fin q × Fin q // p.1 < p.2}
      let J := Fin t × P
      let E := J × Fin 2
      let pat := fun (w : Fin q → C) (i j : Fin q) => decide (w i = w j)
      let onto := (Finset.univ : Finset (Fin q → C)).filter Function.Surjective
      ∃ k : ℕ, ∃ (G : SimpleGraph (Fin k ⊕ E)) (side : Fin k → Bool),
        let loc := fun v : E => (Sum.inr v : Fin k ⊕ E)
        let shore := Sum.elim side (fun v : E => decide (v.2 = 1))
        let g := fun D : Finset J => G.deleteEdges {a | ∃ j ∈ D, a = s(loc (j,0), loc (j,1))}
        let base := (Finset.univ : Finset (Fin k → C)).filter (fun x =>
          ∀ i j, G.Adj (Sum.inl i) (Sum.inl j) → x i ≠ x j)
        k ≤ K*(q*t+1) ∧ (∀ i j : E, G.Adj (loc i) (loc j) ↔ i.1 = j.1 ∧ i.2 ≠ j.2) ∧
        (∀ i (j : E), G.Adj i (loc j) → shore i ≠ shore (loc j)) ∧
        (∀ v : E, G.degree (loc v) = 3) ∧
        (base.image (fun x i j => decide (x i = x j))).card = (onto.image pat).card^t ∧
        (∀ x ∈ base, ((Finset.univ : Finset (E → C)).filter (fun y =>
          ∀ i j, (g Finset.univ).Adj i j → Sum.elim x y i ≠ Sum.elim x y j)).card = 1) ∧
        ∀ D : Finset J,
          let whole := (Finset.univ : Finset (Fin k ⊕ E → C)).filter (fun x =>
            ∀ i j, (g D).Adj i j → x i ≠ x j)
          whole.card = 6 * Finset.univ.prod (fun a : Fin t =>
            ((onto.filter (fun w => ∀ p : P, (a,p) ∉ D → w p.val.1 ≠ w p.val.2)).image pat).card) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  refine ⟨40, fun q t hq ht => ?_⟩
  dsimp only
  refine ⟨coreK q t, fullGraph q t, coreSide q t, ?_⟩
  set k := coreK q t
  set G := fullGraph q t
  set side := coreSide q t
  set loc := fun v : EIdx q t => (Sum.inr v : Fin k ⊕ EIdx q t)
  set shore := Sum.elim side (fun v : EIdx q t => decide (v.2 = 1))
  set g := fun D : Finset (JIdx q t) => G.deleteEdges {a | ∃ j ∈ D, a = s(loc (j,0), loc (j,1))}
  set base := (Finset.univ : Finset (Fin k → Fin 3)).filter (fun x =>
    ∀ i j, G.Adj (Sum.inl i) (Sum.inl j) → x i ≠ x j)
  set pat := fun (w : Fin q → Fin 3) (i j : Fin q) => decide (w i = w j)
  set onto := (Finset.univ : Finset (Fin q → Fin 3)).filter Function.Surjective
  have hk_le : k ≤ 40 * (q * t + 1) := coreK_le q t
  have hloc_adj : ∀ i j : EIdx q t, G.Adj (loc i) (loc j) ↔ i.1 = j.1 ∧ i.2 ≠ j.2 :=
    fun _ _ => Iff.rfl
  have hshore : ∀ i (j : EIdx q t), G.Adj i (loc j) → shore i ≠ shore (loc j) :=
    shore_prop q t
  have hdeg : ∀ v : EIdx q t, G.degree (loc v) = 3 := degree_loc q t
  let canonSet : Finset (Fin q → Fin 3) :=
    (Finset.univ : Finset (Fin q → Fin 3)).filter (fun w => IsCanon hq w)
  let canonTups : Finset (Fin t → Fin q → Fin 3) := Fintype.piFinset (fun _ : Fin t => canonSet)
  have hbase_char : ∀ x : Fin k → Fin 3, x ∈ base ↔
      ∃ (π : Equiv.Perm (Fin 3)) (W : Fin t → Fin q → Fin 3),
        (∀ a, IsCanon hq (W a)) ∧ x = π ∘ buildAnchored W := by
    intro x
    simp only [base, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have h01 : x (palNode q t 0) ≠ x (palNode q t 1) :=
        hx _ _ (Or.inl (Or.inl (Or.inl ⟨rfl, rfl⟩)))
      have h02 : x (palNode q t 0) ≠ x (palNode q t 2) :=
        hx _ _ (Or.inl (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      have h12 : x (palNode q t 1) ≠ x (palNode q t 2) :=
        hx _ _ (Or.inl (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      let π := permOf3 _ _ _ h01 h02 h12
      let x0 : Fin k → Fin 3 := π.symm ∘ x
      have hx0_prop : ∀ u v, G.Adj (Sum.inl u) (Sum.inl v) → x0 u ≠ x0 v := by
        intro u v huv heq
        exact hx u v huv (π.symm.injective heq)
      have hp0 : x0 (palNode q t 0) = 0 := by
        change π.symm (π 0) = 0; exact π.symm_apply_apply 0
      have hp1 : x0 (palNode q t 1) = 1 := by
        change π.symm (π 1) = 1; exact π.symm_apply_apply 1
      have hp2 : x0 (palNode q t 2) = 2 := by
        change π.symm (π 2) = 2; exact π.symm_apply_apply 2
      obtain ⟨hcan, hx0_eq⟩ := (anchored_core_iff hq x0 hp0 hp1 hp2).mp hx0_prop
      refine ⟨π, fun a i => x0 (bNode a i 0), hcan, ?_⟩
      funext u
      have := congrFun hx0_eq u
      simpa [x0] using congrArg π this
    · rintro ⟨π, W, hcan, rfl⟩ u v huv heq
      have hx0 := π.injective heq
      have hW0 : (fun a i => buildAnchored W (bNode a i 0)) = W := by
        funext a i
        rw [buildAnchored_bNode]
        rfl
      have hW0a : ∀ a, (fun i => buildAnchored W (bNode a i 0)) = W a := by
        intro a; funext i; rw [buildAnchored_bNode]; rfl
      have hp0 : buildAnchored W (palNode q t 0) = 0 := buildAnchored_pal W 0
      have hp1 : buildAnchored W (palNode q t 1) = 1 := buildAnchored_pal W 1
      have hp2 : buildAnchored W (palNode q t 2) = 2 := buildAnchored_pal W 2
      have hprop := (anchored_core_iff hq (buildAnchored W) hp0 hp1 hp2).mpr
        ⟨fun a => by rw [hW0a a]; exact hcan a, by rw [hW0]⟩
      exact hprop u v huv hx0
  have hpair_inj : ∀ (π1 π2 : Equiv.Perm (Fin 3)) (W1 W2 : Fin t → Fin q → Fin 3),
      (π1 : Fin 3 → Fin 3) ∘ buildAnchored W1 = (π2 : Fin 3 → Fin 3) ∘ buildAnchored W2 →
      π1 = π2 ∧ W1 = W2 := by
    intro π1 π2 W1 W2 heq
    have hπ : π1 = π2 := Equiv.ext fun c => by
      have := congrFun heq (palNode q t c)
      simpa [Function.comp_apply, buildAnchored_pal] using this
    subst hπ
    refine ⟨rfl, ?_⟩
    funext a i
    have := π1.injective (congrFun heq (bNode a i 0))
    simpa [buildAnchored_bNode, blockFill] using this
  have hprop5 : (base.image (fun x i j => decide (x i = x j))).card = (onto.image pat).card ^ t := by
    let eqPat := fun (x : Fin k → Fin 3) (i j : Fin k) => decide (x i = x j)
    have himg_eq : base.image eqPat = canonTups.image (fun W => eqPat (buildAnchored W)) := by
      ext Pmat
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨π, W, hcan, rfl⟩ := (hbase_char x).mp hx
        refine ⟨W, Fintype.mem_piFinset.mpr (fun a => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcan a⟩), ?_⟩
        funext i j
        simp [eqPat, Function.comp_apply, Equiv.apply_eq_iff_eq]
      · rintro ⟨W, hW, rfl⟩
        have hcan : ∀ a, IsCanon hq (W a) := fun a => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hW a)).2
        refine ⟨buildAnchored W, (hbase_char _).mpr ⟨Equiv.refl _, W, hcan, rfl⟩, rfl⟩
    rw [himg_eq]
    rw [Finset.card_image_of_injOn]
    · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have htrue := card_canon_eq_image_pat hq (fun _ => True) (fun _ _ => Iff.rfl)
      simpa [canonSet, onto, pat] using htrue
    · intro W1 _ W2 _ heq
      dsimp only at heq
      funext a i
      let c := W1 a i
      have h1 : eqPat (buildAnchored W1) (bNode a i 0) (palNode q t c) = true := by
        simp [eqPat, buildAnchored_bNode, buildAnchored_pal, blockFill, c]
      rw [heq] at h1
      have h2 : buildAnchored W2 (bNode a i 0) = buildAnchored W2 (palNode q t c) := of_decide_eq_true h1
      simpa [buildAnchored_bNode, buildAnchored_pal, blockFill, c] using h2.symm
  have hdel_inl_inl : ∀ (D : Finset (JIdx q t)) (u v : Fin k),
      (g D).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj (Sum.inl u) (Sum.inl v) := by
    intro D u v
    simp only [g, SimpleGraph.deleteEdges_adj, Set.mem_setOf_eq]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rintro ⟨j, _, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [loc] at h1
  have hdel_inl_inr : ∀ (D : Finset (JIdx q t)) (u : Fin k) (e : EIdx q t),
      (g D).Adj (Sum.inl u) (loc e) ↔ crossEdge q t u e := by
    intro D u e
    simp only [g, SimpleGraph.deleteEdges_adj, Set.mem_setOf_eq]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rintro ⟨j, _, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [loc] at h1
  have hdel_inr_inr : ∀ (D : Finset (JIdx q t)) (e1 e2 : EIdx q t),
      (g D).Adj (loc e1) (loc e2) ↔ (e1.1 = e2.1 ∧ e1.2 ≠ e2.2 ∧ e1.1 ∉ D) := by
    intro D e1 e2
    simp only [g, SimpleGraph.deleteEdges_adj, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hj, hne⟩, hnot⟩
      refine ⟨hj, hne, fun hmem => hnot ⟨e1.1, hmem, ?_⟩⟩
      rcases e1 with ⟨j1, b1⟩
      rcases e2 with ⟨j2, b2⟩
      dsimp only at hj hne
      subst hj
      fin_cases b1 <;> fin_cases b2
      · exact absurd rfl hne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne
    · rintro ⟨hj, hne, hnmem⟩
      refine ⟨⟨hj, hne⟩, ?_⟩
      rintro ⟨j, hjD, heq⟩
      apply hnmem
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := (Prod.ext_iff.mp (Sum.inr.inj h1)).1
        rwa [this]
      · have := (Prod.ext_iff.mp (Sum.inr.inj h1)).1
        rwa [this]
  let uniqueY (π : Equiv.Perm (Fin 3)) (W : Fin t → Fin q → Fin 3) : EIdx q t → Fin 3 :=
    fun e => if e.2 = 0 then π (W e.1.1 e.1.2.val.1) else π (W e.1.1 e.1.2.val.2)
  have hy_unique : ∀ (π : Equiv.Perm (Fin 3)) (W : Fin t → Fin q → Fin 3) (y : EIdx q t → Fin 3),
      (∀ (u : Fin k) (e : EIdx q t), crossEdge q t u e → (π ∘ buildAnchored W) u ≠ y e) ↔
        y = uniqueY π W := by
    intro π W y
    constructor
    · intro H
      funext ⟨⟨a, p⟩, b⟩
      fin_cases b
      · have h33 := H (bNode a p.val.1 33) ((a, p), 0) (by simp [crossEdge])
        have h34 := H (bNode a p.val.1 34) ((a, p), 0) (by simp [crossEdge])
        simp only [Function.comp_apply, buildAnchored_bNode, blockFill, shift1_out] at h33 h34
        have h1 : shift1Val (W a p.val.1) ≠ π.symm (y ((a, p), 0)) :=
          fun he => h33 (by simpa using congrArg π he)
        have h2 : shift2Val (W a p.val.1) ≠ π.symm (y ((a, p), 0)) :=
          fun he => h34 (by simpa using congrArg π he)
        have heq := (recover_from_shifts _ _).mp ⟨h1, h2⟩
        have := congrArg π heq
        simpa [uniqueY] using this
      · have h10 : (1 : Fin 2) ≠ 0 := fin2_one_ne_zero
        have h35 := H (bNode a p.val.2 35) ((a, p), 1) (by simp [crossEdge, h10])
        have h36 := H (bNode a p.val.2 36) ((a, p), 1) (by simp [crossEdge, h10])
        simp only [Function.comp_apply, buildAnchored_bNode, blockFill] at h35 h36
        have h1 : shift1Val (W a p.val.2) ≠ π.symm (y ((a, p), 1)) :=
          fun he => h35 (by simpa using congrArg π he)
        have h2 : shift2Val (W a p.val.2) ≠ π.symm (y ((a, p), 1)) :=
          fun he => h36 (by simpa using congrArg π he)
        have heq := (recover_from_shifts _ _).mp ⟨h1, h2⟩
        have := congrArg π heq
        simpa [uniqueY, h10] using this
    · rintro rfl u ⟨⟨a, p⟩, b⟩ hcr
      revert hcr
      refine fin2_cases (fun b => crossEdge q t u ((a, p), b) →
          (π ∘ buildAnchored W) u ≠ uniqueY π W ((a, p), b)) ?_ ?_ b
      · intro hcr
        dsimp only [crossEdge] at hcr
        rw [if_pos rfl] at hcr
        rcases hcr with rfl | rfl
        · dsimp only [Function.comp_apply, uniqueY]
          rw [if_pos rfl, buildAnchored_bNode, blockFill_33, shift1_out]
          intro he
          exact ((recover_from_shifts (W a p.val.1) (W a p.val.1)).mpr rfl).1 (π.injective he)
        · dsimp only [Function.comp_apply, uniqueY]
          rw [if_pos rfl, buildAnchored_bNode, blockFill_34]
          intro he
          exact ((recover_from_shifts (W a p.val.1) (W a p.val.1)).mpr rfl).2 (π.injective he)
      · intro hcr
        have h10 : (1 : Fin 2) ≠ 0 := fin2_one_ne_zero
        dsimp only [crossEdge] at hcr
        rw [if_neg h10] at hcr
        rcases hcr with rfl | rfl
        · dsimp only [Function.comp_apply, uniqueY]
          rw [if_neg h10, buildAnchored_bNode, blockFill_35]
          intro he
          exact ((recover_from_shifts (W a p.val.2) (W a p.val.2)).mpr rfl).1 (π.injective he)
        · dsimp only [Function.comp_apply, uniqueY]
          rw [if_neg h10, buildAnchored_bNode, blockFill_36]
          intro he
          exact ((recover_from_shifts (W a p.val.2) (W a p.val.2)).mpr rfl).2 (π.injective he)
  have hprop6 : ∀ x ∈ base, ((Finset.univ : Finset (EIdx q t → Fin 3)).filter (fun y =>
      ∀ i j, (g Finset.univ).Adj i j → Sum.elim x y i ≠ Sum.elim x y j)).card = 1 := by
    intro x hx
    obtain ⟨π, W, hcan, rfl⟩ := (hbase_char x).mp hx
    have hx_base : ∀ u v, G.Adj (Sum.inl u) (Sum.inl v) → (π ∘ buildAnchored W) u ≠ (π ∘ buildAnchored W) v :=
      (Finset.mem_filter.mp hx).2
    have hset_eq : (Finset.univ : Finset (EIdx q t → Fin 3)).filter (fun y =>
        ∀ i j, (g Finset.univ).Adj i j → Sum.elim (π ∘ buildAnchored W) y i ≠ Sum.elim (π ∘ buildAnchored W) y j) =
        {uniqueY π W} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [← hy_unique π W y]
      constructor
      · intro H u e hcr
        exact H (Sum.inl u) (loc e) ((hdel_inl_inr Finset.univ u e).mpr hcr)
      · intro H i j hij
        cases i with
        | inl u =>
          cases j with
          | inl v => exact hx_base u v ((hdel_inl_inl Finset.univ u v).mp hij)
          | inr e => exact H u e ((hdel_inl_inr Finset.univ u e).mp hij)
        | inr e1 =>
          cases j with
          | inl u =>
            exact (H u e1 ((hdel_inl_inr Finset.univ u e1).mp hij.symm)).symm
          | inr e2 =>
            obtain ⟨_, _, hnmem⟩ := (hdel_inr_inr Finset.univ e1 e2).mp hij
            exact absurd (Finset.mem_univ _) hnmem
    rw [hset_eq, Finset.card_singleton]
  have hprop7 : ∀ D : Finset (JIdx q t),
      let whole := (Finset.univ : Finset (Fin k ⊕ EIdx q t → Fin 3)).filter (fun x =>
        ∀ i j, (g D).Adj i j → x i ≠ x j)
      whole.card = 6 * Finset.univ.prod (fun a : Fin t =>
        ((onto.filter (fun w => ∀ p : PairQ q, (a,p) ∉ D → w p.val.1 ≠ w p.val.2)).image pat).card) := by
    intro D
    dsimp only
    let goodA (a : Fin t) : Finset (Fin q → Fin 3) :=
      (Finset.univ : Finset (Fin q → Fin 3)).filter
        (fun w => IsCanon hq w ∧ ∀ p : PairQ q, (a, p) ∉ D → w p.val.1 ≠ w p.val.2)
    let paramSet : Finset (Equiv.Perm (Fin 3) × (Fin t → Fin q → Fin 3)) :=
      (Finset.univ : Finset (Equiv.Perm (Fin 3))) ×ˢ Fintype.piFinset goodA
    let whole := (Finset.univ : Finset (Fin k ⊕ EIdx q t → Fin 3)).filter (fun x =>
      ∀ i j, (g D).Adj i j → x i ≠ x j)
    have hcard_eq : whole.card = paramSet.card := by
      symm
      refine Finset.card_bij (fun pw _ => Sum.elim (pw.1 ∘ buildAnchored pw.2) (uniqueY pw.1 pw.2)) ?_ ?_ ?_
      · rintro ⟨π, W⟩ hmem
        dsimp only [paramSet, goodA] at hmem
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          Finset.mem_filter] at hmem
        have hcan : ∀ a, IsCanon hq (W a) := fun a => (hmem a).1
        have hpairs : ∀ a (p : PairQ q), (a, p) ∉ D → W a p.val.1 ≠ W a p.val.2 := fun a => (hmem a).2
        have hx_mem : π ∘ buildAnchored W ∈ base := (hbase_char _).mpr ⟨π, W, hcan, rfl⟩
        have hx_prop := (Finset.mem_filter.mp hx_mem).2
        have hy_prop := (hy_unique π W (uniqueY π W)).mpr rfl
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => ?_⟩
        cases i with
        | inl u =>
          cases j with
          | inl v => exact hx_prop u v ((hdel_inl_inl D u v).mp hij)
          | inr e => exact hy_prop u e ((hdel_inl_inr D u e).mp hij)
        | inr e1 =>
          cases j with
          | inl u =>
            exact (hy_prop u e1 ((hdel_inl_inr D u e1).mp hij.symm)).symm
          | inr e2 =>
            obtain ⟨hj, hne, hnD⟩ := (hdel_inr_inr D e1 e2).mp hij
            rcases e1 with ⟨⟨a1, p1⟩, b1⟩
            rcases e2 with ⟨⟨a2, p2⟩, b2⟩
            dsimp only at hj hne hnD
            have ha : a1 = a2 := (Prod.ext_iff.mp hj).1
            have hp : p1 = p2 := (Prod.ext_iff.mp hj).2
            subst ha; subst hp
            clear hij hj
            revert hne
            refine fin2_cases (fun b1 => b1 ≠ b2 →
                Sum.elim (π ∘ buildAnchored W) (uniqueY π W) (Sum.inr ((a1, p1), b1)) ≠
                Sum.elim (π ∘ buildAnchored W) (uniqueY π W) (Sum.inr ((a1, p1), b2))) ?_ ?_ b1
            · refine fin2_cases (fun b2 => (0 : Fin 2) ≠ b2 →
                  Sum.elim (π ∘ buildAnchored W) (uniqueY π W) (Sum.inr ((a1, p1), 0)) ≠
                  Sum.elim (π ∘ buildAnchored W) (uniqueY π W) (Sum.inr ((a1, p1), b2))) ?_ ?_ b2
              · intro hne; exact absurd rfl hne
              · intro _
                have h10 : (1 : Fin 2) ≠ 0 := fin2_one_ne_zero
                dsimp only [Sum.elim_inr, uniqueY]
                rw [if_pos rfl, if_neg h10]
                exact fun he => hpairs a1 p1 hnD (π.injective he)
            · refine fin2_cases (fun b2 => (1 : Fin 2) ≠ b2 →
                  Sum.elim (π ∘ buildAnchored W) (uniqueY π W) (Sum.inr ((a1, p1), 1)) ≠
                  Sum.elim (π ∘ buildAnchored W) (uniqueY π W) (Sum.inr ((a1, p1), b2))) ?_ ?_ b2
              · intro _
                have h10 : (1 : Fin 2) ≠ 0 := fin2_one_ne_zero
                dsimp only [Sum.elim_inr, uniqueY]
                rw [if_neg h10, if_pos rfl]
                exact fun he => (hpairs a1 p1 hnD).symm (π.injective he)
              · intro hne; exact absurd rfl hne
      · rintro ⟨π1, W1⟩ _ ⟨π2, W2⟩ _ heq
        have hx_eq : (π1 : Fin 3 → Fin 3) ∘ buildAnchored W1 = (π2 : Fin 3 → Fin 3) ∘ buildAnchored W2 := by
          funext u
          exact congrFun heq (Sum.inl u)
        obtain ⟨rfl, rfl⟩ := hpair_inj π1 π2 W1 W2 hx_eq
        rfl
      · intro z hz
        have hz_prop := (Finset.mem_filter.mp hz).2
        let x : Fin k → Fin 3 := fun u => z (Sum.inl u)
        let y : EIdx q t → Fin 3 := fun e => z (Sum.inr e)
        have hzx : z = Sum.elim x y := by
          funext w; cases w <;> rfl
        have hx_base : x ∈ base := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => ?_⟩
          exact hz_prop (Sum.inl u) (Sum.inl v) ((hdel_inl_inl D u v).mpr huv)
        obtain ⟨π, W, hcan, hx_eq⟩ := (hbase_char x).mp hx_base
        have hy_eq : y = uniqueY π W := by
          apply (hy_unique π W y).mp
          intro u e hcr
          rw [← hx_eq]
          exact hz_prop (Sum.inl u) (loc e) ((hdel_inl_inr D u e).mpr hcr)
        refine ⟨(π, W), ?_, ?_⟩
        · dsimp only [paramSet, goodA]
          simp only [Finset.mem_product, Finset.mem_univ, true_and, Fintype.mem_piFinset,
            Finset.mem_filter]
          intro a
          refine ⟨hcan a, fun p hnD => ?_⟩
          have hadj : (g D).Adj (loc ((a, p), 0)) (loc ((a, p), 1)) :=
            (hdel_inr_inr D ((a, p), 0) ((a, p), 1)).mpr ⟨rfl, fin2_zero_ne_one, hnD⟩
          have hne := hz_prop _ _ hadj
          have h10 : (1 : Fin 2) ≠ 0 := fin2_one_ne_zero
          have hy0 : z (loc ((a, p), 0)) = π (W a p.val.1) := by
            change y ((a, p), 0) = _; rw [hy_eq]; dsimp only [uniqueY]; rw [if_pos rfl]
          have hy1 : z (loc ((a, p), 1)) = π (W a p.val.2) := by
            change y ((a, p), 1) = _; rw [hy_eq]; dsimp only [uniqueY]; rw [if_neg h10]
          rw [hy0, hy1] at hne
          exact fun hw => hne (congrArg π hw)
        · rw [hzx, hx_eq, hy_eq]
    rw [hcard_eq]
    dsimp only [paramSet]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      show Nat.factorial 3 = 6 from rfl, Fintype.card_piFinset]
    congr 1
    apply Finset.prod_congr rfl
    intro a _
    have hinv : ∀ (σ : Equiv.Perm (Fin 3)) (w : Fin q → Fin 3),
        (∀ p : PairQ q, (a, p) ∉ D → (σ ∘ w) p.val.1 ≠ (σ ∘ w) p.val.2) ↔
        (∀ p : PairQ q, (a, p) ∉ D → w p.val.1 ≠ w p.val.2) := by
      intro σ w
      simp [Function.comp_apply]
    simpa [goodA, onto, pat] using card_canon_eq_image_pat hq
      (fun w => ∀ p : PairQ q, (a, p) ∉ D → w p.val.1 ≠ w p.val.2) hinv
  exact ⟨hk_le, hloc_adj, hshore, hdeg, hprop5, hprop6, hprop7⟩

end PEqualNP.Outside.L_meta_61441_aux

theorem PEqualNP.Outside.L_meta_61441 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : ℕ, ∀ q t : ℕ, 3 ≤ q → 0 < t →
  let C := Fin 3
  let P := {p : Fin q × Fin q // p.1 < p.2}
  let J := Fin t × P
  let E := J × Fin 2
  let pat := fun (w : Fin q → C) (i j : Fin q) => decide (w i = w j)
  let onto := (Finset.univ : Finset (Fin q → C)).filter Function.Surjective
  ∃ k : ℕ, ∃ (G : SimpleGraph (Fin k ⊕ E)) (side : Fin k → Bool),
    let loc := fun v : E => (Sum.inr v : Fin k ⊕ E)
    let shore := Sum.elim side (fun v : E => decide (v.2 = 1))
    let g := fun D : Finset J => G.deleteEdges {a | ∃ j ∈ D, a = s(loc (j,0), loc (j,1))}
    let base := (Finset.univ : Finset (Fin k → C)).filter (fun x =>
      ∀ i j, G.Adj (Sum.inl i) (Sum.inl j) → x i ≠ x j)
    k ≤ K*(q*t+1) ∧ (∀ i j : E, G.Adj (loc i) (loc j) ↔ i.1 = j.1 ∧ i.2 ≠ j.2) ∧
    (∀ i (j : E), G.Adj i (loc j) → shore i ≠ shore (loc j)) ∧
    (∀ v : E, G.degree (loc v) = 3) ∧
    (base.image (fun x i j => decide (x i = x j))).card = (onto.image pat).card^t ∧
    (∀ x ∈ base, ((Finset.univ : Finset (E → C)).filter (fun y =>
      ∀ i j, (g Finset.univ).Adj i j → Sum.elim x y i ≠ Sum.elim x y j)).card = 1) ∧
    ∀ D : Finset J,
      let whole := (Finset.univ : Finset (Fin k ⊕ E → C)).filter (fun x =>
        ∀ i j, (g D).Adj i j → x i ≠ x j)
      whole.card = 6 * Finset.univ.prod (fun a : Fin t =>
        ((onto.filter (fun w => ∀ p : P, (a,p) ∉ D → w p.val.1 ≠ w p.val.2)).image pat).card) :=
  PEqualNP.Outside.L_meta_61441_aux.main_thm
